/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Enclose

/-!
# Sine enclosures for the evaluation table

Each folded argument `t ∈ (0, 1/2]` has `sin(π t)` inside a 12-decimal
window of the degree-16 double-angle polynomial, plus `angleErr`.
-/

namespace BotgeLean

@[expose] public section
theorem sinCenters_56 :
    (889889581301 / 1000000000000 ≤
        2 * sinPoly (54855152974791 / 100000000000000) *
          cosPoly (54855152974791 / 100000000000000) ∧
      2 * sinPoly (54855152974791 / 100000000000000) *
          cosPoly (54855152974791 / 100000000000000) ≤
        444944790651 / 500000000000) ∧
    (178033863969 / 200000000000 ≤
        2 * sinPoly (13721458147637 / 25000000000000) *
          cosPoly (13721458147637 / 25000000000000) ∧
      2 * sinPoly (13721458147637 / 25000000000000) *
          cosPoly (13721458147637 / 25000000000000) ≤
        445084659923 / 500000000000) ∧
    (222612180811 / 250000000000 ≤
        2 * sinPoly (27458256103153 / 50000000000000) *
          cosPoly (27458256103153 / 50000000000000) ∧
      2 * sinPoly (27458256103153 / 50000000000000) *
          cosPoly (27458256103153 / 50000000000000) ≤
        178089744649 / 200000000000) ∧
    (222751631047 / 250000000000 ≤
        2 * sinPoly (54977871437821 / 100000000000000) *
          cosPoly (54977871437821 / 100000000000000) ∧
      2 * sinPoly (54977871437821 / 100000000000000) *
          cosPoly (54977871437821 / 100000000000000) ≤
        891006524189 / 1000000000000) ∧
    (445572882397 / 500000000000 ≤
        2 * sinPoly (549932112457 / 1000000000000) *
          cosPoly (549932112457 / 1000000000000) ∧
      2 * sinPoly (549932112457 / 1000000000000) *
          cosPoly (549932112457 / 1000000000000) ≤
        178229152959 / 200000000000) ∧
    (178644860239 / 200000000000 ≤
        2 * sinPoly (55223308363883 / 100000000000000) *
          cosPoly (55223308363883 / 100000000000000) ∧
      2 * sinPoly (55223308363883 / 100000000000000) *
          cosPoly (55223308363883 / 100000000000000) ≤
        223306075299 / 250000000000) ∧
    (223581280489 / 250000000000 ≤
        2 * sinPoly (27673013413457 / 50000000000000) *
          cosPoly (27673013413457 / 50000000000000) ∧
      2 * sinPoly (27673013413457 / 50000000000000) *
          cosPoly (27673013413457 / 50000000000000) ≤
        894325121957 / 1000000000000) ∧
    (447641960519 / 500000000000 ≤
        2 * sinPoly (27726702741033 / 50000000000000) *
          cosPoly (27726702741033 / 50000000000000) ∧
      2 * sinPoly (27726702741033 / 50000000000000) *
          cosPoly (27726702741033 / 50000000000000) ≤
        895283921039 / 1000000000000) ∧
    (111927569421 / 125000000000 ≤
        2 * sinPoly (11093749057989 / 20000000000000) *
          cosPoly (11093749057989 / 20000000000000) ∧
      2 * sinPoly (11093749057989 / 20000000000000) *
          cosPoly (11093749057989 / 20000000000000) ≤
        895420555369 / 1000000000000) ∧
    (223991562439 / 250000000000 ≤
        2 * sinPoly (2776505226073 / 5000000000000) *
          cosPoly (2776505226073 / 5000000000000) ∧
      2 * sinPoly (2776505226073 / 5000000000000) *
          cosPoly (2776505226073 / 5000000000000) ≤
        895966249757 / 1000000000000) ∧
    (89623859101 / 100000000000 ≤
        2 * sinPoly (27780392068609 / 50000000000000) *
          cosPoly (27780392068609 / 50000000000000) ∧
      2 * sinPoly (27780392068609 / 50000000000000) *
          cosPoly (27780392068609 / 50000000000000) ≤
        896238591011 / 1000000000000) ∧
    (448255297417 / 500000000000 ≤
        2 * sinPoly (3474466484561 / 6250000000000) *
          cosPoly (3474466484561 / 6250000000000) ∧
      2 * sinPoly (3474466484561 / 6250000000000) *
          cosPoly (3474466484561 / 6250000000000) ≤
        179302118967 / 200000000000) ∧
    (448391130563 / 500000000000 ≤
        2 * sinPoly (55622143368733 / 100000000000000) *
          cosPoly (55622143368733 / 100000000000000) ∧
      2 * sinPoly (55622143368733 / 100000000000000) *
          cosPoly (55622143368733 / 100000000000000) ≤
        896782261127 / 1000000000000) ∧
    (112131698723 / 125000000000 ≤
        2 * sinPoly (55652822984491 / 100000000000000) *
          cosPoly (55652822984491 / 100000000000000) ∧
      2 * sinPoly (55652822984491 / 100000000000000) *
          cosPoly (55652822984491 / 100000000000000) ≤
        179410717957 / 200000000000) ∧
    (179464916141 / 200000000000 ≤
        2 * sinPoly (55683502600249 / 100000000000000) *
          cosPoly (55683502600249 / 100000000000000) ∧
      2 * sinPoly (55683502600249 / 100000000000000) *
          cosPoly (55683502600249 / 100000000000000) ≤
        448662290353 / 500000000000) ∧
    (897595233787 / 1000000000000 ≤
        2 * sinPoly (27857091108003 / 50000000000000) *
          cosPoly (27857091108003 / 50000000000000) ∧
      2 * sinPoly (27857091108003 / 50000000000000) *
          cosPoly (27857091108003 / 50000000000000) ≤
        224398808447 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_447_1280 :
    (889889581301 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (447 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (447 / 1280 : ℚ)) ≤ (444944790651 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 54855152974791 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 447 / 1280) (mid := 54855152974791 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1789_5120 :
    (178033863969 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1789 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1789 / 5120 : ℚ)) ≤ (445084659923 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 13721458147637 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1789 / 5120) (mid := 13721458147637 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_179_512 :
    (222612180811 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (179 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (179 / 512 : ℚ)) ≤ (178089744649 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 27458256103153 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 179 / 512) (mid := 27458256103153 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_7_20 :
    (222751631047 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 20 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 20 : ℚ)) ≤ (891006524189 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 54977871437821 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 20) (mid := 54977871437821 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_717_2048 :
    (445572882397 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (717 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (717 / 2048 : ℚ)) ≤ (178229152959 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 549932112457 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 717 / 2048) (mid := 549932112457 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_45_128 :
    (178644860239 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 128 : ℚ)) ≤ (223306075299 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 55223308363883 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 128) (mid := 55223308363883 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_451_1280 :
    (223581280489 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (451 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (451 / 1280 : ℚ)) ≤ (894325121957 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 27673013413457 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 451 / 1280) (mid := 27673013413457 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_723_2048 :
    (447641960519 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (723 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (723 / 2048 : ℚ)) ≤ (895283921039 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 27726702741033 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 723 / 2048) (mid := 27726702741033 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_113_320 :
    (111927569421 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 320 : ℚ)) ≤ (895420555369 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 11093749057989 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 320) (mid := 11093749057989 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_181_512 :
    (223991562439 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (181 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (181 / 512 : ℚ)) ≤ (895966249757 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 2776505226073 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 181 / 512) (mid := 2776505226073 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1811_5120 :
    (89623859101 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1811 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1811 / 5120 : ℚ)) ≤ (896238591011 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 27780392068609 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1811 / 5120) (mid := 27780392068609 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_453_1280 :
    (448255297417 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (453 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (453 / 1280 : ℚ)) ≤ (179302118967 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 3474466484561 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 453 / 1280) (mid := 3474466484561 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1813_5120 :
    (448391130563 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1813 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1813 / 5120 : ℚ)) ≤ (896782261127 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 55622143368733 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1813 / 5120) (mid := 55622143368733 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_907_2560 :
    (112131698723 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (907 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (907 / 2560 : ℚ)) ≤ (179410717957 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 55652822984491 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 907 / 2560) (mid := 55652822984491 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_363_1024 :
    (179464916141 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (363 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (363 / 1024 : ℚ)) ≤ (448662290353 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 55683502600249 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 363 / 1024) (mid := 55683502600249 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_227_640 :
    (897595233787 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 640 : ℚ)) ≤ (224398808447 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_56
  refine sin_interval (mid := 27857091108003 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 640) (mid := 27857091108003 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_57 :
    (224533881507 / 250000000000 ≤
        2 * sinPoly (27887770723761 / 50000000000000) *
          cosPoly (27887770723761 / 50000000000000) ∧
      2 * sinPoly (27887770723761 / 50000000000000) *
          cosPoly (27887770723761 / 50000000000000) ≤
        898135526029 / 1000000000000) ∧
    (898674465693 / 1000000000000 ≤
        2 * sinPoly (55836900679037 / 100000000000000) *
          cosPoly (55836900679037 / 100000000000000) ∧
      2 * sinPoly (55836900679037 / 100000000000000) *
          cosPoly (55836900679037 / 100000000000000) ≤
        449337232847 / 500000000000) ∧
    (224937071013 / 250000000000 ≤
        2 * sinPoly (13989904785517 / 25000000000000) *
          cosPoly (13989904785517 / 25000000000000) ∧
      2 * sinPoly (13989904785517 / 25000000000000) *
          cosPoly (13989904785517 / 25000000000000) ≤
        899748284053 / 1000000000000) ∧
    (56250993251 / 62500000000 ≤
        2 * sinPoly (27995149378913 / 50000000000000) *
          cosPoly (27995149378913 / 50000000000000) ∧
      2 * sinPoly (27995149378913 / 50000000000000) *
          cosPoly (27995149378913 / 50000000000000) ≤
        900015892017 / 1000000000000) ∧
    (112535395141 / 125000000000 ≤
        2 * sinPoly (3501311148349 / 6250000000000) *
          cosPoly (3501311148349 / 6250000000000) ∧
      2 * sinPoly (3501311148349 / 6250000000000) *
          cosPoly (3501311148349 / 6250000000000) ≤
        900283161129 / 1000000000000) ∧
    (900550091287 / 1000000000000 ≤
        2 * sinPoly (56051657989341 / 100000000000000) *
          cosPoly (56051657989341 / 100000000000000) ∧
      2 * sinPoly (56051657989341 / 100000000000000) *
          cosPoly (56051657989341 / 100000000000000) ≤
        112568761411 / 125000000000) ∧
    (900816682393 / 1000000000000 ≤
        2 * sinPoly (56082337605099 / 100000000000000) *
          cosPoly (56082337605099 / 100000000000000) ∧
      2 * sinPoly (56082337605099 / 100000000000000) *
          cosPoly (56082337605099 / 100000000000000) ≤
        450408341197 / 500000000000) ∧
    (450541467173 / 500000000000 ≤
        2 * sinPoly (56113017220857 / 100000000000000) *
          cosPoly (56113017220857 / 100000000000000) ∧
      2 * sinPoly (56113017220857 / 100000000000000) *
          cosPoly (56113017220857 / 100000000000000) ≤
        901082934347 / 1000000000000) ∧
    (450674423523 / 500000000000 ≤
        2 * sinPoly (28071848418307 / 50000000000000) *
          cosPoly (28071848418307 / 50000000000000) ∧
      2 * sinPoly (28071848418307 / 50000000000000) *
          cosPoly (28071848418307 / 50000000000000) ≤
        901348847047 / 1000000000000) ∧
    (901879654283 / 1000000000000 ≤
        2 * sinPoly (5620505606813 / 10000000000000) *
          cosPoly (5620505606813 / 10000000000000) ∧
      2 * sinPoly (5620505606813 / 10000000000000) *
          cosPoly (5620505606813 / 10000000000000) ≤
        225469913571 / 250000000000) ∧
    (451006071951 / 500000000000 ≤
        2 * sinPoly (56220395876009 / 100000000000000) *
          cosPoly (56220395876009 / 100000000000000) ∧
      2 * sinPoly (56220395876009 / 100000000000000) *
          cosPoly (56220395876009 / 100000000000000) ≤
        902012143903 / 1000000000000) ∧
    (903989293123 / 1000000000000 ≤
        2 * sinPoly (3528155812137 / 6250000000000) *
          cosPoly (3528155812137 / 6250000000000) ∧
      2 * sinPoly (3528155812137 / 6250000000000) *
          cosPoly (3528155812137 / 6250000000000) ≤
        225997323281 / 250000000000) ∧
    (905947297807 / 1000000000000 ≤
        2 * sinPoly (28340295056187 / 50000000000000) *
          cosPoly (28340295056187 / 50000000000000) ∧
      2 * sinPoly (28340295056187 / 50000000000000) *
          cosPoly (28340295056187 / 50000000000000) ≤
        56621706113 / 62500000000) ∧
    (453297852257 / 500000000000 ≤
        2 * sinPoly (56757289151769 / 100000000000000) *
          cosPoly (56757289151769 / 100000000000000) ∧
      2 * sinPoly (56757289151769 / 100000000000000) *
          cosPoly (56757289151769 / 100000000000000) ≤
        181319140903 / 200000000000) ∧
    (906854469957 / 1000000000000 ≤
        2 * sinPoly (28393984383763 / 50000000000000) *
          cosPoly (28393984383763 / 50000000000000) ∧
      2 * sinPoly (28393984383763 / 50000000000000) *
          cosPoly (28393984383763 / 50000000000000) ≤
        453427234979 / 500000000000) ∧
    (226778223493 / 250000000000 ≤
        2 * sinPoly (14204662095821 / 25000000000000) *
          cosPoly (14204662095821 / 25000000000000) ∧
      2 * sinPoly (14204662095821 / 25000000000000) *
          cosPoly (14204662095821 / 25000000000000) ≤
        907112893973 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_909_2560 :
    (224533881507 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (909 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (909 / 2560 : ℚ)) ≤ (898135526029 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 27887770723761 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 909 / 2560) (mid := 27887770723761 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_91_256 :
    (898674465693 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 256 : ℚ)) ≤ (449337232847 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 55836900679037 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 256) (mid := 55836900679037 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_57_160 :
    (224937071013 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 160 : ℚ)) ≤ (899748284053 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 13989904785517 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 160) (mid := 13989904785517 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_365_1024 :
    (56250993251 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (365 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (365 / 1024 : ℚ)) ≤ (900015892017 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 27995149378913 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 365 / 1024) (mid := 27995149378913 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_913_2560 :
    (112535395141 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (913 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (913 / 2560 : ℚ)) ≤ (900283161129 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 3501311148349 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 913 / 2560) (mid := 3501311148349 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1827_5120 :
    (900550091287 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1827 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1827 / 5120 : ℚ)) ≤ (112568761411 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 56051657989341 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1827 / 5120) (mid := 56051657989341 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_457_1280 :
    (900816682393 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (457 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (457 / 1280 : ℚ)) ≤ (450408341197 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 56082337605099 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 457 / 1280) (mid := 56082337605099 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1829_5120 :
    (450541467173 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1829 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1829 / 5120 : ℚ)) ≤ (901082934347 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 56113017220857 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1829 / 5120) (mid := 56113017220857 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_183_512 :
    (450674423523 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (183 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (183 / 512 : ℚ)) ≤ (901348847047 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 28071848418307 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 183 / 512) (mid := 28071848418307 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_229_640 :
    (901879654283 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 640 : ℚ)) ≤ (225469913571 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 5620505606813 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 640) (mid := 5620505606813 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_733_2048 :
    (451006071951 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (733 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (733 / 2048 : ℚ)) ≤ (902012143903 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 56220395876009 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 733 / 2048) (mid := 56220395876009 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_23_64 :
    (903989293123 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 64 : ℚ)) ≤ (225997323281 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 3528155812137 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 64) (mid := 3528155812137 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_739_2048 :
    (905947297807 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (739 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (739 / 2048 : ℚ)) ≤ (56621706113 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 28340295056187 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 739 / 2048) (mid := 28340295056187 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_185_512 :
    (453297852257 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (185 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (185 / 512 : ℚ)) ≤ (181319140903 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 56757289151769 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 185 / 512) (mid := 56757289151769 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1851_5120 :
    (906854469957 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1851 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1851 / 5120 : ℚ)) ≤ (453427234979 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 28393984383763 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1851 / 5120) (mid := 28393984383763 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_463_1280 :
    (226778223493 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (463 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (463 / 1280 : ℚ)) ≤ (907112893973 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_57
  refine sin_interval (mid := 14204662095821 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 463 / 1280) (mid := 14204662095821 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_58 :
    (56710686029 / 62500000000 ≤
        2 * sinPoly (28424663999521 / 50000000000000) *
          cosPoly (28424663999521 / 50000000000000) ∧
      2 * sinPoly (28424663999521 / 50000000000000) *
          cosPoly (28424663999521 / 50000000000000) ≤
        181474195293 / 200000000000) ∧
    (181525743467 / 200000000000 ≤
        2 * sinPoly (142200019037 / 250000000000) *
          cosPoly (142200019037 / 250000000000) ∧
      2 * sinPoly (142200019037 / 250000000000) *
          cosPoly (142200019037 / 250000000000) ≤
        113453589667 / 125000000000) ∧
    (907886116487 / 1000000000000 ≤
        2 * sinPoly (56910687230557 / 100000000000000) *
          cosPoly (56910687230557 / 100000000000000) ∧
      2 * sinPoly (56910687230557 / 100000000000000) *
          cosPoly (56910687230557 / 100000000000000) ≤
        113485764561 / 125000000000) ∧
    (36325726953 / 40000000000 ≤
        2 * sinPoly (11388273369263 / 20000000000000) *
          cosPoly (11388273369263 / 20000000000000) ∧
      2 * sinPoly (11388273369263 / 20000000000000) *
          cosPoly (11388273369263 / 20000000000000) ≤
        454071586913 / 500000000000) ∧
    (90916798309 / 100000000000 ≤
        2 * sinPoly (28532042654673 / 50000000000000) *
          cosPoly (28532042654673 / 50000000000000) ∧
      2 * sinPoly (28532042654673 / 50000000000000) *
          cosPoly (28532042654673 / 50000000000000) ≤
        909167983091 / 1000000000000) ∧
    (454839167161 / 500000000000 ≤
        2 * sinPoly (57125444540861 / 100000000000000) *
          cosPoly (57125444540861 / 100000000000000) ∧
      2 * sinPoly (57125444540861 / 100000000000000) *
          cosPoly (57125444540861 / 100000000000000) ≤
        909678334323 / 1000000000000) ∧
    (182037463119 / 200000000000 ≤
        2 * sinPoly (57186803772377 / 100000000000000) *
          cosPoly (57186803772377 / 100000000000000) ∧
      2 * sinPoly (57186803772377 / 100000000000000) *
          cosPoly (57186803772377 / 100000000000000) ≤
        227546828899 / 250000000000) ∧
    (455220646129 / 500000000000 ≤
        2 * sinPoly (28608741694067 / 50000000000000) *
          cosPoly (28608741694067 / 50000000000000) ∧
      2 * sinPoly (28608741694067 / 50000000000000) *
          cosPoly (28608741694067 / 50000000000000) ≤
        910441292259 / 1000000000000) ∧
    (910694926143 / 1000000000000 ≤
        2 * sinPoly (14312040750973 / 25000000000000) *
          cosPoly (14312040750973 / 25000000000000) ∧
      2 * sinPoly (14312040750973 / 25000000000000) *
          cosPoly (14312040750973 / 25000000000000) ≤
        14229608221 / 15625000000) ∧
    (182189643431 / 200000000000 ≤
        2 * sinPoly (1145576852393 / 2000000000000) *
          cosPoly (1145576852393 / 2000000000000) ∧
      2 * sinPoly (1145576852393 / 2000000000000) *
          cosPoly (1145576852393 / 2000000000000) ≤
        227737054289 / 250000000000) ∧
    (2278002913 / 2500000000 ≤
        2 * sinPoly (3581845139713 / 6250000000000) *
          cosPoly (3581845139713 / 6250000000000) ∧
      2 * sinPoly (3581845139713 / 6250000000000) *
          cosPoly (3581845139713 / 6250000000000) ≤
        911201165201 / 1000000000000) ∧
    (455726885091 / 500000000000 ≤
        2 * sinPoly (11468040370233 / 20000000000000) *
          cosPoly (11468040370233 / 20000000000000) ∧
      2 * sinPoly (11468040370233 / 20000000000000) *
          cosPoly (11468040370233 / 20000000000000) ≤
        911453770183 / 1000000000000) ∧
    (182341206401 / 200000000000 ≤
        2 * sinPoly (57370881466923 / 100000000000000) *
          cosPoly (57370881466923 / 100000000000000) ∧
      2 * sinPoly (57370881466923 / 100000000000000) *
          cosPoly (57370881466923 / 100000000000000) ≤
        455853016003 / 500000000000) ∧
    (912209525797 / 1000000000000 ≤
        2 * sinPoly (28716120349219 / 50000000000000) *
          cosPoly (28716120349219 / 50000000000000) ∧
      2 * sinPoly (28716120349219 / 50000000000000) *
          cosPoly (28716120349219 / 50000000000000) ≤
        456104762899 / 500000000000) ∧
    (912335184623 / 1000000000000 ≤
        2 * sinPoly (57447580506317 / 100000000000000) *
          cosPoly (57447580506317 / 100000000000000) ∧
      2 * sinPoly (57447580506317 / 100000000000000) *
          cosPoly (57447580506317 / 100000000000000) ≤
        57020949039 / 62500000000) ∧
    (57075774457 / 62500000000 ≤
        2 * sinPoly (57554959161469 / 100000000000000) *
          cosPoly (57554959161469 / 100000000000000) ∧
      2 * sinPoly (57554959161469 / 100000000000000) *
          cosPoly (57554959161469 / 100000000000000) ≤
        913212391313 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_1853_5120 :
    (56710686029 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1853 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1853 / 5120 : ℚ)) ≤ (181474195293 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 28424663999521 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1853 / 5120) (mid := 28424663999521 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_927_2560 :
    (181525743467 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (927 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (927 / 2560 : ℚ)) ≤ (113453589667 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 142200019037 / 250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 927 / 2560) (mid := 142200019037 / 250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_371_1024 :
    (907886116487 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (371 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (371 / 1024 : ℚ)) ≤ (113485764561 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 56910687230557 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 371 / 1024) (mid := 56910687230557 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_29_80 :
    (36325726953 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 80 : ℚ)) ≤ (454071586913 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 11388273369263 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 80) (mid := 11388273369263 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_93_256 :
    (90916798309 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 256 : ℚ)) ≤ (909167983091 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 28532042654673 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 256) (mid := 28532042654673 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_931_2560 :
    (454839167161 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (931 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (931 / 2560 : ℚ)) ≤ (909678334323 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 57125444540861 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 931 / 2560) (mid := 57125444540861 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_233_640 :
    (182037463119 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (233 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (233 / 640 : ℚ)) ≤ (227546828899 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 57186803772377 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 233 / 640) (mid := 57186803772377 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_373_1024 :
    (455220646129 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (373 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (373 / 1024 : ℚ)) ≤ (910441292259 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 28608741694067 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 373 / 1024) (mid := 28608741694067 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_933_2560 :
    (910694926143 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (933 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (933 / 2560 : ℚ)) ≤ (14229608221 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 14312040750973 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 933 / 2560) (mid := 14312040750973 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1867_5120 :
    (182189643431 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1867 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1867 / 5120 : ℚ)) ≤ (227737054289 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 1145576852393 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1867 / 5120) (mid := 1145576852393 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_467_1280 :
    (2278002913 / 2500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (467 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (467 / 1280 : ℚ)) ≤ (911201165201 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 3581845139713 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 467 / 1280) (mid := 3581845139713 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1869_5120 :
    (455726885091 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1869 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1869 / 5120 : ℚ)) ≤ (911453770183 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 11468040370233 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1869 / 5120) (mid := 11468040370233 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_187_512 :
    (182341206401 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 512 : ℚ)) ≤ (455853016003 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 57370881466923 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 512) (mid := 57370881466923 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_117_320 :
    (912209525797 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 320 : ℚ)) ≤ (456104762899 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 28716120349219 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 320) (mid := 28716120349219 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_749_2048 :
    (912335184623 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (749 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (749 / 2048 : ℚ)) ≤ (57020949039 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 57447580506317 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 749 / 2048) (mid := 57447580506317 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_469_1280 :
    (57075774457 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (469 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (469 / 1280 : ℚ)) ≤ (913212391313 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_58
  refine sin_interval (mid := 57554959161469 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 469 / 1280) (mid := 57554959161469 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_59 :
    (914209755703 / 1000000000000 ≤
        2 * sinPoly (115355355249 / 200000000000) *
          cosPoly (115355355249 / 200000000000) ∧
      2 * sinPoly (115355355249 / 200000000000) *
          cosPoly (115355355249 / 200000000000) ≤
        114276219463 / 125000000000) ∧
    (916064965799 / 1000000000000 ≤
        2 * sinPoly (57907774742683 / 100000000000000) *
          cosPoly (57907774742683 / 100000000000000) ∧
      2 * sinPoly (57907774742683 / 100000000000000) *
          cosPoly (57907774742683 / 100000000000000) ≤
        4580324829 / 5000000000) ∧
    (916679059921 / 1000000000000 ≤
        2 * sinPoly (57984473782077 / 100000000000000) *
          cosPoly (57984473782077 / 100000000000000) ∧
      2 * sinPoly (57984473782077 / 100000000000000) *
          cosPoly (57984473782077 / 100000000000000) ≤
        458339529961 / 500000000000) ∧
    (11461551171 / 12500000000 ≤
        2 * sinPoly (11603030679567 / 20000000000000) *
          cosPoly (11603030679567 / 20000000000000) ∧
      2 * sinPoly (11603030679567 / 20000000000000) *
          cosPoly (11603030679567 / 20000000000000) ≤
        916924093681 / 1000000000000) ∧
    (458584391111 / 500000000000 ≤
        2 * sinPoly (58045833013593 / 100000000000000) *
          cosPoly (58045833013593 / 100000000000000) ∧
      2 * sinPoly (58045833013593 / 100000000000000) *
          cosPoly (58045833013593 / 100000000000000) ≤
        917168782223 / 1000000000000) ∧
    (458706562727 / 500000000000 ≤
        2 * sinPoly (1161530252587 / 2000000000000) *
          cosPoly (1161530252587 / 2000000000000) ∧
      2 * sinPoly (1161530252587 / 2000000000000) *
          cosPoly (1161530252587 / 2000000000000) ≤
        183482625091 / 200000000000) ∧
    (183531424657 / 200000000000 ≤
        2 * sinPoly (14526798061277 / 25000000000000) *
          cosPoly (14526798061277 / 25000000000000) ∧
      2 * sinPoly (14526798061277 / 25000000000000) *
          cosPoly (14526798061277 / 25000000000000) ≤
        458828561643 / 500000000000) ∧
    (917900775621 / 1000000000000 ≤
        2 * sinPoly (29068935930433 / 50000000000000) *
          cosPoly (29068935930433 / 50000000000000) ∧
      2 * sinPoly (29068935930433 / 50000000000000) *
          cosPoly (29068935930433 / 50000000000000) ≤
        458950387811 / 500000000000) ∧
    (229536020593 / 250000000000 ≤
        2 * sinPoly (3635534467289 / 6250000000000) *
          cosPoly (3635534467289 / 6250000000000) ∧
      2 * sinPoly (3635534467289 / 6250000000000) *
          cosPoly (3635534467289 / 6250000000000) ≤
        918144082373 / 1000000000000) ∧
    (734903727 / 800000000 ≤
        2 * sinPoly (58229910708139 / 100000000000000) *
          cosPoly (58229910708139 / 100000000000000) ∧
      2 * sinPoly (58229910708139 / 100000000000000) *
          cosPoly (58229910708139 / 100000000000000) ≤
        918629658751 / 1000000000000) ∧
    (91911385169 / 100000000000 ≤
        2 * sinPoly (29145634969827 / 50000000000000) *
          cosPoly (29145634969827 / 50000000000000) ∧
      2 * sinPoly (29145634969827 / 50000000000000) *
          cosPoly (29145634969827 / 50000000000000) ≤
        919113851691 / 1000000000000) ∧
    (920318276709 / 1000000000000 ≤
        2 * sinPoly (58444668018443 / 100000000000000) *
          cosPoly (58444668018443 / 100000000000000) ∧
      2 * sinPoly (58444668018443 / 100000000000000) *
          cosPoly (58444668018443 / 100000000000000) ≤
        92031827671 / 100000000000) ∧
    (920558122587 / 1000000000000 ≤
        2 * sinPoly (58475347634201 / 100000000000000) *
          cosPoly (58475347634201 / 100000000000000) ∧
      2 * sinPoly (58475347634201 / 100000000000000) *
          cosPoly (58475347634201 / 100000000000000) ≤
        230139530647 / 250000000000) ∧
    (23019940547 / 25000000000 ≤
        2 * sinPoly (29253013624979 / 50000000000000) *
          cosPoly (29253013624979 / 50000000000000) ∧
      2 * sinPoly (29253013624979 / 50000000000000) *
          cosPoly (29253013624979 / 50000000000000) ≤
        920797621881 / 1000000000000) ∧
    (921036774497 / 1000000000000 ≤
        2 * sinPoly (14634176716429 / 25000000000000) *
          cosPoly (14634176716429 / 25000000000000) ∧
      2 * sinPoly (14634176716429 / 25000000000000) *
          cosPoly (14634176716429 / 25000000000000) ≤
        460518387249 / 500000000000) ∧
    (921275580347 / 1000000000000 ≤
        2 * sinPoly (29283693240737 / 50000000000000) *
          cosPoly (29283693240737 / 50000000000000) ∧
      2 * sinPoly (29283693240737 / 50000000000000) *
          cosPoly (29283693240737 / 50000000000000) ≤
        230318895087 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_47_128 :
    (914209755703 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 128 : ℚ)) ≤ (114276219463 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 115355355249 / 200000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 128) (mid := 115355355249 / 200000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_755_2048 :
    (916064965799 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (755 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (755 / 2048 : ℚ)) ≤ (4580324829 / 5000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 57907774742683 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 755 / 2048) (mid := 57907774742683 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_189_512 :
    (916679059921 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 512 : ℚ)) ≤ (458339529961 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 57984473782077 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 512) (mid := 57984473782077 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_1891_5120 :
    (11461551171 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1891 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1891 / 5120 : ℚ)) ≤ (916924093681 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 11603030679567 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1891 / 5120) (mid := 11603030679567 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_473_1280 :
    (458584391111 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (473 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (473 / 1280 : ℚ)) ≤ (917168782223 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 58045833013593 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 473 / 1280) (mid := 58045833013593 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1893_5120 :
    (458706562727 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1893 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1893 / 5120 : ℚ)) ≤ (183482625091 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 1161530252587 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1893 / 5120) (mid := 1161530252587 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_947_2560 :
    (183531424657 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (947 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (947 / 2560 : ℚ)) ≤ (458828561643 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 14526798061277 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 947 / 2560) (mid := 14526798061277 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_379_1024 :
    (917900775621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (379 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (379 / 1024 : ℚ)) ≤ (458950387811 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 29068935930433 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 379 / 1024) (mid := 29068935930433 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_237_640 :
    (229536020593 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 640 : ℚ)) ≤ (918144082373 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 3635534467289 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 640) (mid := 3635534467289 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_949_2560 :
    (734903727 / 800000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (949 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (949 / 2560 : ℚ)) ≤ (918629658751 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 58229910708139 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 949 / 2560) (mid := 58229910708139 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_95_256 :
    (91911385169 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (95 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (95 / 256 : ℚ)) ≤ (919113851691 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 29145634969827 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 95 / 256) (mid := 29145634969827 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_381_1024 :
    (920318276709 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (381 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (381 / 1024 : ℚ)) ≤ (92031827671 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 58444668018443 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 381 / 1024) (mid := 58444668018443 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_953_2560 :
    (920558122587 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (953 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (953 / 2560 : ℚ)) ≤ (230139530647 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 58475347634201 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 953 / 2560) (mid := 58475347634201 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1907_5120 :
    (23019940547 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1907 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1907 / 5120 : ℚ)) ≤ (920797621881 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 29253013624979 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1907 / 5120) (mid := 29253013624979 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_477_1280 :
    (921036774497 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (477 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (477 / 1280 : ℚ)) ≤ (460518387249 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 14634176716429 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 477 / 1280) (mid := 14634176716429 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1909_5120 :
    (921275580347 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1909 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1909 / 5120 : ℚ)) ≤ (230318895087 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_59
  refine sin_interval (mid := 29283693240737 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1909 / 5120) (mid := 29283693240737 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
