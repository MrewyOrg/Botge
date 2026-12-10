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
theorem sinCenters_32 :
    (88479709843 / 100000000000 ≤
        2 * sinPoly (3393932493197 / 6250000000000) *
          cosPoly (3393932493197 / 6250000000000) ∧
      2 * sinPoly (3393932493197 / 6250000000000) *
          cosPoly (3393932493197 / 6250000000000) ≤
        884797098431 / 1000000000000) ∧
    (221342067809 / 250000000000 ≤
        2 * sinPoly (54364279122667 / 100000000000000) *
          cosPoly (54364279122667 / 100000000000000) ∧
      2 * sinPoly (54364279122667 / 100000000000000) *
          cosPoly (54364279122667 / 100000000000000) ≤
        885368271237 / 1000000000000) ∧
    (221555632537 / 250000000000 ≤
        2 * sinPoly (2722815898497 / 5000000000000) *
          cosPoly (2722815898497 / 5000000000000) ∧
      2 * sinPoly (2722815898497 / 5000000000000) *
          cosPoly (2722815898497 / 5000000000000) ≤
        886222530149 / 1000000000000) ∧
    (444383638893 / 500000000000 ≤
        2 * sinPoly (684155431397 / 1250000000000) *
          cosPoly (684155431397 / 1250000000000) ∧
      2 * sinPoly (684155431397 / 1250000000000) *
          cosPoly (684155431397 / 1250000000000) ≤
        888767277787 / 1000000000000) ∧
    (444524177927 / 500000000000 ≤
        2 * sinPoly (54763114127517 / 100000000000000) *
          cosPoly (54763114127517 / 100000000000000) ∧
      2 * sinPoly (54763114127517 / 100000000000000) *
          cosPoly (54763114127517 / 100000000000000) ≤
        177809671171 / 200000000000) ∧
    (889889581301 / 1000000000000 ≤
        2 * sinPoly (54855152974791 / 100000000000000) *
          cosPoly (54855152974791 / 100000000000000) ∧
      2 * sinPoly (54855152974791 / 100000000000000) *
          cosPoly (54855152974791 / 100000000000000) ≤
        444944790651 / 500000000000) ∧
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
    (448255297417 / 500000000000 ≤
        2 * sinPoly (3474466484561 / 6250000000000) *
          cosPoly (3474466484561 / 6250000000000) ∧
      2 * sinPoly (3474466484561 / 6250000000000) *
          cosPoly (3474466484561 / 6250000000000) ≤
        179302118967 / 200000000000) ∧
    (179464916141 / 200000000000 ≤
        2 * sinPoly (55683502600249 / 100000000000000) *
          cosPoly (55683502600249 / 100000000000000) ∧
      2 * sinPoly (55683502600249 / 100000000000000) *
          cosPoly (55683502600249 / 100000000000000) ≤
        448662290353 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_177_512 :
    (88479709843 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (177 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (177 / 512 : ℚ)) ≤ (884797098431 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 3393932493197 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 177 / 512) (mid := 3393932493197 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_443_1280 :
    (221342067809 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (443 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (443 / 1280 : ℚ)) ≤ (885368271237 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 54364279122667 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 443 / 1280) (mid := 54364279122667 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_355_1024 :
    (221555632537 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (355 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (355 / 1024 : ℚ)) ≤ (886222530149 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 2722815898497 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 355 / 1024) (mid := 2722815898497 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_223_640 :
    (444383638893 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (223 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (223 / 640 : ℚ)) ≤ (888767277787 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 684155431397 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 223 / 640) (mid := 684155431397 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_357_1024 :
    (444524177927 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (357 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (357 / 1024 : ℚ)) ≤ (177809671171 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 54763114127517 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 357 / 1024) (mid := 54763114127517 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_447_1280 :
    (889889581301 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (447 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (447 / 1280 : ℚ)) ≤ (444944790651 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 54855152974791 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 447 / 1280) (mid := 54855152974791 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_179_512 :
    (222612180811 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (179 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (179 / 512 : ℚ)) ≤ (178089744649 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 27458256103153 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 179 / 512) (mid := 27458256103153 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_7_20 :
    (222751631047 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 20 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 20 : ℚ)) ≤ (891006524189 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 54977871437821 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 20) (mid := 54977871437821 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_717_2048 :
    (445572882397 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (717 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (717 / 2048 : ℚ)) ≤ (178229152959 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 549932112457 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 717 / 2048) (mid := 549932112457 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_45_128 :
    (178644860239 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 128 : ℚ)) ≤ (223306075299 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 55223308363883 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 128) (mid := 55223308363883 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_451_1280 :
    (223581280489 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (451 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (451 / 1280 : ℚ)) ≤ (894325121957 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 27673013413457 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 451 / 1280) (mid := 27673013413457 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_723_2048 :
    (447641960519 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (723 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (723 / 2048 : ℚ)) ≤ (895283921039 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 27726702741033 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 723 / 2048) (mid := 27726702741033 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_113_320 :
    (111927569421 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 320 : ℚ)) ≤ (895420555369 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 11093749057989 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 320) (mid := 11093749057989 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_181_512 :
    (223991562439 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (181 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (181 / 512 : ℚ)) ≤ (895966249757 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 2776505226073 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 181 / 512) (mid := 2776505226073 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_453_1280 :
    (448255297417 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (453 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (453 / 1280 : ℚ)) ≤ (179302118967 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 3474466484561 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 453 / 1280) (mid := 3474466484561 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_363_1024 :
    (179464916141 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (363 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (363 / 1024 : ℚ)) ≤ (448662290353 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 55683502600249 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 363 / 1024) (mid := 55683502600249 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_33 :
    (897595233787 / 1000000000000 ≤
        2 * sinPoly (27857091108003 / 50000000000000) *
          cosPoly (27857091108003 / 50000000000000) ∧
      2 * sinPoly (27857091108003 / 50000000000000) *
          cosPoly (27857091108003 / 50000000000000) ≤
        224398808447 / 250000000000) ∧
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
    (900816682393 / 1000000000000 ≤
        2 * sinPoly (56082337605099 / 100000000000000) *
          cosPoly (56082337605099 / 100000000000000) ∧
      2 * sinPoly (56082337605099 / 100000000000000) *
          cosPoly (56082337605099 / 100000000000000) ≤
        450408341197 / 500000000000) ∧
    (450674423523 / 500000000000 ≤
        2 * sinPoly (28071848418307 / 50000000000000) *
          cosPoly (28071848418307 / 50000000000000) ∧
      2 * sinPoly (28071848418307 / 50000000000000) *
          cosPoly (28071848418307 / 50000000000000) ≤
        901348847047 / 1000000000000) ∧
    (451006071951 / 500000000000 ≤
        2 * sinPoly (56220395876009 / 100000000000000) *
          cosPoly (56220395876009 / 100000000000000) ∧
      2 * sinPoly (56220395876009 / 100000000000000) *
          cosPoly (56220395876009 / 100000000000000) ≤
        902012143903 / 1000000000000) ∧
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
    (226778223493 / 250000000000 ≤
        2 * sinPoly (14204662095821 / 25000000000000) *
          cosPoly (14204662095821 / 25000000000000) ∧
      2 * sinPoly (14204662095821 / 25000000000000) *
          cosPoly (14204662095821 / 25000000000000) ≤
        907112893973 / 1000000000000) ∧
    (907886116487 / 1000000000000 ≤
        2 * sinPoly (56910687230557 / 100000000000000) *
          cosPoly (56910687230557 / 100000000000000) ∧
      2 * sinPoly (56910687230557 / 100000000000000) *
          cosPoly (56910687230557 / 100000000000000) ≤
        113485764561 / 125000000000) ∧
    (90916798309 / 100000000000 ≤
        2 * sinPoly (28532042654673 / 50000000000000) *
          cosPoly (28532042654673 / 50000000000000) ∧
      2 * sinPoly (28532042654673 / 50000000000000) *
          cosPoly (28532042654673 / 50000000000000) ≤
        909167983091 / 1000000000000) ∧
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
    (2278002913 / 2500000000 ≤
        2 * sinPoly (3581845139713 / 6250000000000) *
          cosPoly (3581845139713 / 6250000000000) ∧
      2 * sinPoly (3581845139713 / 6250000000000) *
          cosPoly (3581845139713 / 6250000000000) ≤
        911201165201 / 1000000000000) ∧
    (182341206401 / 200000000000 ≤
        2 * sinPoly (57370881466923 / 100000000000000) *
          cosPoly (57370881466923 / 100000000000000) ∧
      2 * sinPoly (57370881466923 / 100000000000000) *
          cosPoly (57370881466923 / 100000000000000) ≤
        455853016003 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_227_640 :
    (897595233787 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 640 : ℚ)) ≤ (224398808447 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 27857091108003 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 640) (mid := 27857091108003 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_91_256 :
    (898674465693 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 256 : ℚ)) ≤ (449337232847 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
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
  have h := sinCenters_33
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
  have h := sinCenters_33
  refine sin_interval (mid := 27995149378913 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 365 / 1024) (mid := 27995149378913 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_457_1280 :
    (900816682393 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (457 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (457 / 1280 : ℚ)) ≤ (450408341197 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 56082337605099 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 457 / 1280) (mid := 56082337605099 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_183_512 :
    (450674423523 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (183 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (183 / 512 : ℚ)) ≤ (901348847047 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 28071848418307 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 183 / 512) (mid := 28071848418307 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_733_2048 :
    (451006071951 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (733 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (733 / 2048 : ℚ)) ≤ (902012143903 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 56220395876009 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 733 / 2048) (mid := 56220395876009 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_739_2048 :
    (905947297807 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (739 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (739 / 2048 : ℚ)) ≤ (56621706113 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 28340295056187 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 739 / 2048) (mid := 28340295056187 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_185_512 :
    (453297852257 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (185 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (185 / 512 : ℚ)) ≤ (181319140903 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 56757289151769 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 185 / 512) (mid := 56757289151769 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_463_1280 :
    (226778223493 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (463 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (463 / 1280 : ℚ)) ≤ (907112893973 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 14204662095821 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 463 / 1280) (mid := 14204662095821 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_371_1024 :
    (907886116487 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (371 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (371 / 1024 : ℚ)) ≤ (113485764561 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 56910687230557 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 371 / 1024) (mid := 56910687230557 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_93_256 :
    (90916798309 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 256 : ℚ)) ≤ (909167983091 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 28532042654673 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 256) (mid := 28532042654673 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_233_640 :
    (182037463119 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (233 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (233 / 640 : ℚ)) ≤ (227546828899 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 57186803772377 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 233 / 640) (mid := 57186803772377 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_373_1024 :
    (455220646129 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (373 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (373 / 1024 : ℚ)) ≤ (910441292259 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 28608741694067 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 373 / 1024) (mid := 28608741694067 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_467_1280 :
    (2278002913 / 2500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (467 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (467 / 1280 : ℚ)) ≤ (911201165201 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 3581845139713 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 467 / 1280) (mid := 3581845139713 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_187_512 :
    (182341206401 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 512 : ℚ)) ≤ (455853016003 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 57370881466923 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 512) (mid := 57370881466923 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_34 :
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
        913212391313 / 1000000000000) ∧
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
    (458584391111 / 500000000000 ≤
        2 * sinPoly (58045833013593 / 100000000000000) *
          cosPoly (58045833013593 / 100000000000000) ∧
      2 * sinPoly (58045833013593 / 100000000000000) *
          cosPoly (58045833013593 / 100000000000000) ≤
        917168782223 / 1000000000000) ∧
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
    (920318276709 / 1000000000000 ≤
        2 * sinPoly (58444668018443 / 100000000000000) *
          cosPoly (58444668018443 / 100000000000000) ∧
      2 * sinPoly (58444668018443 / 100000000000000) *
          cosPoly (58444668018443 / 100000000000000) ≤
        92031827671 / 100000000000) ∧
    (921036774497 / 1000000000000 ≤
        2 * sinPoly (14634176716429 / 25000000000000) *
          cosPoly (14634176716429 / 25000000000000) ∧
      2 * sinPoly (14634176716429 / 25000000000000) *
          cosPoly (14634176716429 / 25000000000000) ≤
        460518387249 / 500000000000) ∧
    (460757019671 / 500000000000 ≤
        2 * sinPoly (58598066097231 / 100000000000000) *
          cosPoly (58598066097231 / 100000000000000) ∧
      2 * sinPoly (58598066097231 / 100000000000000) *
          cosPoly (58598066097231 / 100000000000000) ≤
        921514039343 / 1000000000000) ∧
    (922108668743 / 1000000000000 ≤
        2 * sinPoly (29337382568313 / 50000000000000) *
          cosPoly (29337382568313 / 50000000000000) ∧
      2 * sinPoly (29337382568313 / 50000000000000) *
          cosPoly (29337382568313 / 50000000000000) ≤
        115263583593 / 125000000000) ∧
    (923879532511 / 1000000000000 ≤
        2 * sinPoly (58904862254809 / 100000000000000) *
          cosPoly (58904862254809 / 100000000000000) ∧
      2 * sinPoly (58904862254809 / 100000000000000) *
          cosPoly (58904862254809 / 100000000000000) ≤
        28871235391 / 31250000000) ∧
    (925630830509 / 1000000000000 ≤
        2 * sinPoly (59134959372991 / 100000000000000) *
          cosPoly (59134959372991 / 100000000000000) ∧
      2 * sinPoly (59134959372991 / 100000000000000) *
          cosPoly (59134959372991 / 100000000000000) ≤
        92563083051 / 100000000000) ∧
    (463105121069 / 500000000000 ≤
        2 * sinPoly (29605829206193 / 50000000000000) *
          cosPoly (29605829206193 / 50000000000000) ∧
      2 * sinPoly (29605829206193 / 50000000000000) *
          cosPoly (29605829206193 / 50000000000000) ≤
        926210242139 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_117_320 :
    (912209525797 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 320 : ℚ)) ≤ (456104762899 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 28716120349219 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 320) (mid := 28716120349219 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_749_2048 :
    (912335184623 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (749 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (749 / 2048 : ℚ)) ≤ (57020949039 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 57447580506317 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 749 / 2048) (mid := 57447580506317 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_469_1280 :
    (57075774457 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (469 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (469 / 1280 : ℚ)) ≤ (913212391313 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 57554959161469 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 469 / 1280) (mid := 57554959161469 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_47_128 :
    (914209755703 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 128 : ℚ)) ≤ (114276219463 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 115355355249 / 200000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 128) (mid := 115355355249 / 200000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_755_2048 :
    (916064965799 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (755 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (755 / 2048 : ℚ)) ≤ (4580324829 / 5000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 57907774742683 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 755 / 2048) (mid := 57907774742683 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_189_512 :
    (916679059921 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 512 : ℚ)) ≤ (458339529961 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 57984473782077 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 512) (mid := 57984473782077 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_473_1280 :
    (458584391111 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (473 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (473 / 1280 : ℚ)) ≤ (917168782223 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 58045833013593 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 473 / 1280) (mid := 58045833013593 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_379_1024 :
    (917900775621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (379 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (379 / 1024 : ℚ)) ≤ (458950387811 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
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
  have h := sinCenters_34
  refine sin_interval (mid := 3635534467289 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 640) (mid := 3635534467289 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_381_1024 :
    (920318276709 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (381 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (381 / 1024 : ℚ)) ≤ (92031827671 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 58444668018443 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 381 / 1024) (mid := 58444668018443 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_477_1280 :
    (921036774497 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (477 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (477 / 1280 : ℚ)) ≤ (460518387249 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 14634176716429 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 477 / 1280) (mid := 14634176716429 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_191_512 :
    (460757019671 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (191 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (191 / 512 : ℚ)) ≤ (921514039343 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 58598066097231 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 191 / 512) (mid := 58598066097231 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_765_2048 :
    (922108668743 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (765 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (765 / 2048 : ℚ)) ≤ (115263583593 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 29337382568313 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 765 / 2048) (mid := 29337382568313 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_8 :
    (923879532511 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 8 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 8 : ℚ)) ≤ (28871235391 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 58904862254809 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 8) (mid := 58904862254809 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_771_2048 :
    (925630830509 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (771 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (771 / 2048 : ℚ)) ≤ (92563083051 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 59134959372991 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 771 / 2048) (mid := 59134959372991 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_193_512 :
    (463105121069 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (193 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (193 / 512 : ℚ)) ≤ (926210242139 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 29605829206193 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 193 / 512) (mid := 29605829206193 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_35 :
    (926672202293 / 1000000000000 ≤
        2 * sinPoly (59273017643901 / 100000000000000) *
          cosPoly (59273017643901 / 100000000000000) ∧
      2 * sinPoly (59273017643901 / 100000000000000) *
          cosPoly (59273017643901 / 100000000000000) ≤
        463336101147 / 500000000000) ∧
    (18547250513 / 20000000000 ≤
        2 * sinPoly (29682528245587 / 50000000000000) *
          cosPoly (29682528245587 / 50000000000000) ∧
      2 * sinPoly (29682528245587 / 50000000000000) *
          cosPoly (29682528245587 / 50000000000000) ≤
        927362525651 / 1000000000000) ∧
    (929414632439 / 1000000000000 ≤
        2 * sinPoly (29820586516497 / 50000000000000) *
          cosPoly (29820586516497 / 50000000000000) ∧
      2 * sinPoly (29820586516497 / 50000000000000) *
          cosPoly (29820586516497 / 50000000000000) ≤
        23235365811 / 25000000000) ∧
    (929640895843 / 1000000000000 ≤
        2 * sinPoly (59671852648751 / 100000000000000) *
          cosPoly (59671852648751 / 100000000000000) ∧
      2 * sinPoly (59671852648751 / 100000000000000) *
          cosPoly (59671852648751 / 100000000000000) ≤
        232410223961 / 250000000000) ∧
    (1815969699 / 1953125000 ≤
        2 * sinPoly (29845130209103 / 50000000000000) *
          cosPoly (29845130209103 / 50000000000000) ∧
      2 * sinPoly (29845130209103 / 50000000000000) *
          cosPoly (29845130209103 / 50000000000000) ≤
        929776485889 / 1000000000000) ∧
    (11628969821 / 12500000000 ≤
        2 * sinPoly (2390555659841 / 4000000000000) *
          cosPoly (2390555659841 / 4000000000000) ∧
      2 * sinPoly (2390555659841 / 4000000000000) *
          cosPoly (2390555659841 / 4000000000000) ≤
        930317585681 / 1000000000000) ∧
    (465383480539 / 500000000000 ≤
        2 * sinPoly (2991262536377 / 5000000000000) *
          cosPoly (2991262536377 / 5000000000000) ∧
      2 * sinPoly (2991262536377 / 5000000000000) *
          cosPoly (2991262536377 / 5000000000000) ≤
        930766961079 / 1000000000000) ∧
    (931326709081 / 1000000000000 ≤
        2 * sinPoly (29950974883467 / 50000000000000) *
          cosPoly (29950974883467 / 50000000000000) ∧
      2 * sinPoly (29950974883467 / 50000000000000) *
          cosPoly (29950974883467 / 50000000000000) ≤
        465663354541 / 500000000000) ∧
    (466496399417 / 500000000000 ≤
        2 * sinPoly (60132046885117 / 100000000000000) *
          cosPoly (60132046885117 / 100000000000000) ∧
      2 * sinPoly (60132046885117 / 100000000000000) *
          cosPoly (60132046885117 / 100000000000000) ≤
        186598559767 / 200000000000) ∧
    (933873303123 / 1000000000000 ≤
        2 * sinPoly (15063691337037 / 25000000000000) *
          cosPoly (15063691337037 / 25000000000000) ∧
      2 * sinPoly (15063691337037 / 25000000000000) *
          cosPoly (15063691337037 / 25000000000000) ≤
        233468325781 / 250000000000) ∧
    (934639129819 / 1000000000000 ≤
        2 * sinPoly (603621440033 / 1000000000000) *
          cosPoly (603621440033 / 1000000000000) ∧
      2 * sinPoly (603621440033 / 1000000000000) *
          cosPoly (603621440033 / 1000000000000) ≤
        46731956491 / 50000000000) ∧
    (233687045457 / 250000000000 ≤
        2 * sinPoly (60377483811179 / 100000000000000) *
          cosPoly (60377483811179 / 100000000000000) ∧
      2 * sinPoly (60377483811179 / 100000000000000) *
          cosPoly (60377483811179 / 100000000000000) ≤
        934748181829 / 1000000000000) ∧
    (467591754969 / 500000000000 ≤
        2 * sinPoly (30219421521347 / 50000000000000) *
          cosPoly (30219421521347 / 50000000000000) ∧
      2 * sinPoly (30219421521347 / 50000000000000) *
          cosPoly (30219421521347 / 50000000000000) ≤
        935183509939 / 1000000000000) ∧
    (11695217871 / 12500000000 ≤
        2 * sinPoly (6050020227421 / 10000000000000) *
          cosPoly (6050020227421 / 10000000000000) ∧
      2 * sinPoly (6050020227421 / 10000000000000) *
          cosPoly (6050020227421 / 10000000000000) ≤
        935617429681 / 1000000000000) ∧
    (93626566717 / 100000000000 ≤
        2 * sinPoly (60592241121483 / 100000000000000) *
          cosPoly (60592241121483 / 100000000000000) ∧
      2 * sinPoly (60592241121483 / 100000000000000) *
          cosPoly (60592241121483 / 100000000000000) ≤
        936265667171 / 1000000000000) ∧
    (468240520721 / 500000000000 ≤
        2 * sinPoly (60622920737241 / 100000000000000) *
          cosPoly (60622920737241 / 100000000000000) ∧
      2 * sinPoly (60622920737241 / 100000000000000) *
          cosPoly (60622920737241 / 100000000000000) ≤
        936481041443 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_483_1280 :
    (926672202293 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (483 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (483 / 1280 : ℚ)) ≤ (463336101147 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 59273017643901 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 483 / 1280) (mid := 59273017643901 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_387_1024 :
    (18547250513 / 20000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (387 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (387 / 1024 : ℚ)) ≤ (927362525651 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 29682528245587 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 387 / 1024) (mid := 29682528245587 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_243_640 :
    (929414632439 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 640 : ℚ)) ≤ (23235365811 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 29820586516497 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 640) (mid := 29820586516497 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_389_1024 :
    (929640895843 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (389 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (389 / 1024 : ℚ)) ≤ (232410223961 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 59671852648751 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 389 / 1024) (mid := 59671852648751 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_19_50 :
    (1815969699 / 1953125000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 50 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 50 : ℚ)) ≤ (929776485889 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 29845130209103 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 50) (mid := 29845130209103 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_487_1280 :
    (11628969821 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (487 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (487 / 1280 : ℚ)) ≤ (930317585681 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 2390555659841 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 487 / 1280) (mid := 2390555659841 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_195_512 :
    (465383480539 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (195 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (195 / 512 : ℚ)) ≤ (930766961079 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 2991262536377 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 195 / 512) (mid := 2991262536377 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_781_2048 :
    (931326709081 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (781 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (781 / 2048 : ℚ)) ≤ (465663354541 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 29950974883467 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 781 / 2048) (mid := 29950974883467 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_49_128 :
    (466496399417 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (49 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (49 / 128 : ℚ)) ≤ (186598559767 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 60132046885117 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 49 / 128) (mid := 60132046885117 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_491_1280 :
    (933873303123 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (491 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (491 / 1280 : ℚ)) ≤ (233468325781 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 15063691337037 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 491 / 1280) (mid := 15063691337037 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_787_2048 :
    (934639129819 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (787 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (787 / 2048 : ℚ)) ≤ (46731956491 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 603621440033 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 787 / 2048) (mid := 603621440033 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_123_320 :
    (233687045457 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 320 : ℚ)) ≤ (934748181829 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 60377483811179 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 320) (mid := 60377483811179 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_197_512 :
    (467591754969 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (197 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (197 / 512 : ℚ)) ≤ (935183509939 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 30219421521347 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 197 / 512) (mid := 30219421521347 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_493_1280 :
    (11695217871 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (493 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (493 / 1280 : ℚ)) ≤ (935617429681 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 6050020227421 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 493 / 1280) (mid := 6050020227421 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_395_1024 :
    (93626566717 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (395 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (395 / 1024 : ℚ)) ≤ (936265667171 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 60592241121483 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 395 / 1024) (mid := 60592241121483 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_247_640 :
    (468240520721 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (247 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (247 / 640 : ℚ)) ≤ (936481041443 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 60622920737241 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 247 / 640) (mid := 60622920737241 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
