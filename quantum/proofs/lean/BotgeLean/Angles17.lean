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
theorem sinCenters_68 :
    (194358806221 / 200000000000 ≤
        2 * sinPoly (8329515678219 / 12500000000000) *
          cosPoly (8329515678219 / 12500000000000) ∧
      2 * sinPoly (8329515678219 / 12500000000000) *
          cosPoly (8329515678219 / 12500000000000) ≤
        485897015553 / 500000000000) ∧
    (485969276189 / 500000000000 ≤
        2 * sinPoly (6666680504151 / 10000000000000) *
          cosPoly (6666680504151 / 10000000000000) ∧
      2 * sinPoly (6666680504151 / 10000000000000) *
          cosPoly (6666680504151 / 10000000000000) ≤
        971938552379 / 1000000000000) ∧
    (972082707721 / 1000000000000 ≤
        2 * sinPoly (16674371164317 / 25000000000000) *
          cosPoly (16674371164317 / 25000000000000) ∧
      2 * sinPoly (16674371164317 / 25000000000000) *
          cosPoly (16674371164317 / 25000000000000) ≤
        486041353861 / 500000000000) ∧
    (486113248539 / 500000000000 ≤
        2 * sinPoly (2669126570921 / 4000000000000) *
          cosPoly (2669126570921 / 4000000000000) ∧
      2 * sinPoly (2669126570921 / 4000000000000) *
          cosPoly (2669126570921 / 4000000000000) ≤
        972226497079 / 1000000000000) ∧
    (972369920397 / 1000000000000 ≤
        2 * sinPoly (66758843888783 / 100000000000000) *
          cosPoly (66758843888783 / 100000000000000) ∧
      2 * sinPoly (66758843888783 / 100000000000000) *
          cosPoly (66758843888783 / 100000000000000) ≤
        486184960199 / 500000000000) ∧
    (194587990441 / 200000000000 ≤
        2 * sinPoly (33440781175907 / 50000000000000) *
          cosPoly (33440781175907 / 50000000000000) ∧
      2 * sinPoly (33440781175907 / 50000000000000) *
          cosPoly (33440781175907 / 50000000000000) ≤
        486469976103 / 500000000000) ∧
    (486611385239 / 500000000000 ≤
        2 * sinPoly (66942921583329 / 100000000000000) *
          cosPoly (66942921583329 / 100000000000000) ∧
      2 * sinPoly (66942921583329 / 100000000000000) *
          cosPoly (66942921583329 / 100000000000000) ≤
        973222770479 / 1000000000000) ∧
    (194700824619 / 200000000000 ≤
        2 * sinPoly (13400856162969 / 20000000000000) *
          cosPoly (13400856162969 / 20000000000000) ∧
      2 * sinPoly (13400856162969 / 20000000000000) *
          cosPoly (13400856162969 / 20000000000000) ≤
        121688015387 / 125000000000) ∧
    (19472884993 / 20000000000 ≤
        2 * sinPoly (67034960430603 / 100000000000000) *
          cosPoly (67034960430603 / 100000000000000) ∧
      2 * sinPoly (67034960430603 / 100000000000000) *
          cosPoly (67034960430603 / 100000000000000) ≤
        973644249651 / 1000000000000) ∧
    (973784009633 / 1000000000000 ≤
        2 * sinPoly (1676641001159 / 2500000000000) *
          cosPoly (1676641001159 / 2500000000000) ∧
      2 * sinPoly (1676641001159 / 2500000000000) *
          cosPoly (1676641001159 / 2500000000000) ≤
        486892004817 / 500000000000) ∧
    (97392340299 / 100000000000 ≤
        2 * sinPoly (33548159831059 / 50000000000000) *
          cosPoly (33548159831059 / 50000000000000) ∧
      2 * sinPoly (33548159831059 / 50000000000000) *
          cosPoly (33548159831059 / 50000000000000) ≤
        973923402991 / 1000000000000) ∧
    (974062429669 / 1000000000000 ≤
        2 * sinPoly (16781749819469 / 25000000000000) *
          cosPoly (16781749819469 / 25000000000000) ∧
      2 * sinPoly (16781749819469 / 25000000000000) *
          cosPoly (16781749819469 / 25000000000000) ≤
        97406242967 / 100000000000) ∧
    (487100544809 / 500000000000 ≤
        2 * sinPoly (67157678893633 / 100000000000000) *
          cosPoly (67157678893633 / 100000000000000) ∧
      2 * sinPoly (67157678893633 / 100000000000000) *
          cosPoly (67157678893633 / 100000000000000) ≤
        974201089619 / 1000000000000) ∧
    (194867876557 / 200000000000 ≤
        2 * sinPoly (67188358509391 / 100000000000000) *
          cosPoly (67188358509391 / 100000000000000) ∧
      2 * sinPoly (67188358509391 / 100000000000000) *
          cosPoly (67188358509391 / 100000000000000) ≤
        487169691393 / 500000000000) ∧
    (243653717141 / 250000000000 ≤
        2 * sinPoly (67249717740907 / 100000000000000) *
          cosPoly (67249717740907 / 100000000000000) ∧
      2 * sinPoly (67249717740907 / 100000000000000) *
          cosPoly (67249717740907 / 100000000000000) ≤
        194922973713 / 200000000000) ∧
    (30458859709 / 31250000000 ≤
        2 * sinPoly (13453011509757 / 20000000000000) *
          cosPoly (13453011509757 / 20000000000000) ∧
      2 * sinPoly (13453011509757 / 20000000000000) *
          cosPoly (13453011509757 / 20000000000000) ≤
        974683510689 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_543_1280 :
    (194358806221 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (543 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (543 / 1280 : ℚ)) ≤ (485897015553 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 8329515678219 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 543 / 1280) (mid := 8329515678219 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_2173_5120 :
    (485969276189 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2173 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2173 / 5120 : ℚ)) ≤ (971938552379 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 6666680504151 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2173 / 5120) (mid := 6666680504151 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1087_2560 :
    (972082707721 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1087 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1087 / 2560 : ℚ)) ≤ (486041353861 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 16674371164317 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1087 / 2560) (mid := 16674371164317 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_435_1024 :
    (486113248539 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (435 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (435 / 1024 : ℚ)) ≤ (972226497079 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 2669126570921 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 435 / 1024) (mid := 2669126570921 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_17_40 :
    (972369920397 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 40 : ℚ)) ≤ (486184960199 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 66758843888783 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 40) (mid := 66758843888783 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_109_256 :
    (194587990441 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 256 : ℚ)) ≤ (486469976103 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 33440781175907 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 256) (mid := 33440781175907 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1091_2560 :
    (486611385239 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1091 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1091 / 2560 : ℚ)) ≤ (973222770479 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 66942921583329 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1091 / 2560) (mid := 66942921583329 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_273_640 :
    (194700824619 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (273 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (273 / 640 : ℚ)) ≤ (121688015387 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 13400856162969 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 273 / 640) (mid := 13400856162969 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_437_1024 :
    (19472884993 / 20000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (437 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (437 / 1024 : ℚ)) ≤ (973644249651 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 67034960430603 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 437 / 1024) (mid := 67034960430603 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1093_2560 :
    (973784009633 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1093 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1093 / 2560 : ℚ)) ≤ (486892004817 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 1676641001159 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1093 / 2560) (mid := 1676641001159 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2187_5120 :
    (97392340299 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2187 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2187 / 5120 : ℚ)) ≤ (973923402991 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 33548159831059 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2187 / 5120) (mid := 33548159831059 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_547_1280 :
    (974062429669 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (547 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (547 / 1280 : ℚ)) ≤ (97406242967 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 16781749819469 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 547 / 1280) (mid := 16781749819469 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2189_5120 :
    (487100544809 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2189 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2189 / 5120 : ℚ)) ≤ (974201089619 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 67157678893633 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2189 / 5120) (mid := 67157678893633 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_219_512 :
    (194867876557 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (219 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (219 / 512 : ℚ)) ≤ (487169691393 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 67188358509391 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 219 / 512) (mid := 67188358509391 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_137_320 :
    (243653717141 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (137 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (137 / 320 : ℚ)) ≤ (194922973713 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 67249717740907 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 137 / 320) (mid := 67249717740907 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_877_2048 :
    (30458859709 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (877 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (877 / 2048 : ℚ)) ≤ (974683510689 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_68
  refine sin_interval (mid := 13453011509757 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 877 / 2048) (mid := 13453011509757 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_69 :
    (975161436451 / 1000000000000 ≤
        2 * sinPoly (67372436203937 / 100000000000000) *
          cosPoly (67372436203937 / 100000000000000) ∧
      2 * sinPoly (67372436203937 / 100000000000000) *
          cosPoly (67372436203937 / 100000000000000) ≤
        243790359113 / 250000000000) ∧
    (487851065019 / 500000000000 ≤
        2 * sinPoly (8436894333371 / 12500000000000) *
          cosPoly (8436894333371 / 12500000000000) ∧
      2 * sinPoly (8436894333371 / 12500000000000) *
          cosPoly (8436894333371 / 12500000000000) ≤
        975702130039 / 1000000000000) ∧
    (61043755383 / 62500000000 ≤
        2 * sinPoly (67725251785151 / 100000000000000) *
          cosPoly (67725251785151 / 100000000000000) ∧
      2 * sinPoly (67725251785151 / 100000000000000) *
          cosPoly (67725251785151 / 100000000000000) ≤
        976700086129 / 1000000000000) ∧
    (24419147033 / 25000000000 ≤
        2 * sinPoly (6774059159303 / 10000000000000) *
          cosPoly (6774059159303 / 10000000000000) ∧
      2 * sinPoly (6774059159303 / 10000000000000) *
          cosPoly (6774059159303 / 10000000000000) ≤
        976765881321 / 1000000000000) ∧
    (977028142657 / 1000000000000 ≤
        2 * sinPoly (13560390164909 / 20000000000000) *
          cosPoly (13560390164909 / 20000000000000) ∧
      2 * sinPoly (13560390164909 / 20000000000000) *
          cosPoly (13560390164909 / 20000000000000) ≤
        488514071329 / 500000000000) ∧
    (48857936079 / 50000000000 ≤
        2 * sinPoly (67832630440303 / 100000000000000) *
          cosPoly (67832630440303 / 100000000000000) ∧
      2 * sinPoly (67832630440303 / 100000000000000) *
          cosPoly (67832630440303 / 100000000000000) ≤
        977158721581 / 1000000000000) ∧
    (977288932607 / 1000000000000 ≤
        2 * sinPoly (67863310056061 / 100000000000000) *
          cosPoly (67863310056061 / 100000000000000) ∧
      2 * sinPoly (67863310056061 / 100000000000000) *
          cosPoly (67863310056061 / 100000000000000) ≤
        3817534893 / 3906250000) ∧
    (97741877569 / 100000000000 ≤
        2 * sinPoly (33946994835909 / 50000000000000) *
          cosPoly (33946994835909 / 50000000000000) ∧
      2 * sinPoly (33946994835909 / 50000000000000) *
          cosPoly (33946994835909 / 50000000000000) ≤
        977418775691 / 1000000000000) ∧
    (488774125389 / 500000000000 ≤
        2 * sinPoly (8490583660947 / 12500000000000) *
          cosPoly (8490583660947 / 12500000000000) ∧
      2 * sinPoly (8490583660947 / 12500000000000) *
          cosPoly (8490583660947 / 12500000000000) ≤
        977548250779 / 1000000000000) ∧
    (3819052179 / 3906250000 ≤
        2 * sinPoly (33977674451667 / 50000000000000) *
          cosPoly (33977674451667 / 50000000000000) ∧
      2 * sinPoly (33977674451667 / 50000000000000) *
          cosPoly (33977674451667 / 50000000000000) ≤
        39107094313 / 40000000000) ∧
    (977806096779 / 1000000000000 ≤
        2 * sinPoly (16996507129773 / 25000000000000) *
          cosPoly (16996507129773 / 25000000000000) ∧
      2 * sinPoly (16996507129773 / 25000000000000) *
          cosPoly (16996507129773 / 25000000000000) ≤
        48890304839 / 50000000000) ∧
    (978062470221 / 1000000000000 ≤
        2 * sinPoly (68047387750607 / 100000000000000) *
          cosPoly (68047387750607 / 100000000000000) ∧
      2 * sinPoly (68047387750607 / 100000000000000) *
          cosPoly (68047387750607 / 100000000000000) ≤
        489031235111 / 500000000000) ∧
    (978317370719 / 1000000000000 ≤
        2 * sinPoly (34054373491061 / 50000000000000) *
          cosPoly (34054373491061 / 50000000000000) ∧
      2 * sinPoly (34054373491061 / 50000000000000) *
          cosPoly (34054373491061 / 50000000000000) ≤
        6114483567 / 6250000000) ∧
    (978948175319 / 1000000000000 ≤
        2 * sinPoly (68262145060911 / 100000000000000) *
          cosPoly (68262145060911 / 100000000000000) ∧
      2 * sinPoly (68262145060911 / 100000000000000) *
          cosPoly (68262145060911 / 100000000000000) ≤
        24473704383 / 25000000000) ∧
    (979073230719 / 1000000000000 ≤
        2 * sinPoly (68292824676669 / 100000000000000) *
          cosPoly (68292824676669 / 100000000000000) ∧
      2 * sinPoly (68292824676669 / 100000000000000) *
          cosPoly (68292824676669 / 100000000000000) ≤
        1529801923 / 1562500000) ∧
    (979197917503 / 1000000000000 ≤
        2 * sinPoly (34161752146213 / 50000000000000) *
          cosPoly (34161752146213 / 50000000000000) ∧
      2 * sinPoly (34161752146213 / 50000000000000) *
          cosPoly (34161752146213 / 50000000000000) ≤
        15299967461 / 15625000000) :=
  by
  decide +kernel

theorem sinIv_549_1280 :
    (975161436451 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (549 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (549 / 1280 : ℚ)) ≤ (243790359113 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 67372436203937 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 549 / 1280) (mid := 67372436203937 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_55_128 :
    (487851065019 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (55 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (55 / 128 : ℚ)) ≤ (975702130039 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 8436894333371 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 55 / 128) (mid := 8436894333371 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_883_2048 :
    (61043755383 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (883 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (883 / 2048 : ℚ)) ≤ (976700086129 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 67725251785151 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 883 / 2048) (mid := 67725251785151 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_69_160 :
    (24419147033 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 160 : ℚ)) ≤ (976765881321 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 6774059159303 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 160) (mid := 6774059159303 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_221_512 :
    (977028142657 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (221 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (221 / 512 : ℚ)) ≤ (488514071329 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 13560390164909 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 221 / 512) (mid := 13560390164909 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_2211_5120 :
    (48857936079 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2211 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2211 / 5120 : ℚ)) ≤ (977158721581 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 67832630440303 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2211 / 5120) (mid := 67832630440303 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_553_1280 :
    (977288932607 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (553 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (553 / 1280 : ℚ)) ≤ (3817534893 / 3906250000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 67863310056061 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 553 / 1280) (mid := 67863310056061 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_2213_5120 :
    (97741877569 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2213 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2213 / 5120 : ℚ)) ≤ (977418775691 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 33946994835909 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2213 / 5120) (mid := 33946994835909 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1107_2560 :
    (488774125389 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1107 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1107 / 2560 : ℚ)) ≤ (977548250779 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 8490583660947 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1107 / 2560) (mid := 8490583660947 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_443_1024 :
    (3819052179 / 3906250000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (443 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (443 / 1024 : ℚ)) ≤ (39107094313 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 33977674451667 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 443 / 1024) (mid := 33977674451667 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_277_640 :
    (977806096779 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (277 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (277 / 640 : ℚ)) ≤ (48890304839 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 16996507129773 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 277 / 640) (mid := 16996507129773 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1109_2560 :
    (978062470221 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1109 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1109 / 2560 : ℚ)) ≤ (489031235111 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 68047387750607 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1109 / 2560) (mid := 68047387750607 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_111_256 :
    (978317370719 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (111 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (111 / 256 : ℚ)) ≤ (6114483567 / 6250000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 34054373491061 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 111 / 256) (mid := 34054373491061 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_445_1024 :
    (978948175319 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (445 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (445 / 1024 : ℚ)) ≤ (24473704383 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 68262145060911 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 445 / 1024) (mid := 68262145060911 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1113_2560 :
    (979073230719 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1113 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1113 / 2560 : ℚ)) ≤ (1529801923 / 1562500000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 68292824676669 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1113 / 2560) (mid := 68292824676669 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2227_5120 :
    (979197917503 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2227 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2227 / 5120 : ℚ)) ≤ (15299967461 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_69
  refine sin_interval (mid := 34161752146213 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2227 / 5120) (mid := 34161752146213 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_70 :
    (979322235623 / 1000000000000 ≤
        2 * sinPoly (8544272988523 / 12500000000000) *
          cosPoly (8544272988523 / 12500000000000) ∧
      2 * sinPoly (8544272988523 / 12500000000000) *
          cosPoly (8544272988523 / 12500000000000) ≤
        122415279453 / 125000000000) ∧
    (122430773129 / 125000000000 ≤
        2 * sinPoly (34192431761971 / 50000000000000) *
          cosPoly (34192431761971 / 50000000000000) ∧
      2 * sinPoly (34192431761971 / 50000000000000) *
          cosPoly (34192431761971 / 50000000000000) ≤
        979446185033 / 1000000000000) ∧
    (195913953137 / 200000000000 ≤
        2 * sinPoly (684155431397 / 1000000000000) *
          cosPoly (684155431397 / 1000000000000) ∧
      2 * sinPoly (684155431397 / 1000000000000) *
          cosPoly (684155431397 / 1000000000000) ≤
        489784882843 / 500000000000) ∧
    (979877103699 / 1000000000000 ≤
        2 * sinPoly (34246121089547 / 50000000000000) *
          cosPoly (34246121089547 / 50000000000000) ∧
      2 * sinPoly (34246121089547 / 50000000000000) *
          cosPoly (34246121089547 / 50000000000000) ≤
        9798771037 / 10000000000) ∧
    (980785280403 / 1000000000000 ≤
        2 * sinPoly (68722339297277 / 100000000000000) *
          cosPoly (68722339297277 / 100000000000000) ∧
      2 * sinPoly (68722339297277 / 100000000000000) *
          cosPoly (68722339297277 / 100000000000000) ≤
        245196320101 / 250000000000) ∧
    (245418171549 / 250000000000 ≤
        2 * sinPoly (3447621820773 / 5000000000000) *
          cosPoly (3447621820773 / 5000000000000) ∧
      2 * sinPoly (3447621820773 / 5000000000000) *
          cosPoly (3447621820773 / 5000000000000) ≤
        981672686197 / 1000000000000) ∧
    (981963869109 / 1000000000000 ≤
        2 * sinPoly (34514567727427 / 50000000000000) *
          cosPoly (34514567727427 / 50000000000000) ∧
      2 * sinPoly (34514567727427 / 50000000000000) *
          cosPoly (34514567727427 / 50000000000000) ≤
        98196386911 / 100000000000) ∧
    (982079695329 / 1000000000000 ≤
        2 * sinPoly (17264953767653 / 25000000000000) *
          cosPoly (17264953767653 / 25000000000000) ∧
      2 * sinPoly (17264953767653 / 25000000000000) *
          cosPoly (17264953767653 / 25000000000000) ≤
        98207969533 / 100000000000) ∧
    (4910975759 / 5000000000 ≤
        2 * sinPoly (69090494686369 / 100000000000000) *
          cosPoly (69090494686369 / 100000000000000) ∧
      2 * sinPoly (69090494686369 / 100000000000000) *
          cosPoly (69090494686369 / 100000000000000) ≤
        982195151801 / 1000000000000) ∧
    (982310238479 / 1000000000000 ≤
        2 * sinPoly (69121174302127 / 100000000000000) *
          cosPoly (69121174302127 / 100000000000000) ∧
      2 * sinPoly (69121174302127 / 100000000000000) *
          cosPoly (69121174302127 / 100000000000000) ≤
        12278877981 / 12500000000) ∧
    (491212477661 / 500000000000 ≤
        2 * sinPoly (13830370783577 / 20000000000000) *
          cosPoly (13830370783577 / 20000000000000) ∧
      2 * sinPoly (13830370783577 / 20000000000000) *
          cosPoly (13830370783577 / 20000000000000) ≤
        982424955323 / 1000000000000) ∧
    (982539302287 / 1000000000000 ≤
        2 * sinPoly (34591266766821 / 50000000000000) *
          cosPoly (34591266766821 / 50000000000000) ∧
      2 * sinPoly (34591266766821 / 50000000000000) *
          cosPoly (34591266766821 / 50000000000000) ≤
        61408706393 / 62500000000) ∧
    (983105487431 / 1000000000000 ≤
        2 * sinPoly (69335931612431 / 100000000000000) *
          cosPoly (69335931612431 / 100000000000000) ∧
      2 * sinPoly (69335931612431 / 100000000000000) *
          cosPoly (69335931612431 / 100000000000000) ≤
        122888185929 / 125000000000) ∧
    (491664685421 / 500000000000 ≤
        2 * sinPoly (34698645421973 / 50000000000000) *
          cosPoly (34698645421973 / 50000000000000) ∧
      2 * sinPoly (34698645421973 / 50000000000000) *
          cosPoly (34698645421973 / 50000000000000) ≤
        983329370843 / 1000000000000) ∧
    (983551773377 / 1000000000000 ≤
        2 * sinPoly (34729325037731 / 50000000000000) *
          cosPoly (34729325037731 / 50000000000000) ∧
      2 * sinPoly (34729325037731 / 50000000000000) *
          cosPoly (34729325037731 / 50000000000000) ≤
        491775886689 / 500000000000) ∧
    (983662419211 / 1000000000000 ≤
        2 * sinPoly (3474466484561 / 5000000000000) *
          cosPoly (3474466484561 / 5000000000000) ∧
      2 * sinPoly (3474466484561 / 5000000000000) *
          cosPoly (3474466484561 / 5000000000000) ≤
        245915604803 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_557_1280 :
    (979322235623 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (557 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (557 / 1280 : ℚ)) ≤ (122415279453 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 8544272988523 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 557 / 1280) (mid := 8544272988523 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_2229_5120 :
    (122430773129 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2229 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2229 / 5120 : ℚ)) ≤ (979446185033 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 34192431761971 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2229 / 5120) (mid := 34192431761971 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_223_512 :
    (195913953137 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (223 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (223 / 512 : ℚ)) ≤ (489784882843 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 684155431397 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 223 / 512) (mid := 684155431397 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_893_2048 :
    (979877103699 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (893 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (893 / 2048 : ℚ)) ≤ (9798771037 / 10000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 34246121089547 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 893 / 2048) (mid := 34246121089547 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_7_16 :
    (980785280403 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 16 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 16 : ℚ)) ≤ (245196320101 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 68722339297277 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 16) (mid := 68722339297277 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_899_2048 :
    (245418171549 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (899 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (899 / 2048 : ℚ)) ≤ (981672686197 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 3447621820773 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 899 / 2048) (mid := 3447621820773 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_225_512 :
    (981963869109 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (225 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (225 / 512 : ℚ)) ≤ (98196386911 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 34514567727427 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 225 / 512) (mid := 34514567727427 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_2251_5120 :
    (982079695329 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2251 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2251 / 5120 : ℚ)) ≤ (98207969533 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 17264953767653 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2251 / 5120) (mid := 17264953767653 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_563_1280 :
    (4910975759 / 5000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (563 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (563 / 1280 : ℚ)) ≤ (982195151801 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 69090494686369 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 563 / 1280) (mid := 69090494686369 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2253_5120 :
    (982310238479 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2253 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2253 / 5120 : ℚ)) ≤ (12278877981 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 69121174302127 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2253 / 5120) (mid := 69121174302127 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1127_2560 :
    (491212477661 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1127 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1127 / 2560 : ℚ)) ≤ (982424955323 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 13830370783577 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1127 / 2560) (mid := 13830370783577 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_451_1024 :
    (982539302287 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (451 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (451 / 1024 : ℚ)) ≤ (61408706393 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 34591266766821 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 451 / 1024) (mid := 34591266766821 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_113_256 :
    (983105487431 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 256 : ℚ)) ≤ (122888185929 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 69335931612431 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 256) (mid := 69335931612431 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1131_2560 :
    (491664685421 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1131 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1131 / 2560 : ℚ)) ≤ (983329370843 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 34698645421973 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1131 / 2560) (mid := 34698645421973 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_283_640 :
    (983551773377 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (283 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (283 / 640 : ℚ)) ≤ (491775886689 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 34729325037731 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 283 / 640) (mid := 34729325037731 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_453_1024 :
    (983662419211 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (453 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (453 / 1024 : ℚ)) ≤ (245915604803 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_70
  refine sin_interval (mid := 3474466484561 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 453 / 1024) (mid := 3474466484561 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_71 :
    (983772694701 / 1000000000000 ≤
        2 * sinPoly (69520009306977 / 100000000000000) *
          cosPoly (69520009306977 / 100000000000000) ∧
      2 * sinPoly (69520009306977 / 100000000000000) *
          cosPoly (69520009306977 / 100000000000000) ≤
        491886347351 / 500000000000) ∧
    (196776519961 / 200000000000 ≤
        2 * sinPoly (13910137784547 / 20000000000000) *
          cosPoly (13910137784547 / 20000000000000) ∧
      2 * sinPoly (13910137784547 / 20000000000000) *
          cosPoly (13910137784547 / 20000000000000) ≤
        491941299903 / 500000000000) ∧
    (983992134481 / 1000000000000 ≤
        2 * sinPoly (69581368538493 / 100000000000000) *
          cosPoly (69581368538493 / 100000000000000) ∧
      2 * sinPoly (69581368538493 / 100000000000000) *
          cosPoly (69581368538493 / 100000000000000) ≤
        491996067241 / 500000000000) ∧
    (984101298689 / 1000000000000 ≤
        2 * sinPoly (278448192617 / 400000000000) *
          cosPoly (278448192617 / 400000000000) ∧
      2 * sinPoly (278448192617 / 400000000000) *
          cosPoly (278448192617 / 400000000000) ≤
        98410129869 / 100000000000) ∧
    (492105046193 / 500000000000 ≤
        2 * sinPoly (8705340971251 / 12500000000000) *
          cosPoly (8705340971251 / 12500000000000) ∧
      2 * sinPoly (8705340971251 / 12500000000000) *
          cosPoly (8705340971251 / 12500000000000) ≤
        984210092387 / 1000000000000) ∧
    (984480455383 / 1000000000000 ≤
        2 * sinPoly (34859713404701 / 50000000000000) *
          cosPoly (34859713404701 / 50000000000000) ∧
      2 * sinPoly (34859713404701 / 50000000000000) *
          cosPoly (34859713404701 / 50000000000000) ≤
        123060056923 / 125000000000) ∧
    (246319410597 / 250000000000 ≤
        2 * sinPoly (13989904785517 / 20000000000000) *
          cosPoly (13989904785517 / 20000000000000) ∧
      2 * sinPoly (13989904785517 / 20000000000000) *
          cosPoly (13989904785517 / 20000000000000) ≤
        985277642389 / 1000000000000) ∧
    (15401473093 / 15625000000 ≤
        2 * sinPoly (8759030298827 / 12500000000000) *
          cosPoly (8759030298827 / 12500000000000) ∧
      2 * sinPoly (8759030298827 / 12500000000000) *
          cosPoly (8759030298827 / 12500000000000) ≤
        985694277953 / 1000000000000) ∧
    (493026981673 / 500000000000 ≤
        2 * sinPoly (8772452630721 / 12500000000000) *
          cosPoly (8772452630721 / 12500000000000) ∧
      2 * sinPoly (8772452630721 / 12500000000000) *
          cosPoly (8772452630721 / 12500000000000) ≤
        986053963347 / 1000000000000) ∧
    (986104975767 / 1000000000000 ≤
        2 * sinPoly (70194960853647 / 100000000000000) *
          cosPoly (70194960853647 / 100000000000000) ∧
      2 * sinPoly (70194960853647 / 100000000000000) *
          cosPoly (70194960853647 / 100000000000000) ≤
        123263121971 / 125000000000) ∧
    (246577024311 / 250000000000 ≤
        2 * sinPoly (35128160042581 / 50000000000000) *
          cosPoly (35128160042581 / 50000000000000) ∧
      2 * sinPoly (35128160042581 / 50000000000000) *
          cosPoly (35128160042581 / 50000000000000) ≤
        197261619449 / 200000000000) ∧
    (986409100991 / 1000000000000 ≤
        2 * sinPoly (1757174992523 / 2500000000000) *
          cosPoly (1757174992523 / 2500000000000) ∧
      2 * sinPoly (1757174992523 / 2500000000000) *
          cosPoly (1757174992523 / 2500000000000) ≤
        15412642203 / 15625000000) ∧
    (986509733359 / 1000000000000 ≤
        2 * sinPoly (35158839658339 / 50000000000000) *
          cosPoly (35158839658339 / 50000000000000) ∧
      2 * sinPoly (35158839658339 / 50000000000000) *
          cosPoly (35158839658339 / 50000000000000) ≤
        12331371667 / 12500000000) ∧
    (986609994311 / 1000000000000 ≤
        2 * sinPoly (17587089733109 / 25000000000000) *
          cosPoly (17587089733109 / 25000000000000) ∧
      2 * sinPoly (17587089733109 / 25000000000000) *
          cosPoly (17587089733109 / 25000000000000) ≤
        123326249289 / 125000000000) ∧
    (30834683869 / 31250000000 ≤
        2 * sinPoly (70379038548193 / 100000000000000) *
          cosPoly (70379038548193 / 100000000000000) ∧
      2 * sinPoly (70379038548193 / 100000000000000) *
          cosPoly (70379038548193 / 100000000000000) ≤
        986709883809 / 1000000000000) ∧
    (493404700907 / 500000000000 ≤
        2 * sinPoly (70409718163951 / 100000000000000) *
          cosPoly (70409718163951 / 100000000000000) ∧
      2 * sinPoly (70409718163951 / 100000000000000) *
          cosPoly (70409718163951 / 100000000000000) ≤
        197361880363 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_1133_2560 :
    (983772694701 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1133 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1133 / 2560 : ℚ)) ≤ (491886347351 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 69520009306977 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1133 / 2560) (mid := 69520009306977 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_2267_5120 :
    (196776519961 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2267 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2267 / 5120 : ℚ)) ≤ (491941299903 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 13910137784547 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2267 / 5120) (mid := 13910137784547 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_567_1280 :
    (983992134481 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (567 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (567 / 1280 : ℚ)) ≤ (491996067241 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 69581368538493 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 567 / 1280) (mid := 69581368538493 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_2269_5120 :
    (984101298689 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2269 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2269 / 5120 : ℚ)) ≤ (98410129869 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 278448192617 / 400000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2269 / 5120) (mid := 278448192617 / 400000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_227_512 :
    (492105046193 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 512 : ℚ)) ≤ (984210092387 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 8705340971251 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 512) (mid := 8705340971251 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_909_2048 :
    (984480455383 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (909 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (909 / 2048 : ℚ)) ≤ (123060056923 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 34859713404701 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 909 / 2048) (mid := 34859713404701 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_57_128 :
    (246319410597 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 128 : ℚ)) ≤ (985277642389 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 13989904785517 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 128) (mid := 13989904785517 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_571_1280 :
    (15401473093 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (571 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (571 / 1280 : ℚ)) ≤ (985694277953 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 8759030298827 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 571 / 1280) (mid := 8759030298827 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_915_2048 :
    (493026981673 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (915 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (915 / 2048 : ℚ)) ≤ (986053963347 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 8772452630721 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 915 / 2048) (mid := 8772452630721 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_143_320 :
    (986104975767 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (143 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (143 / 320 : ℚ)) ≤ (123263121971 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 70194960853647 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 143 / 320) (mid := 70194960853647 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_229_512 :
    (246577024311 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 512 : ℚ)) ≤ (197261619449 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 35128160042581 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 512) (mid := 35128160042581 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2291_5120 :
    (986409100991 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2291 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2291 / 5120 : ℚ)) ≤ (15412642203 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 1757174992523 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2291 / 5120) (mid := 1757174992523 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_573_1280 :
    (986509733359 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (573 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (573 / 1280 : ℚ)) ≤ (12331371667 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 35158839658339 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 573 / 1280) (mid := 35158839658339 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2293_5120 :
    (986609994311 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2293 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2293 / 5120 : ℚ)) ≤ (123326249289 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 17587089733109 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2293 / 5120) (mid := 17587089733109 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1147_2560 :
    (30834683869 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1147 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1147 / 2560 : ℚ)) ≤ (986709883809 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 70379038548193 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1147 / 2560) (mid := 70379038548193 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_459_1024 :
    (493404700907 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (459 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (459 / 1024 : ℚ)) ≤ (197361880363 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_71
  refine sin_interval (mid := 70409718163951 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 459 / 1024) (mid := 70409718163951 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
