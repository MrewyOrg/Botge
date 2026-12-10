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
theorem sinCenters_40 :
    (30458859709 / 31250000000 ≤
        2 * sinPoly (13453011509757 / 20000000000000) *
          cosPoly (13453011509757 / 20000000000000) ∧
      2 * sinPoly (13453011509757 / 20000000000000) *
          cosPoly (13453011509757 / 20000000000000) ≤
        974683510689 / 1000000000000) ∧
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
    (977028142657 / 1000000000000 ≤
        2 * sinPoly (13560390164909 / 20000000000000) *
          cosPoly (13560390164909 / 20000000000000) ∧
      2 * sinPoly (13560390164909 / 20000000000000) *
          cosPoly (13560390164909 / 20000000000000) ≤
        488514071329 / 500000000000) ∧
    (977288932607 / 1000000000000 ≤
        2 * sinPoly (67863310056061 / 100000000000000) *
          cosPoly (67863310056061 / 100000000000000) ∧
      2 * sinPoly (67863310056061 / 100000000000000) *
          cosPoly (67863310056061 / 100000000000000) ≤
        3817534893 / 3906250000) ∧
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
    (978948175319 / 1000000000000 ≤
        2 * sinPoly (68262145060911 / 100000000000000) *
          cosPoly (68262145060911 / 100000000000000) ∧
      2 * sinPoly (68262145060911 / 100000000000000) *
          cosPoly (68262145060911 / 100000000000000) ≤
        24473704383 / 25000000000) ∧
    (979322235623 / 1000000000000 ≤
        2 * sinPoly (8544272988523 / 12500000000000) *
          cosPoly (8544272988523 / 12500000000000) ∧
      2 * sinPoly (8544272988523 / 12500000000000) *
          cosPoly (8544272988523 / 12500000000000) ≤
        122415279453 / 125000000000) ∧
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
    (4910975759 / 5000000000 ≤
        2 * sinPoly (69090494686369 / 100000000000000) *
          cosPoly (69090494686369 / 100000000000000) ∧
      2 * sinPoly (69090494686369 / 100000000000000) *
          cosPoly (69090494686369 / 100000000000000) ≤
        982195151801 / 1000000000000) ∧
    (982539302287 / 1000000000000 ≤
        2 * sinPoly (34591266766821 / 50000000000000) *
          cosPoly (34591266766821 / 50000000000000) ∧
      2 * sinPoly (34591266766821 / 50000000000000) *
          cosPoly (34591266766821 / 50000000000000) ≤
        61408706393 / 62500000000) :=
  by
  decide +kernel

theorem sinIv_877_2048 :
    (30458859709 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (877 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (877 / 2048 : ℚ)) ≤ (974683510689 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 13453011509757 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 877 / 2048) (mid := 13453011509757 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_549_1280 :
    (975161436451 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (549 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (549 / 1280 : ℚ)) ≤ (243790359113 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 67372436203937 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 549 / 1280) (mid := 67372436203937 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_55_128 :
    (487851065019 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (55 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (55 / 128 : ℚ)) ≤ (975702130039 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 8436894333371 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 55 / 128) (mid := 8436894333371 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_883_2048 :
    (61043755383 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (883 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (883 / 2048 : ℚ)) ≤ (976700086129 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 67725251785151 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 883 / 2048) (mid := 67725251785151 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_221_512 :
    (977028142657 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (221 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (221 / 512 : ℚ)) ≤ (488514071329 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 13560390164909 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 221 / 512) (mid := 13560390164909 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_553_1280 :
    (977288932607 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (553 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (553 / 1280 : ℚ)) ≤ (3817534893 / 3906250000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 67863310056061 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 553 / 1280) (mid := 67863310056061 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_443_1024 :
    (3819052179 / 3906250000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (443 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (443 / 1024 : ℚ)) ≤ (39107094313 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 33977674451667 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 443 / 1024) (mid := 33977674451667 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_277_640 :
    (977806096779 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (277 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (277 / 640 : ℚ)) ≤ (48890304839 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 16996507129773 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 277 / 640) (mid := 16996507129773 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_445_1024 :
    (978948175319 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (445 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (445 / 1024 : ℚ)) ≤ (24473704383 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 68262145060911 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 445 / 1024) (mid := 68262145060911 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_557_1280 :
    (979322235623 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (557 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (557 / 1280 : ℚ)) ≤ (122415279453 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 8544272988523 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 557 / 1280) (mid := 8544272988523 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_223_512 :
    (195913953137 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (223 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (223 / 512 : ℚ)) ≤ (489784882843 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 684155431397 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 223 / 512) (mid := 684155431397 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_893_2048 :
    (979877103699 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (893 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (893 / 2048 : ℚ)) ≤ (9798771037 / 10000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 34246121089547 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 893 / 2048) (mid := 34246121089547 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_899_2048 :
    (245418171549 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (899 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (899 / 2048 : ℚ)) ≤ (981672686197 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 3447621820773 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 899 / 2048) (mid := 3447621820773 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_225_512 :
    (981963869109 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (225 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (225 / 512 : ℚ)) ≤ (98196386911 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 34514567727427 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 225 / 512) (mid := 34514567727427 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_563_1280 :
    (4910975759 / 5000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (563 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (563 / 1280 : ℚ)) ≤ (982195151801 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 69090494686369 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 563 / 1280) (mid := 69090494686369 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_451_1024 :
    (982539302287 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (451 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (451 / 1024 : ℚ)) ≤ (61408706393 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 34591266766821 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 451 / 1024) (mid := 34591266766821 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_41 :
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
        245915604803 / 250000000000) ∧
    (983992134481 / 1000000000000 ≤
        2 * sinPoly (69581368538493 / 100000000000000) *
          cosPoly (69581368538493 / 100000000000000) ∧
      2 * sinPoly (69581368538493 / 100000000000000) *
          cosPoly (69581368538493 / 100000000000000) ≤
        491996067241 / 500000000000) ∧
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
    (986509733359 / 1000000000000 ≤
        2 * sinPoly (35158839658339 / 50000000000000) *
          cosPoly (35158839658339 / 50000000000000) ∧
      2 * sinPoly (35158839658339 / 50000000000000) *
          cosPoly (35158839658339 / 50000000000000) ≤
        12331371667 / 12500000000) ∧
    (493404700907 / 500000000000 ≤
        2 * sinPoly (70409718163951 / 100000000000000) *
          cosPoly (70409718163951 / 100000000000000) ∧
      2 * sinPoly (70409718163951 / 100000000000000) *
          cosPoly (70409718163951 / 100000000000000) ≤
        197361880363 / 200000000000) ∧
    (98690854829 / 100000000000 ≤
        2 * sinPoly (70440397779709 / 100000000000000) *
          cosPoly (70440397779709 / 100000000000000) ∧
      2 * sinPoly (70440397779709 / 100000000000000) *
          cosPoly (70440397779709 / 100000000000000) ≤
        986908548291 / 1000000000000) ∧
    (987301418157 / 1000000000000 ≤
        2 * sinPoly (70563116242739 / 100000000000000) *
          cosPoly (70563116242739 / 100000000000000) ∧
      2 * sinPoly (70563116242739 / 100000000000000) *
          cosPoly (70563116242739 / 100000000000000) ≤
        493650709079 / 500000000000) ∧
    (246946035411 / 250000000000 ≤
        2 * sinPoly (8839564290191 / 12500000000000) *
          cosPoly (8839564290191 / 12500000000000) ∧
      2 * sinPoly (8839564290191 / 12500000000000) *
          cosPoly (8839564290191 / 12500000000000) ≤
        197556828329 / 200000000000) ∧
    (988069313271 / 1000000000000 ≤
        2 * sinPoly (70808553168801 / 100000000000000) *
          cosPoly (70808553168801 / 100000000000000) ∧
      2 * sinPoly (70808553168801 / 100000000000000) *
          cosPoly (70808553168801 / 100000000000000) ≤
        123508664159 / 125000000000) :=
  by
  decide +kernel

theorem sinIv_283_640 :
    (983551773377 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (283 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (283 / 640 : ℚ)) ≤ (491775886689 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 34729325037731 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 283 / 640) (mid := 34729325037731 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_453_1024 :
    (983662419211 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (453 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (453 / 1024 : ℚ)) ≤ (245915604803 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 3474466484561 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 453 / 1024) (mid := 3474466484561 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_567_1280 :
    (983992134481 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (567 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (567 / 1280 : ℚ)) ≤ (491996067241 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 69581368538493 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 567 / 1280) (mid := 69581368538493 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_227_512 :
    (492105046193 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 512 : ℚ)) ≤ (984210092387 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 8705340971251 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 512) (mid := 8705340971251 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_909_2048 :
    (984480455383 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (909 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (909 / 2048 : ℚ)) ≤ (123060056923 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 34859713404701 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 909 / 2048) (mid := 34859713404701 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_57_128 :
    (246319410597 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 128 : ℚ)) ≤ (985277642389 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 13989904785517 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 128) (mid := 13989904785517 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_571_1280 :
    (15401473093 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (571 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (571 / 1280 : ℚ)) ≤ (985694277953 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 8759030298827 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 571 / 1280) (mid := 8759030298827 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_915_2048 :
    (493026981673 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (915 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (915 / 2048 : ℚ)) ≤ (986053963347 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 8772452630721 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 915 / 2048) (mid := 8772452630721 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_143_320 :
    (986104975767 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (143 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (143 / 320 : ℚ)) ≤ (123263121971 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 70194960853647 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 143 / 320) (mid := 70194960853647 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_229_512 :
    (246577024311 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 512 : ℚ)) ≤ (197261619449 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 35128160042581 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 512) (mid := 35128160042581 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_573_1280 :
    (986509733359 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (573 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (573 / 1280 : ℚ)) ≤ (12331371667 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 35158839658339 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 573 / 1280) (mid := 35158839658339 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_459_1024 :
    (493404700907 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (459 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (459 / 1024 : ℚ)) ≤ (197361880363 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 70409718163951 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 459 / 1024) (mid := 70409718163951 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_287_640 :
    (98690854829 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (287 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (287 / 640 : ℚ)) ≤ (986908548291 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 70440397779709 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 287 / 640) (mid := 70440397779709 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_115_256 :
    (987301418157 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (115 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (115 / 256 : ℚ)) ≤ (493650709079 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 70563116242739 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 115 / 256) (mid := 70563116242739 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_461_1024 :
    (246946035411 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (461 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (461 / 1024 : ℚ)) ≤ (197556828329 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 8839564290191 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 461 / 1024) (mid := 8839564290191 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_577_1280 :
    (988069313271 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (577 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (577 / 1280 : ℚ)) ≤ (123508664159 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 70808553168801 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 577 / 1280) (mid := 70808553168801 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_42 :
    (98825756773 / 100000000000 ≤
        2 * sinPoly (70869912400317 / 100000000000000) *
          cosPoly (70869912400317 / 100000000000000) ∧
      2 * sinPoly (70869912400317 / 100000000000000) *
          cosPoly (70869912400317 / 100000000000000) ≤
        988257567731 / 1000000000000) ∧
    (247122698213 / 250000000000 ≤
        2 * sinPoly (70946611439711 / 100000000000000) *
          cosPoly (70946611439711 / 100000000000000) ∧
      2 * sinPoly (70946611439711 / 100000000000000) *
          cosPoly (70946611439711 / 100000000000000) ≤
        988490792853 / 1000000000000) ∧
    (494920639229 / 500000000000 ≤
        2 * sinPoly (71406805676077 / 100000000000000) *
          cosPoly (71406805676077 / 100000000000000) ∧
      2 * sinPoly (71406805676077 / 100000000000000) *
          cosPoly (71406805676077 / 100000000000000) ≤
        989841278459 / 1000000000000) ∧
    (495029105131 / 500000000000 ≤
        2 * sinPoly (71483504715471 / 100000000000000) *
          cosPoly (71483504715471 / 100000000000000) ∧
      2 * sinPoly (71483504715471 / 100000000000000) *
          cosPoly (71483504715471 / 100000000000000) ≤
        990058210263 / 1000000000000) ∧
    (990230078343 / 1000000000000 ≤
        2 * sinPoly (35772431973493 / 50000000000000) *
          cosPoly (35772431973493 / 50000000000000) ∧
      2 * sinPoly (35772431973493 / 50000000000000) *
          cosPoly (35772431973493 / 50000000000000) ≤
        123778759793 / 125000000000) ∧
    (30952658883 / 31250000000 ≤
        2 * sinPoly (71636902794259 / 100000000000000) *
          cosPoly (71636902794259 / 100000000000000) ∧
      2 * sinPoly (71636902794259 / 100000000000000) *
          cosPoly (71636902794259 / 100000000000000) ≤
        990485084257 / 1000000000000) ∧
    (990569340443 / 1000000000000 ≤
        2 * sinPoly (71667582410017 / 100000000000000) *
          cosPoly (71667582410017 / 100000000000000) ∧
      2 * sinPoly (71667582410017 / 100000000000000) *
          cosPoly (71667582410017 / 100000000000000) ≤
        247642335111 / 250000000000) ∧
    (990902635427 / 1000000000000 ≤
        2 * sinPoly (8973787609131 / 12500000000000) *
          cosPoly (8973787609131 / 12500000000000) ∧
      2 * sinPoly (8973787609131 / 12500000000000) *
          cosPoly (8973787609131 / 12500000000000) ≤
        247725658857 / 250000000000) ∧
    (123903745161 / 125000000000 ≤
        2 * sinPoly (71913019336079 / 100000000000000) *
          cosPoly (71913019336079 / 100000000000000) ∧
      2 * sinPoly (71913019336079 / 100000000000000) *
          cosPoly (71913019336079 / 100000000000000) ≤
        991229961289 / 1000000000000) ∧
    (495655429923 / 500000000000 ≤
        2 * sinPoly (71943698951837 / 100000000000000) *
          cosPoly (71943698951837 / 100000000000000) ∧
      2 * sinPoly (71943698951837 / 100000000000000) *
          cosPoly (71943698951837 / 100000000000000) ≤
        991310859847 / 1000000000000) ∧
    (991551316053 / 1000000000000 ≤
        2 * sinPoly (7203573779911 / 10000000000000) *
          cosPoly (7203573779911 / 10000000000000) ∧
      2 * sinPoly (7203573779911 / 10000000000000) *
          cosPoly (7203573779911 / 10000000000000) ≤
        495775658027 / 500000000000) ∧
    (991709753669 / 1000000000000 ≤
        2 * sinPoly (115355355249 / 160000000000) *
          cosPoly (115355355249 / 160000000000) ∧
      2 * sinPoly (115355355249 / 160000000000) *
          cosPoly (115355355249 / 160000000000) ≤
        99170975367 / 100000000000) ∧
    (991866697787 / 1000000000000 ≤
        2 * sinPoly (72158456262141 / 100000000000000) *
          cosPoly (72158456262141 / 100000000000000) ∧
      2 * sinPoly (72158456262141 / 100000000000000) *
          cosPoly (72158456262141 / 100000000000000) ≤
        247966674447 / 250000000000) ∧
    (99190570043 / 100000000000 ≤
        2 * sinPoly (72173796070019 / 100000000000000) *
          cosPoly (72173796070019 / 100000000000000) ∧
      2 * sinPoly (72173796070019 / 100000000000000) *
          cosPoly (72173796070019 / 100000000000000) ≤
        991905700431 / 1000000000000) ∧
    (99217610459 / 100000000000 ≤
        2 * sinPoly (72281174725171 / 100000000000000) *
          cosPoly (72281174725171 / 100000000000000) ∧
      2 * sinPoly (72281174725171 / 100000000000000) *
          cosPoly (72281174725171 / 100000000000000) ≤
        992176104591 / 1000000000000) ∧
    (496239767299 / 500000000000 ≤
        2 * sinPoly (36201946594101 / 50000000000000) *
          cosPoly (36201946594101 / 50000000000000) ∧
      2 * sinPoly (36201946594101 / 50000000000000) *
          cosPoly (36201946594101 / 50000000000000) ≤
        992479534599 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_231_512 :
    (98825756773 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (231 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (231 / 512 : ℚ)) ≤ (988257567731 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 70869912400317 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 231 / 512) (mid := 70869912400317 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_925_2048 :
    (247122698213 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (925 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (925 / 2048 : ℚ)) ≤ (988490792853 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 70946611439711 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 925 / 2048) (mid := 70946611439711 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_931_2048 :
    (494920639229 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (931 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (931 / 2048 : ℚ)) ≤ (989841278459 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 71406805676077 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 931 / 2048) (mid := 71406805676077 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_233_512 :
    (495029105131 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (233 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (233 / 512 : ℚ)) ≤ (990058210263 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 71483504715471 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 233 / 512) (mid := 71483504715471 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_583_1280 :
    (990230078343 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (583 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (583 / 1280 : ℚ)) ≤ (123778759793 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 35772431973493 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 583 / 1280) (mid := 35772431973493 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_467_1024 :
    (30952658883 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (467 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (467 / 1024 : ℚ)) ≤ (990485084257 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 71636902794259 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 467 / 1024) (mid := 71636902794259 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_73_160 :
    (990569340443 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 160 : ℚ)) ≤ (247642335111 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 71667582410017 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 160) (mid := 71667582410017 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_117_256 :
    (990902635427 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 256 : ℚ)) ≤ (247725658857 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 8973787609131 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 256) (mid := 8973787609131 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_293_640 :
    (123903745161 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (293 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (293 / 640 : ℚ)) ≤ (991229961289 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 71913019336079 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 293 / 640) (mid := 71913019336079 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_469_1024 :
    (495655429923 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (469 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (469 / 1024 : ℚ)) ≤ (991310859847 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 71943698951837 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 469 / 1024) (mid := 71943698951837 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_587_1280 :
    (991551316053 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (587 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (587 / 1280 : ℚ)) ≤ (495775658027 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 7203573779911 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 587 / 1280) (mid := 7203573779911 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_235_512 :
    (991709753669 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (235 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (235 / 512 : ℚ)) ≤ (99170975367 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 115355355249 / 160000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 235 / 512) (mid := 115355355249 / 160000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_147_320 :
    (991866697787 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 320 : ℚ)) ≤ (247966674447 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 72158456262141 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 320) (mid := 72158456262141 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_941_2048 :
    (99190570043 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (941 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (941 / 2048 : ℚ)) ≤ (991905700431 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 72173796070019 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 941 / 2048) (mid := 72173796070019 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_589_1280 :
    (99217610459 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (589 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (589 / 1280 : ℚ)) ≤ (992176104591 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 72281174725171 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 589 / 1280) (mid := 72281174725171 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_59_128 :
    (496239767299 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (59 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (59 / 128 : ℚ)) ≤ (992479534599 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 36201946594101 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 59 / 128) (mid := 36201946594101 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_43 :
    (993032350197 / 1000000000000 ≤
        2 * sinPoly (14526798061277 / 20000000000000) *
          cosPoly (14526798061277 / 20000000000000) ∧
      2 * sinPoly (14526798061277 / 20000000000000) *
          cosPoly (14526798061277 / 20000000000000) ≤
        496516175099 / 500000000000) ∧
    (496605974617 / 500000000000 ≤
        2 * sinPoly (72710689345779 / 100000000000000) *
          cosPoly (72710689345779 / 100000000000000) ∧
      2 * sinPoly (72710689345779 / 100000000000000) *
          cosPoly (72710689345779 / 100000000000000) ≤
        198642389847 / 200000000000) ∧
    (198670789151 / 200000000000 ≤
        2 * sinPoly (14554409715459 / 20000000000000) *
          cosPoly (14554409715459 / 20000000000000) ∧
      2 * sinPoly (14554409715459 / 20000000000000) *
          cosPoly (14554409715459 / 20000000000000) ≤
        248338486439 / 250000000000) ∧
    (6209775847 / 6250000000 ≤
        2 * sinPoly (9108010928071 / 12500000000000) *
          cosPoly (9108010928071 / 12500000000000) ∧
      2 * sinPoly (9108010928071 / 12500000000000) *
          cosPoly (9108010928071 / 12500000000000) ≤
        993564135521 / 1000000000000) ∧
    (198726690133 / 200000000000 ≤
        2 * sinPoly (36447383520163 / 50000000000000) *
          cosPoly (36447383520163 / 50000000000000) ∧
      2 * sinPoly (36447383520163 / 50000000000000) *
          cosPoly (36447383520163 / 50000000000000) ≤
        496816725333 / 500000000000) ∧
    (994240449453 / 1000000000000 ≤
        2 * sinPoly (14634176716429 / 20000000000000) *
          cosPoly (14634176716429 / 20000000000000) ∧
      2 * sinPoly (14634176716429 / 20000000000000) *
          cosPoly (14634176716429 / 20000000000000) ≤
        497120224727 / 500000000000) ∧
    (994436045399 / 1000000000000 ≤
        2 * sinPoly (36631461214709 / 50000000000000) *
          cosPoly (36631461214709 / 50000000000000) ∧
      2 * sinPoly (36631461214709 / 50000000000000) *
          cosPoly (36631461214709 / 50000000000000) ≤
        4972180227 / 5000000000) ∧
    (497282285367 / 500000000000 ≤
        2 * sinPoly (36662140830467 / 50000000000000) *
          cosPoly (36662140830467 / 50000000000000) ∧
      2 * sinPoly (36662140830467 / 50000000000000) *
          cosPoly (36662140830467 / 50000000000000) ≤
        198912914147 / 200000000000) ∧
    (62170195069 / 62500000000 ≤
        2 * sinPoly (9175122587541 / 12500000000000) *
          cosPoly (9175122587541 / 12500000000000) ∧
      2 * sinPoly (9175122587541 / 12500000000000) *
          cosPoly (9175122587541 / 12500000000000) ≤
        198944624221 / 200000000000) ∧
    (49781262819 / 50000000000 ≤
        2 * sinPoly (36930587468347 / 50000000000000) *
          cosPoly (36930587468347 / 50000000000000) ∧
      2 * sinPoly (36930587468347 / 50000000000000) *
          cosPoly (36930587468347 / 50000000000000) ≤
        995625256381 / 1000000000000) ∧
    (995767414467 / 1000000000000 ≤
        2 * sinPoly (9242234247011 / 12500000000000) *
          cosPoly (9242234247011 / 12500000000000) ∧
      2 * sinPoly (9242234247011 / 12500000000000) *
          cosPoly (9242234247011 / 12500000000000) ≤
        248941853617 / 250000000000) ∧
    (497939726947 / 500000000000 ≤
        2 * sinPoly (73999233207603 / 100000000000000) *
          cosPoly (73999233207603 / 100000000000000) ∧
      2 * sinPoly (73999233207603 / 100000000000000) *
          cosPoly (73999233207603 / 100000000000000) ≤
        199175890779 / 200000000000) ∧
    (996044700901 / 1000000000000 ≤
        2 * sinPoly (18522818013719 / 25000000000000) *
          cosPoly (18522818013719 / 25000000000000) ∧
      2 * sinPoly (18522818013719 / 25000000000000) *
          cosPoly (18522818013719 / 25000000000000) ≤
        498022350451 / 500000000000) ∧
    (4982600947 / 5000000000 ≤
        2 * sinPoly (9295923574587 / 12500000000000) *
          cosPoly (9295923574587 / 12500000000000) ∧
      2 * sinPoly (9295923574587 / 12500000000000) *
          cosPoly (9295923574587 / 12500000000000) ≤
        996520189401 / 1000000000000) ∧
    (99657114579 / 100000000000 ≤
        2 * sinPoly (37199034106227 / 50000000000000) *
          cosPoly (37199034106227 / 50000000000000) ∧
      2 * sinPoly (37199034106227 / 50000000000000) *
          cosPoly (37199034106227 / 50000000000000) ≤
        996571145791 / 1000000000000) ∧
    (199344352731 / 200000000000 ≤
        2 * sinPoly (74490107059727 / 100000000000000) *
          cosPoly (74490107059727 / 100000000000000) ∧
      2 * sinPoly (74490107059727 / 100000000000000) *
          cosPoly (74490107059727 / 100000000000000) ≤
        124590220457 / 125000000000) :=
  by
  decide +kernel

theorem sinIv_947_2048 :
    (993032350197 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (947 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (947 / 2048 : ℚ)) ≤ (496516175099 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 14526798061277 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 947 / 2048) (mid := 14526798061277 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_237_512 :
    (496605974617 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 512 : ℚ)) ≤ (198642389847 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 72710689345779 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 512) (mid := 72710689345779 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_593_1280 :
    (198670789151 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (593 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (593 / 1280 : ℚ)) ≤ (248338486439 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 14554409715459 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 593 / 1280) (mid := 14554409715459 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_475_1024 :
    (6209775847 / 6250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (475 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (475 / 1024 : ℚ)) ≤ (993564135521 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 9108010928071 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 475 / 1024) (mid := 9108010928071 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_297_640 :
    (198726690133 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (297 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (297 / 640 : ℚ)) ≤ (496816725333 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 36447383520163 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 297 / 640) (mid := 36447383520163 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_477_1024 :
    (994240449453 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (477 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (477 / 1024 : ℚ)) ≤ (497120224727 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 14634176716429 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 477 / 1024) (mid := 14634176716429 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_597_1280 :
    (994436045399 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (597 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (597 / 1280 : ℚ)) ≤ (4972180227 / 5000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 36631461214709 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 597 / 1280) (mid := 36631461214709 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_239_512 :
    (497282285367 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (239 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (239 / 512 : ℚ)) ≤ (198912914147 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 36662140830467 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 239 / 512) (mid := 36662140830467 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_957_2048 :
    (62170195069 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (957 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (957 / 2048 : ℚ)) ≤ (198944624221 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 9175122587541 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 957 / 2048) (mid := 9175122587541 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_963_2048 :
    (49781262819 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (963 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (963 / 2048 : ℚ)) ≤ (995625256381 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 36930587468347 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 963 / 2048) (mid := 36930587468347 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_241_512 :
    (995767414467 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (241 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (241 / 512 : ℚ)) ≤ (248941853617 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 9242234247011 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 241 / 512) (mid := 9242234247011 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_603_1280 :
    (497939726947 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (603 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (603 / 1280 : ℚ)) ≤ (199175890779 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 73999233207603 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 603 / 1280) (mid := 73999233207603 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_483_1024 :
    (996044700901 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (483 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (483 / 1024 : ℚ)) ≤ (498022350451 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 18522818013719 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 483 / 1024) (mid := 18522818013719 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_303_640 :
    (4982600947 / 5000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (303 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (303 / 640 : ℚ)) ≤ (996520189401 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 9295923574587 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 303 / 640) (mid := 9295923574587 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_485_1024 :
    (99657114579 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (485 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (485 / 1024 : ℚ)) ≤ (996571145791 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 37199034106227 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 485 / 1024) (mid := 37199034106227 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_607_1280 :
    (199344352731 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (607 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (607 / 1280 : ℚ)) ≤ (124590220457 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 74490107059727 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 607 / 1280) (mid := 74490107059727 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
