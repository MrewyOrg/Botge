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
theorem sinCenters_20 :
    (194172523349 / 500000000000 ≤
        2 * sinPoly (19941750242513 / 100000000000000) *
          cosPoly (19941750242513 / 100000000000000) ∧
      2 * sinPoly (19941750242513 / 100000000000000) *
          cosPoly (19941750242513 / 100000000000000) ≤
        388345046699 / 1000000000000) ∧
    (388910407491 / 1000000000000 ≤
        2 * sinPoly (19972429858271 / 100000000000000) *
          cosPoly (19972429858271 / 100000000000000) ∧
      2 * sinPoly (19972429858271 / 100000000000000) *
          cosPoly (19972429858271 / 100000000000000) ≤
        97227601873 / 250000000000) ∧
    (19473781093 / 50000000000 ≤
        2 * sinPoly (20003109474029 / 100000000000000) *
          cosPoly (20003109474029 / 100000000000000) ∧
      2 * sinPoly (20003109474029 / 100000000000000) *
          cosPoly (20003109474029 / 100000000000000) ≤
        389475621861 / 1000000000000) ∧
    (390040689593 / 1000000000000 ≤
        2 * sinPoly (10016894544893 / 50000000000000) *
          cosPoly (10016894544893 / 50000000000000) ∧
      2 * sinPoly (10016894544893 / 50000000000000) *
          cosPoly (10016894544893 / 50000000000000) ≤
        195020344797 / 500000000000) ∧
    (195302805239 / 500000000000 ≤
        2 * sinPoly (2508058588193 / 12500000000000) *
          cosPoly (2508058588193 / 12500000000000) ∧
      2 * sinPoly (2508058588193 / 12500000000000) *
          cosPoly (2508058588193 / 12500000000000) ≤
        390605610479 / 1000000000000) ∧
    (195585192151 / 500000000000 ≤
        2 * sinPoly (10047574160651 / 50000000000000) *
          cosPoly (10047574160651 / 50000000000000) ∧
      2 * sinPoly (10047574160651 / 50000000000000) *
          cosPoly (10047574160651 / 50000000000000) ≤
        391170384303 / 1000000000000) ∧
    (393992040061 / 1000000000000 ≤
        2 * sinPoly (2024854640009 / 10000000000000) *
          cosPoly (2024854640009 / 10000000000000) ∧
      2 * sinPoly (2024854640009 / 10000000000000) *
          cosPoly (2024854640009 / 10000000000000) ≤
        196996020031 / 500000000000) ∧
    (395119665497 / 1000000000000 ≤
        2 * sinPoly (10154952815803 / 50000000000000) *
          cosPoly (10154952815803 / 50000000000000) ∧
      2 * sinPoly (10154952815803 / 50000000000000) *
          cosPoly (10154952815803 / 50000000000000) ≤
        197559832749 / 500000000000) ∧
    (396246695891 / 1000000000000 ≤
        2 * sinPoly (20371264863121 / 100000000000000) *
          cosPoly (20371264863121 / 100000000000000) ∧
      2 * sinPoly (20371264863121 / 100000000000000) *
          cosPoly (20371264863121 / 100000000000000) ≤
        99061673973 / 250000000000) ∧
    (49601248427 / 125000000000 ≤
        2 * sinPoly (20401944478879 / 100000000000000) *
          cosPoly (20401944478879 / 100000000000000) ∧
      2 * sinPoly (20401944478879 / 100000000000000) *
          cosPoly (20401944478879 / 100000000000000) ≤
        396809987417 / 1000000000000) ∧
    (49671641193 / 125000000000 ≤
        2 * sinPoly (20432624094637 / 100000000000000) *
          cosPoly (20432624094637 / 100000000000000) ∧
      2 * sinPoly (20432624094637 / 100000000000000) *
          cosPoly (20432624094637 / 100000000000000) ≤
        79474625909 / 200000000000) ∧
    (397936122063 / 1000000000000 ≤
        2 * sinPoly (10231651855197 / 50000000000000) *
          cosPoly (10231651855197 / 50000000000000) ∧
      2 * sinPoly (10231651855197 / 50000000000000) *
          cosPoly (10231651855197 / 50000000000000) ≤
        24871007629 / 62500000000) ∧
    (398498964761 / 1000000000000 ≤
        2 * sinPoly (2561747915769 / 12500000000000) *
          cosPoly (2561747915769 / 12500000000000) ∧
      2 * sinPoly (2561747915769 / 12500000000000) *
          cosPoly (2561747915769 / 12500000000000) ≤
        199249482381 / 500000000000) ∧
    (15962466297 / 40000000000 ≤
        2 * sinPoly (2052466294191 / 10000000000000) *
          cosPoly (2052466294191 / 10000000000000) ∧
      2 * sinPoly (2052466294191 / 10000000000000) *
          cosPoly (2052466294191 / 10000000000000) ≤
        199530828713 / 500000000000) ∧
    (79924839969 / 200000000000 ≤
        2 * sinPoly (5138835639417 / 25000000000000) *
          cosPoly (5138835639417 / 25000000000000) ∧
      2 * sinPoly (5138835639417 / 25000000000000) *
          cosPoly (5138835639417 / 25000000000000) ≤
        199812099923 / 500000000000) ∧
    (401029897183 / 1000000000000 ≤
        2 * sinPoly (10316020798531 / 50000000000000) *
          cosPoly (10316020798531 / 50000000000000) ∧
      2 * sinPoly (10316020798531 / 50000000000000) *
          cosPoly (10316020798531 / 50000000000000) ≤
        12532184287 / 31250000000) :=
  by
  decide +kernel

theorem sinIv_65_512 :
    (194172523349 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (65 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (65 / 512 : ℚ)) ≤ (388345046699 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 19941750242513 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 65 / 512) (mid := 19941750242513 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_651_5120 :
    (388910407491 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (651 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (651 / 5120 : ℚ)) ≤ (97227601873 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 19972429858271 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 651 / 5120) (mid := 19972429858271 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_163_1280 :
    (19473781093 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 1280 : ℚ)) ≤ (389475621861 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 20003109474029 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 1280) (mid := 20003109474029 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_653_5120 :
    (390040689593 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (653 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (653 / 5120 : ℚ)) ≤ (195020344797 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 10016894544893 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 653 / 5120) (mid := 10016894544893 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_327_2560 :
    (195302805239 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (327 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (327 / 2560 : ℚ)) ≤ (390605610479 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 2508058588193 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 327 / 2560) (mid := 2508058588193 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_131_1024 :
    (195585192151 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 1024 : ℚ)) ≤ (391170384303 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 10047574160651 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 1024) (mid := 10047574160651 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_33_256 :
    (393992040061 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 256 : ℚ)) ≤ (196996020031 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 2024854640009 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 256) (mid := 2024854640009 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_331_2560 :
    (395119665497 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (331 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (331 / 2560 : ℚ)) ≤ (197559832749 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 10154952815803 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 331 / 2560) (mid := 10154952815803 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_83_640 :
    (396246695891 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 640 : ℚ)) ≤ (99061673973 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 20371264863121 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 640) (mid := 20371264863121 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_133_1024 :
    (49601248427 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 1024 : ℚ)) ≤ (396809987417 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 20401944478879 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 1024) (mid := 20401944478879 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_333_2560 :
    (49671641193 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (333 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (333 / 2560 : ℚ)) ≤ (79474625909 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 20432624094637 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 333 / 2560) (mid := 20432624094637 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_667_5120 :
    (397936122063 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (667 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (667 / 5120 : ℚ)) ≤ (24871007629 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 10231651855197 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 667 / 5120) (mid := 10231651855197 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_167_1280 :
    (398498964761 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (167 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (167 / 1280 : ℚ)) ≤ (199249482381 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 2561747915769 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 167 / 1280) (mid := 2561747915769 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_669_5120 :
    (15962466297 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (669 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (669 / 5120 : ℚ)) ≤ (199530828713 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 2052466294191 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 669 / 5120) (mid := 2052466294191 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_512 :
    (79924839969 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 512 : ℚ)) ≤ (199812099923 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 5138835639417 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 512) (mid := 5138835639417 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_269_2048 :
    (401029897183 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 2048 : ℚ)) ≤ (12532184287 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 10316020798531 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 2048) (mid := 10316020798531 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_21 :
    (101310328501 / 250000000000 ≤
        2 * sinPoly (4172427743049 / 20000000000000) *
          cosPoly (4172427743049 / 20000000000000) ∧
      2 * sinPoly (4172427743049 / 20000000000000) *
          cosPoly (4172427743049 / 20000000000000) ≤
        81048262801 / 200000000000) ∧
    (203741949751 / 500000000000 ≤
        2 * sinPoly (5246214294569 / 25000000000000) *
          cosPoly (5246214294569 / 25000000000000) ∧
      2 * sinPoly (5246214294569 / 25000000000000) *
          cosPoly (5246214294569 / 25000000000000) ≤
        407483899503 / 1000000000000) ∧
    (102361037173 / 250000000000 ≤
        2 * sinPoly (5273058958357 / 25000000000000) *
          cosPoly (5273058958357 / 25000000000000) ∧
      2 * sinPoly (5273058958357 / 25000000000000) *
          cosPoly (5273058958357 / 25000000000000) ≤
        409444148693 / 1000000000000) ∧
    (409724030347 / 1000000000000 ≤
        2 * sinPoly (10553787820653 / 50000000000000) *
          cosPoly (10553787820653 / 50000000000000) ∧
      2 * sinPoly (10553787820653 / 50000000000000) *
          cosPoly (10553787820653 / 50000000000000) ≤
        102431007587 / 250000000000) ∧
    (410843171057 / 1000000000000 ≤
        2 * sinPoly (10584467436411 / 50000000000000) *
          cosPoly (10584467436411 / 50000000000000) ∧
      2 * sinPoly (10584467436411 / 50000000000000) *
          cosPoly (10584467436411 / 50000000000000) ≤
        205421585529 / 500000000000) ∧
    (411402509497 / 1000000000000 ≤
        2 * sinPoly (1059980724429 / 5000000000000) *
          cosPoly (1059980724429 / 5000000000000) ∧
      2 * sinPoly (1059980724429 / 5000000000000) *
          cosPoly (1059980724429 / 5000000000000) ≤
        205701254749 / 500000000000) ∧
    (82392338609 / 200000000000 ≤
        2 * sinPoly (21230294104337 / 100000000000000) *
          cosPoly (21230294104337 / 100000000000000) ∧
      2 * sinPoly (21230294104337 / 100000000000000) *
          cosPoly (21230294104337 / 100000000000000) ≤
        205980846523 / 500000000000) ∧
    (103130180373 / 250000000000 ≤
        2 * sinPoly (4252194744019 / 20000000000000) *
          cosPoly (4252194744019 / 20000000000000) ∧
      2 * sinPoly (4252194744019 / 20000000000000) *
          cosPoly (4252194744019 / 20000000000000) ≤
        412520721493 / 1000000000000) ∧
    (206539797313 / 500000000000 ≤
        2 * sinPoly (21291653335853 / 100000000000000) *
          cosPoly (21291653335853 / 100000000000000) ∧
      2 * sinPoly (21291653335853 / 100000000000000) *
          cosPoly (21291653335853 / 100000000000000) ≤
        413079594627 / 1000000000000) ∧
    (206819156119 / 500000000000 ≤
        2 * sinPoly (2132233295161 / 10000000000000) *
          cosPoly (2132233295161 / 10000000000000) ∧
      2 * sinPoly (2132233295161 / 10000000000000) *
          cosPoly (2132233295161 / 10000000000000) ≤
        413638312239 / 1000000000000) ∧
    (414196874117 / 1000000000000 ≤
        2 * sinPoly (2669126570921 / 12500000000000) *
          cosPoly (2669126570921 / 12500000000000) ∧
      2 * sinPoly (2669126570921 / 12500000000000) *
          cosPoly (2669126570921 / 12500000000000) ≤
        207098437059 / 500000000000) ∧
    (207656764917 / 500000000000 ≤
        2 * sinPoly (5353592949721 / 25000000000000) *
          cosPoly (5353592949721 / 25000000000000) ∧
      2 * sinPoly (5353592949721 / 25000000000000) *
          cosPoly (5353592949721 / 25000000000000) ≤
        83062705967 / 200000000000) ∧
    (416429560097 / 1000000000000 ≤
        2 * sinPoly (21475731030399 / 100000000000000) *
          cosPoly (21475731030399 / 100000000000000) ∧
      2 * sinPoly (21475731030399 / 100000000000000) *
          cosPoly (21475731030399 / 100000000000000) ≤
        208214780049 / 500000000000) ∧
    (418659737537 / 1000000000000 ≤
        2 * sinPoly (2159844949343 / 10000000000000) *
          cosPoly (2159844949343 / 10000000000000) ∧
      2 * sinPoly (2159844949343 / 10000000000000) *
          cosPoly (2159844949343 / 10000000000000) ≤
        209329868769 / 500000000000) ∧
    (419216888363 / 1000000000000 ≤
        2 * sinPoly (5407282277297 / 25000000000000) *
          cosPoly (5407282277297 / 25000000000000) ∧
      2 * sinPoly (5407282277297 / 25000000000000) *
          cosPoly (5407282277297 / 25000000000000) ≤
        104804222091 / 250000000000) ∧
    (83954776271 / 200000000000 ≤
        2 * sinPoly (4331961744989 / 20000000000000) *
          cosPoly (4331961744989 / 20000000000000) ∧
      2 * sinPoly (4331961744989 / 20000000000000) *
          cosPoly (4331961744989 / 20000000000000) ≤
        104943470339 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_17_128 :
    (101310328501 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 128 : ℚ)) ≤ (81048262801 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 4172427743049 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 128) (mid := 4172427743049 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_171_1280 :
    (203741949751 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 1280 : ℚ)) ≤ (407483899503 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 5246214294569 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 1280) (mid := 5246214294569 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_275_2048 :
    (102361037173 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (275 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (275 / 2048 : ℚ)) ≤ (409444148693 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 5273058958357 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 275 / 2048) (mid := 5273058958357 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_43_320 :
    (409724030347 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 320 : ℚ)) ≤ (102431007587 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 10553787820653 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 320) (mid := 10553787820653 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_69_512 :
    (410843171057 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 512 : ℚ)) ≤ (205421585529 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 10584467436411 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 512) (mid := 10584467436411 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_691_5120 :
    (411402509497 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (691 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (691 / 5120 : ℚ)) ≤ (205701254749 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 1059980724429 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 691 / 5120) (mid := 1059980724429 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_173_1280 :
    (82392338609 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 1280 : ℚ)) ≤ (205980846523 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 21230294104337 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 1280) (mid := 21230294104337 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_693_5120 :
    (103130180373 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (693 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (693 / 5120 : ℚ)) ≤ (412520721493 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 4252194744019 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 693 / 5120) (mid := 4252194744019 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_347_2560 :
    (206539797313 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (347 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (347 / 2560 : ℚ)) ≤ (413079594627 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 21291653335853 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 347 / 2560) (mid := 21291653335853 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_139_1024 :
    (206819156119 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (139 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (139 / 1024 : ℚ)) ≤ (413638312239 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 2132233295161 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 139 / 1024) (mid := 2132233295161 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_87_640 :
    (414196874117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 640 : ℚ)) ≤ (207098437059 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 2669126570921 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 640) (mid := 2669126570921 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_349_2560 :
    (207656764917 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (349 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (349 / 2560 : ℚ)) ≤ (83062705967 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 5353592949721 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 349 / 2560) (mid := 5353592949721 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_35_256 :
    (416429560097 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 256 : ℚ)) ≤ (208214780049 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 21475731030399 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 256) (mid := 21475731030399 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_80 :
    (418659737537 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 80 : ℚ)) ≤ (209329868769 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 2159844949343 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 80) (mid := 2159844949343 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_141_1024 :
    (419216888363 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (141 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (141 / 1024 : ℚ)) ≤ (104804222091 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 5407282277297 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 141 / 1024) (mid := 5407282277297 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_353_2560 :
    (83954776271 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (353 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (353 / 2560 : ℚ)) ≤ (104943470339 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 4331961744989 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 353 / 2560) (mid := 4331961744989 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_22 :
    (84066143261 / 200000000000 ≤
        2 * sinPoly (21690488340703 / 100000000000000) *
          cosPoly (21690488340703 / 100000000000000) ∧
      2 * sinPoly (21690488340703 / 100000000000000) *
          cosPoly (21690488340703 / 100000000000000) ≤
        210165358153 / 500000000000) ∧
    (210443696501 / 500000000000 ≤
        2 * sinPoly (21721167956461 / 100000000000000) *
          cosPoly (21721167956461 / 100000000000000) ∧
      2 * sinPoly (21721167956461 / 100000000000000) *
          cosPoly (21721167956461 / 100000000000000) ≤
        420887393003 / 1000000000000) ∧
    (105360977809 / 250000000000 ≤
        2 * sinPoly (10875923786109 / 50000000000000) *
          cosPoly (10875923786109 / 50000000000000) ∧
      2 * sinPoly (10875923786109 / 50000000000000) *
          cosPoly (10875923786109 / 50000000000000) ≤
        421443911237 / 1000000000000) ∧
    (422000270799 / 1000000000000 ≤
        2 * sinPoly (2722815898497 / 12500000000000) *
          cosPoly (2722815898497 / 12500000000000) ∧
      2 * sinPoly (2722815898497 / 12500000000000) *
          cosPoly (2722815898497 / 12500000000000) ≤
        1055000677 / 2500000000) ∧
    (423390474143 / 1000000000000 ≤
        2 * sinPoly (2185922622737 / 10000000000000) *
          cosPoly (2185922622737 / 10000000000000) ∧
      2 * sinPoly (2185922622737 / 10000000000000) *
          cosPoly (2185922622737 / 10000000000000) ≤
        13230952317 / 31250000000) ∧
    (42755509343 / 100000000000 ≤
        2 * sinPoly (22089323345553 / 100000000000000) *
          cosPoly (22089323345553 / 100000000000000) ∧
      2 * sinPoly (22089323345553 / 100000000000000) *
          cosPoly (22089323345553 / 100000000000000) ≤
        427555093431 / 1000000000000) ∧
    (17268426321 / 40000000000 ≤
        2 * sinPoly (2789927557967 / 12500000000000) *
          cosPoly (2789927557967 / 12500000000000) ∧
      2 * sinPoly (2789927557967 / 12500000000000) *
          cosPoly (2789927557967 / 12500000000000) ≤
        215855329013 / 500000000000) ∧
    (431987371563 / 1000000000000 ≤
        2 * sinPoly (4466952054323 / 20000000000000) *
          cosPoly (4466952054323 / 20000000000000) ∧
      2 * sinPoly (4466952054323 / 20000000000000) *
          cosPoly (4466952054323 / 20000000000000) ≤
        107996842891 / 250000000000) ∧
    (433093818853 / 1000000000000 ≤
        2 * sinPoly (2239611950313 / 10000000000000) *
          cosPoly (2239611950313 / 10000000000000) ∧
      2 * sinPoly (2239611950313 / 10000000000000) *
          cosPoly (2239611950313 / 10000000000000) ≤
        216546909427 / 500000000000) ∧
    (86729359603 / 200000000000 ≤
        2 * sinPoly (2803349889861 / 12500000000000) *
          cosPoly (2803349889861 / 12500000000000) ∧
      2 * sinPoly (2803349889861 / 12500000000000) *
          cosPoly (2803349889861 / 12500000000000) ≤
        6775731219 / 15625000000) ∧
    (434199613911 / 1000000000000 ≤
        2 * sinPoly (11228739367323 / 50000000000000) *
          cosPoly (11228739367323 / 50000000000000) ∧
      2 * sinPoly (11228739367323 / 50000000000000) *
          cosPoly (11228739367323 / 50000000000000) ≤
        54274951739 / 125000000000) ∧
    (434752266333 / 1000000000000 ≤
        2 * sinPoly (5622039587601 / 25000000000000) *
          cosPoly (5622039587601 / 25000000000000) ∧
      2 * sinPoly (5622039587601 / 25000000000000) *
          cosPoly (5622039587601 / 25000000000000) ≤
        217376133167 / 500000000000) ∧
    (3400818399 / 7812500000 ≤
        2 * sinPoly (22518837966161 / 100000000000000) *
          cosPoly (22518837966161 / 100000000000000) ∧
      2 * sinPoly (22518837966161 / 100000000000000) *
          cosPoly (22518837966161 / 100000000000000) ≤
        435304755073 / 1000000000000) ∧
    (217928539961 / 500000000000 ≤
        2 * sinPoly (22549517581919 / 100000000000000) *
          cosPoly (22549517581919 / 100000000000000) ∧
      2 * sinPoly (22549517581919 / 100000000000000) *
          cosPoly (22549517581919 / 100000000000000) ≤
        435857079923 / 1000000000000) ∧
    (436409240673 / 1000000000000 ≤
        2 * sinPoly (22580197197677 / 100000000000000) *
          cosPoly (22580197197677 / 100000000000000) ∧
      2 * sinPoly (22580197197677 / 100000000000000) *
          cosPoly (22580197197677 / 100000000000000) ≤
        218204620337 / 500000000000) ∧
    (219308119269 / 500000000000 ≤
        2 * sinPoly (22702915660707 / 100000000000000) *
          cosPoly (22702915660707 / 100000000000000) ∧
      2 * sinPoly (22702915660707 / 100000000000000) *
          cosPoly (22702915660707 / 100000000000000) ≤
        438616238539 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_707_5120 :
    (84066143261 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (707 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (707 / 5120 : ℚ)) ≤ (210165358153 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 21690488340703 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 707 / 5120) (mid := 21690488340703 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_177_1280 :
    (210443696501 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (177 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (177 / 1280 : ℚ)) ≤ (420887393003 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 21721167956461 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 177 / 1280) (mid := 21721167956461 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_709_5120 :
    (105360977809 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (709 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (709 / 5120 : ℚ)) ≤ (421443911237 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 10875923786109 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 709 / 5120) (mid := 10875923786109 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_71_512 :
    (422000270799 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (71 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (71 / 512 : ℚ)) ≤ (1055000677 / 2500000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 2722815898497 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 71 / 512) (mid := 2722815898497 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_285_2048 :
    (423390474143 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (285 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (285 / 2048 : ℚ)) ≤ (13230952317 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 2185922622737 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 285 / 2048) (mid := 2185922622737 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_9_64 :
    (42755509343 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (9 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (9 / 64 : ℚ)) ≤ (427555093431 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 22089323345553 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 9 / 64) (mid := 22089323345553 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_291_2048 :
    (17268426321 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 2048 : ℚ)) ≤ (215855329013 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 2789927557967 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 2048) (mid := 2789927557967 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_91_640 :
    (431987371563 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 640 : ℚ)) ≤ (107996842891 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 4466952054323 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 640) (mid := 4466952054323 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_73_512 :
    (433093818853 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 512 : ℚ)) ≤ (216546909427 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 2239611950313 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 512) (mid := 2239611950313 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_731_5120 :
    (86729359603 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (731 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (731 / 5120 : ℚ)) ≤ (6775731219 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 2803349889861 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 731 / 5120) (mid := 2803349889861 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_183_1280 :
    (434199613911 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (183 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (183 / 1280 : ℚ)) ≤ (54274951739 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 11228739367323 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 183 / 1280) (mid := 11228739367323 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_733_5120 :
    (434752266333 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (733 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (733 / 5120 : ℚ)) ≤ (217376133167 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 5622039587601 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 733 / 5120) (mid := 5622039587601 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_367_2560 :
    (3400818399 / 7812500000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (367 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (367 / 2560 : ℚ)) ≤ (435304755073 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 22518837966161 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 367 / 2560) (mid := 22518837966161 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_147_1024 :
    (217928539961 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 1024 : ℚ)) ≤ (435857079923 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 22549517581919 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 1024) (mid := 22549517581919 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_23_160 :
    (436409240673 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 160 : ℚ)) ≤ (218204620337 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 22580197197677 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 160) (mid := 22580197197677 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_37_256 :
    (219308119269 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 256 : ℚ)) ≤ (438616238539 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 22702915660707 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 256) (mid := 22702915660707 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_23 :
    (439718747479 / 1000000000000 ≤
        2 * sinPoly (22764274892223 / 100000000000000) *
          cosPoly (22764274892223 / 100000000000000) ∧
      2 * sinPoly (22764274892223 / 100000000000000) *
          cosPoly (22764274892223 / 100000000000000) ≤
        10992968687 / 25000000000) ∧
    (110205148553 / 250000000000 ≤
        2 * sinPoly (11412817061869 / 50000000000000) *
          cosPoly (11412817061869 / 50000000000000) ∧
      2 * sinPoly (11412817061869 / 50000000000000) *
          cosPoly (11412817061869 / 50000000000000) ≤
        440820594213 / 1000000000000) ∧
    (441371268731 / 1000000000000 ≤
        2 * sinPoly (2857039217437 / 12500000000000) *
          cosPoly (2857039217437 / 12500000000000) ∧
      2 * sinPoly (2857039217437 / 12500000000000) *
          cosPoly (2857039217437 / 12500000000000) ≤
        110342817183 / 250000000000) ∧
    (110480444269 / 250000000000 ≤
        2 * sinPoly (11443496677627 / 50000000000000) *
          cosPoly (11443496677627 / 50000000000000) ∧
      2 * sinPoly (11443496677627 / 50000000000000) *
          cosPoly (11443496677627 / 50000000000000) ≤
        441921777077 / 1000000000000) ∧
    (345681343 / 781250000 ≤
        2 * sinPoly (22917672971011 / 100000000000000) *
          cosPoly (22917672971011 / 100000000000000) ∧
      2 * sinPoly (22917672971011 / 100000000000000) *
          cosPoly (22917672971011 / 100000000000000) ≤
        442472119041 / 1000000000000) ∧
    (88604458883 / 200000000000 ≤
        2 * sinPoly (22948352586769 / 100000000000000) *
          cosPoly (22948352586769 / 100000000000000) ∧
      2 * sinPoly (22948352586769 / 100000000000000) *
          cosPoly (22948352586769 / 100000000000000) ≤
        27688893401 / 62500000000) ∧
    (221786151497 / 500000000000 ≤
        2 * sinPoly (22979032202527 / 100000000000000) *
          cosPoly (22979032202527 / 100000000000000) ∧
      2 * sinPoly (22979032202527 / 100000000000000) *
          cosPoly (22979032202527 / 100000000000000) ≤
        88714460599 / 200000000000) ∧
    (44412214457 / 100000000000 ≤
        2 * sinPoly (4601942363657 / 20000000000000) *
          cosPoly (4601942363657 / 20000000000000) ∧
      2 * sinPoly (4601942363657 / 20000000000000) *
          cosPoly (4601942363657 / 20000000000000) ≤
        444122144571 / 1000000000000) ∧
    (89044265177 / 200000000000 ≤
        2 * sinPoly (115355355249 / 500000000000) *
          cosPoly (115355355249 / 500000000000) ∧
      2 * sinPoly (115355355249 / 500000000000) *
          cosPoly (115355355249 / 500000000000) ≤
        222610662943 / 500000000000) ∧
    (445496016513 / 1000000000000 ≤
        2 * sinPoly (23086410857679 / 100000000000000) *
          cosPoly (23086410857679 / 100000000000000) ∧
      2 * sinPoly (23086410857679 / 100000000000000) *
          cosPoly (23086410857679 / 100000000000000) ≤
        222748008257 / 500000000000) ∧
    (3579341403 / 8000000000 ≤
        2 * sinPoly (23193789512831 / 100000000000000) *
          cosPoly (23193789512831 / 100000000000000) ∧
      2 * sinPoly (23193789512831 / 100000000000000) *
          cosPoly (23193789512831 / 100000000000000) ≤
        27963604711 / 62500000000) ∧
    (224805664827 / 500000000000 ≤
        2 * sinPoly (11658253987931 / 50000000000000) *
          cosPoly (11658253987931 / 50000000000000) ∧
      2 * sinPoly (11658253987931 / 50000000000000) *
          cosPoly (11658253987931 / 50000000000000) ≤
        89922265931 / 200000000000) ∧
    (453717121 / 1000000000 ≤
        2 * sinPoly (4709321018809 / 20000000000000) *
          cosPoly (4709321018809 / 20000000000000) ∧
      2 * sinPoly (4709321018809 / 20000000000000) *
          cosPoly (4709321018809 / 20000000000000) ≤
        453717121001 / 1000000000000) ∧
    (453990499739 / 1000000000000 ≤
        2 * sinPoly (23561944901923 / 100000000000000) *
          cosPoly (23561944901923 / 100000000000000) ∧
      2 * sinPoly (23561944901923 / 100000000000000) *
          cosPoly (23561944901923 / 100000000000000) ≤
        22699524987 / 50000000000) ∧
    (227541793563 / 500000000000 ≤
        2 * sinPoly (23623304133439 / 100000000000000) *
          cosPoly (23623304133439 / 100000000000000) ∧
      2 * sinPoly (23623304133439 / 100000000000000) *
          cosPoly (23623304133439 / 100000000000000) ≤
        455083587127 / 1000000000000) ∧
    (455629873917 / 1000000000000 ≤
        2 * sinPoly (23653983749197 / 100000000000000) *
          cosPoly (23653983749197 / 100000000000000) ∧
      2 * sinPoly (23653983749197 / 100000000000000) *
          cosPoly (23653983749197 / 100000000000000) ≤
        227814936959 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_371_2560 :
    (439718747479 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (371 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (371 / 2560 : ℚ)) ≤ (10992968687 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 22764274892223 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 371 / 2560) (mid := 22764274892223 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_93_640 :
    (110205148553 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 640 : ℚ)) ≤ (440820594213 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 11412817061869 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 640) (mid := 11412817061869 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_149_1024 :
    (441371268731 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 1024 : ℚ)) ≤ (110342817183 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 2857039217437 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 1024) (mid := 2857039217437 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_373_2560 :
    (110480444269 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (373 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (373 / 2560 : ℚ)) ≤ (441921777077 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 11443496677627 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 373 / 2560) (mid := 11443496677627 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_747_5120 :
    (345681343 / 781250000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (747 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (747 / 5120 : ℚ)) ≤ (442472119041 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 22917672971011 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 747 / 5120) (mid := 22917672971011 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_187_1280 :
    (88604458883 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 1280 : ℚ)) ≤ (27688893401 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 22948352586769 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 1280) (mid := 22948352586769 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_749_5120 :
    (221786151497 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (749 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (749 / 5120 : ℚ)) ≤ (88714460599 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 22979032202527 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 749 / 5120) (mid := 22979032202527 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_75_512 :
    (44412214457 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (75 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (75 / 512 : ℚ)) ≤ (444122144571 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 4601942363657 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 75 / 512) (mid := 4601942363657 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_47_320 :
    (89044265177 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 320 : ℚ)) ≤ (222610662943 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 115355355249 / 500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 320) (mid := 115355355249 / 500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_301_2048 :
    (445496016513 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (301 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (301 / 2048 : ℚ)) ≤ (222748008257 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 23086410857679 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 301 / 2048) (mid := 23086410857679 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_189_1280 :
    (3579341403 / 8000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 1280 : ℚ)) ≤ (27963604711 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 23193789512831 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 1280) (mid := 23193789512831 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_128 :
    (224805664827 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 128 : ℚ)) ≤ (89922265931 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 11658253987931 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 128) (mid := 11658253987931 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_307_2048 :
    (453717121 / 1000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (307 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (307 / 2048 : ℚ)) ≤ (453717121001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 4709321018809 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 307 / 2048) (mid := 4709321018809 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_20 :
    (453990499739 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 20 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 20 : ℚ)) ≤ (22699524987 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 23561944901923 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 20) (mid := 23561944901923 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_77_512 :
    (227541793563 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 512 : ℚ)) ≤ (455083587127 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 23623304133439 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 512) (mid := 23623304133439 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_771_5120 :
    (455629873917 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (771 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (771 / 5120 : ℚ)) ≤ (227814936959 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 23653983749197 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 771 / 5120) (mid := 23653983749197 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
