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
theorem sinCenters_12 :
    (401029897183 / 1000000000000 ≤
        2 * sinPoly (10316020798531 / 50000000000000) *
          cosPoly (10316020798531 / 50000000000000) ∧
      2 * sinPoly (10316020798531 / 50000000000000) *
          cosPoly (10316020798531 / 50000000000000) ≤
        12532184287 / 31250000000) ∧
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
    (82392338609 / 200000000000 ≤
        2 * sinPoly (21230294104337 / 100000000000000) *
          cosPoly (21230294104337 / 100000000000000) ∧
      2 * sinPoly (21230294104337 / 100000000000000) *
          cosPoly (21230294104337 / 100000000000000) ≤
        205980846523 / 500000000000) ∧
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
    (416429560097 / 1000000000000 ≤
        2 * sinPoly (21475731030399 / 100000000000000) *
          cosPoly (21475731030399 / 100000000000000) ∧
      2 * sinPoly (21475731030399 / 100000000000000) *
          cosPoly (21475731030399 / 100000000000000) ≤
        208214780049 / 500000000000) ∧
    (419216888363 / 1000000000000 ≤
        2 * sinPoly (5407282277297 / 25000000000000) *
          cosPoly (5407282277297 / 25000000000000) ∧
      2 * sinPoly (5407282277297 / 25000000000000) *
          cosPoly (5407282277297 / 25000000000000) ≤
        104804222091 / 250000000000) ∧
    (210443696501 / 500000000000 ≤
        2 * sinPoly (21721167956461 / 100000000000000) *
          cosPoly (21721167956461 / 100000000000000) ∧
      2 * sinPoly (21721167956461 / 100000000000000) *
          cosPoly (21721167956461 / 100000000000000) ≤
        420887393003 / 1000000000000) ∧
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
    (17268426321 / 40000000000 ≤
        2 * sinPoly (2789927557967 / 12500000000000) *
          cosPoly (2789927557967 / 12500000000000) ∧
      2 * sinPoly (2789927557967 / 12500000000000) *
          cosPoly (2789927557967 / 12500000000000) ≤
        215855329013 / 500000000000) ∧
    (433093818853 / 1000000000000 ≤
        2 * sinPoly (2239611950313 / 10000000000000) *
          cosPoly (2239611950313 / 10000000000000) ∧
      2 * sinPoly (2239611950313 / 10000000000000) *
          cosPoly (2239611950313 / 10000000000000) ≤
        216546909427 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_269_2048 :
    (401029897183 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 2048 : ℚ)) ≤ (12532184287 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 10316020798531 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 2048) (mid := 10316020798531 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_17_128 :
    (101310328501 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 128 : ℚ)) ≤ (81048262801 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 4172427743049 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 128) (mid := 4172427743049 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_171_1280 :
    (203741949751 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 1280 : ℚ)) ≤ (407483899503 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 5246214294569 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 1280) (mid := 5246214294569 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_275_2048 :
    (102361037173 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (275 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (275 / 2048 : ℚ)) ≤ (409444148693 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 5273058958357 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 275 / 2048) (mid := 5273058958357 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_43_320 :
    (409724030347 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 320 : ℚ)) ≤ (102431007587 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 10553787820653 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 320) (mid := 10553787820653 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_69_512 :
    (410843171057 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 512 : ℚ)) ≤ (205421585529 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 10584467436411 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 512) (mid := 10584467436411 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_173_1280 :
    (82392338609 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 1280 : ℚ)) ≤ (205980846523 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 21230294104337 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 1280) (mid := 21230294104337 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_139_1024 :
    (206819156119 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (139 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (139 / 1024 : ℚ)) ≤ (413638312239 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2132233295161 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 139 / 1024) (mid := 2132233295161 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_87_640 :
    (414196874117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 640 : ℚ)) ≤ (207098437059 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2669126570921 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 640) (mid := 2669126570921 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_35_256 :
    (416429560097 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 256 : ℚ)) ≤ (208214780049 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 21475731030399 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 256) (mid := 21475731030399 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_141_1024 :
    (419216888363 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (141 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (141 / 1024 : ℚ)) ≤ (104804222091 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 5407282277297 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 141 / 1024) (mid := 5407282277297 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_177_1280 :
    (210443696501 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (177 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (177 / 1280 : ℚ)) ≤ (420887393003 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 21721167956461 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 177 / 1280) (mid := 21721167956461 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_71_512 :
    (422000270799 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (71 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (71 / 512 : ℚ)) ≤ (1055000677 / 2500000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2722815898497 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 71 / 512) (mid := 2722815898497 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_285_2048 :
    (423390474143 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (285 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (285 / 2048 : ℚ)) ≤ (13230952317 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2185922622737 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 285 / 2048) (mid := 2185922622737 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_291_2048 :
    (17268426321 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 2048 : ℚ)) ≤ (215855329013 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2789927557967 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 2048) (mid := 2789927557967 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_73_512 :
    (433093818853 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 512 : ℚ)) ≤ (216546909427 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2239611950313 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 512) (mid := 2239611950313 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_13 :
    (434199613911 / 1000000000000 ≤
        2 * sinPoly (11228739367323 / 50000000000000) *
          cosPoly (11228739367323 / 50000000000000) ∧
      2 * sinPoly (11228739367323 / 50000000000000) *
          cosPoly (11228739367323 / 50000000000000) ≤
        54274951739 / 125000000000) ∧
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
        438616238539 / 1000000000000) ∧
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
    (88604458883 / 200000000000 ≤
        2 * sinPoly (22948352586769 / 100000000000000) *
          cosPoly (22948352586769 / 100000000000000) ∧
      2 * sinPoly (22948352586769 / 100000000000000) *
          cosPoly (22948352586769 / 100000000000000) ≤
        27688893401 / 62500000000) ∧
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
    (91235197833 / 200000000000 ≤
        2 * sinPoly (11842331682477 / 50000000000000) *
          cosPoly (11842331682477 / 50000000000000) ∧
      2 * sinPoly (11842331682477 / 50000000000000) *
          cosPoly (11842331682477 / 50000000000000) ≤
        228087994583 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_183_1280 :
    (434199613911 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (183 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (183 / 1280 : ℚ)) ≤ (54274951739 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 11228739367323 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 183 / 1280) (mid := 11228739367323 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_147_1024 :
    (217928539961 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 1024 : ℚ)) ≤ (435857079923 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 22549517581919 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 1024) (mid := 22549517581919 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_23_160 :
    (436409240673 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 160 : ℚ)) ≤ (218204620337 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 22580197197677 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 160) (mid := 22580197197677 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_37_256 :
    (219308119269 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 256 : ℚ)) ≤ (438616238539 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 22702915660707 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 256) (mid := 22702915660707 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_93_640 :
    (110205148553 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 640 : ℚ)) ≤ (440820594213 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 11412817061869 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 640) (mid := 11412817061869 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_149_1024 :
    (441371268731 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 1024 : ℚ)) ≤ (110342817183 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 2857039217437 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 1024) (mid := 2857039217437 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_187_1280 :
    (88604458883 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 1280 : ℚ)) ≤ (27688893401 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 22948352586769 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 1280) (mid := 22948352586769 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_75_512 :
    (44412214457 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (75 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (75 / 512 : ℚ)) ≤ (444122144571 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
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
  have h := sinCenters_13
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
  have h := sinCenters_13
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
  have h := sinCenters_13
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
  have h := sinCenters_13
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
  have h := sinCenters_13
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
  have h := sinCenters_13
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
  have h := sinCenters_13
  refine sin_interval (mid := 23623304133439 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 512) (mid := 23623304133439 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_193_1280 :
    (91235197833 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (193 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (193 / 1280 : ℚ)) ≤ (228087994583 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 11842331682477 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 193 / 1280) (mid := 11842331682477 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_14 :
    (228906651799 / 500000000000 ≤
        2 * sinPoly (23776702212227 / 100000000000000) *
          cosPoly (23776702212227 / 100000000000000) ∧
      2 * sinPoly (23776702212227 / 100000000000000) *
          cosPoly (23776702212227 / 100000000000000) ≤
        457813303599 / 1000000000000) ∧
    (458358730621 / 1000000000000 ≤
        2 * sinPoly (4761476365597 / 20000000000000) *
          cosPoly (4761476365597 / 20000000000000) ∧
      2 * sinPoly (4761476365597 / 20000000000000) *
          cosPoly (4761476365597 / 20000000000000) ≤
        229179365311 / 500000000000) ∧
    (463259783551 / 1000000000000 ≤
        2 * sinPoly (4816699673961 / 20000000000000) *
          cosPoly (4816699673961 / 20000000000000) ∧
      2 * sinPoly (4816699673961 / 20000000000000) *
          cosPoly (4816699673961 / 20000000000000) ≤
        3619217059 / 7812500000) ∧
    (116222583941 / 250000000000 ≤
        2 * sinPoly (12087768608539 / 50000000000000) *
          cosPoly (12087768608539 / 50000000000000) ∧
      2 * sinPoly (12087768608539 / 50000000000000) *
          cosPoly (12087768608539 / 50000000000000) ≤
        92978067153 / 200000000000) ∧
    (465976495767 / 1000000000000 ≤
        2 * sinPoly (24236896448593 / 100000000000000) *
          cosPoly (24236896448593 / 100000000000000) ∧
      2 * sinPoly (24236896448593 / 100000000000000) *
          cosPoly (24236896448593 / 100000000000000) ≤
        58247061971 / 125000000000) ∧
    (467333208741 / 1000000000000 ≤
        2 * sinPoly (24313595487987 / 100000000000000) *
          cosPoly (24313595487987 / 100000000000000) ∧
      2 * sinPoly (24313595487987 / 100000000000000) *
          cosPoly (24313595487987 / 100000000000000) ≤
        233666604371 / 500000000000) ∧
    (23396490713 / 50000000000 ≤
        2 * sinPoly (24347343065321 / 100000000000000) *
          cosPoly (24347343065321 / 100000000000000) ∧
      2 * sinPoly (24347343065321 / 100000000000000) *
          cosPoly (24347343065321 / 100000000000000) ≤
        467929814261 / 1000000000000) ∧
    (18855869473 / 40000000000 ≤
        2 * sinPoly (2454369260617 / 10000000000000) *
          cosPoly (2454369260617 / 10000000000000) ∧
      2 * sinPoly (2454369260617 / 10000000000000) *
          cosPoly (2454369260617 / 10000000000000) ≤
        235698368413 / 500000000000) ∧
    (475450281747 / 1000000000000 ≤
        2 * sinPoly (24773789724353 / 100000000000000) *
          cosPoly (24773789724353 / 100000000000000) ∧
      2 * sinPoly (24773789724353 / 100000000000000) *
          cosPoly (24773789724353 / 100000000000000) ≤
        118862570437 / 250000000000) ∧
    (476799230063 / 1000000000000 ≤
        2 * sinPoly (24850488763747 / 100000000000000) *
          cosPoly (24850488763747 / 100000000000000) ∧
      2 * sinPoly (24850488763747 / 100000000000000) *
          cosPoly (24850488763747 / 100000000000000) ≤
        29799951879 / 62500000000) ∧
    (477877581061 / 1000000000000 ≤
        2 * sinPoly (24911847995263 / 100000000000000) *
          cosPoly (24911847995263 / 100000000000000) ∧
      2 * sinPoly (24911847995263 / 100000000000000) *
          cosPoly (24911847995263 / 100000000000000) ≤
        238938790531 / 500000000000) ∧
    (23974687883 / 50000000000 ≤
        2 * sinPoly (3125485855317 / 12500000000000) *
          cosPoly (3125485855317 / 12500000000000) ∧
      2 * sinPoly (3125485855317 / 12500000000000) *
          cosPoly (3125485855317 / 12500000000000) ≤
        479493757661 / 1000000000000) ∧
    (48433251711 / 100000000000 ≤
        2 * sinPoly (5056000676871 / 20000000000000) *
          cosPoly (5056000676871 / 20000000000000) ∧
      2 * sinPoly (5056000676871 / 20000000000000) *
          cosPoly (5056000676871 / 20000000000000) ≤
        484332517111 / 1000000000000) ∧
    (3788041 / 7812500 ≤
        2 * sinPoly (25310683000113 / 100000000000000) *
          cosPoly (25310683000113 / 100000000000000) ∧
      2 * sinPoly (25310683000113 / 100000000000000) *
          cosPoly (25310683000113 / 100000000000000) ≤
        484869248001 / 1000000000000) ∧
    (243239172279 / 500000000000 ≤
        2 * sinPoly (12701360923693 / 50000000000000) *
          cosPoly (12701360923693 / 50000000000000) ∧
      2 * sinPoly (12701360923693 / 50000000000000) *
          cosPoly (12701360923693 / 50000000000000) ≤
        486478344559 / 1000000000000) ∧
    (121887540037 / 250000000000 ≤
        2 * sinPoly (12732040539451 / 50000000000000) *
          cosPoly (12732040539451 / 50000000000000) ∧
      2 * sinPoly (12732040539451 / 50000000000000) *
          cosPoly (12732040539451 / 50000000000000) ≤
        487550160149 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_155_1024 :
    (228906651799 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (155 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (155 / 1024 : ℚ)) ≤ (457813303599 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 23776702212227 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 155 / 1024) (mid := 23776702212227 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_97_640 :
    (458358730621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 640 : ℚ)) ≤ (229179365311 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 4761476365597 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 640) (mid := 4761476365597 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_157_1024 :
    (463259783551 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 1024 : ℚ)) ≤ (3619217059 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 4816699673961 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 1024) (mid := 4816699673961 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_197_1280 :
    (116222583941 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (197 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (197 / 1280 : ℚ)) ≤ (92978067153 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 12087768608539 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 197 / 1280) (mid := 12087768608539 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_79_512 :
    (465976495767 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (79 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (79 / 512 : ℚ)) ≤ (58247061971 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 24236896448593 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 79 / 512) (mid := 24236896448593 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_317_2048 :
    (467333208741 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (317 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (317 / 2048 : ℚ)) ≤ (233666604371 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 24313595487987 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 317 / 2048) (mid := 24313595487987 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_31_200 :
    (23396490713 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (31 / 200 : ℚ)) ∧
      Real.sin (Real.pi * (31 / 200 : ℚ)) ≤ (467929814261 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 24347343065321 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 31 / 200) (mid := 24347343065321 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_5_32 :
    (18855869473 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 32 : ℚ)) ≤ (235698368413 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 2454369260617 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 32) (mid := 2454369260617 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_323_2048 :
    (475450281747 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (323 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (323 / 2048 : ℚ)) ≤ (118862570437 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 24773789724353 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 323 / 2048) (mid := 24773789724353 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_81_512 :
    (476799230063 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (81 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (81 / 512 : ℚ)) ≤ (29799951879 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 24850488763747 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 81 / 512) (mid := 24850488763747 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_203_1280 :
    (477877581061 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (203 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (203 / 1280 : ℚ)) ≤ (238938790531 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 24911847995263 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 203 / 1280) (mid := 24911847995263 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_163_1024 :
    (23974687883 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 1024 : ℚ)) ≤ (479493757661 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 3125485855317 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 1024) (mid := 3125485855317 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_103_640 :
    (48433251711 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 640 : ℚ)) ≤ (484332517111 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 5056000676871 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 640) (mid := 5056000676871 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_165_1024 :
    (3788041 / 7812500 : ℚ) - angleErr ≤ Real.sin (Real.pi * (165 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (165 / 1024 : ℚ)) ≤ (484869248001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 25310683000113 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 165 / 1024) (mid := 25310683000113 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_207_1280 :
    (243239172279 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (207 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (207 / 1280 : ℚ)) ≤ (486478344559 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 12701360923693 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 207 / 1280) (mid := 12701360923693 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_83_512 :
    (121887540037 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 512 : ℚ)) ≤ (487550160149 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 12732040539451 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 512) (mid := 12732040539451 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_15 :
    (488888896919 / 1000000000000 ≤
        2 * sinPoly (3192597514787 / 12500000000000) *
          cosPoly (3192597514787 / 12500000000000) ∧
      2 * sinPoly (3192597514787 / 12500000000000) *
          cosPoly (3192597514787 / 12500000000000) ≤
        12222222423 / 25000000000) ∧
    (492898192229 / 1000000000000 ≤
        2 * sinPoly (25770877236479 / 100000000000000) *
          cosPoly (25770877236479 / 100000000000000) ∧
      2 * sinPoly (25770877236479 / 100000000000000) *
          cosPoly (25770877236479 / 100000000000000) ≤
        49289819223 / 100000000000) ∧
    (495032220259 / 1000000000000 ≤
        2 * sinPoly (2589359569951 / 10000000000000) *
          cosPoly (2589359569951 / 10000000000000) ∧
      2 * sinPoly (2589359569951 / 10000000000000) *
          cosPoly (2589359569951 / 10000000000000) ≤
        24751611013 / 50000000000) ∧
    (248448524511 / 500000000000 ≤
        2 * sinPoly (13000487177331 / 50000000000000) *
          cosPoly (13000487177331 / 50000000000000) ∧
      2 * sinPoly (13000487177331 / 50000000000000) *
          cosPoly (13000487177331 / 50000000000000) ≤
        496897049023 / 1000000000000) ∧
    (124290816563 / 250000000000 ≤
        2 * sinPoly (1300815708127 / 5000000000000) *
          cosPoly (1300815708127 / 5000000000000) ∧
      2 * sinPoly (1300815708127 / 5000000000000) *
          cosPoly (1300815708127 / 5000000000000) ≤
        497163266253 / 1000000000000) ∧
    (124556916743 / 250000000000 ≤
        2 * sinPoly (3259709174257 / 12500000000000) *
          cosPoly (3259709174257 / 12500000000000) ∧
      2 * sinPoly (3259709174257 / 12500000000000) *
          cosPoly (3259709174257 / 12500000000000) ≤
        498227666973 / 1000000000000) ∧
    (499291317371 / 1000000000000 ≤
        2 * sinPoly (26139032625571 / 100000000000000) *
          cosPoly (26139032625571 / 100000000000000) ∧
      2 * sinPoly (26139032625571 / 100000000000000) *
          cosPoly (26139032625571 / 100000000000000) ≤
        124822829343 / 250000000000) ∧
    (500885382611 / 1000000000000 ≤
        2 * sinPoly (6557767868211 / 25000000000000) *
          cosPoly (6557767868211 / 25000000000000) ∧
      2 * sinPoly (6557767868211 / 25000000000000) *
          cosPoly (6557767868211 / 25000000000000) ≤
        125221345653 / 250000000000) ∧
    (100283272159 / 200000000000 ≤
        2 * sinPoly (13130875544301 / 50000000000000) *
          cosPoly (13130875544301 / 50000000000000) ∧
      2 * sinPoly (13130875544301 / 50000000000000) *
          cosPoly (13130875544301 / 50000000000000) ≤
        125354090199 / 250000000000) ∧
    (20141535349 / 40000000000 ≤
        2 * sinPoly (26384469551633 / 100000000000000) *
          cosPoly (26384469551633 / 100000000000000) ∧
      2 * sinPoly (26384469551633 / 100000000000000) *
          cosPoly (26384469551633 / 100000000000000) ≤
        251769191863 / 500000000000) ∧
    (505657373377 / 1000000000000 ≤
        2 * sinPoly (3313398501833 / 12500000000000) *
          cosPoly (3313398501833 / 12500000000000) ∧
      2 * sinPoly (3313398501833 / 12500000000000) *
          cosPoly (3313398501833 / 12500000000000) ≤
        252828686689 / 500000000000) ∧
    (101237329069 / 200000000000 ≤
        2 * sinPoly (13268933815211 / 50000000000000) *
          cosPoly (13268933815211 / 50000000000000) ∧
      2 * sinPoly (13268933815211 / 50000000000000) *
          cosPoly (13268933815211 / 50000000000000) ≤
        253093322673 / 500000000000) ∧
    (507773316987 / 1000000000000 ≤
        2 * sinPoly (5325981295539 / 20000000000000) *
          cosPoly (5325981295539 / 20000000000000) ∧
      2 * sinPoly (5325981295539 / 20000000000000) *
          cosPoly (5325981295539 / 20000000000000) ≤
        126943329247 / 250000000000) ∧
    (508830142543 / 1000000000000 ≤
        2 * sinPoly (2669126570921 / 10000000000000) *
          cosPoly (2669126570921 / 10000000000000) ∧
      2 * sinPoly (2669126570921 / 10000000000000) *
          cosPoly (2669126570921 / 10000000000000) ≤
        31801883909 / 62500000000) ∧
    (255075048353 / 500000000000 ≤
        2 * sinPoly (6691991187151 / 25000000000000) *
          cosPoly (6691991187151 / 25000000000000) ∧
      2 * sinPoly (6691991187151 / 25000000000000) *
          cosPoly (6691991187151 / 25000000000000) ≤
        510150096707 / 1000000000000) ∧
    (103608900819 / 200000000000 ≤
        2 * sinPoly (2722815898497 / 10000000000000) *
          cosPoly (2722815898497 / 10000000000000) ∧
      2 * sinPoly (2722815898497 / 10000000000000) *
          cosPoly (2722815898497 / 10000000000000) ≤
        16188890753 / 31250000000) :=
  by
  decide +kernel

theorem sinIv_333_2048 :
    (488888896919 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (333 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (333 / 2048 : ℚ)) ≤ (12222222423 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 3192597514787 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 333 / 2048) (mid := 3192597514787 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_21_128 :
    (492898192229 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 128 : ℚ)) ≤ (49289819223 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 25770877236479 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 128) (mid := 25770877236479 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_211_1280 :
    (495032220259 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 1280 : ℚ)) ≤ (24751611013 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 2589359569951 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 1280) (mid := 2589359569951 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_339_2048 :
    (248448524511 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (339 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (339 / 2048 : ℚ)) ≤ (496897049023 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 13000487177331 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 339 / 2048) (mid := 13000487177331 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_53_320 :
    (124290816563 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 320 : ℚ)) ≤ (497163266253 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 1300815708127 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 320) (mid := 1300815708127 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_85_512 :
    (124556916743 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (85 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (85 / 512 : ℚ)) ≤ (498227666973 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 3259709174257 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 85 / 512) (mid := 3259709174257 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_213_1280 :
    (499291317371 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 1280 : ℚ)) ≤ (124822829343 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 26139032625571 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 1280) (mid := 26139032625571 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_171_1024 :
    (500885382611 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 1024 : ℚ)) ≤ (125221345653 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 6557767868211 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 1024) (mid := 6557767868211 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_107_640 :
    (100283272159 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 640 : ℚ)) ≤ (125354090199 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 13130875544301 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 640) (mid := 13130875544301 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_256 :
    (20141535349 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 256 : ℚ)) ≤ (251769191863 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 26384469551633 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 256) (mid := 26384469551633 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_160 :
    (505657373377 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 160 : ℚ)) ≤ (252828686689 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 3313398501833 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 160) (mid := 3313398501833 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_173_1024 :
    (101237329069 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 1024 : ℚ)) ≤ (253093322673 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 13268933815211 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 1024) (mid := 13268933815211 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_217_1280 :
    (507773316987 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (217 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (217 / 1280 : ℚ)) ≤ (126943329247 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 5325981295539 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 217 / 1280) (mid := 5325981295539 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_87_512 :
    (508830142543 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 512 : ℚ)) ≤ (31801883909 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 2669126570921 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 512) (mid := 2669126570921 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_349_2048 :
    (255075048353 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (349 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (349 / 2048 : ℚ)) ≤ (510150096707 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 6691991187151 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 349 / 2048) (mid := 6691991187151 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_355_2048 :
    (103608900819 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (355 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (355 / 2048 : ℚ)) ≤ (16188890753 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 2722815898497 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 355 / 2048) (mid := 2722815898497 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
