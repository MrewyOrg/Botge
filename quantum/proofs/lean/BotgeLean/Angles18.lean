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
theorem sinCenters_72 :
    (98690854829 / 100000000000 ≤
        2 * sinPoly (70440397779709 / 100000000000000) *
          cosPoly (70440397779709 / 100000000000000) ∧
      2 * sinPoly (70440397779709 / 100000000000000) *
          cosPoly (70440397779709 / 100000000000000) ≤
        986908548291 / 1000000000000) ∧
    (197421145301 / 200000000000 ≤
        2 * sinPoly (8812719626403 / 12500000000000) *
          cosPoly (8812719626403 / 12500000000000) ∧
      2 * sinPoly (8812719626403 / 12500000000000) *
          cosPoly (8812719626403 / 12500000000000) ≤
        493552863253 / 500000000000) ∧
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
    (987879570797 / 1000000000000 ≤
        2 * sinPoly (35373596968643 / 50000000000000) *
          cosPoly (35373596968643 / 50000000000000) ∧
      2 * sinPoly (35373596968643 / 50000000000000) *
          cosPoly (35373596968643 / 50000000000000) ≤
        493939785399 / 500000000000) ∧
    (493987314009 / 500000000000 ≤
        2 * sinPoly (70777873553043 / 100000000000000) *
          cosPoly (70777873553043 / 100000000000000) ∧
      2 * sinPoly (70777873553043 / 100000000000000) *
          cosPoly (70777873553043 / 100000000000000) ≤
        987974628019 / 1000000000000) ∧
    (988069313271 / 1000000000000 ≤
        2 * sinPoly (70808553168801 / 100000000000000) *
          cosPoly (70808553168801 / 100000000000000) ∧
      2 * sinPoly (70808553168801 / 100000000000000) *
          cosPoly (70808553168801 / 100000000000000) ≤
        123508664159 / 125000000000) ∧
    (24704090663 / 25000000000 ≤
        2 * sinPoly (70839232784559 / 100000000000000) *
          cosPoly (70839232784559 / 100000000000000) ∧
      2 * sinPoly (70839232784559 / 100000000000000) *
          cosPoly (70839232784559 / 100000000000000) ≤
        988163626521 / 1000000000000) ∧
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
    (247294127491 / 250000000000 ≤
        2 * sinPoly (35588354278947 / 50000000000000) *
          cosPoly (35588354278947 / 50000000000000) ∧
      2 * sinPoly (35588354278947 / 50000000000000) *
          cosPoly (35588354278947 / 50000000000000) ≤
        197835301993 / 200000000000) ∧
    (494920639229 / 500000000000 ≤
        2 * sinPoly (71406805676077 / 100000000000000) *
          cosPoly (71406805676077 / 100000000000000) ∧
      2 * sinPoly (71406805676077 / 100000000000000) *
          cosPoly (71406805676077 / 100000000000000) ≤
        989841278459 / 1000000000000) ∧
    (989884851171 / 1000000000000 ≤
        2 * sinPoly (14284429096791 / 20000000000000) *
          cosPoly (14284429096791 / 20000000000000) ∧
      2 * sinPoly (14284429096791 / 20000000000000) *
          cosPoly (14284429096791 / 20000000000000) ≤
        247471212793 / 250000000000) ∧
    (495029105131 / 500000000000 ≤
        2 * sinPoly (71483504715471 / 100000000000000) *
          cosPoly (71483504715471 / 100000000000000) ∧
      2 * sinPoly (71483504715471 / 100000000000000) *
          cosPoly (71483504715471 / 100000000000000) ≤
        990058210263 / 1000000000000) ∧
    (198028866139 / 200000000000 ≤
        2 * sinPoly (71514184331229 / 100000000000000) *
          cosPoly (71514184331229 / 100000000000000) ∧
      2 * sinPoly (71514184331229 / 100000000000000) *
          cosPoly (71514184331229 / 100000000000000) ≤
        123768041337 / 125000000000) ∧
    (990230078343 / 1000000000000 ≤
        2 * sinPoly (35772431973493 / 50000000000000) *
          cosPoly (35772431973493 / 50000000000000) ∧
      2 * sinPoly (35772431973493 / 50000000000000) *
          cosPoly (35772431973493 / 50000000000000) ≤
        123778759793 / 125000000000) :=
  by
  decide +kernel

theorem sinIv_287_640 :
    (98690854829 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (287 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (287 / 640 : ℚ)) ≤ (986908548291 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 70440397779709 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 287 / 640) (mid := 70440397779709 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1149_2560 :
    (197421145301 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1149 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1149 / 2560 : ℚ)) ≤ (493552863253 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 8812719626403 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1149 / 2560) (mid := 8812719626403 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_115_256 :
    (987301418157 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (115 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (115 / 256 : ℚ)) ≤ (493650709079 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 70563116242739 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 115 / 256) (mid := 70563116242739 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_461_1024 :
    (246946035411 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (461 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (461 / 1024 : ℚ)) ≤ (197556828329 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 8839564290191 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 461 / 1024) (mid := 8839564290191 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1153_2560 :
    (987879570797 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1153 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1153 / 2560 : ℚ)) ≤ (493939785399 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 35373596968643 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1153 / 2560) (mid := 35373596968643 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_2307_5120 :
    (493987314009 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2307 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2307 / 5120 : ℚ)) ≤ (987974628019 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 70777873553043 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2307 / 5120) (mid := 70777873553043 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_577_1280 :
    (988069313271 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (577 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (577 / 1280 : ℚ)) ≤ (123508664159 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 70808553168801 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 577 / 1280) (mid := 70808553168801 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_2309_5120 :
    (24704090663 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2309 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2309 / 5120 : ℚ)) ≤ (988163626521 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 70839232784559 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2309 / 5120) (mid := 70839232784559 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_231_512 :
    (98825756773 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (231 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (231 / 512 : ℚ)) ≤ (988257567731 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 70869912400317 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 231 / 512) (mid := 70869912400317 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_925_2048 :
    (247122698213 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (925 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (925 / 2048 : ℚ)) ≤ (988490792853 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 70946611439711 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 925 / 2048) (mid := 70946611439711 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_29_64 :
    (247294127491 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 64 : ℚ)) ≤ (197835301993 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 35588354278947 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 64) (mid := 35588354278947 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_931_2048 :
    (494920639229 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (931 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (931 / 2048 : ℚ)) ≤ (989841278459 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 71406805676077 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 931 / 2048) (mid := 71406805676077 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_291_640 :
    (989884851171 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 640 : ℚ)) ≤ (247471212793 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 14284429096791 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 640) (mid := 14284429096791 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_233_512 :
    (495029105131 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (233 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (233 / 512 : ℚ)) ≤ (990058210263 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 71483504715471 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 233 / 512) (mid := 71483504715471 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2331_5120 :
    (198028866139 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2331 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2331 / 5120 : ℚ)) ≤ (123768041337 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 71514184331229 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2331 / 5120) (mid := 71514184331229 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_583_1280 :
    (990230078343 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (583 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (583 / 1280 : ℚ)) ≤ (123778759793 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_72
  refine sin_interval (mid := 35772431973493 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 583 / 1280) (mid := 35772431973493 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_73 :
    (495157726587 / 500000000000 ≤
        2 * sinPoly (8946942945343 / 12500000000000) *
          cosPoly (8946942945343 / 12500000000000) ∧
      2 * sinPoly (8946942945343 / 12500000000000) *
          cosPoly (8946942945343 / 12500000000000) ≤
        39612618127 / 40000000000) ∧
    (247600113789 / 250000000000 ≤
        2 * sinPoly (35803111589251 / 50000000000000) *
          cosPoly (35803111589251 / 50000000000000) ∧
      2 * sinPoly (35803111589251 / 50000000000000) *
          cosPoly (35803111589251 / 50000000000000) ≤
        990400455157 / 1000000000000) ∧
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
    (495533522311 / 500000000000 ≤
        2 * sinPoly (71851660104563 / 100000000000000) *
          cosPoly (71851660104563 / 100000000000000) ∧
      2 * sinPoly (71851660104563 / 100000000000000) *
          cosPoly (71851660104563 / 100000000000000) ≤
        991067044623 / 1000000000000) ∧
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
    (991391385179 / 1000000000000 ≤
        2 * sinPoly (35987189283797 / 50000000000000) *
          cosPoly (35987189283797 / 50000000000000) ∧
      2 * sinPoly (35987189283797 / 50000000000000) *
          cosPoly (35987189283797 / 50000000000000) ≤
        49569569259 / 50000000000) ∧
    (495735768629 / 500000000000 ≤
        2 * sinPoly (9000632272919 / 12500000000000) *
          cosPoly (9000632272919 / 12500000000000) ∧
      2 * sinPoly (9000632272919 / 12500000000000) *
          cosPoly (9000632272919 / 12500000000000) ≤
        991471537259 / 1000000000000) ∧
    (991551316053 / 1000000000000 ≤
        2 * sinPoly (7203573779911 / 10000000000000) *
          cosPoly (7203573779911 / 10000000000000) ∧
      2 * sinPoly (7203573779911 / 10000000000000) *
          cosPoly (7203573779911 / 10000000000000) ≤
        495775658027 / 500000000000) ∧
    (991630721533 / 1000000000000 ≤
        2 * sinPoly (72066417414867 / 100000000000000) *
          cosPoly (72066417414867 / 100000000000000) ∧
      2 * sinPoly (72066417414867 / 100000000000000) *
          cosPoly (72066417414867 / 100000000000000) ≤
        495815360767 / 500000000000) ∧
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
        992176104591 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_2333_5120 :
    (495157726587 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2333 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2333 / 5120 : ℚ)) ≤ (39612618127 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 8946942945343 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2333 / 5120) (mid := 8946942945343 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1167_2560 :
    (247600113789 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1167 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1167 / 2560 : ℚ)) ≤ (990400455157 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 35803111589251 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1167 / 2560) (mid := 35803111589251 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_467_1024 :
    (30952658883 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (467 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (467 / 1024 : ℚ)) ≤ (990485084257 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 71636902794259 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 467 / 1024) (mid := 71636902794259 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_73_160 :
    (990569340443 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 160 : ℚ)) ≤ (247642335111 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 71667582410017 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 160) (mid := 71667582410017 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_117_256 :
    (990902635427 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 256 : ℚ)) ≤ (247725658857 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 8973787609131 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 256) (mid := 8973787609131 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1171_2560 :
    (495533522311 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1171 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1171 / 2560 : ℚ)) ≤ (991067044623 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 71851660104563 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1171 / 2560) (mid := 71851660104563 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_293_640 :
    (123903745161 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (293 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (293 / 640 : ℚ)) ≤ (991229961289 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 71913019336079 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 293 / 640) (mid := 71913019336079 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_469_1024 :
    (495655429923 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (469 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (469 / 1024 : ℚ)) ≤ (991310859847 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 71943698951837 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 469 / 1024) (mid := 71943698951837 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1173_2560 :
    (991391385179 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1173 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1173 / 2560 : ℚ)) ≤ (49569569259 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 35987189283797 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1173 / 2560) (mid := 35987189283797 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2347_5120 :
    (495735768629 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2347 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2347 / 5120 : ℚ)) ≤ (991471537259 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 9000632272919 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2347 / 5120) (mid := 9000632272919 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_587_1280 :
    (991551316053 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (587 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (587 / 1280 : ℚ)) ≤ (495775658027 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 7203573779911 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 587 / 1280) (mid := 7203573779911 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2349_5120 :
    (991630721533 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2349 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2349 / 5120 : ℚ)) ≤ (495815360767 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 72066417414867 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2349 / 5120) (mid := 72066417414867 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_235_512 :
    (991709753669 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (235 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (235 / 512 : ℚ)) ≤ (99170975367 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 115355355249 / 160000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 235 / 512) (mid := 115355355249 / 160000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_147_320 :
    (991866697787 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 320 : ℚ)) ≤ (247966674447 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 72158456262141 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 320) (mid := 72158456262141 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_941_2048 :
    (99190570043 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (941 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (941 / 2048 : ℚ)) ≤ (991905700431 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 72173796070019 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 941 / 2048) (mid := 72173796070019 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_589_1280 :
    (99217610459 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (589 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (589 / 1280 : ℚ)) ≤ (992176104591 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_73
  refine sin_interval (mid := 72281174725171 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 589 / 1280) (mid := 72281174725171 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_74 :
    (496239767299 / 500000000000 ≤
        2 * sinPoly (36201946594101 / 50000000000000) *
          cosPoly (36201946594101 / 50000000000000) ∧
      2 * sinPoly (36201946594101 / 50000000000000) *
          cosPoly (36201946594101 / 50000000000000) ≤
        992479534599 / 1000000000000) ∧
    (993032350197 / 1000000000000 ≤
        2 * sinPoly (14526798061277 / 20000000000000) *
          cosPoly (14526798061277 / 20000000000000) ∧
      2 * sinPoly (14526798061277 / 20000000000000) *
          cosPoly (14526798061277 / 20000000000000) ≤
        496516175099 / 500000000000) ∧
    (496534228477 / 500000000000 ≤
        2 * sinPoly (9081166264283 / 12500000000000) *
          cosPoly (9081166264283 / 12500000000000) ∧
      2 * sinPoly (9081166264283 / 12500000000000) *
          cosPoly (9081166264283 / 12500000000000) ≤
        198613691391 / 200000000000) ∧
    (496605974617 / 500000000000 ≤
        2 * sinPoly (72710689345779 / 100000000000000) *
          cosPoly (72710689345779 / 100000000000000) ∧
      2 * sinPoly (72710689345779 / 100000000000000) *
          cosPoly (72710689345779 / 100000000000000) ≤
        198642389847 / 200000000000) ∧
    (496641567239 / 500000000000 ≤
        2 * sinPoly (72741368961537 / 100000000000000) *
          cosPoly (72741368961537 / 100000000000000) ∧
      2 * sinPoly (72741368961537 / 100000000000000) *
          cosPoly (72741368961537 / 100000000000000) ≤
        993283134479 / 1000000000000) ∧
    (198670789151 / 200000000000 ≤
        2 * sinPoly (14554409715459 / 20000000000000) *
          cosPoly (14554409715459 / 20000000000000) ∧
      2 * sinPoly (14554409715459 / 20000000000000) *
          cosPoly (14554409715459 / 20000000000000) ≤
        248338486439 / 250000000000) ∧
    (993424383039 / 1000000000000 ≤
        2 * sinPoly (72802728193053 / 100000000000000) *
          cosPoly (72802728193053 / 100000000000000) ∧
      2 * sinPoly (72802728193053 / 100000000000000) *
          cosPoly (72802728193053 / 100000000000000) ≤
        3104451197 / 3125000000) ∧
    (496747223151 / 500000000000 ≤
        2 * sinPoly (7283340780881 / 10000000000000) *
          cosPoly (7283340780881 / 10000000000000) ∧
      2 * sinPoly (7283340780881 / 10000000000000) *
          cosPoly (7283340780881 / 10000000000000) ≤
        993494446303 / 1000000000000) ∧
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
    (496885479317 / 500000000000 ≤
        2 * sinPoly (72956126271841 / 100000000000000) *
          cosPoly (72956126271841 / 100000000000000) ∧
      2 * sinPoly (72956126271841 / 100000000000000) *
          cosPoly (72956126271841 / 100000000000000) ≤
        198754191727 / 200000000000) ∧
    (496953485001 / 500000000000 ≤
        2 * sinPoly (73017485503357 / 100000000000000) *
          cosPoly (73017485503357 / 100000000000000) ∧
      2 * sinPoly (73017485503357 / 100000000000000) *
          cosPoly (73017485503357 / 100000000000000) ≤
        993906970003 / 1000000000000) ∧
    (994174502117 / 1000000000000 ≤
        2 * sinPoly (73140203966387 / 100000000000000) *
          cosPoly (73140203966387 / 100000000000000) ∧
      2 * sinPoly (73140203966387 / 100000000000000) *
          cosPoly (73140203966387 / 100000000000000) ≤
        497087251059 / 500000000000) ∧
    (994240449453 / 1000000000000 ≤
        2 * sinPoly (14634176716429 / 20000000000000) *
          cosPoly (14634176716429 / 20000000000000) ∧
      2 * sinPoly (14634176716429 / 20000000000000) *
          cosPoly (14634176716429 / 20000000000000) ≤
        497120224727 / 500000000000) ∧
    (994306022461 / 1000000000000 ≤
        2 * sinPoly (73201563197903 / 100000000000000) *
          cosPoly (73201563197903 / 100000000000000) ∧
      2 * sinPoly (73201563197903 / 100000000000000) *
          cosPoly (73201563197903 / 100000000000000) ≤
        497153011231 / 500000000000) ∧
    (497185610559 / 500000000000 ≤
        2 * sinPoly (73232242813661 / 100000000000000) *
          cosPoly (73232242813661 / 100000000000000) ∧
      2 * sinPoly (73232242813661 / 100000000000000) *
          cosPoly (73232242813661 / 100000000000000) ≤
        994371221119 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_59_128 :
    (496239767299 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (59 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (59 / 128 : ℚ)) ≤ (992479534599 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 36201946594101 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 59 / 128) (mid := 36201946594101 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_947_2048 :
    (993032350197 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (947 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (947 / 2048 : ℚ)) ≤ (496516175099 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 14526798061277 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 947 / 2048) (mid := 14526798061277 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_37_80 :
    (496534228477 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 80 : ℚ)) ≤ (198613691391 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 9081166264283 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 80) (mid := 9081166264283 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_237_512 :
    (496605974617 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 512 : ℚ)) ≤ (198642389847 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 72710689345779 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 512) (mid := 72710689345779 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_2371_5120 :
    (496641567239 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2371 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2371 / 5120 : ℚ)) ≤ (993283134479 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 72741368961537 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2371 / 5120) (mid := 72741368961537 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_593_1280 :
    (198670789151 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (593 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (593 / 1280 : ℚ)) ≤ (248338486439 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 14554409715459 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 593 / 1280) (mid := 14554409715459 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_2373_5120 :
    (993424383039 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2373 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2373 / 5120 : ℚ)) ≤ (3104451197 / 3125000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 72802728193053 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2373 / 5120) (mid := 72802728193053 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1187_2560 :
    (496747223151 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1187 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1187 / 2560 : ℚ)) ≤ (993494446303 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 7283340780881 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1187 / 2560) (mid := 7283340780881 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_475_1024 :
    (6209775847 / 6250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (475 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (475 / 1024 : ℚ)) ≤ (993564135521 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 9108010928071 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 475 / 1024) (mid := 9108010928071 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_297_640 :
    (198726690133 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (297 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (297 / 640 : ℚ)) ≤ (496816725333 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 36447383520163 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 297 / 640) (mid := 36447383520163 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1189_2560 :
    (496885479317 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1189 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1189 / 2560 : ℚ)) ≤ (198754191727 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 72956126271841 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1189 / 2560) (mid := 72956126271841 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_119_256 :
    (496953485001 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (119 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (119 / 256 : ℚ)) ≤ (993906970003 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 73017485503357 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 119 / 256) (mid := 73017485503357 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_149_320 :
    (994174502117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 320 : ℚ)) ≤ (497087251059 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 73140203966387 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 320) (mid := 73140203966387 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_477_1024 :
    (994240449453 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (477 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (477 / 1024 : ℚ)) ≤ (497120224727 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 14634176716429 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 477 / 1024) (mid := 14634176716429 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1193_2560 :
    (994306022461 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1193 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1193 / 2560 : ℚ)) ≤ (497153011231 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 73201563197903 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1193 / 2560) (mid := 73201563197903 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2387_5120 :
    (497185610559 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2387 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2387 / 5120 : ℚ)) ≤ (994371221119 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_74
  refine sin_interval (mid := 73232242813661 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2387 / 5120) (mid := 73232242813661 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_75 :
    (994436045399 / 1000000000000 ≤
        2 * sinPoly (36631461214709 / 50000000000000) *
          cosPoly (36631461214709 / 50000000000000) ∧
      2 * sinPoly (36631461214709 / 50000000000000) *
          cosPoly (36631461214709 / 50000000000000) ≤
        4972180227 / 5000000000) ∧
    (994500495279 / 1000000000000 ≤
        2 * sinPoly (9161700255647 / 12500000000000) *
          cosPoly (9161700255647 / 12500000000000) ∧
      2 * sinPoly (9161700255647 / 12500000000000) *
          cosPoly (9161700255647 / 12500000000000) ≤
        12431256191 / 12500000000) ∧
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
    (62199045417 / 62500000000 ≤
        2 * sinPoly (73631077818511 / 100000000000000) *
          cosPoly (73631077818511 / 100000000000000) ∧
      2 * sinPoly (73631077818511 / 100000000000000) *
          cosPoly (73631077818511 / 100000000000000) ≤
        995184726673 / 1000000000000) ∧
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
    (497911810821 / 500000000000 ≤
        2 * sinPoly (36984276795923 / 50000000000000) *
          cosPoly (36984276795923 / 50000000000000) ∧
      2 * sinPoly (36984276795923 / 50000000000000) *
          cosPoly (36984276795923 / 50000000000000) ≤
        995823621643 / 1000000000000) ∧
    (497939726947 / 500000000000 ≤
        2 * sinPoly (73999233207603 / 100000000000000) *
          cosPoly (73999233207603 / 100000000000000) ∧
      2 * sinPoly (73999233207603 / 100000000000000) *
          cosPoly (73999233207603 / 100000000000000) ≤
        199175890779 / 200000000000) ∧
    (995934911201 / 1000000000000 ≤
        2 * sinPoly (74029912823361 / 100000000000000) *
          cosPoly (74029912823361 / 100000000000000) ∧
      2 * sinPoly (74029912823361 / 100000000000000) *
          cosPoly (74029912823361 / 100000000000000) ≤
        497967455601 / 500000000000) ∧
    (124498749193 / 125000000000 ≤
        2 * sinPoly (74060592439119 / 100000000000000) *
          cosPoly (74060592439119 / 100000000000000) ∧
      2 * sinPoly (74060592439119 / 100000000000000) *
          cosPoly (74060592439119 / 100000000000000) ≤
        199197998709 / 200000000000) ∧
    (996044700901 / 1000000000000 ≤
        2 * sinPoly (18522818013719 / 25000000000000) *
          cosPoly (18522818013719 / 25000000000000) ∧
      2 * sinPoly (18522818013719 / 25000000000000) *
          cosPoly (18522818013719 / 25000000000000) ≤
        498022350451 / 500000000000) ∧
    (498156306091 / 500000000000 ≤
        2 * sinPoly (14848934026733 / 20000000000000) *
          cosPoly (14848934026733 / 20000000000000) ∧
      2 * sinPoly (14848934026733 / 20000000000000) *
          cosPoly (14848934026733 / 20000000000000) ≤
        996312612183 / 1000000000000) ∧
    (249104287771 / 250000000000 ≤
        2 * sinPoly (3715301468259 / 5000000000000) *
          cosPoly (3715301468259 / 5000000000000) ∧
      2 * sinPoly (3715301468259 / 5000000000000) *
          cosPoly (3715301468259 / 5000000000000) ≤
        199283430217 / 200000000000) ∧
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
        996571145791 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_597_1280 :
    (994436045399 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (597 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (597 / 1280 : ℚ)) ≤ (4972180227 / 5000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 36631461214709 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 597 / 1280) (mid := 36631461214709 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_2389_5120 :
    (994500495279 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2389 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2389 / 5120 : ℚ)) ≤ (12431256191 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 9161700255647 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2389 / 5120) (mid := 9161700255647 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_239_512 :
    (497282285367 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (239 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (239 / 512 : ℚ)) ≤ (198912914147 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 36662140830467 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 239 / 512) (mid := 36662140830467 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_957_2048 :
    (62170195069 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (957 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (957 / 2048 : ℚ)) ≤ (198944624221 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 9175122587541 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 957 / 2048) (mid := 9175122587541 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_15_32 :
    (62199045417 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (15 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (15 / 32 : ℚ)) ≤ (995184726673 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 73631077818511 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 15 / 32) (mid := 73631077818511 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_963_2048 :
    (49781262819 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (963 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (963 / 2048 : ℚ)) ≤ (995625256381 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 36930587468347 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 963 / 2048) (mid := 36930587468347 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_241_512 :
    (995767414467 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (241 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (241 / 512 : ℚ)) ≤ (248941853617 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 9242234247011 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 241 / 512) (mid := 9242234247011 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_2411_5120 :
    (497911810821 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2411 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2411 / 5120 : ℚ)) ≤ (995823621643 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 36984276795923 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2411 / 5120) (mid := 36984276795923 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_603_1280 :
    (497939726947 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (603 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (603 / 1280 : ℚ)) ≤ (199175890779 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 73999233207603 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 603 / 1280) (mid := 73999233207603 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2413_5120 :
    (995934911201 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2413 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2413 / 5120 : ℚ)) ≤ (497967455601 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 74029912823361 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2413 / 5120) (mid := 74029912823361 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1207_2560 :
    (124498749193 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1207 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1207 / 2560 : ℚ)) ≤ (199197998709 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 74060592439119 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1207 / 2560) (mid := 74060592439119 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_483_1024 :
    (996044700901 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (483 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (483 / 1024 : ℚ)) ≤ (498022350451 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 18522818013719 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 483 / 1024) (mid := 18522818013719 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_121_256 :
    (498156306091 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (121 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (121 / 256 : ℚ)) ≤ (996312612183 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 14848934026733 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 121 / 256) (mid := 14848934026733 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1211_2560 :
    (249104287771 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1211 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1211 / 2560 : ℚ)) ≤ (199283430217 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 3715301468259 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1211 / 2560) (mid := 3715301468259 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_303_640 :
    (4982600947 / 5000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (303 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (303 / 640 : ℚ)) ≤ (996520189401 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 9295923574587 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 303 / 640) (mid := 9295923574587 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_485_1024 :
    (99657114579 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (485 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (485 / 1024 : ℚ)) ≤ (996571145791 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_75
  refine sin_interval (mid := 37199034106227 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 485 / 1024) (mid := 37199034106227 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
