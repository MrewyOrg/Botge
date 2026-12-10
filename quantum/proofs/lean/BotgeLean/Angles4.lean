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
theorem sinCenters_16 :
    (307849640041 / 1000000000000 ≤
        2 * sinPoly (7823302018217 / 50000000000000) *
          cosPoly (7823302018217 / 50000000000000) ∧
      2 * sinPoly (7823302018217 / 50000000000000) *
          cosPoly (7823302018217 / 50000000000000) ≤
        153924820021 / 500000000000) ∧
    (38663595039 / 125000000000 ≤
        2 * sinPoly (3930825768957 / 25000000000000) *
          cosPoly (3930825768957 / 25000000000000) ∧
      2 * sinPoly (3930825768957 / 25000000000000) *
          cosPoly (3930825768957 / 25000000000000) ≤
        309308760313 / 1000000000000) ∧
    (156840870199 / 500000000000 ≤
        2 * sinPoly (15953400194011 / 100000000000000) *
          cosPoly (15953400194011 / 100000000000000) ∧
      2 * sinPoly (15953400194011 / 100000000000000) *
          cosPoly (15953400194011 / 100000000000000) ≤
        313681740399 / 1000000000000) ∧
    (316011286039 / 1000000000000 ≤
        2 * sinPoly (8038059328521 / 50000000000000) *
          cosPoly (8038059328521 / 50000000000000) ∧
      2 * sinPoly (8038059328521 / 50000000000000) *
          cosPoly (8038059328521 / 50000000000000) ≤
        7900282151 / 25000000000) ∧
    (63609615477 / 200000000000 ≤
        2 * sinPoly (8091748656097 / 50000000000000) *
          cosPoly (8091748656097 / 50000000000000) ∧
      2 * sinPoly (8091748656097 / 50000000000000) *
          cosPoly (8091748656097 / 50000000000000) ≤
        159024038693 / 500000000000) ∧
    (79584732013 / 250000000000 ≤
        2 * sinPoly (2024854640009 / 12500000000000) *
          cosPoly (2024854640009 / 12500000000000) ∧
      2 * sinPoly (2024854640009 / 12500000000000) *
          cosPoly (2024854640009 / 12500000000000) ≤
        318338928053 / 1000000000000) ∧
    (9984438463 / 31250000000 ≤
        2 * sinPoly (4065049087897 / 25000000000000) *
          cosPoly (4065049087897 / 25000000000000) ∧
      2 * sinPoly (4065049087897 / 25000000000000) *
          cosPoly (4065049087897 / 25000000000000) ≤
        319502030817 / 1000000000000) ∧
    (32008340187 / 100000000000 ≤
        2 * sinPoly (8145437983673 / 50000000000000) *
          cosPoly (8145437983673 / 50000000000000) ∧
      2 * sinPoly (8145437983673 / 50000000000000) *
          cosPoly (8145437983673 / 50000000000000) ≤
        320083401871 / 1000000000000) ∧
    (64132930483 / 200000000000 ≤
        2 * sinPoly (16321555583103 / 100000000000000) *
          cosPoly (16321555583103 / 100000000000000) ∧
      2 * sinPoly (16321555583103 / 100000000000000) *
          cosPoly (16321555583103 / 100000000000000) ≤
        2505192597 / 7812500000) ∧
    (321245782231 / 1000000000000 ≤
        2 * sinPoly (16352235198861 / 100000000000000) *
          cosPoly (16352235198861 / 100000000000000) ∧
      2 * sinPoly (16352235198861 / 100000000000000) *
          cosPoly (16352235198861 / 100000000000000) ≤
        40155722779 / 125000000000) ∧
    (321826791099 / 1000000000000 ≤
        2 * sinPoly (16382914814619 / 100000000000000) *
          cosPoly (16382914814619 / 100000000000000) ∧
      2 * sinPoly (16382914814619 / 100000000000000) *
          cosPoly (16382914814619 / 100000000000000) ≤
        3218267911 / 10000000000) ∧
    (322407678801 / 1000000000000 ≤
        2 * sinPoly (2051699303797 / 12500000000000) *
          cosPoly (2051699303797 / 12500000000000) ∧
      2 * sinPoly (2051699303797 / 12500000000000) *
          cosPoly (2051699303797 / 12500000000000) ≤
        161203839401 / 500000000000) ∧
    (322988445117 / 1000000000000 ≤
        2 * sinPoly (8222137023067 / 50000000000000) *
          cosPoly (8222137023067 / 50000000000000) ∧
      2 * sinPoly (8222137023067 / 50000000000000) *
          cosPoly (8222137023067 / 50000000000000) ≤
        161494222559 / 500000000000) ∧
    (324149612721 / 1000000000000 ≤
        2 * sinPoly (16505633277649 / 100000000000000) *
          cosPoly (16505633277649 / 100000000000000) ∧
      2 * sinPoly (16505633277649 / 100000000000000) *
          cosPoly (16505633277649 / 100000000000000) ≤
        162074806361 / 500000000000) ∧
    (162655146081 / 500000000000 ≤
        2 * sinPoly (3313398501833 / 20000000000000) *
          cosPoly (3313398501833 / 20000000000000) ∧
      2 * sinPoly (3313398501833 / 20000000000000) *
          cosPoly (3313398501833 / 20000000000000) ≤
        325310292163 / 1000000000000) ∧
    (327630179561 / 1000000000000 ≤
        2 * sinPoly (4172427743049 / 25000000000000) *
          cosPoly (4172427743049 / 25000000000000) ∧
      2 * sinPoly (4172427743049 / 25000000000000) *
          cosPoly (4172427743049 / 25000000000000) ≤
        163815089781 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_51_512 :
    (307849640041 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 512 : ℚ)) ≤ (153924820021 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 7823302018217 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 512) (mid := 7823302018217 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_205_2048 :
    (38663595039 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (205 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (205 / 2048 : ℚ)) ≤ (309308760313 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 3930825768957 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 205 / 2048) (mid := 3930825768957 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_13_128 :
    (156840870199 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 128 : ℚ)) ≤ (313681740399 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 15953400194011 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 128) (mid := 15953400194011 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_131_1280 :
    (316011286039 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 1280 : ℚ)) ≤ (7900282151 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 8038059328521 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 1280) (mid := 8038059328521 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_211_2048 :
    (63609615477 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 2048 : ℚ)) ≤ (159024038693 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 8091748656097 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 2048) (mid := 8091748656097 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_33_320 :
    (79584732013 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 320 : ℚ)) ≤ (318338928053 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 2024854640009 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 320) (mid := 2024854640009 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_53_512 :
    (9984438463 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 512 : ℚ)) ≤ (319502030817 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 4065049087897 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 512) (mid := 4065049087897 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_531_5120 :
    (32008340187 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (531 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (531 / 5120 : ℚ)) ≤ (320083401871 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 8145437983673 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 531 / 5120) (mid := 8145437983673 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_133_1280 :
    (64132930483 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 1280 : ℚ)) ≤ (2505192597 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 16321555583103 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 1280) (mid := 16321555583103 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_533_5120 :
    (321245782231 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (533 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (533 / 5120 : ℚ)) ≤ (40155722779 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 16352235198861 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 533 / 5120) (mid := 16352235198861 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_267_2560 :
    (321826791099 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (267 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (267 / 2560 : ℚ)) ≤ (3218267911 / 10000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 16382914814619 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 267 / 2560) (mid := 16382914814619 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_107_1024 :
    (322407678801 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 1024 : ℚ)) ≤ (161203839401 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 2051699303797 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 1024) (mid := 2051699303797 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_640 :
    (322988445117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 640 : ℚ)) ≤ (161494222559 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 8222137023067 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 640) (mid := 8222137023067 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_269_2560 :
    (324149612721 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 2560 : ℚ)) ≤ (162074806361 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 16505633277649 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 2560) (mid := 16505633277649 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_256 :
    (162655146081 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 256 : ℚ)) ≤ (325310292163 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 3313398501833 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 256) (mid := 3313398501833 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_17_160 :
    (327630179561 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 160 : ℚ)) ≤ (163815089781 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 4172427743049 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 160) (mid := 4172427743049 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_17 :
    (328209843579 / 1000000000000 ≤
        2 * sinPoly (16720390587953 / 100000000000000) *
          cosPoly (16720390587953 / 100000000000000) ∧
      2 * sinPoly (16720390587953 / 100000000000000) *
          cosPoly (16720390587953 / 100000000000000) ≤
        16410492179 / 50000000000) ∧
    (164394692013 / 500000000000 ≤
        2 * sinPoly (16751070203711 / 100000000000000) *
          cosPoly (16751070203711 / 100000000000000) ∧
      2 * sinPoly (16751070203711 / 100000000000000) *
          cosPoly (16751070203711 / 100000000000000) ≤
        328789384027 / 1000000000000) ∧
    (329368800687 / 1000000000000 ≤
        2 * sinPoly (16781749819469 / 100000000000000) *
          cosPoly (16781749819469 / 100000000000000) ∧
      2 * sinPoly (16781749819469 / 100000000000000) *
          cosPoly (16781749819469 / 100000000000000) ≤
        20585550043 / 62500000000) ∧
    (329948093341 / 1000000000000 ≤
        2 * sinPoly (16812429435227 / 100000000000000) *
          cosPoly (16812429435227 / 100000000000000) ∧
      2 * sinPoly (16812429435227 / 100000000000000) *
          cosPoly (16812429435227 / 100000000000000) ≤
        164974046671 / 500000000000) ∧
    (330527261771 / 1000000000000 ≤
        2 * sinPoly (2105388631373 / 12500000000000) *
          cosPoly (2105388631373 / 12500000000000) ∧
      2 * sinPoly (2105388631373 / 12500000000000) *
          cosPoly (2105388631373 / 12500000000000) ≤
        82631815443 / 250000000000) ∧
    (331106305759 / 1000000000000 ≤
        2 * sinPoly (8436894333371 / 50000000000000) *
          cosPoly (8436894333371 / 50000000000000) ∧
      2 * sinPoly (8436894333371 / 50000000000000) *
          cosPoly (8436894333371 / 50000000000000) ≤
        2069414411 / 6250000000) ∧
    (166132009769 / 500000000000 ≤
        2 * sinPoly (16935147898257 / 100000000000000) *
          cosPoly (16935147898257 / 100000000000000) ∧
      2 * sinPoly (16935147898257 / 100000000000000) *
          cosPoly (16935147898257 / 100000000000000) ≤
        332264019539 / 1000000000000) ∧
    (166276684933 / 500000000000 ≤
        2 * sinPoly (2118810963267 / 12500000000000) *
          cosPoly (2118810963267 / 12500000000000) ∧
      2 * sinPoly (2118810963267 / 12500000000000) *
          cosPoly (2118810963267 / 12500000000000) ≤
        332553369867 / 1000000000000) ∧
    (21055615837 / 62500000000 ≤
        2 * sinPoly (17180584824319 / 100000000000000) *
          cosPoly (17180584824319 / 100000000000000) ∧
      2 * sinPoly (17180584824319 / 100000000000000) *
          cosPoly (17180584824319 / 100000000000000) ≤
        336889853393 / 1000000000000) ∧
    (4265240029 / 12500000000 ≤
        2 * sinPoly (8705340971251 / 50000000000000) *
          cosPoly (8705340971251 / 50000000000000) ∧
      2 * sinPoly (8705340971251 / 50000000000000) *
          cosPoly (8705340971251 / 50000000000000) ≤
        341219202321 / 1000000000000) ∧
    (342660717311 / 1000000000000 ≤
        2 * sinPoly (2185922622737 / 12500000000000) *
          cosPoly (2185922622737 / 12500000000000) ∧
      2 * sinPoly (2185922622737 / 12500000000000) *
          cosPoly (2185922622737 / 12500000000000) ≤
        1338518427 / 3906250000) ∧
    (34323709773 / 100000000000 ≤
        2 * sinPoly (8759030298827 / 50000000000000) *
          cosPoly (8759030298827 / 50000000000000) ∧
      2 * sinPoly (8759030298827 / 50000000000000) *
          cosPoly (8759030298827 / 50000000000000) ≤
        343237097731 / 1000000000000) ∧
    (171906674461 / 500000000000 ≤
        2 * sinPoly (4387185053353 / 25000000000000) *
          cosPoly (4387185053353 / 25000000000000) ∧
      2 * sinPoly (4387185053353 / 25000000000000) *
          cosPoly (4387185053353 / 25000000000000) ≤
        343813348923 / 1000000000000) ∧
    (344389470669 / 1000000000000 ≤
        2 * sinPoly (17579419829169 / 100000000000000) *
          cosPoly (17579419829169 / 100000000000000) ∧
      2 * sinPoly (17579419829169 / 100000000000000) *
          cosPoly (17579419829169 / 100000000000000) ≤
        34438947067 / 100000000000) ∧
    (68993092551 / 200000000000 ≤
        2 * sinPoly (17610099444927 / 100000000000000) *
          cosPoly (17610099444927 / 100000000000000) ∧
      2 * sinPoly (17610099444927 / 100000000000000) *
          cosPoly (17610099444927 / 100000000000000) ≤
        86241365689 / 250000000000) ∧
    (345541324963 / 1000000000000 ≤
        2 * sinPoly (3528155812137 / 20000000000000) *
          cosPoly (3528155812137 / 20000000000000) ∧
      2 * sinPoly (3528155812137 / 20000000000000) *
          cosPoly (3528155812137 / 20000000000000) ≤
        86385331241 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_109_1024 :
    (328209843579 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 1024 : ℚ)) ≤ (16410492179 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 16720390587953 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 1024) (mid := 16720390587953 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_273_2560 :
    (164394692013 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (273 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (273 / 2560 : ℚ)) ≤ (328789384027 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 16751070203711 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 273 / 2560) (mid := 16751070203711 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_547_5120 :
    (329368800687 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (547 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (547 / 5120 : ℚ)) ≤ (20585550043 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 16781749819469 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 547 / 5120) (mid := 16781749819469 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_137_1280 :
    (329948093341 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (137 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (137 / 1280 : ℚ)) ≤ (164974046671 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 16812429435227 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 137 / 1280) (mid := 16812429435227 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_549_5120 :
    (330527261771 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (549 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (549 / 5120 : ℚ)) ≤ (82631815443 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 2105388631373 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 549 / 5120) (mid := 2105388631373 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_55_512 :
    (331106305759 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (55 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (55 / 512 : ℚ)) ≤ (2069414411 / 6250000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 8436894333371 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 55 / 512) (mid := 8436894333371 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_69_640 :
    (166132009769 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 640 : ℚ)) ≤ (332264019539 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 16935147898257 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 640) (mid := 16935147898257 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_221_2048 :
    (166276684933 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (221 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (221 / 2048 : ℚ)) ≤ (332553369867 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 2118810963267 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 221 / 2048) (mid := 2118810963267 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_7_64 :
    (21055615837 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 64 : ℚ)) ≤ (336889853393 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 17180584824319 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 64) (mid := 17180584824319 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_227_2048 :
    (4265240029 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 2048 : ℚ)) ≤ (341219202321 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 8705340971251 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 2048) (mid := 8705340971251 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_57_512 :
    (342660717311 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 512 : ℚ)) ≤ (1338518427 / 3906250000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 2185922622737 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 512) (mid := 2185922622737 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_571_5120 :
    (34323709773 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (571 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (571 / 5120 : ℚ)) ≤ (343237097731 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 8759030298827 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 571 / 5120) (mid := 8759030298827 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_143_1280 :
    (171906674461 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (143 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (143 / 1280 : ℚ)) ≤ (343813348923 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 4387185053353 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 143 / 1280) (mid := 4387185053353 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_573_5120 :
    (344389470669 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (573 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (573 / 5120 : ℚ)) ≤ (34438947067 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 17579419829169 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 573 / 5120) (mid := 17579419829169 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_287_2560 :
    (68993092551 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (287 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (287 / 2560 : ℚ)) ≤ (86241365689 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 17610099444927 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 287 / 2560) (mid := 17610099444927 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_115_1024 :
    (345541324963 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (115 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (115 / 1024 : ℚ)) ≤ (86385331241 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 3528155812137 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 115 / 1024) (mid := 3528155812137 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_18 :
    (348418680249 / 1000000000000 ≤
        2 * sinPoly (17794177139473 / 100000000000000) *
          cosPoly (17794177139473 / 100000000000000) ∧
      2 * sinPoly (17794177139473 / 100000000000000) *
          cosPoly (17794177139473 / 100000000000000) ≤
        1393674721 / 4000000000) ∧
    (349568705633 / 1000000000000 ≤
        2 * sinPoly (17855536370989 / 100000000000000) *
          cosPoly (17855536370989 / 100000000000000) ∧
      2 * sinPoly (17855536370989 / 100000000000000) *
          cosPoly (17855536370989 / 100000000000000) ≤
        174784352817 / 500000000000) ∧
    (350718204573 / 1000000000000 ≤
        2 * sinPoly (2239611950313 / 12500000000000) *
          cosPoly (2239611950313 / 12500000000000) ∧
      2 * sinPoly (2239611950313 / 12500000000000) *
          cosPoly (2239611950313 / 12500000000000) ≤
        175359102287 / 500000000000) ∧
    (70258551217 / 200000000000 ≤
        2 * sinPoly (8973787609131 / 50000000000000) *
          cosPoly (8973787609131 / 50000000000000) ∧
      2 * sinPoly (8973787609131 / 50000000000000) *
          cosPoly (8973787609131 / 50000000000000) ≤
        175646378043 / 500000000000) ∧
    (351867175337 / 1000000000000 ≤
        2 * sinPoly (898912741701 / 5000000000000) *
          cosPoly (898912741701 / 5000000000000) ∧
      2 * sinPoly (898912741701 / 5000000000000) *
          cosPoly (898912741701 / 5000000000000) ≤
        175933587669 / 500000000000) ∧
    (352441462113 / 1000000000000 ≤
        2 * sinPoly (18008934449777 / 100000000000000) *
          cosPoly (18008934449777 / 100000000000000) ∧
      2 * sinPoly (18008934449777 / 100000000000000) *
          cosPoly (18008934449777 / 100000000000000) ≤
        176220731057 / 500000000000) ∧
    (88253904049 / 250000000000 ≤
        2 * sinPoly (3607922813107 / 20000000000000) *
          cosPoly (3607922813107 / 20000000000000) ∧
      2 * sinPoly (3607922813107 / 20000000000000) *
          cosPoly (3607922813107 / 20000000000000) ≤
        353015616197 / 1000000000000) ∧
    (353589637371 / 1000000000000 ≤
        2 * sinPoly (18070293681293 / 100000000000000) *
          cosPoly (18070293681293 / 100000000000000) ∧
      2 * sinPoly (18070293681293 / 100000000000000) *
          cosPoly (18070293681293 / 100000000000000) ≤
        88397409343 / 250000000000) ∧
    (17708176271 / 50000000000 ≤
        2 * sinPoly (18100973297051 / 100000000000000) *
          cosPoly (18100973297051 / 100000000000000) ∧
      2 * sinPoly (18100973297051 / 100000000000000) *
          cosPoly (18100973297051 / 100000000000000) ≤
        354163525421 / 1000000000000) ∧
    (2220693133 / 6250000000 ≤
        2 * sinPoly (9081166264283 / 50000000000000) *
          cosPoly (9081166264283 / 50000000000000) ∧
      2 * sinPoly (9081166264283 / 50000000000000) *
          cosPoly (9081166264283 / 50000000000000) ≤
        355310901281 / 1000000000000) ∧
    (44449707713 / 125000000000 ≤
        2 * sinPoly (3635534467289 / 20000000000000) *
          cosPoly (3635534467289 / 20000000000000) ∧
      2 * sinPoly (3635534467289 / 20000000000000) *
          cosPoly (3635534467289 / 20000000000000) ≤
        71119532341 / 200000000000) ∧
    (357604045997 / 1000000000000 ≤
        2 * sinPoly (18285050991597 / 100000000000000) *
          cosPoly (18285050991597 / 100000000000000) ∧
      2 * sinPoly (18285050991597 / 100000000000000) *
          cosPoly (18285050991597 / 100000000000000) ≤
        178802022999 / 500000000000) ∧
    (179947518267 / 500000000000 ≤
        2 * sinPoly (4601942363657 / 25000000000000) *
          cosPoly (4601942363657 / 25000000000000) ∧
      2 * sinPoly (4601942363657 / 25000000000000) *
          cosPoly (4601942363657 / 25000000000000) ≤
        71979007307 / 200000000000) ∧
    (364184789567 / 1000000000000 ≤
        2 * sinPoly (18637866572811 / 100000000000000) *
          cosPoly (18637866572811 / 100000000000000) ∧
      2 * sinPoly (18637866572811 / 100000000000000) *
          cosPoly (18637866572811 / 100000000000000) ≤
        5690387337 / 15625000000) ∧
    (91403249451 / 250000000000 ≤
        2 * sinPoly (3742913122441 / 20000000000000) *
          cosPoly (3742913122441 / 20000000000000) ∧
      2 * sinPoly (3742913122441 / 20000000000000) *
          cosPoly (3742913122441 / 20000000000000) ≤
        73122599561 / 200000000000) ∧
    (366184040397 / 1000000000000 ≤
        2 * sinPoly (18745245227963 / 100000000000000) *
          cosPoly (18745245227963 / 100000000000000) ∧
      2 * sinPoly (18745245227963 / 100000000000000) *
          cosPoly (18745245227963 / 100000000000000) ≤
        183092020199 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_29_256 :
    (348418680249 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 256 : ℚ)) ≤ (1393674721 / 4000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 17794177139473 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 256) (mid := 17794177139473 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_291_2560 :
    (349568705633 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 2560 : ℚ)) ≤ (174784352817 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 17855536370989 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 2560) (mid := 17855536370989 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_73_640 :
    (350718204573 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 640 : ℚ)) ≤ (175359102287 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 2239611950313 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 640) (mid := 2239611950313 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_117_1024 :
    (70258551217 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 1024 : ℚ)) ≤ (175646378043 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 8973787609131 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 1024) (mid := 8973787609131 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_293_2560 :
    (351867175337 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (293 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (293 / 2560 : ℚ)) ≤ (175933587669 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 898912741701 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 293 / 2560) (mid := 898912741701 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_587_5120 :
    (352441462113 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (587 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (587 / 5120 : ℚ)) ≤ (176220731057 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 18008934449777 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 587 / 5120) (mid := 18008934449777 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_147_1280 :
    (88253904049 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 1280 : ℚ)) ≤ (353015616197 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 3607922813107 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 1280) (mid := 3607922813107 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_589_5120 :
    (353589637371 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (589 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (589 / 5120 : ℚ)) ≤ (88397409343 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 18070293681293 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 589 / 5120) (mid := 18070293681293 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_59_512 :
    (17708176271 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (59 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (59 / 512 : ℚ)) ≤ (354163525421 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 18100973297051 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 59 / 512) (mid := 18100973297051 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_37_320 :
    (2220693133 / 6250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 320 : ℚ)) ≤ (355310901281 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 9081166264283 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 320) (mid := 9081166264283 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_237_2048 :
    (44449707713 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 2048 : ℚ)) ≤ (71119532341 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 3635534467289 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 2048) (mid := 3635534467289 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_149_1280 :
    (357604045997 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 1280 : ℚ)) ≤ (178802022999 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 18285050991597 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 1280) (mid := 18285050991597 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_15_128 :
    (179947518267 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (15 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (15 / 128 : ℚ)) ≤ (71979007307 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 4601942363657 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 15 / 128) (mid := 4601942363657 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_243_2048 :
    (364184789567 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 2048 : ℚ)) ≤ (5690387337 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 18637866572811 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 2048) (mid := 18637866572811 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_61_512 :
    (91403249451 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (61 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (61 / 512 : ℚ)) ≤ (73122599561 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 3742913122441 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 512) (mid := 3742913122441 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_611_5120 :
    (366184040397 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (611 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (611 / 5120 : ℚ)) ≤ (183092020199 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 18745245227963 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 611 / 5120) (mid := 18745245227963 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_19 :
    (366754945123 / 1000000000000 ≤
        2 * sinPoly (469398121093 / 2500000000000) *
          cosPoly (469398121093 / 2500000000000) ∧
      2 * sinPoly (469398121093 / 2500000000000) *
          cosPoly (469398121093 / 2500000000000) ≤
        91688736281 / 250000000000) ∧
    (45915713971 / 125000000000 ≤
        2 * sinPoly (9403302229739 / 50000000000000) *
          cosPoly (9403302229739 / 50000000000000) ∧
      2 * sinPoly (9403302229739 / 50000000000000) *
          cosPoly (9403302229739 / 50000000000000) ≤
        367325711769 / 1000000000000) ∧
    (91974085029 / 250000000000 ≤
        2 * sinPoly (4709321018809 / 25000000000000) *
          cosPoly (4709321018809 / 25000000000000) ∧
      2 * sinPoly (4709321018809 / 25000000000000) *
          cosPoly (4709321018809 / 25000000000000) ≤
        367896340117 / 1000000000000) ∧
    (368466829953 / 1000000000000 ≤
        2 * sinPoly (18867963690993 / 100000000000000) *
          cosPoly (18867963690993 / 100000000000000) ∧
      2 * sinPoly (18867963690993 / 100000000000000) *
          cosPoly (18867963690993 / 100000000000000) ≤
        184233414977 / 500000000000) ∧
    (46129647633 / 125000000000 ≤
        2 * sinPoly (18898643306751 / 100000000000000) *
          cosPoly (18898643306751 / 100000000000000) ∧
      2 * sinPoly (18898643306751 / 100000000000000) *
          cosPoly (18898643306751 / 100000000000000) ≤
        73807436213 / 200000000000) ∧
    (46272183281 / 125000000000 ≤
        2 * sinPoly (18960002538267 / 100000000000000) *
          cosPoly (18960002538267 / 100000000000000) ∧
      2 * sinPoly (18960002538267 / 100000000000000) *
          cosPoly (18960002538267 / 100000000000000) ≤
        370177466249 / 1000000000000) ∧
    (371317193951 / 1000000000000 ≤
        2 * sinPoly (9510680884891 / 50000000000000) *
          cosPoly (9510680884891 / 50000000000000) ∧
      2 * sinPoly (9510680884891 / 50000000000000) *
          cosPoly (9510680884891 / 50000000000000) ≤
        11603662311 / 31250000000) ∧
    (374164062971 / 1000000000000 ≤
        2 * sinPoly (19174759848571 / 100000000000000) *
          cosPoly (19174759848571 / 100000000000000) ∧
      2 * sinPoly (19174759848571 / 100000000000000) *
          cosPoly (19174759848571 / 100000000000000) ≤
        93541015743 / 250000000000) ∧
    (374733015019 / 1000000000000 ≤
        2 * sinPoly (2400679933041 / 12500000000000) *
          cosPoly (2400679933041 / 12500000000000) ∧
      2 * sinPoly (2400679933041 / 12500000000000) *
          cosPoly (2400679933041 / 12500000000000) ≤
        18736650751 / 50000000000) ∧
    (375301825981 / 1000000000000 ≤
        2 * sinPoly (9618059540043 / 50000000000000) *
          cosPoly (9618059540043 / 50000000000000) ∧
      2 * sinPoly (9618059540043 / 50000000000000) *
          cosPoly (9618059540043 / 50000000000000) ≤
        187650912991 / 500000000000) ∧
    (93967623911 / 250000000000 ≤
        2 * sinPoly (4816699673961 / 25000000000000) *
          cosPoly (4816699673961 / 25000000000000) ∧
      2 * sinPoly (4816699673961 / 25000000000000) *
          cosPoly (4816699673961 / 25000000000000) ≤
        75174099129 / 200000000000) ∧
    (188219511897 / 500000000000 ≤
        2 * sinPoly (19297478311601 / 100000000000000) *
          cosPoly (19297478311601 / 100000000000000) ∧
      2 * sinPoly (19297478311601 / 100000000000000) *
          cosPoly (19297478311601 / 100000000000000) ≤
        75287804759 / 200000000000) ∧
    (47125926277 / 125000000000 ≤
        2 * sinPoly (19328157927359 / 100000000000000) *
          cosPoly (19328157927359 / 100000000000000) ∧
      2 * sinPoly (19328157927359 / 100000000000000) *
          cosPoly (19328157927359 / 100000000000000) ≤
        377007410217 / 1000000000000) ∧
    (47303469351 / 125000000000 ≤
        2 * sinPoly (19404856966753 / 100000000000000) *
          cosPoly (19404856966753 / 100000000000000) ∧
      2 * sinPoly (19404856966753 / 100000000000000) *
          cosPoly (19404856966753 / 100000000000000) ≤
        378427754809 / 1000000000000) ∧
    (76536686473 / 200000000000 ≤
        2 * sinPoly (2454369260617 / 12500000000000) *
          cosPoly (2454369260617 / 12500000000000) ∧
      2 * sinPoly (2454369260617 / 12500000000000) *
          cosPoly (2454369260617 / 12500000000000) ≤
        191341716183 / 500000000000) ∧
    (193465502757 / 500000000000 ≤
        2 * sinPoly (19865051203119 / 100000000000000) *
          cosPoly (19865051203119 / 100000000000000) ∧
      2 * sinPoly (19865051203119 / 100000000000000) *
          cosPoly (19865051203119 / 100000000000000) ≤
        77386201103 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_153_1280 :
    (366754945123 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (153 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (153 / 1280 : ℚ)) ≤ (91688736281 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 469398121093 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 153 / 1280) (mid := 469398121093 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_613_5120 :
    (45915713971 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (613 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (613 / 5120 : ℚ)) ≤ (367325711769 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 9403302229739 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 613 / 5120) (mid := 9403302229739 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_307_2560 :
    (91974085029 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (307 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (307 / 2560 : ℚ)) ≤ (367896340117 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 4709321018809 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 307 / 2560) (mid := 4709321018809 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_123_1024 :
    (368466829953 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 1024 : ℚ)) ≤ (184233414977 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 18867963690993 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 1024) (mid := 18867963690993 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_77_640 :
    (46129647633 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 640 : ℚ)) ≤ (73807436213 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 18898643306751 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 640) (mid := 18898643306751 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_309_2560 :
    (46272183281 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (309 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (309 / 2560 : ℚ)) ≤ (370177466249 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 18960002538267 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 309 / 2560) (mid := 18960002538267 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_31_256 :
    (371317193951 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (31 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (31 / 256 : ℚ)) ≤ (11603662311 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 9510680884891 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 31 / 256) (mid := 9510680884891 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_125_1024 :
    (374164062971 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (125 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (125 / 1024 : ℚ)) ≤ (93541015743 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 19174759848571 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 125 / 1024) (mid := 19174759848571 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_313_2560 :
    (374733015019 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (313 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (313 / 2560 : ℚ)) ≤ (18736650751 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 2400679933041 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 313 / 2560) (mid := 2400679933041 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_627_5120 :
    (375301825981 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (627 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (627 / 5120 : ℚ)) ≤ (187650912991 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 9618059540043 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 627 / 5120) (mid := 9618059540043 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_157_1280 :
    (93967623911 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 1280 : ℚ)) ≤ (75174099129 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 4816699673961 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 1280) (mid := 4816699673961 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_629_5120 :
    (188219511897 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (629 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (629 / 5120 : ℚ)) ≤ (75287804759 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 19297478311601 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 629 / 5120) (mid := 19297478311601 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_63_512 :
    (47125926277 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 512 : ℚ)) ≤ (377007410217 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 19328157927359 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 512) (mid := 19328157927359 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_253_2048 :
    (47303469351 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 2048 : ℚ)) ≤ (378427754809 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 19404856966753 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 2048) (mid := 19404856966753 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1_8 :
    (76536686473 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 8 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 8 : ℚ)) ≤ (191341716183 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 2454369260617 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 8) (mid := 2454369260617 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_259_2048 :
    (193465502757 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (259 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (259 / 2048 : ℚ)) ≤ (77386201103 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 19865051203119 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 259 / 2048) (mid := 19865051203119 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
