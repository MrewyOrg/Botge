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
theorem sinCenters_52 :
    (85296060493 / 100000000000 ≤
        2 * sinPoly (3192597514787 / 6250000000000) *
          cosPoly (3192597514787 / 6250000000000) ∧
      2 * sinPoly (3192597514787 / 6250000000000) *
          cosPoly (3192597514787 / 6250000000000) ≤
        852960604931 / 1000000000000) ∧
    (85328072437 / 100000000000 ≤
        2 * sinPoly (1022244797047 / 2000000000000) *
          cosPoly (1022244797047 / 2000000000000) ∧
      2 * sinPoly (1022244797047 / 2000000000000) *
          cosPoly (1022244797047 / 2000000000000) ≤
        853280724371 / 1000000000000) ∧
    (426800261277 / 500000000000 ≤
        2 * sinPoly (51142919468107 / 100000000000000) *
          cosPoly (51142919468107 / 100000000000000) ∧
      2 * sinPoly (51142919468107 / 100000000000000) *
          cosPoly (51142919468107 / 100000000000000) ≤
        170720104511 / 200000000000) ∧
    (426959999681 / 500000000000 ≤
        2 * sinPoly (10234719816773 / 20000000000000) *
          cosPoly (10234719816773 / 20000000000000) ∧
      2 * sinPoly (10234719816773 / 20000000000000) *
          cosPoly (10234719816773 / 20000000000000) ≤
        853919999363 / 1000000000000) ∧
    (53389947167 / 62500000000 ≤
        2 * sinPoly (51204278699623 / 100000000000000) *
          cosPoly (51204278699623 / 100000000000000) ∧
      2 * sinPoly (51204278699623 / 100000000000000) *
          cosPoly (51204278699623 / 100000000000000) ≤
        854239154673 / 1000000000000) ∧
    (170911597673 / 200000000000 ≤
        2 * sinPoly (2561747915769 / 5000000000000) *
          cosPoly (2561747915769 / 5000000000000) ∧
      2 * sinPoly (2561747915769 / 5000000000000) *
          cosPoly (2561747915769 / 5000000000000) ≤
        427278994183 / 500000000000) ∧
    (171070732947 / 200000000000 ≤
        2 * sinPoly (2052466294191 / 4000000000000) *
          cosPoly (2052466294191 / 4000000000000) ∧
      2 * sinPoly (2052466294191 / 4000000000000) *
          cosPoly (2052466294191 / 4000000000000) ≤
        26729802023 / 31250000000) ∧
    (85772861 / 100000000 ≤
        2 * sinPoly (25770877236479 / 50000000000000) *
          cosPoly (25770877236479 / 50000000000000) ∧
      2 * sinPoly (25770877236479 / 50000000000000) *
          cosPoly (25770877236479 / 50000000000000) ≤
        857728610001 / 1000000000000) ∧
    (860085390429 / 1000000000000 ≤
        2 * sinPoly (2588592579557 / 5000000000000) *
          cosPoly (2588592579557 / 5000000000000) ∧
      2 * sinPoly (2588592579557 / 5000000000000) *
          cosPoly (2588592579557 / 5000000000000) ≤
        86008539043 / 100000000000) ∧
    (860241862039 / 1000000000000 ≤
        2 * sinPoly (51787191399019 / 100000000000000) *
          cosPoly (51787191399019 / 100000000000000) ∧
      2 * sinPoly (51787191399019 / 100000000000000) *
          cosPoly (51787191399019 / 100000000000000) ≤
        21506046551 / 25000000000) ∧
    (860866938637 / 1000000000000 ≤
        2 * sinPoly (10369710126107 / 20000000000000) *
          cosPoly (10369710126107 / 20000000000000) ∧
      2 * sinPoly (10369710126107 / 20000000000000) *
          cosPoly (10369710126107 / 20000000000000) ≤
        430433469319 / 500000000000) ∧
    (861178990827 / 1000000000000 ≤
        2 * sinPoly (12969807561573 / 25000000000000) *
          cosPoly (12969807561573 / 25000000000000) ∧
      2 * sinPoly (12969807561573 / 25000000000000) *
          cosPoly (12969807561573 / 25000000000000) ≤
        215294747707 / 250000000000) ∧
    (430745359393 / 500000000000 ≤
        2 * sinPoly (1038198197241 / 2000000000000) *
          cosPoly (1038198197241 / 2000000000000) ∧
      2 * sinPoly (1038198197241 / 2000000000000) *
          cosPoly (1038198197241 / 2000000000000) ≤
        861490718787 / 1000000000000) ∧
    (430901061199 / 500000000000 ≤
        2 * sinPoly (3246286842363 / 6250000000000) *
          cosPoly (3246286842363 / 6250000000000) ∧
      2 * sinPoly (3246286842363 / 6250000000000) *
          cosPoly (3246286842363 / 6250000000000) ≤
        861802122399 / 1000000000000) ∧
    (172422640309 / 200000000000 ≤
        2 * sinPoly (25985634546783 / 50000000000000) *
          cosPoly (25985634546783 / 50000000000000) ∧
      2 * sinPoly (25985634546783 / 50000000000000) *
          cosPoly (25985634546783 / 50000000000000) ≤
        431056600773 / 500000000000) ∧
    (862423956111 / 1000000000000 ≤
        2 * sinPoly (52001948709323 / 100000000000000) *
          cosPoly (52001948709323 / 100000000000000) ∧
      2 * sinPoly (52001948709323 / 100000000000000) *
          cosPoly (52001948709323 / 100000000000000) ≤
        53901497257 / 62500000000) :=
  by
  decide +kernel

theorem sinIv_333_1024 :
    (85296060493 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (333 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (333 / 1024 : ℚ)) ≤ (852960604931 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 3192597514787 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 333 / 1024) (mid := 3192597514787 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_833_2560 :
    (85328072437 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (833 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (833 / 2560 : ℚ)) ≤ (853280724371 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 1022244797047 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 833 / 2560) (mid := 1022244797047 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1667_5120 :
    (426800261277 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1667 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1667 / 5120 : ℚ)) ≤ (170720104511 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 51142919468107 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1667 / 5120) (mid := 51142919468107 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_417_1280 :
    (426959999681 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (417 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (417 / 1280 : ℚ)) ≤ (853919999363 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 10234719816773 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 417 / 1280) (mid := 10234719816773 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1669_5120 :
    (53389947167 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1669 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1669 / 5120 : ℚ)) ≤ (854239154673 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 51204278699623 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1669 / 5120) (mid := 51204278699623 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_167_512 :
    (170911597673 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (167 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (167 / 512 : ℚ)) ≤ (427278994183 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 2561747915769 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 167 / 512) (mid := 2561747915769 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_669_2048 :
    (171070732947 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (669 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (669 / 2048 : ℚ)) ≤ (26729802023 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 2052466294191 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 669 / 2048) (mid := 2052466294191 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_21_64 :
    (85772861 / 100000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 64 : ℚ)) ≤ (857728610001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 25770877236479 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 64) (mid := 25770877236479 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_675_2048 :
    (860085390429 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (675 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (675 / 2048 : ℚ)) ≤ (86008539043 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 2588592579557 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 675 / 2048) (mid := 2588592579557 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_211_640 :
    (860241862039 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 640 : ℚ)) ≤ (21506046551 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 51787191399019 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 640) (mid := 51787191399019 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_169_512 :
    (860866938637 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (169 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (169 / 512 : ℚ)) ≤ (430433469319 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 10369710126107 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 169 / 512) (mid := 10369710126107 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1691_5120 :
    (861178990827 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1691 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1691 / 5120 : ℚ)) ≤ (215294747707 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 12969807561573 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1691 / 5120) (mid := 12969807561573 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_423_1280 :
    (430745359393 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (423 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (423 / 1280 : ℚ)) ≤ (861490718787 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 1038198197241 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 423 / 1280) (mid := 1038198197241 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1693_5120 :
    (430901061199 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1693 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1693 / 5120 : ℚ)) ≤ (861802122399 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 3246286842363 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1693 / 5120) (mid := 3246286842363 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_847_2560 :
    (172422640309 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (847 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (847 / 2560 : ℚ)) ≤ (431056600773 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 25985634546783 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 847 / 2560) (mid := 25985634546783 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_339_1024 :
    (862423956111 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (339 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (339 / 1024 : ℚ)) ≤ (53901497257 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_52
  refine sin_interval (mid := 52001948709323 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 339 / 1024) (mid := 52001948709323 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_53 :
    (862734385977 / 1000000000000 ≤
        2 * sinPoly (52032628325081 / 100000000000000) *
          cosPoly (52032628325081 / 100000000000000) ∧
      2 * sinPoly (52032628325081 / 100000000000000) *
          cosPoly (52032628325081 / 100000000000000) ≤
        431367192989 / 500000000000) ∧
    (863972856121 / 1000000000000 ≤
        2 * sinPoly (3259709174257 / 6250000000000) *
          cosPoly (3259709174257 / 6250000000000) ∧
      2 * sinPoly (3259709174257 / 6250000000000) *
          cosPoly (3259709174257 / 6250000000000) ≤
        431986428061 / 500000000000) ∧
    (13509220937 / 15625000000 ≤
        2 * sinPoly (52216706019627 / 100000000000000) *
          cosPoly (52216706019627 / 100000000000000) ∧
      2 * sinPoly (52216706019627 / 100000000000000) *
          cosPoly (52216706019627 / 100000000000000) ≤
        864590139969 / 1000000000000) ∧
    (865206121757 / 1000000000000 ≤
        2 * sinPoly (52278065251143 / 100000000000000) *
          cosPoly (52278065251143 / 100000000000000) ∧
      2 * sinPoly (52278065251143 / 100000000000000) *
          cosPoly (52278065251143 / 100000000000000) ≤
        432603060879 / 500000000000) ∧
    (86551362409 / 100000000000 ≤
        2 * sinPoly (523087448669 / 1000000000000) *
          cosPoly (523087448669 / 1000000000000) ∧
      2 * sinPoly (523087448669 / 1000000000000) *
          cosPoly (523087448669 / 1000000000000) ≤
        865513624091 / 1000000000000) ∧
    (865820800561 / 1000000000000 ≤
        2 * sinPoly (26169712241329 / 50000000000000) *
          cosPoly (26169712241329 / 50000000000000) ∧
      2 * sinPoly (26169712241329 / 50000000000000) *
          cosPoly (26169712241329 / 50000000000000) ≤
        432910400281 / 500000000000) ∧
    (173225530211 / 200000000000 ≤
        2 * sinPoly (3273131506151 / 6250000000000) *
          cosPoly (3273131506151 / 6250000000000) ∧
      2 * sinPoly (3273131506151 / 6250000000000) *
          cosPoly (3273131506151 / 6250000000000) ≤
        54132978191 / 62500000000) ∧
    (173286835091 / 200000000000 ≤
        2 * sinPoly (26200391857087 / 50000000000000) *
          cosPoly (26200391857087 / 50000000000000) ∧
      2 * sinPoly (26200391857087 / 50000000000000) *
          cosPoly (26200391857087 / 50000000000000) ≤
        27076067983 / 31250000000) ∧
    (866740373647 / 1000000000000 ≤
        2 * sinPoly (52431463329931 / 100000000000000) *
          cosPoly (52431463329931 / 100000000000000) ∧
      2 * sinPoly (52431463329931 / 100000000000000) *
          cosPoly (52431463329931 / 100000000000000) ≤
        54171273353 / 62500000000) ∧
    (173409249103 / 200000000000 ≤
        2 * sinPoly (52462142945689 / 100000000000000) *
          cosPoly (52462142945689 / 100000000000000) ∧
      2 * sinPoly (52462142945689 / 100000000000000) *
          cosPoly (52462142945689 / 100000000000000) ≤
        216761561379 / 250000000000) ∧
    (867657009819 / 1000000000000 ≤
        2 * sinPoly (13130875544301 / 25000000000000) *
          cosPoly (13130875544301 / 25000000000000) ∧
      2 * sinPoly (13130875544301 / 25000000000000) *
          cosPoly (13130875544301 / 25000000000000) ≤
        43382850491 / 50000000000) ∧
    (867809496763 / 1000000000000 ≤
        2 * sinPoly (52538841985083 / 100000000000000) *
          cosPoly (52538841985083 / 100000000000000) ∧
      2 * sinPoly (52538841985083 / 100000000000000) *
          cosPoly (52538841985083 / 100000000000000) ≤
        216952374191 / 250000000000) ∧
    (434437308741 / 500000000000 ≤
        2 * sinPoly (10529244128047 / 20000000000000) *
          cosPoly (10529244128047 / 20000000000000) ∧
      2 * sinPoly (10529244128047 / 20000000000000) *
          cosPoly (10529244128047 / 20000000000000) ≤
        868874617483 / 1000000000000) ∧
    (217521747777 / 250000000000 ≤
        2 * sinPoly (26384469551633 / 50000000000000) *
          cosPoly (26384469551633 / 50000000000000) ∧
      2 * sinPoly (26384469551633 / 50000000000000) *
          cosPoly (26384469551633 / 50000000000000) ≤
        870086991109 / 1000000000000) ∧
    (436173029447 / 500000000000 ≤
        2 * sinPoly (52999036221449 / 100000000000000) *
          cosPoly (52999036221449 / 100000000000000) ∧
      2 * sinPoly (52999036221449 / 100000000000000) *
          cosPoly (52999036221449 / 100000000000000) ≤
        174469211779 / 200000000000) ∧
    (27265500221 / 31250000000 ≤
        2 * sinPoly (3313398501833 / 6250000000000) *
          cosPoly (3313398501833 / 6250000000000) ∧
      2 * sinPoly (3313398501833 / 6250000000000) *
          cosPoly (3313398501833 / 6250000000000) ≤
        872496007073 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_53_160 :
    (862734385977 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 160 : ℚ)) ≤ (431367192989 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 52032628325081 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 160) (mid := 52032628325081 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_85_256 :
    (863972856121 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (85 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (85 / 256 : ℚ)) ≤ (431986428061 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 3259709174257 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 85 / 256) (mid := 3259709174257 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_851_2560 :
    (13509220937 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (851 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (851 / 2560 : ℚ)) ≤ (864590139969 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 52216706019627 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 851 / 2560) (mid := 52216706019627 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_213_640 :
    (865206121757 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 640 : ℚ)) ≤ (432603060879 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 52278065251143 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 640) (mid := 52278065251143 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_341_1024 :
    (86551362409 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (341 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (341 / 1024 : ℚ)) ≤ (865513624091 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 523087448669 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 341 / 1024) (mid := 523087448669 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_853_2560 :
    (865820800561 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (853 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (853 / 2560 : ℚ)) ≤ (432910400281 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 26169712241329 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 853 / 2560) (mid := 26169712241329 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1707_5120 :
    (173225530211 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1707 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1707 / 5120 : ℚ)) ≤ (54132978191 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 3273131506151 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1707 / 5120) (mid := 3273131506151 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_427_1280 :
    (173286835091 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (427 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (427 / 1280 : ℚ)) ≤ (27076067983 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 26200391857087 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 427 / 1280) (mid := 26200391857087 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1709_5120 :
    (866740373647 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1709 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1709 / 5120 : ℚ)) ≤ (54171273353 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 52431463329931 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1709 / 5120) (mid := 52431463329931 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_171_512 :
    (173409249103 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 512 : ℚ)) ≤ (216761561379 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 52462142945689 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 512) (mid := 52462142945689 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_107_320 :
    (867657009819 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 320 : ℚ)) ≤ (43382850491 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 13130875544301 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 320) (mid := 13130875544301 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_685_2048 :
    (867809496763 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (685 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (685 / 2048 : ℚ)) ≤ (216952374191 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 52538841985083 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 685 / 2048) (mid := 52538841985083 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_429_1280 :
    (434437308741 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (429 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (429 / 1280 : ℚ)) ≤ (868874617483 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 10529244128047 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 429 / 1280) (mid := 10529244128047 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_128 :
    (217521747777 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 128 : ℚ)) ≤ (870086991109 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 26384469551633 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 128) (mid := 26384469551633 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_691_2048 :
    (436173029447 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (691 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (691 / 2048 : ℚ)) ≤ (174469211779 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 52999036221449 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 691 / 2048) (mid := 52999036221449 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_80 :
    (27265500221 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 80 : ℚ)) ≤ (872496007073 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_53
  refine sin_interval (mid := 3313398501833 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 80) (mid := 3313398501833 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_54 :
    (436547489209 / 500000000000 ≤
        2 * sinPoly (53075735260843 / 100000000000000) *
          cosPoly (53075735260843 / 100000000000000) ∧
      2 * sinPoly (53075735260843 / 100000000000000) *
          cosPoly (53075735260843 / 100000000000000) ≤
        873094978419 / 1000000000000) ∧
    (6823390399 / 7812500000 ≤
        2 * sinPoly (53106414876601 / 100000000000000) *
          cosPoly (53106414876601 / 100000000000000) ∧
      2 * sinPoly (53106414876601 / 100000000000000) *
          cosPoly (53106414876601 / 100000000000000) ≤
        873393971073 / 1000000000000) ∧
    (436846317449 / 500000000000 ≤
        2 * sinPoly (53137094492359 / 100000000000000) *
          cosPoly (53137094492359 / 100000000000000) ∧
      2 * sinPoly (53137094492359 / 100000000000000) *
          cosPoly (53137094492359 / 100000000000000) ≤
        873692634899 / 1000000000000) ∧
    (436995484891 / 500000000000 ≤
        2 * sinPoly (13291943527029 / 25000000000000) *
          cosPoly (13291943527029 / 25000000000000) ∧
      2 * sinPoly (13291943527029 / 25000000000000) *
          cosPoly (13291943527029 / 25000000000000) ≤
        873990969783 / 1000000000000) ∧
    (874288975613 / 1000000000000 ≤
        2 * sinPoly (26599226861937 / 50000000000000) *
          cosPoly (26599226861937 / 50000000000000) ∧
      2 * sinPoly (26599226861937 / 50000000000000) *
          cosPoly (26599226861937 / 50000000000000) ≤
        437144487807 / 500000000000) ∧
    (437293326139 / 500000000000 ≤
        2 * sinPoly (3326820833727 / 6250000000000) *
          cosPoly (3326820833727 / 6250000000000) ∧
      2 * sinPoly (3326820833727 / 6250000000000) *
          cosPoly (3326820833727 / 6250000000000) ≤
        874586652279 / 1000000000000) ∧
    (54680249979 / 62500000000 ≤
        2 * sinPoly (53259812955389 / 100000000000000) *
          cosPoly (53259812955389 / 100000000000000) ∧
      2 * sinPoly (53259812955389 / 100000000000000) *
          cosPoly (53259812955389 / 100000000000000) ≤
        174976799933 / 200000000000) ∧
    (218869426539 / 250000000000 ≤
        2 * sinPoly (10664234437381 / 20000000000000) *
          cosPoly (10664234437381 / 20000000000000) ∧
      2 * sinPoly (10664234437381 / 20000000000000) *
          cosPoly (10664234437381 / 20000000000000) ≤
        875477706157 / 1000000000000) ∧
    (175214018839 / 200000000000 ≤
        2 * sinPoly (2669126570921 / 5000000000000) *
          cosPoly (2669126570921 / 5000000000000) ∧
      2 * sinPoly (2669126570921 / 5000000000000) *
          cosPoly (2669126570921 / 5000000000000) ≤
        219017523549 / 250000000000) ∧
    (54828181959 / 62500000000 ≤
        2 * sinPoly (53505249881451 / 100000000000000) *
          cosPoly (53505249881451 / 100000000000000) ∧
      2 * sinPoly (53505249881451 / 100000000000000) *
          cosPoly (53505249881451 / 100000000000000) ≤
        175450182269 / 200000000000) ∧
    (877545290207 / 1000000000000 ≤
        2 * sinPoly (53535929497209 / 100000000000000) *
          cosPoly (53535929497209 / 100000000000000) ∧
      2 * sinPoly (53535929497209 / 100000000000000) *
          cosPoly (53535929497209 / 100000000000000) ≤
        27423290319 / 31250000000) ∧
    (877839338677 / 1000000000000 ≤
        2 * sinPoly (53566609112967 / 100000000000000) *
          cosPoly (53566609112967 / 100000000000000) ∧
      2 * sinPoly (53566609112967 / 100000000000000) *
          cosPoly (53566609112967 / 100000000000000) ≤
        438919669339 / 500000000000) ∧
    (175626611329 / 200000000000 ≤
        2 * sinPoly (13399322182181 / 25000000000000) *
          cosPoly (13399322182181 / 25000000000000) ∧
      2 * sinPoly (13399322182181 / 25000000000000) *
          cosPoly (13399322182181 / 25000000000000) ≤
        439066528323 / 500000000000) ∧
    (219606611 / 250000000 ≤
        2 * sinPoly (26813984172241 / 50000000000000) *
          cosPoly (26813984172241 / 50000000000000) ∧
      2 * sinPoly (26813984172241 / 50000000000000) *
          cosPoly (26813984172241 / 50000000000000) ≤
        878426444001 / 1000000000000) ∧
    (878719500631 / 1000000000000 ≤
        2 * sinPoly (670733099503 / 1250000000000) *
          cosPoly (670733099503 / 1250000000000) ∧
      2 * sinPoly (670733099503 / 1250000000000) *
          cosPoly (670733099503 / 1250000000000) ≤
        109839937579 / 125000000000) ∧
    (219753056607 / 250000000000 ≤
        2 * sinPoly (53689327575997 / 100000000000000) *
          cosPoly (53689327575997 / 100000000000000) ∧
      2 * sinPoly (53689327575997 / 100000000000000) *
          cosPoly (53689327575997 / 100000000000000) ≤
        879012226429 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_173_512 :
    (436547489209 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 512 : ℚ)) ≤ (873094978419 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 53075735260843 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 512) (mid := 53075735260843 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1731_5120 :
    (6823390399 / 7812500000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1731 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1731 / 5120 : ℚ)) ≤ (873393971073 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 53106414876601 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1731 / 5120) (mid := 53106414876601 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_433_1280 :
    (436846317449 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (433 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (433 / 1280 : ℚ)) ≤ (873692634899 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 53137094492359 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 433 / 1280) (mid := 53137094492359 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_1733_5120 :
    (436995484891 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1733 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1733 / 5120 : ℚ)) ≤ (873990969783 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 13291943527029 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1733 / 5120) (mid := 13291943527029 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_867_2560 :
    (874288975613 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (867 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (867 / 2560 : ℚ)) ≤ (437144487807 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 26599226861937 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 867 / 2560) (mid := 26599226861937 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_347_1024 :
    (437293326139 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (347 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (347 / 1024 : ℚ)) ≤ (874586652279 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 3326820833727 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 347 / 1024) (mid := 3326820833727 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_217_640 :
    (54680249979 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (217 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (217 / 640 : ℚ)) ≤ (174976799933 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 53259812955389 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 217 / 640) (mid := 53259812955389 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_869_2560 :
    (218869426539 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (869 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (869 / 2560 : ℚ)) ≤ (875477706157 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 10664234437381 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 869 / 2560) (mid := 10664234437381 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_87_256 :
    (175214018839 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 256 : ℚ)) ≤ (219017523549 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 2669126570921 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 256) (mid := 2669126570921 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_320 :
    (54828181959 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 320 : ℚ)) ≤ (175450182269 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 53505249881451 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 320) (mid := 53505249881451 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_349_1024 :
    (877545290207 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (349 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (349 / 1024 : ℚ)) ≤ (27423290319 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 53535929497209 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 349 / 1024) (mid := 53535929497209 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_873_2560 :
    (877839338677 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (873 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (873 / 2560 : ℚ)) ≤ (438919669339 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 53566609112967 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 873 / 2560) (mid := 53566609112967 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1747_5120 :
    (175626611329 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1747 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1747 / 5120 : ℚ)) ≤ (439066528323 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 13399322182181 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1747 / 5120) (mid := 13399322182181 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_437_1280 :
    (219606611 / 250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (437 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (437 / 1280 : ℚ)) ≤ (878426444001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 26813984172241 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 437 / 1280) (mid := 26813984172241 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1749_5120 :
    (878719500631 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1749 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1749 / 5120 : ℚ)) ≤ (109839937579 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 670733099503 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1749 / 5120) (mid := 670733099503 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_175_512 :
    (219753056607 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (175 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (175 / 512 : ℚ)) ≤ (879012226429 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_54
  refine sin_interval (mid := 53689327575997 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 175 / 512) (mid := 53689327575997 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_55 :
    (1099678241 / 1250000000 ≤
        2 * sinPoly (1680188331731 / 3125000000000) *
          cosPoly (1680188331731 / 3125000000000) ∧
      2 * sinPoly (1680188331731 / 3125000000000) *
          cosPoly (1680188331731 / 3125000000000) ≤
        879742592801 / 1000000000000) ∧
    (220480316087 / 250000000000 ≤
        2 * sinPoly (2159844949343 / 4000000000000) *
          cosPoly (2159844949343 / 4000000000000) ∧
      2 * sinPoly (2159844949343 / 4000000000000) *
          cosPoly (2159844949343 / 4000000000000) ≤
        881921264349 / 1000000000000) ∧
    (110470703761 / 125000000000 ≤
        2 * sinPoly (6774059159303 / 12500000000000) *
          cosPoly (6774059159303 / 12500000000000) ∧
      2 * sinPoly (6774059159303 / 12500000000000) *
          cosPoly (6774059159303 / 12500000000000) ≤
        883765630089 / 1000000000000) ∧
    (110510157339 / 125000000000 ≤
        2 * sinPoly (54226220851757 / 100000000000000) *
          cosPoly (54226220851757 / 100000000000000) ∧
      2 * sinPoly (54226220851757 / 100000000000000) *
          cosPoly (54226220851757 / 100000000000000) ≤
        884081258713 / 1000000000000) ∧
    (88479709843 / 100000000000 ≤
        2 * sinPoly (3393932493197 / 6250000000000) *
          cosPoly (3393932493197 / 6250000000000) ∧
      2 * sinPoly (3393932493197 / 6250000000000) *
          cosPoly (3393932493197 / 6250000000000) ≤
        884797098431 / 1000000000000) ∧
    (110635356431 / 125000000000 ≤
        2 * sinPoly (54333599506909 / 100000000000000) *
          cosPoly (54333599506909 / 100000000000000) ∧
      2 * sinPoly (54333599506909 / 100000000000000) *
          cosPoly (54333599506909 / 100000000000000) ≤
        885082851449 / 1000000000000) ∧
    (221342067809 / 250000000000 ≤
        2 * sinPoly (54364279122667 / 100000000000000) *
          cosPoly (54364279122667 / 100000000000000) ∧
      2 * sinPoly (54364279122667 / 100000000000000) *
          cosPoly (54364279122667 / 100000000000000) ≤
        885368271237 / 1000000000000) ∧
    (885653357687 / 1000000000000 ≤
        2 * sinPoly (2175798349537 / 4000000000000) *
          cosPoly (2175798349537 / 4000000000000) ∧
      2 * sinPoly (2175798349537 / 4000000000000) *
          cosPoly (2175798349537 / 4000000000000) ≤
        110706669711 / 125000000000) ∧
    (442969055347 / 500000000000 ≤
        2 * sinPoly (54425638354183 / 100000000000000) *
          cosPoly (54425638354183 / 100000000000000) ∧
      2 * sinPoly (54425638354183 / 100000000000000) *
          cosPoly (54425638354183 / 100000000000000) ≤
        177187622139 / 200000000000) ∧
    (221555632537 / 250000000000 ≤
        2 * sinPoly (2722815898497 / 5000000000000) *
          cosPoly (2722815898497 / 5000000000000) ∧
      2 * sinPoly (2722815898497 / 5000000000000) *
          cosPoly (2722815898497 / 5000000000000) ≤
        886222530149 / 1000000000000) ∧
    (443819810201 / 500000000000 ≤
        2 * sinPoly (54609716048729 / 100000000000000) *
          cosPoly (54609716048729 / 100000000000000) ∧
      2 * sinPoly (54609716048729 / 100000000000000) *
          cosPoly (54609716048729 / 100000000000000) ≤
        887639620403 / 1000000000000) ∧
    (55512757369 / 62500000000 ≤
        2 * sinPoly (13667768820061 / 25000000000000) *
          cosPoly (13667768820061 / 25000000000000) ∧
      2 * sinPoly (13667768820061 / 25000000000000) *
          cosPoly (13667768820061 / 25000000000000) ≤
        177640823581 / 200000000000) ∧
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
    (555830687 / 625000000 ≤
        2 * sinPoly (2191751749731 / 4000000000000) *
          cosPoly (2191751749731 / 4000000000000) ∧
      2 * sinPoly (2191751749731 / 4000000000000) *
          cosPoly (2191751749731 / 4000000000000) ≤
        889329099201 / 1000000000000) ∧
    (889609507717 / 1000000000000 ≤
        2 * sinPoly (54824473359033 / 100000000000000) *
          cosPoly (54824473359033 / 100000000000000) ∧
      2 * sinPoly (54824473359033 / 100000000000000) *
          cosPoly (54824473359033 / 100000000000000) ≤
        444804753859 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_701_2048 :
    (1099678241 / 1250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (701 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (701 / 2048 : ℚ)) ≤ (879742592801 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 1680188331731 / 3125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 701 / 2048) (mid := 1680188331731 / 3125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_11_32 :
    (220480316087 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 32 : ℚ)) ≤ (881921264349 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 2159844949343 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 32) (mid := 2159844949343 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_69_200 :
    (110470703761 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 200 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 200 : ℚ)) ≤ (883765630089 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 6774059159303 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 200) (mid := 6774059159303 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_707_2048 :
    (110510157339 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (707 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (707 / 2048 : ℚ)) ≤ (884081258713 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 54226220851757 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 707 / 2048) (mid := 54226220851757 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_177_512 :
    (88479709843 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (177 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (177 / 512 : ℚ)) ≤ (884797098431 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 3393932493197 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 177 / 512) (mid := 3393932493197 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1771_5120 :
    (110635356431 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1771 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1771 / 5120 : ℚ)) ≤ (885082851449 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 54333599506909 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1771 / 5120) (mid := 54333599506909 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_443_1280 :
    (221342067809 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (443 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (443 / 1280 : ℚ)) ≤ (885368271237 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 54364279122667 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 443 / 1280) (mid := 54364279122667 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1773_5120 :
    (885653357687 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1773 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1773 / 5120 : ℚ)) ≤ (110706669711 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 2175798349537 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1773 / 5120) (mid := 2175798349537 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_887_2560 :
    (442969055347 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (887 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (887 / 2560 : ℚ)) ≤ (177187622139 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 54425638354183 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 887 / 2560) (mid := 54425638354183 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_355_1024 :
    (221555632537 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (355 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (355 / 1024 : ℚ)) ≤ (886222530149 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 2722815898497 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 355 / 1024) (mid := 2722815898497 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_89_256 :
    (443819810201 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (89 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (89 / 256 : ℚ)) ≤ (887639620403 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 54609716048729 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 89 / 256) (mid := 54609716048729 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_891_2560 :
    (55512757369 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (891 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (891 / 2560 : ℚ)) ≤ (177640823581 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 13667768820061 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 891 / 2560) (mid := 13667768820061 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_223_640 :
    (444383638893 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (223 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (223 / 640 : ℚ)) ≤ (888767277787 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 684155431397 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 223 / 640) (mid := 684155431397 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_357_1024 :
    (444524177927 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (357 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (357 / 1024 : ℚ)) ≤ (177809671171 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 54763114127517 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 357 / 1024) (mid := 54763114127517 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_893_2560 :
    (555830687 / 625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (893 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (893 / 2560 : ℚ)) ≤ (889329099201 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 2191751749731 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 893 / 2560) (mid := 2191751749731 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1787_5120 :
    (889609507717 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1787 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1787 / 5120 : ℚ)) ≤ (444804753859 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_55
  refine sin_interval (mid := 54824473359033 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1787 / 5120) (mid := 54824473359033 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
