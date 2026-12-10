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
theorem sinCenters_8 :
    (20008703067 / 125000000000 ≤
        2 * sinPoly (8038059328521 / 100000000000000) *
          cosPoly (8038059328521 / 100000000000000) ∧
      2 * sinPoly (8038059328521 / 100000000000000) *
          cosPoly (8038059328521 / 100000000000000) ≤
        160069624537 / 1000000000000) ∧
    (161280864677 / 1000000000000 ≤
        2 * sinPoly (2024854640009 / 25000000000000) *
          cosPoly (2024854640009 / 25000000000000) ∧
      2 * sinPoly (2024854640009 / 25000000000000) *
          cosPoly (2024854640009 / 25000000000000) ≤
        80640432339 / 500000000000) ∧
    (8094319689 / 50000000000 ≤
        2 * sinPoly (4065049087897 / 50000000000000) *
          cosPoly (4065049087897 / 50000000000000) ∧
      2 * sinPoly (4065049087897 / 50000000000000) *
          cosPoly (4065049087897 / 50000000000000) ≤
        161886393781 / 1000000000000) ∧
    (40622965483 / 250000000000 ≤
        2 * sinPoly (127512152993 / 1562500000000) *
          cosPoly (127512152993 / 1562500000000) ∧
      2 * sinPoly (127512152993 / 1562500000000) *
          cosPoly (127512152993 / 1562500000000) ≤
        162491861933 / 1000000000000) ∧
    (40774317227 / 250000000000 ≤
        2 * sinPoly (8191457407309 / 100000000000000) *
          cosPoly (8191457407309 / 100000000000000) ∧
      2 * sinPoly (8191457407309 / 100000000000000) *
          cosPoly (8191457407309 / 100000000000000) ≤
        163097268909 / 1000000000000) ∧
    (163702614477 / 1000000000000 ≤
        2 * sinPoly (8222137023067 / 100000000000000) *
          cosPoly (8222137023067 / 100000000000000) ∧
      2 * sinPoly (8222137023067 / 100000000000000) *
          cosPoly (8222137023067 / 100000000000000) ≤
        81851307239 / 500000000000) ∧
    (82153949207 / 500000000000 ≤
        2 * sinPoly (330112665553 / 4000000000000) *
          cosPoly (330112665553 / 4000000000000) ∧
      2 * sinPoly (330112665553 / 4000000000000) *
          cosPoly (330112665553 / 4000000000000) ≤
        32861579683 / 200000000000) ∧
    (164913120489 / 1000000000000 ≤
        2 * sinPoly (4141748127291 / 50000000000000) *
          cosPoly (4141748127291 / 50000000000000) ∧
      2 * sinPoly (4141748127291 / 50000000000000) *
          cosPoly (4141748127291 / 50000000000000) ≤
        16491312049 / 100000000000) ∧
    (33224675629 / 200000000000 ≤
        2 * sinPoly (4172427743049 / 50000000000000) *
          cosPoly (4172427743049 / 50000000000000) ∧
      2 * sinPoly (4172427743049 / 50000000000000) *
          cosPoly (4172427743049 / 50000000000000) ≤
        83061689073 / 500000000000) ∧
    (8321295177 / 50000000000 ≤
        2 * sinPoly (8360195293977 / 100000000000000) *
          cosPoly (8360195293977 / 100000000000000) ∧
      2 * sinPoly (8360195293977 / 100000000000000) *
          cosPoly (8360195293977 / 100000000000000) ≤
        166425903541 / 1000000000000) ∧
    (84271570549 / 500000000000 ≤
        2 * sinPoly (8467573949129 / 100000000000000) *
          cosPoly (8467573949129 / 100000000000000) ∧
      2 * sinPoly (8467573949129 / 100000000000000) *
          cosPoly (8467573949129 / 100000000000000) ≤
        168543141099 / 1000000000000) ∧
    (4274047219 / 25000000000 ≤
        2 * sinPoly (6711165947 / 78125000000) *
          cosPoly (6711165947 / 78125000000) ∧
      2 * sinPoly (6711165947 / 78125000000) *
          cosPoly (6711165947 / 78125000000) ≤
        170961888761 / 1000000000000) ∧
    (175494253377 / 1000000000000 ≤
        2 * sinPoly (4410194765171 / 50000000000000) *
          cosPoly (4410194765171 / 50000000000000) ∧
      2 * sinPoly (4410194765171 / 50000000000000) *
          cosPoly (4410194765171 / 50000000000000) ≤
        87747126689 / 500000000000) ∧
    (44251055103 / 250000000000 ≤
        2 * sinPoly (8897088569737 / 100000000000000) *
          cosPoly (8897088569737 / 100000000000000) ∧
      2 * sinPoly (8897088569737 / 100000000000000) *
          cosPoly (8897088569737 / 100000000000000) ≤
        177004220413 / 1000000000000) ∧
    (88804045401 / 500000000000 ≤
        2 * sinPoly (4463884092747 / 50000000000000) *
          cosPoly (4463884092747 / 50000000000000) ∧
      2 * sinPoly (4463884092747 / 50000000000000) *
          cosPoly (4463884092747 / 50000000000000) ≤
        177608090803 / 1000000000000) ∧
    (44552973581 / 250000000000 ≤
        2 * sinPoly (2239611950313 / 25000000000000) *
          cosPoly (2239611950313 / 25000000000000) ∧
      2 * sinPoly (2239611950313 / 25000000000000) *
          cosPoly (2239611950313 / 25000000000000) ≤
        7128475773 / 40000000000) :=
  by
  decide +kernel

theorem sinIv_131_2560 :
    (20008703067 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 2560 : ℚ)) ≤ (160069624537 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 8038059328521 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 2560) (mid := 8038059328521 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_33_640 :
    (161280864677 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 640 : ℚ)) ≤ (80640432339 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 2024854640009 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 640) (mid := 2024854640009 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_53_1024 :
    (8094319689 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 1024 : ℚ)) ≤ (161886393781 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 4065049087897 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 1024) (mid := 4065049087897 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_133_2560 :
    (40622965483 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 2560 : ℚ)) ≤ (162491861933 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 127512152993 / 1562500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 2560) (mid := 127512152993 / 1562500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_267_5120 :
    (40774317227 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (267 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (267 / 5120 : ℚ)) ≤ (163097268909 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 8191457407309 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 267 / 5120) (mid := 8191457407309 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_67_1280 :
    (163702614477 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 1280 : ℚ)) ≤ (81851307239 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 8222137023067 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 1280) (mid := 8222137023067 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_269_5120 :
    (82153949207 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 5120 : ℚ)) ≤ (32861579683 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 330112665553 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 5120) (mid := 330112665553 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_27_512 :
    (164913120489 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 512 : ℚ)) ≤ (16491312049 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 4141748127291 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 512) (mid := 4141748127291 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_17_320 :
    (33224675629 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 320 : ℚ)) ≤ (83061689073 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 4172427743049 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 320) (mid := 4172427743049 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_2048 :
    (8321295177 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 2048 : ℚ)) ≤ (166425903541 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 8360195293977 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 2048) (mid := 8360195293977 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_69_1280 :
    (84271570549 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 1280 : ℚ)) ≤ (168543141099 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 8467573949129 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 1280) (mid := 8467573949129 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_7_128 :
    (4274047219 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 128 : ℚ)) ≤ (170961888761 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 6711165947 / 78125000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 128) (mid := 6711165947 / 78125000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_115_2048 :
    (175494253377 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (115 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (115 / 2048 : ℚ)) ≤ (87747126689 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 4410194765171 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 115 / 2048) (mid := 4410194765171 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_29_512 :
    (44251055103 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 512 : ℚ)) ≤ (177004220413 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 8897088569737 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 512) (mid := 8897088569737 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_291_5120 :
    (88804045401 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 5120 : ℚ)) ≤ (177608090803 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 4463884092747 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 5120) (mid := 4463884092747 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_73_1280 :
    (44552973581 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 1280 : ℚ)) ≤ (7128475773 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 2239611950313 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 1280) (mid := 2239611950313 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_9 :
    (715262523 / 4000000000 ≤
        2 * sinPoly (898912741701 / 10000000000000) *
          cosPoly (898912741701 / 10000000000000) ∧
      2 * sinPoly (898912741701 / 10000000000000) *
          cosPoly (898912741701 / 10000000000000) ≤
        178815630751 / 1000000000000) ∧
    (179419299853 / 1000000000000 ≤
        2 * sinPoly (140934484887 / 1562500000000) *
          cosPoly (140934484887 / 1562500000000) ∧
      2 * sinPoly (140934484887 / 1562500000000) *
          cosPoly (140934484887 / 1562500000000) ≤
        89709649927 / 500000000000) ∧
    (36004580281 / 200000000000 ≤
        2 * sinPoly (362019465941 / 4000000000000) *
          cosPoly (362019465941 / 4000000000000) ∧
      2 * sinPoly (362019465941 / 4000000000000) *
          cosPoly (362019465941 / 4000000000000) ≤
        90011450703 / 500000000000) ∧
    (9031321759 / 50000000000 ≤
        2 * sinPoly (9081166264283 / 100000000000000) *
          cosPoly (9081166264283 / 100000000000000) ∧
      2 * sinPoly (9081166264283 / 100000000000000) *
          cosPoly (9081166264283 / 100000000000000) ≤
        180626435181 / 1000000000000) ∧
    (90916649243 / 500000000000 ≤
        2 * sinPoly (4571262747899 / 50000000000000) *
          cosPoly (4571262747899 / 50000000000000) ∧
      2 * sinPoly (4571262747899 / 50000000000000) *
          cosPoly (4571262747899 / 50000000000000) ≤
        181833298487 / 1000000000000) ∧
    (36607977591 / 200000000000 ≤
        2 * sinPoly (4601942363657 / 50000000000000) *
          cosPoly (4601942363657 / 50000000000000) ∧
      2 * sinPoly (4601942363657 / 50000000000000) *
          cosPoly (4601942363657 / 50000000000000) ≤
        45759971989 / 250000000000) ∧
    (186055151663 / 1000000000000 ≤
        2 * sinPoly (4678641403051 / 50000000000000) *
          cosPoly (4678641403051 / 50000000000000) ∧
      2 * sinPoly (4678641403051 / 50000000000000) *
          cosPoly (4678641403051 / 50000000000000) ≤
        11628446979 / 62500000000) ∧
    (93328997583 / 500000000000 ≤
        2 * sinPoly (469398121093 / 5000000000000) *
          cosPoly (469398121093 / 5000000000000) ∧
      2 * sinPoly (469398121093 / 5000000000000) *
          cosPoly (469398121093 / 5000000000000) ≤
        186657995167 / 1000000000000) ∧
    (187260768393 / 1000000000000 ≤
        2 * sinPoly (4709321018809 / 50000000000000) *
          cosPoly (4709321018809 / 50000000000000) ∧
      2 * sinPoly (4709321018809 / 50000000000000) *
          cosPoly (4709321018809 / 50000000000000) ≤
        93630384197 / 500000000000) ∧
    (187863471117 / 1000000000000 ≤
        2 * sinPoly (73822825417 / 781250000000) *
          cosPoly (73822825417 / 781250000000) ∧
      2 * sinPoly (73822825417 / 781250000000) *
          cosPoly (73822825417 / 781250000000) ≤
        93931735559 / 500000000000) ∧
    (23558262889 / 125000000000 ≤
        2 * sinPoly (9480001269133 / 100000000000000) *
          cosPoly (9480001269133 / 100000000000000) ∧
      2 * sinPoly (9480001269133 / 100000000000000) *
          cosPoly (9480001269133 / 100000000000000) ≤
        188466103113 / 1000000000000) ∧
    (189068664149 / 1000000000000 ≤
        2 * sinPoly (9510680884891 / 100000000000000) *
          cosPoly (9510680884891 / 100000000000000) ∧
      2 * sinPoly (9510680884891 / 100000000000000) *
          cosPoly (9510680884891 / 100000000000000) ≤
        3781373283 / 20000000000) ∧
    (9528737741 / 50000000000 ≤
        2 * sinPoly (1917475984857 / 20000000000000) *
          cosPoly (1917475984857 / 20000000000000) ∧
      2 * sinPoly (1917475984857 / 20000000000000) *
          cosPoly (1917475984857 / 20000000000000) ≤
        190574754821 / 1000000000000) ∧
    (6096572563 / 31250000000 ≤
        2 * sinPoly (2454369260617 / 25000000000000) *
          cosPoly (2454369260617 / 25000000000000) ∧
      2 * sinPoly (2454369260617 / 25000000000000) *
          cosPoly (2454369260617 / 25000000000000) ≤
        195090322017 / 1000000000000) ∧
    (199601757621 / 1000000000000 ≤
        2 * sinPoly (10047574160651 / 100000000000000) *
          cosPoly (10047574160651 / 100000000000000) ∧
      2 * sinPoly (10047574160651 / 100000000000000) *
          cosPoly (10047574160651 / 100000000000000) ≤
        99800878811 / 500000000000) ∧
    (100552317421 / 500000000000 ≤
        2 * sinPoly (2024854640009 / 20000000000000) *
          cosPoly (2024854640009 / 20000000000000) ∧
      2 * sinPoly (2024854640009 / 20000000000000) *
          cosPoly (2024854640009 / 20000000000000) ≤
        201104634843 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_293_5120 :
    (715262523 / 4000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (293 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (293 / 5120 : ℚ)) ≤ (178815630751 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 898912741701 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 293 / 5120) (mid := 898912741701 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_147_2560 :
    (179419299853 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 2560 : ℚ)) ≤ (89709649927 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 140934484887 / 1562500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 2560) (mid := 140934484887 / 1562500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_59_1024 :
    (36004580281 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (59 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (59 / 1024 : ℚ)) ≤ (90011450703 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 362019465941 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 59 / 1024) (mid := 362019465941 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_37_640 :
    (9031321759 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 640 : ℚ)) ≤ (180626435181 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 9081166264283 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 640) (mid := 9081166264283 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_149_2560 :
    (90916649243 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 2560 : ℚ)) ≤ (181833298487 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 4571262747899 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 2560) (mid := 4571262747899 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_15_256 :
    (36607977591 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (15 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (15 / 256 : ℚ)) ≤ (45759971989 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 4601942363657 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 15 / 256) (mid := 4601942363657 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_61_1024 :
    (186055151663 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (61 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (61 / 1024 : ℚ)) ≤ (11628446979 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 4678641403051 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 1024) (mid := 4678641403051 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_153_2560 :
    (93328997583 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (153 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (153 / 2560 : ℚ)) ≤ (186657995167 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 469398121093 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 153 / 2560) (mid := 469398121093 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_307_5120 :
    (187260768393 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (307 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (307 / 5120 : ℚ)) ≤ (93630384197 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 4709321018809 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 307 / 5120) (mid := 4709321018809 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_77_1280 :
    (187863471117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 1280 : ℚ)) ≤ (93931735559 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 73822825417 / 781250000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 1280) (mid := 73822825417 / 781250000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_309_5120 :
    (23558262889 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (309 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (309 / 5120 : ℚ)) ≤ (188466103113 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 9480001269133 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 309 / 5120) (mid := 9480001269133 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_31_512 :
    (189068664149 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (31 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (31 / 512 : ℚ)) ≤ (3781373283 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 9510680884891 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 31 / 512) (mid := 9510680884891 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_125_2048 :
    (9528737741 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (125 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (125 / 2048 : ℚ)) ≤ (190574754821 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 1917475984857 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 125 / 2048) (mid := 1917475984857 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1_16 :
    (6096572563 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 16 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 16 : ℚ)) ≤ (195090322017 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 2454369260617 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 16) (mid := 2454369260617 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_131_2048 :
    (199601757621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 2048 : ℚ)) ≤ (99800878811 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 10047574160651 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 2048) (mid := 10047574160651 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_33_512 :
    (100552317421 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 512 : ℚ)) ≤ (201104634843 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 2024854640009 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 512) (mid := 2024854640009 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_10 :
    (201705653427 / 1000000000000 ≤
        2 * sinPoly (10154952815803 / 100000000000000) *
          cosPoly (10154952815803 / 100000000000000) ∧
      2 * sinPoly (10154952815803 / 100000000000000) *
          cosPoly (10154952815803 / 100000000000000) ≤
        50426413357 / 250000000000) ∧
    (202306596071 / 1000000000000 ≤
        2 * sinPoly (10185632431561 / 100000000000000) *
          cosPoly (10185632431561 / 100000000000000) ∧
      2 * sinPoly (10185632431561 / 100000000000000) *
          cosPoly (10185632431561 / 100000000000000) ≤
        25288324509 / 125000000000) ∧
    (202907462547 / 1000000000000 ≤
        2 * sinPoly (5108156023659 / 50000000000000) *
          cosPoly (5108156023659 / 50000000000000) ∧
      2 * sinPoly (5108156023659 / 50000000000000) *
          cosPoly (5108156023659 / 50000000000000) ≤
        50726865637 / 250000000000) ∧
    (20350825263 / 100000000000 ≤
        2 * sinPoly (2561747915769 / 25000000000000) *
          cosPoly (2561747915769 / 25000000000000) ∧
      2 * sinPoly (2561747915769 / 25000000000000) *
          cosPoly (2561747915769 / 25000000000000) ≤
        203508252631 / 1000000000000) ∧
    (51027241523 / 250000000000 ≤
        2 * sinPoly (5138835639417 / 50000000000000) *
          cosPoly (5138835639417 / 50000000000000) ∧
      2 * sinPoly (5138835639417 / 50000000000000) *
          cosPoly (5138835639417 / 50000000000000) ≤
        204108966093 / 1000000000000) ∧
    (3236115253 / 15625000000 ≤
        2 * sinPoly (5215534678811 / 50000000000000) *
          cosPoly (5215534678811 / 50000000000000) ∧
      2 * sinPoly (5215534678811 / 50000000000000) *
          cosPoly (5215534678811 / 50000000000000) ≤
        207111376193 / 1000000000000) ∧
    (104155897989 / 500000000000 ≤
        2 * sinPoly (5246214294569 / 50000000000000) *
          cosPoly (5246214294569 / 50000000000000) ∧
      2 * sinPoly (5246214294569 / 50000000000000) *
          cosPoly (5246214294569 / 50000000000000) ≤
        208311795979 / 1000000000000) ∧
    (209511902051 / 1000000000000 ≤
        2 * sinPoly (10553787820653 / 100000000000000) *
          cosPoly (10553787820653 / 100000000000000) ∧
      2 * sinPoly (10553787820653 / 100000000000000) *
          cosPoly (10553787820653 / 100000000000000) ≤
        52377975513 / 250000000000) ∧
    (2626397961 / 12500000000 ≤
        2 * sinPoly (10584467436411 / 100000000000000) *
          cosPoly (10584467436411 / 100000000000000) ∧
      2 * sinPoly (10584467436411 / 100000000000000) *
          cosPoly (10584467436411 / 100000000000000) ≤
        210111836881 / 1000000000000) ∧
    (210711692603 / 1000000000000 ≤
        2 * sinPoly (10615147052169 / 100000000000000) *
          cosPoly (10615147052169 / 100000000000000) ∧
      2 * sinPoly (10615147052169 / 100000000000000) *
          cosPoly (10615147052169 / 100000000000000) ≤
        52677923151 / 250000000000) ∧
    (211311468993 / 1000000000000 ≤
        2 * sinPoly (5322913333963 / 50000000000000) *
          cosPoly (5322913333963 / 50000000000000) ∧
      2 * sinPoly (5322913333963 / 50000000000000) *
          cosPoly (5322913333963 / 50000000000000) ≤
        105655734497 / 500000000000) ∧
    (105955582913 / 500000000000 ≤
        2 * sinPoly (2669126570921 / 25000000000000) *
          cosPoly (2669126570921 / 25000000000000) ∧
      2 * sinPoly (2669126570921 / 25000000000000) *
          cosPoly (2669126570921 / 25000000000000) ≤
        211911165827 / 1000000000000) ∧
    (53127695719 / 250000000000 ≤
        2 * sinPoly (5353592949721 / 50000000000000) *
          cosPoly (5353592949721 / 50000000000000) ∧
      2 * sinPoly (5353592949721 / 50000000000000) *
          cosPoly (5353592949721 / 50000000000000) ≤
        212510782877 / 1000000000000) ∧
    (53277579979 / 250000000000 ≤
        2 * sinPoly (10737865515199 / 100000000000000) *
          cosPoly (10737865515199 / 100000000000000) ∧
      2 * sinPoly (10737865515199 / 100000000000000) *
          cosPoly (10737865515199 / 100000000000000) ≤
        213110319917 / 1000000000000) ∧
    (42861830613 / 200000000000 ≤
        2 * sinPoly (2159844949343 / 20000000000000) *
          cosPoly (2159844949343 / 20000000000000) ∧
      2 * sinPoly (2159844949343 / 20000000000000) *
          cosPoly (2159844949343 / 20000000000000) ≤
        107154576533 / 500000000000) ∧
    (214608810993 / 1000000000000 ≤
        2 * sinPoly (5407282277297 / 50000000000000) *
          cosPoly (5407282277297 / 50000000000000) ∧
      2 * sinPoly (5407282277297 / 50000000000000) *
          cosPoly (5407282277297 / 50000000000000) ≤
        107304405497 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_331_5120 :
    (201705653427 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (331 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (331 / 5120 : ℚ)) ≤ (50426413357 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 10154952815803 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 331 / 5120) (mid := 10154952815803 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_83_1280 :
    (202306596071 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 1280 : ℚ)) ≤ (25288324509 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 10185632431561 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 1280) (mid := 10185632431561 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_333_5120 :
    (202907462547 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (333 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (333 / 5120 : ℚ)) ≤ (50726865637 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 5108156023659 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 333 / 5120) (mid := 5108156023659 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_167_2560 :
    (20350825263 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (167 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (167 / 2560 : ℚ)) ≤ (203508252631 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 2561747915769 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 167 / 2560) (mid := 2561747915769 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_67_1024 :
    (51027241523 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 1024 : ℚ)) ≤ (204108966093 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 5138835639417 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 1024) (mid := 5138835639417 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_17_256 :
    (3236115253 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 256 : ℚ)) ≤ (207111376193 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 5215534678811 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 256) (mid := 5215534678811 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_171_2560 :
    (104155897989 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 2560 : ℚ)) ≤ (208311795979 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 5246214294569 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 2560) (mid := 5246214294569 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_43_640 :
    (209511902051 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 640 : ℚ)) ≤ (52377975513 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 10553787820653 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 640) (mid := 10553787820653 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_69_1024 :
    (2626397961 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 1024 : ℚ)) ≤ (210111836881 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 10584467436411 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 1024) (mid := 10584467436411 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_173_2560 :
    (210711692603 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 2560 : ℚ)) ≤ (52677923151 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 10615147052169 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 2560) (mid := 10615147052169 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_347_5120 :
    (211311468993 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (347 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (347 / 5120 : ℚ)) ≤ (105655734497 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 5322913333963 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 347 / 5120) (mid := 5322913333963 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_87_1280 :
    (105955582913 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 1280 : ℚ)) ≤ (211911165827 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 2669126570921 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 1280) (mid := 2669126570921 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_349_5120 :
    (53127695719 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (349 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (349 / 5120 : ℚ)) ≤ (212510782877 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 5353592949721 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 349 / 5120) (mid := 5353592949721 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_35_512 :
    (53277579979 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 512 : ℚ)) ≤ (213110319917 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 10737865515199 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 512) (mid := 10737865515199 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_160 :
    (42861830613 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 160 : ℚ)) ≤ (107154576533 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 2159844949343 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 160) (mid := 2159844949343 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_141_2048 :
    (214608810993 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (141 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (141 / 2048 : ℚ)) ≤ (107304405497 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 5407282277297 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 141 / 2048) (mid := 5407282277297 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_11 :
    (54775310039 / 250000000000 ≤
        2 * sinPoly (11044661672777 / 100000000000000) *
          cosPoly (11044661672777 / 100000000000000) ∧
      2 * sinPoly (11044661672777 / 100000000000000) *
          cosPoly (11044661672777 / 100000000000000) ≤
        219101240157 / 1000000000000) ∧
    (221495311143 / 1000000000000 ≤
        2 * sinPoly (11167380135807 / 100000000000000) *
          cosPoly (11167380135807 / 100000000000000) ∧
      2 * sinPoly (11167380135807 / 100000000000000) *
          cosPoly (11167380135807 / 100000000000000) ≤
        27686913893 / 125000000000) ∧
    (223589029229 / 1000000000000 ≤
        2 * sinPoly (11274758790959 / 100000000000000) *
          cosPoly (11274758790959 / 100000000000000) ∧
      2 * sinPoly (11274758790959 / 100000000000000) *
          cosPoly (11274758790959 / 100000000000000) ≤
        22358902923 / 100000000000) ∧
    (111944023929 / 500000000000 ≤
        2 * sinPoly (5645049299419 / 50000000000000) *
          cosPoly (5645049299419 / 50000000000000) ∧
      2 * sinPoly (5645049299419 / 50000000000000) *
          cosPoly (5645049299419 / 50000000000000) ≤
        223888047859 / 1000000000000) ∧
    (225083911359 / 1000000000000 ≤
        2 * sinPoly (5675728915177 / 50000000000000) *
          cosPoly (5675728915177 / 50000000000000) ∧
      2 * sinPoly (5675728915177 / 50000000000000) *
          cosPoly (5675728915177 / 50000000000000) ≤
        703387223 / 3125000000) ∧
    (56420429027 / 250000000000 ≤
        2 * sinPoly (11382137446111 / 100000000000000) *
          cosPoly (11382137446111 / 100000000000000) ∧
      2 * sinPoly (11382137446111 / 100000000000000) *
          cosPoly (11382137446111 / 100000000000000) ≤
        225681716109 / 1000000000000) ∧
    (14142464743 / 62500000000 ≤
        2 * sinPoly (11412817061869 / 100000000000000) *
          cosPoly (11412817061869 / 100000000000000) ∧
      2 * sinPoly (11412817061869 / 100000000000000) *
          cosPoly (11412817061869 / 100000000000000) ≤
        226279435889 / 1000000000000) ∧
    (56719267619 / 250000000000 ≤
        2 * sinPoly (11443496677627 / 100000000000000) *
          cosPoly (11443496677627 / 100000000000000) ∧
      2 * sinPoly (11443496677627 / 100000000000000) *
          cosPoly (11443496677627 / 100000000000000) ≤
        226877070477 / 1000000000000) ∧
    (45494923929 / 200000000000 ≤
        2 * sinPoly (2294835258677 / 20000000000000) *
          cosPoly (2294835258677 / 20000000000000) ∧
      2 * sinPoly (2294835258677 / 20000000000000) *
          cosPoly (2294835258677 / 20000000000000) ≤
        113737309823 / 500000000000) ∧
    (22807208317 / 100000000000 ≤
        2 * sinPoly (5752427954571 / 50000000000000) *
          cosPoly (5752427954571 / 50000000000000) ∧
      2 * sinPoly (5752427954571 / 50000000000000) *
          cosPoly (5752427954571 / 50000000000000) ≤
        228072083171 / 1000000000000) ∧
    (57167365207 / 250000000000 ≤
        2 * sinPoly (115355355249 / 1000000000000) *
          cosPoly (115355355249 / 1000000000000) ∧
      2 * sinPoly (115355355249 / 1000000000000) *
          cosPoly (115355355249 / 1000000000000) ≤
        228669460829 / 1000000000000) ∧
    (5746598941 / 25000000000 ≤
        2 * sinPoly (2319378951283 / 20000000000000) *
          cosPoly (2319378951283 / 20000000000000) ∧
      2 * sinPoly (2319378951283 / 20000000000000) *
          cosPoly (2319378951283 / 20000000000000) ≤
        229863957641 / 1000000000000) ∧
    (5776452707 / 25000000000 ≤
        2 * sinPoly (11658253987931 / 100000000000000) *
          cosPoly (11658253987931 / 100000000000000) ∧
      2 * sinPoly (11658253987931 / 100000000000000) *
          cosPoly (11658253987931 / 100000000000000) ≤
        231058108281 / 1000000000000) ∧
    (46689072771 / 200000000000 ≤
        2 * sinPoly (5890486225481 / 50000000000000) *
          cosPoly (5890486225481 / 50000000000000) ∧
      2 * sinPoly (5890486225481 / 50000000000000) *
          cosPoly (5890486225481 / 50000000000000) ≤
        14590335241 / 62500000000) ∧
    (234041958583 / 1000000000000 ≤
        2 * sinPoly (11811652066719 / 100000000000000) *
          cosPoly (11811652066719 / 100000000000000) ∧
      2 * sinPoly (11811652066719 / 100000000000000) *
          cosPoly (11811652066719 / 100000000000000) ≤
        29255244823 / 125000000000) ∧
    (46927693039 / 200000000000 ≤
        2 * sinPoly (11842331682477 / 100000000000000) *
          cosPoly (11842331682477 / 100000000000000) ∧
      2 * sinPoly (11842331682477 / 100000000000000) *
          cosPoly (11842331682477 / 100000000000000) ≤
        58659616299 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_9_128 :
    (54775310039 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (9 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (9 / 128 : ℚ)) ≤ (219101240157 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11044661672777 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 9 / 128) (mid := 11044661672777 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_91_1280 :
    (221495311143 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 1280 : ℚ)) ≤ (27686913893 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11167380135807 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 1280) (mid := 11167380135807 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_147_2048 :
    (223589029229 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 2048 : ℚ)) ≤ (22358902923 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11274758790959 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 2048) (mid := 11274758790959 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_23_320 :
    (111944023929 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 320 : ℚ)) ≤ (223888047859 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 5645049299419 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 320) (mid := 5645049299419 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_37_512 :
    (225083911359 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 512 : ℚ)) ≤ (703387223 / 3125000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 5675728915177 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 512) (mid := 5675728915177 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_371_5120 :
    (56420429027 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (371 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (371 / 5120 : ℚ)) ≤ (225681716109 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11382137446111 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 371 / 5120) (mid := 11382137446111 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_93_1280 :
    (14142464743 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 1280 : ℚ)) ≤ (226279435889 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11412817061869 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 1280) (mid := 11412817061869 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_373_5120 :
    (56719267619 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (373 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (373 / 5120 : ℚ)) ≤ (226877070477 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11443496677627 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 373 / 5120) (mid := 11443496677627 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_187_2560 :
    (45494923929 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 2560 : ℚ)) ≤ (113737309823 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 2294835258677 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 2560) (mid := 2294835258677 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_75_1024 :
    (22807208317 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (75 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (75 / 1024 : ℚ)) ≤ (228072083171 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 5752427954571 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 75 / 1024) (mid := 5752427954571 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_47_640 :
    (57167365207 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 640 : ℚ)) ≤ (228669460829 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 115355355249 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 640) (mid := 115355355249 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_189_2560 :
    (5746598941 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 2560 : ℚ)) ≤ (229863957641 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 2319378951283 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 2560) (mid := 2319378951283 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_256 :
    (5776452707 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 256 : ℚ)) ≤ (231058108281 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11658253987931 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 256) (mid := 11658253987931 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_40 :
    (46689072771 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 40 : ℚ)) ≤ (14590335241 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 5890486225481 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 40) (mid := 5890486225481 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_77_1024 :
    (234041958583 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 1024 : ℚ)) ≤ (29255244823 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11811652066719 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 1024) (mid := 11811652066719 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_193_2560 :
    (46927693039 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (193 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (193 / 2560 : ℚ)) ≤ (58659616299 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 11842331682477 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 193 / 2560) (mid := 11842331682477 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
