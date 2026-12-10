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
theorem sinCenters_4 :
    (68810060793 / 500000000000 ≤
        2 * sinPoly (1380582709097 / 20000000000000) *
          cosPoly (1380582709097 / 20000000000000) ∧
      2 * sinPoly (1380582709097 / 20000000000000) *
          cosPoly (1380582709097 / 20000000000000) ≤
        137620121587 / 1000000000000) ∧
    (2178799211 / 15625000000 ≤
        2 * sinPoly (6994952392759 / 100000000000000) *
          cosPoly (6994952392759 / 100000000000000) ∧
      2 * sinPoly (6994952392759 / 100000000000000) *
          cosPoly (6994952392759 / 100000000000000) ≤
        27888629901 / 200000000000) ∧
    (35164559833 / 250000000000 ≤
        2 * sinPoly (3528155812137 / 50000000000000) *
          cosPoly (3528155812137 / 50000000000000) ∧
      2 * sinPoly (3528155812137 / 50000000000000) *
          cosPoly (3528155812137 / 50000000000000) ≤
        140658239333 / 1000000000000) ∧
    (142176803519 / 1000000000000 ≤
        2 * sinPoly (1783252665917 / 25000000000000) *
          cosPoly (1783252665917 / 25000000000000) ∧
      2 * sinPoly (1783252665917 / 25000000000000) *
          cosPoly (1783252665917 / 25000000000000) ≤
        444302511 / 3125000000) ∧
    (151281037957 / 1000000000000 ≤
        2 * sinPoly (3796602450017 / 50000000000000) *
          cosPoly (3796602450017 / 50000000000000) ∧
      2 * sinPoly (3796602450017 / 50000000000000) *
          cosPoly (3796602450017 / 50000000000000) ≤
        75640518979 / 500000000000) ∧
    (76398592629 / 500000000000 ≤
        2 * sinPoly (1917475984857 / 25000000000000) *
          cosPoly (1917475984857 / 25000000000000) ∧
      2 * sinPoly (1917475984857 / 25000000000000) *
          cosPoly (1917475984857 / 25000000000000) ≤
        152797185259 / 1000000000000) ∧
    (154009844397 / 1000000000000 ≤
        2 * sinPoly (60400493523 / 781250000000) *
          cosPoly (60400493523 / 781250000000) ∧
      2 * sinPoly (60400493523 / 781250000000) *
          cosPoly (60400493523 / 781250000000) ≤
        77004922199 / 500000000000) ∧
    (77914198827 / 500000000000 ≤
        2 * sinPoly (7823302018217 / 100000000000000) *
          cosPoly (7823302018217 / 100000000000000) ∧
      2 * sinPoly (7823302018217 / 100000000000000) *
          cosPoly (7823302018217 / 100000000000000) ≤
        31165679531 / 200000000000) ∧
    (158858143333 / 1000000000000 ≤
        2 * sinPoly (1595340019401 / 20000000000000) *
          cosPoly (1595340019401 / 20000000000000) ∧
      2 * sinPoly (1595340019401 / 20000000000000) *
          cosPoly (1595340019401 / 20000000000000) ≤
        79429071667 / 500000000000) ∧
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
    (163702614477 / 1000000000000 ≤
        2 * sinPoly (8222137023067 / 100000000000000) *
          cosPoly (8222137023067 / 100000000000000) ∧
      2 * sinPoly (8222137023067 / 100000000000000) *
          cosPoly (8222137023067 / 100000000000000) ≤
        81851307239 / 500000000000) ∧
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
        168543141099 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_45_1024 :
    (68810060793 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 1024 : ℚ)) ≤ (137620121587 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 1380582709097 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 1024) (mid := 1380582709097 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_57_1280 :
    (2178799211 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 1280 : ℚ)) ≤ (27888629901 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 6994952392759 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 1280) (mid := 6994952392759 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_23_512 :
    (35164559833 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 512 : ℚ)) ≤ (140658239333 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 3528155812137 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 512) (mid := 3528155812137 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_93_2048 :
    (142176803519 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 2048 : ℚ)) ≤ (444302511 / 3125000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 1783252665917 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 2048) (mid := 1783252665917 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_99_2048 :
    (151281037957 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (99 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (99 / 2048 : ℚ)) ≤ (75640518979 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 3796602450017 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 99 / 2048) (mid := 3796602450017 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_25_512 :
    (76398592629 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (25 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (25 / 512 : ℚ)) ≤ (152797185259 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 1917475984857 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 25 / 512) (mid := 1917475984857 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_63_1280 :
    (154009844397 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 1280 : ℚ)) ≤ (77004922199 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 60400493523 / 781250000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 1280) (mid := 60400493523 / 781250000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_51_1024 :
    (77914198827 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 1024 : ℚ)) ≤ (31165679531 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 7823302018217 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 1024) (mid := 7823302018217 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_13_256 :
    (158858143333 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 256 : ℚ)) ≤ (79429071667 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 1595340019401 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 256) (mid := 1595340019401 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_33_640 :
    (161280864677 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 640 : ℚ)) ≤ (80640432339 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 2024854640009 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 640) (mid := 2024854640009 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_53_1024 :
    (8094319689 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 1024 : ℚ)) ≤ (161886393781 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 4065049087897 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 1024) (mid := 4065049087897 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_1280 :
    (163702614477 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 1280 : ℚ)) ≤ (81851307239 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 8222137023067 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 1280) (mid := 8222137023067 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_512 :
    (164913120489 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 512 : ℚ)) ≤ (16491312049 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 4141748127291 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 512) (mid := 4141748127291 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_17_320 :
    (33224675629 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 320 : ℚ)) ≤ (83061689073 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 4172427743049 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 320) (mid := 4172427743049 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_2048 :
    (8321295177 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 2048 : ℚ)) ≤ (166425903541 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 8360195293977 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 2048) (mid := 8360195293977 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_69_1280 :
    (84271570549 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 1280 : ℚ)) ≤ (168543141099 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 8467573949129 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 1280) (mid := 8467573949129 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_5 :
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
    (44552973581 / 250000000000 ≤
        2 * sinPoly (2239611950313 / 25000000000000) *
          cosPoly (2239611950313 / 25000000000000) ∧
      2 * sinPoly (2239611950313 / 25000000000000) *
          cosPoly (2239611950313 / 25000000000000) ≤
        7128475773 / 40000000000) ∧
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
    (186055151663 / 1000000000000 ≤
        2 * sinPoly (4678641403051 / 50000000000000) *
          cosPoly (4678641403051 / 50000000000000) ∧
      2 * sinPoly (4678641403051 / 50000000000000) *
          cosPoly (4678641403051 / 50000000000000) ≤
        11628446979 / 62500000000) ∧
    (187863471117 / 1000000000000 ≤
        2 * sinPoly (73822825417 / 781250000000) *
          cosPoly (73822825417 / 781250000000) ∧
      2 * sinPoly (73822825417 / 781250000000) *
          cosPoly (73822825417 / 781250000000) ≤
        93931735559 / 500000000000) ∧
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
        201104634843 / 1000000000000) ∧
    (202306596071 / 1000000000000 ≤
        2 * sinPoly (10185632431561 / 100000000000000) *
          cosPoly (10185632431561 / 100000000000000) ∧
      2 * sinPoly (10185632431561 / 100000000000000) *
          cosPoly (10185632431561 / 100000000000000) ≤
        25288324509 / 125000000000) ∧
    (51027241523 / 250000000000 ≤
        2 * sinPoly (5138835639417 / 50000000000000) *
          cosPoly (5138835639417 / 50000000000000) ∧
      2 * sinPoly (5138835639417 / 50000000000000) *
          cosPoly (5138835639417 / 50000000000000) ≤
        204108966093 / 1000000000000) ∧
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
        210111836881 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_7_128 :
    (4274047219 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 128 : ℚ)) ≤ (170961888761 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 6711165947 / 78125000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 128) (mid := 6711165947 / 78125000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_115_2048 :
    (175494253377 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (115 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (115 / 2048 : ℚ)) ≤ (87747126689 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 4410194765171 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 115 / 2048) (mid := 4410194765171 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_29_512 :
    (44251055103 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 512 : ℚ)) ≤ (177004220413 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 8897088569737 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 512) (mid := 8897088569737 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_73_1280 :
    (44552973581 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 1280 : ℚ)) ≤ (7128475773 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 2239611950313 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 1280) (mid := 2239611950313 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_59_1024 :
    (36004580281 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (59 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (59 / 1024 : ℚ)) ≤ (90011450703 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 362019465941 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 59 / 1024) (mid := 362019465941 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_37_640 :
    (9031321759 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 640 : ℚ)) ≤ (180626435181 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 9081166264283 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 640) (mid := 9081166264283 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_61_1024 :
    (186055151663 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (61 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (61 / 1024 : ℚ)) ≤ (11628446979 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 4678641403051 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 1024) (mid := 4678641403051 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_77_1280 :
    (187863471117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 1280 : ℚ)) ≤ (93931735559 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 73822825417 / 781250000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 1280) (mid := 73822825417 / 781250000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_31_512 :
    (189068664149 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (31 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (31 / 512 : ℚ)) ≤ (3781373283 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 9510680884891 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 31 / 512) (mid := 9510680884891 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_125_2048 :
    (9528737741 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (125 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (125 / 2048 : ℚ)) ≤ (190574754821 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 1917475984857 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 125 / 2048) (mid := 1917475984857 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_131_2048 :
    (199601757621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 2048 : ℚ)) ≤ (99800878811 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 10047574160651 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 2048) (mid := 10047574160651 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_33_512 :
    (100552317421 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 512 : ℚ)) ≤ (201104634843 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 2024854640009 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 512) (mid := 2024854640009 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_83_1280 :
    (202306596071 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 1280 : ℚ)) ≤ (25288324509 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 10185632431561 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 1280) (mid := 10185632431561 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_1024 :
    (51027241523 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 1024 : ℚ)) ≤ (204108966093 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 5138835639417 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 1024) (mid := 5138835639417 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_640 :
    (209511902051 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 640 : ℚ)) ≤ (52377975513 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 10553787820653 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 640) (mid := 10553787820653 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_69_1024 :
    (2626397961 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 1024 : ℚ)) ≤ (210111836881 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 10584467436411 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 1024) (mid := 10584467436411 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_6 :
    (105955582913 / 500000000000 ≤
        2 * sinPoly (2669126570921 / 25000000000000) *
          cosPoly (2669126570921 / 25000000000000) ∧
      2 * sinPoly (2669126570921 / 25000000000000) *
          cosPoly (2669126570921 / 25000000000000) ≤
        211911165827 / 1000000000000) ∧
    (53277579979 / 250000000000 ≤
        2 * sinPoly (10737865515199 / 100000000000000) *
          cosPoly (10737865515199 / 100000000000000) ∧
      2 * sinPoly (10737865515199 / 100000000000000) *
          cosPoly (10737865515199 / 100000000000000) ≤
        213110319917 / 1000000000000) ∧
    (214608810993 / 1000000000000 ≤
        2 * sinPoly (5407282277297 / 50000000000000) *
          cosPoly (5407282277297 / 50000000000000) ∧
      2 * sinPoly (5407282277297 / 50000000000000) *
          cosPoly (5407282277297 / 50000000000000) ≤
        107304405497 / 500000000000) ∧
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
    (14142464743 / 62500000000 ≤
        2 * sinPoly (11412817061869 / 100000000000000) *
          cosPoly (11412817061869 / 100000000000000) ∧
      2 * sinPoly (11412817061869 / 100000000000000) *
          cosPoly (11412817061869 / 100000000000000) ≤
        226279435889 / 1000000000000) ∧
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
    (235831213173 / 1000000000000 ≤
        2 * sinPoly (11903690913993 / 100000000000000) *
          cosPoly (11903690913993 / 100000000000000) ∧
      2 * sinPoly (11903690913993 / 100000000000000) *
          cosPoly (11903690913993 / 100000000000000) ≤
        117915606587 / 500000000000) ∧
    (118511802997 / 500000000000 ≤
        2 * sinPoly (2991262536377 / 25000000000000) *
          cosPoly (2991262536377 / 25000000000000) ∧
      2 * sinPoly (2991262536377 / 25000000000000) *
          cosPoly (2991262536377 / 25000000000000) ≤
        47404721199 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_87_1280 :
    (105955582913 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 1280 : ℚ)) ≤ (211911165827 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 2669126570921 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 1280) (mid := 2669126570921 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_35_512 :
    (53277579979 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 512 : ℚ)) ≤ (213110319917 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 10737865515199 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 512) (mid := 10737865515199 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_141_2048 :
    (214608810993 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (141 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (141 / 2048 : ℚ)) ≤ (107304405497 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 5407282277297 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 141 / 2048) (mid := 5407282277297 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_9_128 :
    (54775310039 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (9 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (9 / 128 : ℚ)) ≤ (219101240157 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 11044661672777 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 9 / 128) (mid := 11044661672777 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_91_1280 :
    (221495311143 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 1280 : ℚ)) ≤ (27686913893 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 11167380135807 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 1280) (mid := 11167380135807 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_147_2048 :
    (223589029229 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 2048 : ℚ)) ≤ (22358902923 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 11274758790959 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 2048) (mid := 11274758790959 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_23_320 :
    (111944023929 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 320 : ℚ)) ≤ (223888047859 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 5645049299419 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 320) (mid := 5645049299419 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_37_512 :
    (225083911359 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 512 : ℚ)) ≤ (703387223 / 3125000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 5675728915177 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 512) (mid := 5675728915177 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_93_1280 :
    (14142464743 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 1280 : ℚ)) ≤ (226279435889 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 11412817061869 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 1280) (mid := 11412817061869 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_75_1024 :
    (22807208317 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (75 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (75 / 1024 : ℚ)) ≤ (228072083171 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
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
  have h := sinCenters_6
  refine sin_interval (mid := 115355355249 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 640) (mid := 115355355249 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_256 :
    (5776452707 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 256 : ℚ)) ≤ (231058108281 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 11658253987931 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 256) (mid := 11658253987931 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_40 :
    (46689072771 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 40 : ℚ)) ≤ (14590335241 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 5890486225481 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 40) (mid := 5890486225481 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_77_1024 :
    (234041958583 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 1024 : ℚ)) ≤ (29255244823 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 11811652066719 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 1024) (mid := 11811652066719 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_97_1280 :
    (235831213173 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 1280 : ℚ)) ≤ (117915606587 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 11903690913993 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 1280) (mid := 11903690913993 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_39_512 :
    (118511802997 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (39 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (39 / 512 : ℚ)) ≤ (47404721199 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 2991262536377 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 39 / 512) (mid := 2991262536377 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_7 :
    (59628398711 / 250000000000 ≤
        2 * sinPoly (6020874592451 / 50000000000000) *
          cosPoly (6020874592451 / 50000000000000) ∧
      2 * sinPoly (6020874592451 / 50000000000000) *
          cosPoly (6020874592451 / 50000000000000) ≤
        47702718969 / 200000000000) ∧
    (247441619167 / 1000000000000 ≤
        2 * sinPoly (3125485855317 / 25000000000000) *
          cosPoly (3125485855317 / 25000000000000) ∧
      2 * sinPoly (3125485855317 / 25000000000000) *
          cosPoly (3125485855317 / 25000000000000) ≤
        7732550599 / 31250000000) ∧
    (49785521149 / 200000000000 ≤
        2 * sinPoly (6289321230331 / 50000000000000) *
          cosPoly (6289321230331 / 50000000000000) ∧
      2 * sinPoly (6289321230331 / 50000000000000) *
          cosPoly (6289321230331 / 50000000000000) ≤
        124463802873 / 500000000000) ∧
    (50023194687 / 200000000000 ≤
        2 * sinPoly (6320000846089 / 50000000000000) *
          cosPoly (6320000846089 / 50000000000000) ∧
      2 * sinPoly (6320000846089 / 50000000000000) *
          cosPoly (6320000846089 / 50000000000000) ≤
        62528993359 / 250000000000) ∧
    (125948909077 / 500000000000 ≤
        2 * sinPoly (12732040539451 / 100000000000000) *
          cosPoly (12732040539451 / 100000000000000) ∧
      2 * sinPoly (12732040539451 / 100000000000000) *
          cosPoly (12732040539451 / 100000000000000) ≤
        50379563631 / 200000000000) ∧
    (50498315403 / 200000000000 ≤
        2 * sinPoly (12762720155209 / 100000000000000) *
          cosPoly (12762720155209 / 100000000000000) ∧
      2 * sinPoly (12762720155209 / 100000000000000) *
          cosPoly (12762720155209 / 100000000000000) ≤
        31561447127 / 125000000000) ∧
    (63716414901 / 250000000000 ≤
        2 * sinPoly (12885438618239 / 100000000000000) *
          cosPoly (12885438618239 / 100000000000000) ∧
      2 * sinPoly (12885438618239 / 100000000000000) *
          cosPoly (12885438618239 / 100000000000000) ≤
        50973131921 / 200000000000) ∧
    (128619103451 / 500000000000 ≤
        2 * sinPoly (1300815708127 / 10000000000000) *
          cosPoly (1300815708127 / 10000000000000) ∧
      2 * sinPoly (1300815708127 / 10000000000000) *
          cosPoly (1300815708127 / 10000000000000) ≤
        257238206903 / 1000000000000) ∧
    (128915551081 / 500000000000 ≤
        2 * sinPoly (3259709174257 / 25000000000000) *
          cosPoly (3259709174257 / 25000000000000) ∧
      2 * sinPoly (3259709174257 / 25000000000000) *
          cosPoly (3259709174257 / 25000000000000) ≤
        257831102163 / 1000000000000) ∧
    (51921840923 / 200000000000 ≤
        2 * sinPoly (13130875544301 / 100000000000000) *
          cosPoly (13130875544301 / 100000000000000) ∧
      2 * sinPoly (13130875544301 / 100000000000000) *
          cosPoly (13130875544301 / 100000000000000) ≤
        32451150577 / 125000000000) ∧
    (52158823583 / 200000000000 ≤
        2 * sinPoly (13192234775817 / 100000000000000) *
          cosPoly (13192234775817 / 100000000000000) ∧
      2 * sinPoly (13192234775817 / 100000000000000) *
          cosPoly (13192234775817 / 100000000000000) ≤
        65198529479 / 250000000000) ∧
    (261978638463 / 1000000000000 ≤
        2 * sinPoly (3313398501833 / 25000000000000) *
          cosPoly (3313398501833 / 25000000000000) ∧
      2 * sinPoly (3313398501833 / 25000000000000) *
          cosPoly (3313398501833 / 25000000000000) ≤
        2046708113 / 7812500000) ∧
    (262274707023 / 1000000000000 ≤
        2 * sinPoly (13268933815211 / 100000000000000) *
          cosPoly (13268933815211 / 100000000000000) ∧
      2 * sinPoly (13268933815211 / 100000000000000) *
          cosPoly (13268933815211 / 100000000000000) ≤
        16392169189 / 62500000000) ∧
    (26434649417 / 100000000000 ≤
        2 * sinPoly (13376312470363 / 100000000000000) *
          cosPoly (13376312470363 / 100000000000000) ∧
      2 * sinPoly (13376312470363 / 100000000000000) *
          cosPoly (13376312470363 / 100000000000000) ≤
        264346494171 / 1000000000000) ∧
    (133356378737 / 500000000000 ≤
        2 * sinPoly (6749515466697 / 50000000000000) *
          cosPoly (6749515466697 / 50000000000000) ∧
      2 * sinPoly (6749515466697 / 50000000000000) *
          cosPoly (6749515466697 / 50000000000000) ≤
        10668510299 / 40000000000) ∧
    (135572579763 / 500000000000 ≤
        2 * sinPoly (1716141006447 / 12500000000000) *
          cosPoly (1716141006447 / 12500000000000) ∧
      2 * sinPoly (1716141006447 / 12500000000000) *
          cosPoly (1716141006447 / 12500000000000) ≤
        271145159527 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_157_2048 :
    (59628398711 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 2048 : ℚ)) ≤ (47702718969 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 6020874592451 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 2048) (mid := 6020874592451 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_163_2048 :
    (247441619167 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 2048 : ℚ)) ≤ (7732550599 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 3125485855317 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 2048) (mid := 3125485855317 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_41_512 :
    (49785521149 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (41 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (41 / 512 : ℚ)) ≤ (124463802873 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 6289321230331 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 41 / 512) (mid := 6289321230331 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_103_1280 :
    (50023194687 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 1280 : ℚ)) ≤ (62528993359 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 6320000846089 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 1280) (mid := 6320000846089 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_83_1024 :
    (125948909077 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 1024 : ℚ)) ≤ (50379563631 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 12732040539451 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 1024) (mid := 12732040539451 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_13_160 :
    (50498315403 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 160 : ℚ)) ≤ (31561447127 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 12762720155209 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 160) (mid := 12762720155209 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_21_256 :
    (63716414901 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 256 : ℚ)) ≤ (50973131921 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 12885438618239 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 256) (mid := 12885438618239 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_53_640 :
    (128619103451 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 640 : ℚ)) ≤ (257238206903 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 1300815708127 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 640) (mid := 1300815708127 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_85_1024 :
    (128915551081 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (85 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (85 / 1024 : ℚ)) ≤ (257831102163 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 3259709174257 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 85 / 1024) (mid := 3259709174257 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_107_1280 :
    (51921840923 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 1280 : ℚ)) ≤ (32451150577 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 13130875544301 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 1280) (mid := 13130875544301 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_512 :
    (52158823583 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 512 : ℚ)) ≤ (65198529479 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 13192234775817 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 512) (mid := 13192234775817 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_320 :
    (261978638463 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 320 : ℚ)) ≤ (2046708113 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 3313398501833 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 320) (mid := 3313398501833 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_173_2048 :
    (262274707023 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 2048 : ℚ)) ≤ (16392169189 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 13268933815211 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 2048) (mid := 13268933815211 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_1280 :
    (26434649417 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 1280 : ℚ)) ≤ (264346494171 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 13376312470363 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 1280) (mid := 13376312470363 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_128 :
    (133356378737 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 128 : ℚ)) ≤ (10668510299 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 6749515466697 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 128) (mid := 6749515466697 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_179_2048 :
    (135572579763 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (179 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (179 / 2048 : ℚ)) ≤ (271145159527 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 1716141006447 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 179 / 2048) (mid := 1716141006447 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
