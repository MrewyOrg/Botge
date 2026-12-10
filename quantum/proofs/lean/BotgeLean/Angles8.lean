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
    (294140774111 / 500000000000 ≤
        2 * sinPoly (3930825768957 / 12500000000000) *
          cosPoly (3930825768957 / 12500000000000) ∧
      2 * sinPoly (3930825768957 / 12500000000000) *
          cosPoly (3930825768957 / 12500000000000) ≤
        588281548223 / 1000000000000) ∧
    (588777622667 / 1000000000000 ≤
        2 * sinPoly (31477285767413 / 100000000000000) *
          cosPoly (31477285767413 / 100000000000000) ∧
      2 * sinPoly (31477285767413 / 100000000000000) *
          cosPoly (31477285767413 / 100000000000000) ≤
        147194405667 / 250000000000) ∧
    (7365918443 / 12500000000 ≤
        2 * sinPoly (31507965383171 / 100000000000000) *
          cosPoly (31507965383171 / 100000000000000) ∧
      2 * sinPoly (31507965383171 / 100000000000000) *
          cosPoly (31507965383171 / 100000000000000) ≤
        589273475441 / 1000000000000) ∧
    (589769106353 / 1000000000000 ≤
        2 * sinPoly (31538644998929 / 100000000000000) *
          cosPoly (31538644998929 / 100000000000000) ∧
      2 * sinPoly (31538644998929 / 100000000000000) *
          cosPoly (31538644998929 / 100000000000000) ≤
        294884553177 / 500000000000) ∧
    (295132257611 / 500000000000 ≤
        2 * sinPoly (15784662307343 / 50000000000000) *
          cosPoly (15784662307343 / 50000000000000) ∧
      2 * sinPoly (15784662307343 / 50000000000000) *
          cosPoly (15784662307343 / 50000000000000) ≤
        590264515223 / 1000000000000) ∧
    (295379850929 / 500000000000 ≤
        2 * sinPoly (7900001057611 / 25000000000000) *
          cosPoly (7900001057611 / 25000000000000) ∧
      2 * sinPoly (7900001057611 / 25000000000000) *
          cosPoly (7900001057611 / 25000000000000) ≤
        590759701859 / 1000000000000) ∧
    (295998347481 / 500000000000 ≤
        2 * sinPoly (15838351634919 / 50000000000000) *
          cosPoly (15838351634919 / 50000000000000) ∧
      2 * sinPoly (15838351634919 / 50000000000000) *
          cosPoly (15838351634919 / 50000000000000) ≤
        591996694963 / 1000000000000) ∧
    (148924826123 / 250000000000 ≤
        2 * sinPoly (31906800388021 / 100000000000000) *
          cosPoly (31906800388021 / 100000000000000) ∧
      2 * sinPoly (31906800388021 / 100000000000000) *
          cosPoly (31906800388021 / 100000000000000) ≤
        595699304493 / 1000000000000) ∧
    (749236623 / 1250000000 ≤
        2 * sinPoly (8034224376551 / 25000000000000) *
          cosPoly (8034224376551 / 25000000000000) ∧
      2 * sinPoly (8034224376551 / 25000000000000) *
          cosPoly (8034224376551 / 25000000000000) ≤
        599389298401 / 1000000000000) ∧
    (599634847523 / 1000000000000 ≤
        2 * sinPoly (32152237314083 / 100000000000000) *
          cosPoly (32152237314083 / 100000000000000) ∧
      2 * sinPoly (32152237314083 / 100000000000000) *
          cosPoly (32152237314083 / 100000000000000) ≤
        149908711881 / 250000000000) ∧
    (600616479383 / 1000000000000 ≤
        2 * sinPoly (16106798272799 / 50000000000000) *
          cosPoly (16106798272799 / 50000000000000) ∧
      2 * sinPoly (16106798272799 / 50000000000000) *
          cosPoly (16106798272799 / 50000000000000) ≤
        75077059923 / 125000000000) ∧
    (150276739053 / 250000000000 ≤
        2 * sinPoly (8061069040339 / 25000000000000) *
          cosPoly (8061069040339 / 25000000000000) ∧
      2 * sinPoly (8061069040339 / 25000000000000) *
          cosPoly (8061069040339 / 25000000000000) ≤
        601106956213 / 1000000000000) ∧
    (300798603363 / 500000000000 ≤
        2 * sinPoly (16137477888557 / 50000000000000) *
          cosPoly (16137477888557 / 50000000000000) ∧
      2 * sinPoly (16137477888557 / 50000000000000) *
          cosPoly (16137477888557 / 50000000000000) ≤
        601597206727 / 1000000000000) ∧
    (301043615371 / 500000000000 ≤
        2 * sinPoly (4038204424109 / 12500000000000) *
          cosPoly (4038204424109 / 12500000000000) ∧
      2 * sinPoly (4038204424109 / 12500000000000) *
          cosPoly (4038204424109 / 12500000000000) ≤
        602087230743 / 1000000000000) ∧
    (24103081123 / 40000000000 ≤
        2 * sinPoly (32336315008629 / 100000000000000) *
          cosPoly (32336315008629 / 100000000000000) ∧
      2 * sinPoly (32336315008629 / 100000000000000) *
          cosPoly (32336315008629 / 100000000000000) ≤
        150644257019 / 250000000000) ∧
    (30153329927 / 50000000000 ≤
        2 * sinPoly (32366994624387 / 100000000000000) *
          cosPoly (32366994624387 / 100000000000000) ∧
      2 * sinPoly (32366994624387 / 100000000000000) *
          cosPoly (32366994624387 / 100000000000000) ≤
        603066598541 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_205_1024 :
    (294140774111 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (205 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (205 / 1024 : ℚ)) ≤ (588281548223 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 3930825768957 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 205 / 1024) (mid := 3930825768957 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_513_2560 :
    (588777622667 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (513 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (513 / 2560 : ℚ)) ≤ (147194405667 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 31477285767413 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 513 / 2560) (mid := 31477285767413 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1027_5120 :
    (7365918443 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1027 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1027 / 5120 : ℚ)) ≤ (589273475441 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 31507965383171 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1027 / 5120) (mid := 31507965383171 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_257_1280 :
    (589769106353 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (257 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (257 / 1280 : ℚ)) ≤ (294884553177 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 31538644998929 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 257 / 1280) (mid := 31538644998929 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1029_5120 :
    (295132257611 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1029 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1029 / 5120 : ℚ)) ≤ (590264515223 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 15784662307343 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1029 / 5120) (mid := 15784662307343 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_103_512 :
    (295379850929 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 512 : ℚ)) ≤ (590759701859 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 7900001057611 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 512) (mid := 7900001057611 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_413_2048 :
    (295998347481 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (413 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (413 / 2048 : ℚ)) ≤ (591996694963 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 15838351634919 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 413 / 2048) (mid := 15838351634919 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_13_64 :
    (148924826123 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 64 : ℚ)) ≤ (595699304493 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 31906800388021 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 64) (mid := 31906800388021 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_419_2048 :
    (749236623 / 1250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (419 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (419 / 2048 : ℚ)) ≤ (599389298401 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 8034224376551 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 419 / 2048) (mid := 8034224376551 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_131_640 :
    (599634847523 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 640 : ℚ)) ≤ (149908711881 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 32152237314083 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 640) (mid := 32152237314083 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_105_512 :
    (600616479383 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (105 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (105 / 512 : ℚ)) ≤ (75077059923 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 16106798272799 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 105 / 512) (mid := 16106798272799 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1051_5120 :
    (150276739053 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1051 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1051 / 5120 : ℚ)) ≤ (601106956213 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 8061069040339 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1051 / 5120) (mid := 8061069040339 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_263_1280 :
    (300798603363 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (263 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (263 / 1280 : ℚ)) ≤ (601597206727 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 16137477888557 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 263 / 1280) (mid := 16137477888557 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1053_5120 :
    (301043615371 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1053 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1053 / 5120 : ℚ)) ≤ (602087230743 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 4038204424109 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1053 / 5120) (mid := 4038204424109 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_527_2560 :
    (24103081123 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (527 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (527 / 2560 : ℚ)) ≤ (150644257019 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 32336315008629 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 527 / 2560) (mid := 32336315008629 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_211_1024 :
    (30153329927 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 1024 : ℚ)) ≤ (603066598541 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_32
  refine sin_interval (mid := 32366994624387 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 1024) (mid := 32366994624387 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_33 :
    (603555941953 / 1000000000000 ≤
        2 * sinPoly (6479534848029 / 20000000000000) *
          cosPoly (6479534848029 / 20000000000000) ∧
      2 * sinPoly (6479534848029 / 20000000000000) *
          cosPoly (6479534848029 / 20000000000000) ≤
        301777970977 / 500000000000) ∧
    (151377760351 / 250000000000 ≤
        2 * sinPoly (4065049087897 / 12500000000000) *
          cosPoly (4065049087897 / 12500000000000) ∧
      2 * sinPoly (4065049087897 / 12500000000000) *
          cosPoly (4065049087897 / 12500000000000) ≤
        121102208281 / 200000000000) ∧
    (18952725751 / 31250000000 ≤
        2 * sinPoly (32581751934691 / 100000000000000) *
          cosPoly (32581751934691 / 100000000000000) ∧
      2 * sinPoly (32581751934691 / 100000000000000) *
          cosPoly (32581751934691 / 100000000000000) ≤
        606487224033 / 1000000000000) ∧
    (607462493301 / 1000000000000 ≤
        2 * sinPoly (16321555583103 / 50000000000000) *
          cosPoly (16321555583103 / 50000000000000) ∧
      2 * sinPoly (16321555583103 / 50000000000000) *
          cosPoly (16321555583103 / 50000000000000) ≤
        303731246651 / 500000000000) ∧
    (607949784967 / 1000000000000 ≤
        2 * sinPoly (8168447695491 / 25000000000000) *
          cosPoly (8168447695491 / 25000000000000) ∧
      2 * sinPoly (8168447695491 / 25000000000000) *
          cosPoly (8168447695491 / 25000000000000) ≤
        75993723121 / 125000000000) ∧
    (608436847743 / 1000000000000 ≤
        2 * sinPoly (16352235198861 / 50000000000000) *
          cosPoly (16352235198861 / 50000000000000) ∧
      2 * sinPoly (16352235198861 / 50000000000000) *
          cosPoly (16352235198861 / 50000000000000) ≤
        4753412873 / 7812500000) ∧
    (121784736289 / 200000000000 ≤
        2 * sinPoly (818378750337 / 2500000000000) *
          cosPoly (818378750337 / 2500000000000) ∧
      2 * sinPoly (818378750337 / 2500000000000) *
          cosPoly (818378750337 / 2500000000000) ≤
        304461840723 / 500000000000) ∧
    (60941028589 / 100000000000 ≤
        2 * sinPoly (32765829629237 / 100000000000000) *
          cosPoly (32765829629237 / 100000000000000) ∧
      2 * sinPoly (32765829629237 / 100000000000000) *
          cosPoly (32765829629237 / 100000000000000) ≤
        609410285891 / 1000000000000) ∧
    (304948330447 / 500000000000 ≤
        2 * sinPoly (6559301848999 / 20000000000000) *
          cosPoly (6559301848999 / 20000000000000) ∧
      2 * sinPoly (6559301848999 / 20000000000000) *
          cosPoly (6559301848999 / 20000000000000) ≤
        121979332179 / 200000000000) ∧
    (152595701569 / 250000000000 ≤
        2 * sinPoly (32827188860753 / 100000000000000) *
          cosPoly (32827188860753 / 100000000000000) ∧
      2 * sinPoly (32827188860753 / 100000000000000) *
          cosPoly (32827188860753 / 100000000000000) ≤
        610382806277 / 1000000000000) ∧
    (152838601859 / 250000000000 ≤
        2 * sinPoly (8222137023067 / 25000000000000) *
          cosPoly (8222137023067 / 25000000000000) ∧
      2 * sinPoly (8222137023067 / 25000000000000) *
          cosPoly (8222137023067 / 25000000000000) ≤
        611354407437 / 1000000000000) ∧
    (305798581963 / 500000000000 ≤
        2 * sinPoly (32903887900147 / 100000000000000) *
          cosPoly (32903887900147 / 100000000000000) ∧
      2 * sinPoly (32903887900147 / 100000000000000) *
          cosPoly (32903887900147 / 100000000000000) ≤
        611597163927 / 1000000000000) ∧
    (613294846229 / 1000000000000 ≤
        2 * sinPoly (33011266555299 / 100000000000000) *
          cosPoly (33011266555299 / 100000000000000) ∧
      2 * sinPoly (33011266555299 / 100000000000000) *
          cosPoly (33011266555299 / 100000000000000) ≤
        61329484623 / 100000000000) ∧
    (30761579529 / 50000000000 ≤
        2 * sinPoly (3313398501833 / 10000000000000) *
          cosPoly (3313398501833 / 10000000000000) ∧
      2 * sinPoly (3313398501833 / 10000000000000) *
          cosPoly (3313398501833 / 10000000000000) ≤
        615231590581 / 1000000000000) ∧
    (15471324699 / 25000000000 ≤
        2 * sinPoly (33364082136513 / 100000000000000) *
          cosPoly (33364082136513 / 100000000000000) ∧
      2 * sinPoly (33364082136513 / 100000000000000) *
          cosPoly (33364082136513 / 100000000000000) ≤
        618852987961 / 1000000000000) ∧
    (619093949309 / 1000000000000 ≤
        2 * sinPoly (4172427743049 / 12500000000000) *
          cosPoly (4172427743049 / 12500000000000) ∧
      2 * sinPoly (4172427743049 / 12500000000000) *
          cosPoly (4172427743049 / 12500000000000) ≤
        61909394931 / 100000000000) :=
  by
  decide +kernel

theorem sinIv_33_160 :
    (603555941953 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 160 : ℚ)) ≤ (301777970977 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 6479534848029 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 160) (mid := 6479534848029 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_53_256 :
    (151377760351 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 256 : ℚ)) ≤ (121102208281 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 4065049087897 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 256) (mid := 4065049087897 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_531_2560 :
    (18952725751 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (531 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (531 / 2560 : ℚ)) ≤ (606487224033 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 32581751934691 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 531 / 2560) (mid := 32581751934691 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_133_640 :
    (607462493301 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 640 : ℚ)) ≤ (303731246651 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 16321555583103 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 640) (mid := 16321555583103 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_213_1024 :
    (607949784967 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 1024 : ℚ)) ≤ (75993723121 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 8168447695491 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 1024) (mid := 8168447695491 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_533_2560 :
    (608436847743 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (533 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (533 / 2560 : ℚ)) ≤ (4753412873 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 16352235198861 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 533 / 2560) (mid := 16352235198861 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1067_5120 :
    (121784736289 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1067 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1067 / 5120 : ℚ)) ≤ (304461840723 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 818378750337 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1067 / 5120) (mid := 818378750337 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_267_1280 :
    (60941028589 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (267 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (267 / 1280 : ℚ)) ≤ (609410285891 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 32765829629237 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 267 / 1280) (mid := 32765829629237 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1069_5120 :
    (304948330447 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1069 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1069 / 5120 : ℚ)) ≤ (121979332179 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 6559301848999 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1069 / 5120) (mid := 6559301848999 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_107_512 :
    (152595701569 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 512 : ℚ)) ≤ (610382806277 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 32827188860753 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 512) (mid := 32827188860753 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_320 :
    (152838601859 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 320 : ℚ)) ≤ (611354407437 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 8222137023067 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 320) (mid := 8222137023067 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_429_2048 :
    (305798581963 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (429 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (429 / 2048 : ℚ)) ≤ (611597163927 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 32903887900147 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 429 / 2048) (mid := 32903887900147 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_269_1280 :
    (613294846229 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 1280 : ℚ)) ≤ (61329484623 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 33011266555299 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 1280) (mid := 33011266555299 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_128 :
    (30761579529 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 128 : ℚ)) ≤ (615231590581 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 3313398501833 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 128) (mid := 3313398501833 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_435_2048 :
    (15471324699 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (435 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (435 / 2048 : ℚ)) ≤ (618852987961 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 33364082136513 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 435 / 2048) (mid := 33364082136513 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_17_80 :
    (619093949309 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 80 : ℚ)) ≤ (61909394931 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_33
  refine sin_interval (mid := 4172427743049 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 80) (mid := 4172427743049 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_34 :
    (620057211763 / 1000000000000 ≤
        2 * sinPoly (33440781175907 / 100000000000000) *
          cosPoly (33440781175907 / 100000000000000) ∧
      2 * sinPoly (33440781175907 / 100000000000000) *
          cosPoly (33440781175907 / 100000000000000) ≤
        155014302941 / 250000000000) ∧
    (620538492907 / 1000000000000 ≤
        2 * sinPoly (6694292158333 / 20000000000000) *
          cosPoly (6694292158333 / 20000000000000) ∧
      2 * sinPoly (6694292158333 / 20000000000000) *
          cosPoly (6694292158333 / 20000000000000) ≤
        155134623227 / 250000000000) ∧
    (621019540421 / 1000000000000 ≤
        2 * sinPoly (16751070203711 / 50000000000000) *
          cosPoly (16751070203711 / 50000000000000) ∧
      2 * sinPoly (16751070203711 / 50000000000000) *
          cosPoly (16751070203711 / 50000000000000) ≤
        310509770211 / 500000000000) ∧
    (155375088531 / 250000000000 ≤
        2 * sinPoly (1676641001159 / 5000000000000) *
          cosPoly (1676641001159 / 5000000000000) ∧
      2 * sinPoly (1676641001159 / 5000000000000) *
          cosPoly (1676641001159 / 5000000000000) ≤
        4972002833 / 8000000000) ∧
    (155495233459 / 250000000000 ≤
        2 * sinPoly (16781749819469 / 50000000000000) *
          cosPoly (16781749819469 / 50000000000000) ∧
      2 * sinPoly (16781749819469 / 50000000000000) *
          cosPoly (16781749819469 / 50000000000000) ≤
        621980933837 / 1000000000000) ∧
    (311230639687 / 500000000000 ≤
        2 * sinPoly (4199272406837 / 12500000000000) *
          cosPoly (4199272406837 / 12500000000000) ∧
      2 * sinPoly (4199272406837 / 12500000000000) *
          cosPoly (4199272406837 / 12500000000000) ≤
        995938047 / 1600000000) ∧
    (311470695279 / 500000000000 ≤
        2 * sinPoly (33624858870453 / 100000000000000) *
          cosPoly (33624858870453 / 100000000000000) ∧
      2 * sinPoly (33624858870453 / 100000000000000) *
          cosPoly (33624858870453 / 100000000000000) ≤
        622941390559 / 1000000000000) ∧
    (311950454571 / 500000000000 ≤
        2 * sinPoly (33686218101969 / 100000000000000) *
          cosPoly (33686218101969 / 100000000000000) ∧
      2 * sinPoly (33686218101969 / 100000000000000) *
          cosPoly (33686218101969 / 100000000000000) ≤
        623900909143 / 1000000000000) ∧
    (312429744071 / 500000000000 ≤
        2 * sinPoly (8436894333371 / 25000000000000) *
          cosPoly (8436894333371 / 25000000000000) ∧
      2 * sinPoly (8436894333371 / 25000000000000) *
          cosPoly (8436894333371 / 25000000000000) ≤
        624859488143 / 1000000000000) ∧
    (626773821619 / 1000000000000 ≤
        2 * sinPoly (6774059159303 / 20000000000000) *
          cosPoly (6774059159303 / 20000000000000) ∧
      2 * sinPoly (6774059159303 / 20000000000000) *
          cosPoly (6774059159303 / 20000000000000) ≤
        31338691081 / 50000000000) ∧
    (125450363099 / 200000000000 ≤
        2 * sinPoly (33900975412273 / 100000000000000) *
          cosPoly (33900975412273 / 100000000000000) ∧
      2 * sinPoly (33900975412273 / 100000000000000) *
          cosPoly (33900975412273 / 100000000000000) ≤
        78406476937 / 125000000000) ∧
    (627729573213 / 1000000000000 ≤
        2 * sinPoly (3393165502803 / 10000000000000) *
          cosPoly (3393165502803 / 10000000000000) ∧
      2 * sinPoly (3393165502803 / 10000000000000) *
          cosPoly (3393165502803 / 10000000000000) ≤
        313864786607 / 500000000000) ∧
    (314103547297 / 500000000000 ≤
        2 * sinPoly (8490583660947 / 25000000000000) *
          cosPoly (8490583660947 / 25000000000000) ∧
      2 * sinPoly (8490583660947 / 25000000000000) *
          cosPoly (8490583660947 / 25000000000000) ≤
        125641418919 / 200000000000) ∧
    (628684379457 / 1000000000000 ≤
        2 * sinPoly (16996507129773 / 50000000000000) *
          cosPoly (16996507129773 / 50000000000000) ∧
      2 * sinPoly (16996507129773 / 50000000000000) *
          cosPoly (16996507129773 / 50000000000000) ≤
        314342189729 / 500000000000) ∧
    (78645178453 / 125000000000 ≤
        2 * sinPoly (4252961734413 / 12500000000000) *
          cosPoly (4252961734413 / 12500000000000) ∧
      2 * sinPoly (4252961734413 / 12500000000000) *
          cosPoly (4252961734413 / 12500000000000) ≤
        5033291421 / 8000000000) ∧
    (314819119457 / 500000000000 ≤
        2 * sinPoly (34054373491061 / 100000000000000) *
          cosPoly (34054373491061 / 100000000000000) ∧
      2 * sinPoly (34054373491061 / 100000000000000) *
          cosPoly (34054373491061 / 100000000000000) ≤
        125927647783 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_109_512 :
    (620057211763 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 512 : ℚ)) ≤ (155014302941 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 33440781175907 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 512) (mid := 33440781175907 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1091_5120 :
    (620538492907 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1091 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1091 / 5120 : ℚ)) ≤ (155134623227 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 6694292158333 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1091 / 5120) (mid := 6694292158333 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_273_1280 :
    (621019540421 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (273 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (273 / 1280 : ℚ)) ≤ (310509770211 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 16751070203711 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 273 / 1280) (mid := 16751070203711 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_1093_5120 :
    (155375088531 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1093 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1093 / 5120 : ℚ)) ≤ (4972002833 / 8000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 1676641001159 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1093 / 5120) (mid := 1676641001159 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_547_2560 :
    (155495233459 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (547 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (547 / 2560 : ℚ)) ≤ (621980933837 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 16781749819469 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 547 / 2560) (mid := 16781749819469 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_219_1024 :
    (311230639687 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (219 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (219 / 1024 : ℚ)) ≤ (995938047 / 1600000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 4199272406837 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 219 / 1024) (mid := 4199272406837 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_137_640 :
    (311470695279 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (137 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (137 / 640 : ℚ)) ≤ (622941390559 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 33624858870453 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 137 / 640) (mid := 33624858870453 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_549_2560 :
    (311950454571 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (549 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (549 / 2560 : ℚ)) ≤ (623900909143 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 33686218101969 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 549 / 2560) (mid := 33686218101969 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_55_256 :
    (312429744071 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (55 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (55 / 256 : ℚ)) ≤ (624859488143 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 8436894333371 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 55 / 256) (mid := 8436894333371 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_69_320 :
    (626773821619 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 320 : ℚ)) ≤ (31338691081 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 6774059159303 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 320) (mid := 6774059159303 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_221_1024 :
    (125450363099 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (221 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (221 / 1024 : ℚ)) ≤ (78406476937 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 33900975412273 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 221 / 1024) (mid := 33900975412273 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_553_2560 :
    (627729573213 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (553 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (553 / 2560 : ℚ)) ≤ (313864786607 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 3393165502803 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 553 / 2560) (mid := 3393165502803 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1107_5120 :
    (314103547297 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1107 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1107 / 5120 : ℚ)) ≤ (125641418919 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 8490583660947 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1107 / 5120) (mid := 8490583660947 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_277_1280 :
    (628684379457 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (277 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (277 / 1280 : ℚ)) ≤ (314342189729 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 16996507129773 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 277 / 1280) (mid := 16996507129773 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1109_5120 :
    (78645178453 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1109 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1109 / 5120 : ℚ)) ≤ (5033291421 / 8000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 4252961734413 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1109 / 5120) (mid := 4252961734413 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_111_512 :
    (314819119457 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (111 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (111 / 512 : ℚ)) ≤ (125927647783 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_34
  refine sin_interval (mid := 34054373491061 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 111 / 512) (mid := 34054373491061 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_35 :
    (157707307407 / 250000000000 ≤
        2 * sinPoly (4266384066307 / 12500000000000) *
          cosPoly (4266384066307 / 12500000000000) ∧
      2 * sinPoly (4266384066307 / 12500000000000) *
          cosPoly (4266384066307 / 12500000000000) ≤
        630829229629 / 1000000000000) ∧
    (634393284163 / 1000000000000 ≤
        2 * sinPoly (17180584824319 / 50000000000000) *
          cosPoly (17180584824319 / 50000000000000) ∧
      2 * sinPoly (17180584824319 / 50000000000000) *
          cosPoly (17180584824319 / 50000000000000) ≤
        158598321041 / 250000000000) ∧
    (637943903621 / 1000000000000 ≤
        2 * sinPoly (34591266766821 / 100000000000000) *
          cosPoly (34591266766821 / 100000000000000) ∧
      2 * sinPoly (34591266766821 / 100000000000000) *
          cosPoly (34591266766821 / 100000000000000) ≤
        318971951811 / 500000000000) ∧
    (639124444863 / 1000000000000 ≤
        2 * sinPoly (6933593161243 / 20000000000000) *
          cosPoly (6933593161243 / 20000000000000) ∧
      2 * sinPoly (6933593161243 / 20000000000000) *
          cosPoly (6933593161243 / 20000000000000) ≤
        9986319451 / 15625000000) ∧
    (639596240417 / 1000000000000 ≤
        2 * sinPoly (34698645421973 / 100000000000000) *
          cosPoly (34698645421973 / 100000000000000) ∧
      2 * sinPoly (34698645421973 / 100000000000000) *
          cosPoly (34698645421973 / 100000000000000) ≤
        319798120209 / 500000000000) ∧
    (640067795167 / 1000000000000 ≤
        2 * sinPoly (34729325037731 / 100000000000000) *
          cosPoly (34729325037731 / 100000000000000) ∧
      2 * sinPoly (34729325037731 / 100000000000000) *
          cosPoly (34729325037731 / 100000000000000) ≤
        20002118599 / 31250000000) ∧
    (640539108933 / 1000000000000 ≤
        2 * sinPoly (34760004653489 / 100000000000000) *
          cosPoly (34760004653489 / 100000000000000) ∧
      2 * sinPoly (34760004653489 / 100000000000000) *
          cosPoly (34760004653489 / 100000000000000) ≤
        320269554467 / 500000000000) ∧
    (641010181539 / 1000000000000 ≤
        2 * sinPoly (17395342134623 / 50000000000000) *
          cosPoly (17395342134623 / 50000000000000) ∧
      2 * sinPoly (17395342134623 / 50000000000000) *
          cosPoly (17395342134623 / 50000000000000) ≤
        32050509077 / 50000000000) ∧
    (80185126601 / 125000000000 ≤
        2 * sinPoly (8705340971251 / 25000000000000) *
          cosPoly (8705340971251 / 25000000000000) ∧
      2 * sinPoly (8705340971251 / 25000000000000) *
          cosPoly (8705340971251 / 25000000000000) ≤
        641481012809 / 1000000000000) ∧
    (643831542889 / 1000000000000 ≤
        2 * sinPoly (34974761963793 / 100000000000000) *
          cosPoly (34974761963793 / 100000000000000) ∧
      2 * sinPoly (34974761963793 / 100000000000000) *
          cosPoly (34974761963793 / 100000000000000) ≤
        64383154289 / 100000000000) ∧
    (322385029681 / 500000000000 ≤
        2 * sinPoly (8759030298827 / 25000000000000) *
          cosPoly (8759030298827 / 25000000000000) ∧
      2 * sinPoly (8759030298827 / 25000000000000) *
          cosPoly (8759030298827 / 25000000000000) ≤
        644770059363 / 1000000000000) ∧
    (645707604823 / 1000000000000 ≤
        2 * sinPoly (35097480426823 / 100000000000000) *
          cosPoly (35097480426823 / 100000000000000) ∧
      2 * sinPoly (35097480426823 / 100000000000000) *
          cosPoly (35097480426823 / 100000000000000) ≤
        80713450603 / 125000000000) ∧
    (646176012983 / 1000000000000 ≤
        2 * sinPoly (35128160042581 / 100000000000000) *
          cosPoly (35128160042581 / 100000000000000) ∧
      2 * sinPoly (35128160042581 / 100000000000000) *
          cosPoly (35128160042581 / 100000000000000) ≤
        80772001623 / 125000000000) ∧
    (32332208893 / 50000000000 ≤
        2 * sinPoly (35158839658339 / 100000000000000) *
          cosPoly (35158839658339 / 100000000000000) ∧
      2 * sinPoly (35158839658339 / 100000000000000) *
          cosPoly (35158839658339 / 100000000000000) ≤
        646644177861 / 1000000000000) ∧
    (647112099279 / 1000000000000 ≤
        2 * sinPoly (35189519274097 / 100000000000000) *
          cosPoly (35189519274097 / 100000000000000) ∧
      2 * sinPoly (35189519274097 / 100000000000000) *
          cosPoly (35189519274097 / 100000000000000) ≤
        8088901241 / 12500000000) ∧
    (647579777063 / 1000000000000 ≤
        2 * sinPoly (17610099444927 / 50000000000000) *
          cosPoly (17610099444927 / 50000000000000) ∧
      2 * sinPoly (17610099444927 / 50000000000000) *
          cosPoly (17610099444927 / 50000000000000) ≤
        80947472133 / 125000000000) :=
  by
  decide +kernel

theorem sinIv_445_2048 :
    (157707307407 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (445 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (445 / 2048 : ℚ)) ≤ (630829229629 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 4266384066307 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 445 / 2048) (mid := 4266384066307 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_7_32 :
    (634393284163 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 32 : ℚ)) ≤ (158598321041 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 17180584824319 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 32) (mid := 17180584824319 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_451_2048 :
    (637943903621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (451 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (451 / 2048 : ℚ)) ≤ (318971951811 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 34591266766821 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 451 / 2048) (mid := 34591266766821 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_113_512 :
    (639124444863 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 512 : ℚ)) ≤ (9986319451 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 6933593161243 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 512) (mid := 6933593161243 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1131_5120 :
    (639596240417 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1131 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1131 / 5120 : ℚ)) ≤ (319798120209 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 34698645421973 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1131 / 5120) (mid := 34698645421973 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_283_1280 :
    (640067795167 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (283 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (283 / 1280 : ℚ)) ≤ (20002118599 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 34729325037731 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 283 / 1280) (mid := 34729325037731 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1133_5120 :
    (640539108933 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1133 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1133 / 5120 : ℚ)) ≤ (320269554467 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 34760004653489 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1133 / 5120) (mid := 34760004653489 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_567_2560 :
    (641010181539 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (567 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (567 / 2560 : ℚ)) ≤ (32050509077 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 17395342134623 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 567 / 2560) (mid := 17395342134623 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_227_1024 :
    (80185126601 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 1024 : ℚ)) ≤ (641481012809 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 8705340971251 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 1024) (mid := 8705340971251 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_57_256 :
    (643831542889 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 256 : ℚ)) ≤ (64383154289 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 34974761963793 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 256) (mid := 34974761963793 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_571_2560 :
    (322385029681 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (571 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (571 / 2560 : ℚ)) ≤ (644770059363 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 8759030298827 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 571 / 2560) (mid := 8759030298827 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_143_640 :
    (645707604823 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (143 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (143 / 640 : ℚ)) ≤ (80713450603 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 35097480426823 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 143 / 640) (mid := 35097480426823 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_229_1024 :
    (646176012983 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 1024 : ℚ)) ≤ (80772001623 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 35128160042581 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 1024) (mid := 35128160042581 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_573_2560 :
    (32332208893 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (573 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (573 / 2560 : ℚ)) ≤ (646644177861 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 35158839658339 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 573 / 2560) (mid := 35158839658339 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1147_5120 :
    (647112099279 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1147 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1147 / 5120 : ℚ)) ≤ (8088901241 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 35189519274097 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1147 / 5120) (mid := 35189519274097 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_287_1280 :
    (647579777063 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (287 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (287 / 1280 : ℚ)) ≤ (80947472133 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_35
  refine sin_interval (mid := 17610099444927 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 287 / 1280) (mid := 17610099444927 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
