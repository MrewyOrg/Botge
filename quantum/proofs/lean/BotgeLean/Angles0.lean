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
theorem sinCenters_0 :
    (115048153 / 25000000000 ≤
        2 * sinPoly (230097118183 / 100000000000000) *
          cosPoly (230097118183 / 100000000000000) ∧
      2 * sinPoly (230097118183 / 100000000000000) *
          cosPoly (230097118183 / 100000000000000) ≤
        4601926121 / 1000000000000) ∧
    (6135884649 / 1000000000000 ≤
        2 * sinPoly (306796157577 / 100000000000000) *
          cosPoly (306796157577 / 100000000000000) ∧
      2 * sinPoly (306796157577 / 100000000000000) *
          cosPoly (306796157577 / 100000000000000) ≤
        122717693 / 20000000000) ∧
    (7363041249 / 1000000000000 ≤
        2 * sinPoly (368155389093 / 100000000000000) *
          cosPoly (368155389093 / 100000000000000) ∧
      2 * sinPoly (368155389093 / 100000000000000) *
          cosPoly (368155389093 / 100000000000000) ≤
        5890433 / 800000000) ∧
    (4601877391 / 500000000000 ≤
        2 * sinPoly (230097118183 / 50000000000000) *
          cosPoly (230097118183 / 50000000000000) ∧
      2 * sinPoly (230097118183 / 50000000000000) *
          cosPoly (230097118183 / 50000000000000) ≤
        9203754783 / 1000000000000) ∧
    (14725683311 / 1000000000000 ≤
        2 * sinPoly (147262155637 / 20000000000000) *
          cosPoly (147262155637 / 20000000000000) ∧
      2 * sinPoly (147262155637 / 20000000000000) *
          cosPoly (147262155637 / 20000000000000) ≤
        920355207 / 62500000000) ∧
    (3834801571 / 250000000000 ≤
        2 * sinPoly (766990393943 / 100000000000000) *
          cosPoly (766990393943 / 100000000000000) ∧
      2 * sinPoly (766990393943 / 100000000000000) *
          cosPoly (766990393943 / 100000000000000) ≤
        3067841257 / 200000000000) ∧
    (1717973963 / 100000000000 ≤
        2 * sinPoly (6711165947 / 781250000000) *
          cosPoly (6711165947 / 781250000000) ∧
      2 * sinPoly (6711165947 / 781250000000) *
          cosPoly (6711165947 / 781250000000) ≤
        17179739631 / 1000000000000) ∧
    (3681345981 / 200000000000 ≤
        2 * sinPoly (920388472731 / 100000000000000) *
          cosPoly (920388472731 / 100000000000000) ∧
      2 * sinPoly (920388472731 / 100000000000000) *
          cosPoly (920388472731 / 100000000000000) ≤
        9203364953 / 500000000000) ∧
    (19940428551 / 1000000000000 ≤
        2 * sinPoly (498543756063 / 50000000000000) *
          cosPoly (498543756063 / 50000000000000) ∧
      2 * sinPoly (498543756063 / 50000000000000) *
          cosPoly (498543756063 / 50000000000000) ≤
        2492553569 / 125000000000) ∧
    (12270614261 / 500000000000 ≤
        2 * sinPoly (1227184630309 / 100000000000000) *
          cosPoly (1227184630309 / 100000000000000) ∧
      2 * sinPoly (1227184630309 / 100000000000000) *
          cosPoly (1227184630309 / 100000000000000) ≤
        24541228523 / 1000000000000) ∧
    (1687173887 / 62500000000 ≤
        2 * sinPoly (1349903093339 / 100000000000000) *
          cosPoly (1349903093339 / 100000000000000) ∧
      2 * sinPoly (1349903093339 / 100000000000000) *
          cosPoly (1349903093339 / 100000000000000) ≤
        26994782193 / 1000000000000) ∧
    (7285377191 / 250000000000 ≤
        2 * sinPoly (1457281748491 / 100000000000000) *
          cosPoly (1457281748491 / 100000000000000) ∧
      2 * sinPoly (1457281748491 / 100000000000000) *
          cosPoly (1457281748491 / 100000000000000) ≤
        5828301753 / 200000000000) ∧
    (29448173247 / 1000000000000 ≤
        2 * sinPoly (147262155637 / 10000000000000) *
          cosPoly (147262155637 / 10000000000000) ∧
      2 * sinPoly (147262155637 / 10000000000000) *
          cosPoly (147262155637 / 10000000000000) ≤
        460127707 / 15625000000) ∧
    (3834350397 / 125000000000 ≤
        2 * sinPoly (766990393943 / 50000000000000) *
          cosPoly (766990393943 / 50000000000000) ∧
      2 * sinPoly (766990393943 / 50000000000000) *
          cosPoly (766990393943 / 50000000000000) ≤
        30674803177 / 1000000000000) ∧
    (31901386909 / 1000000000000 ≤
        2 * sinPoly (1595340019401 / 100000000000000) *
          cosPoly (1595340019401 / 100000000000000) ∧
      2 * sinPoly (1595340019401 / 100000000000000) *
          cosPoly (1595340019401 / 100000000000000) ≤
        3190138691 / 100000000000) ∧
    (33741171851 / 1000000000000 ≤
        2 * sinPoly (843689433337 / 50000000000000) *
          cosPoly (843689433337 / 50000000000000) ∧
      2 * sinPoly (843689433337 / 50000000000000) *
          cosPoly (843689433337 / 50000000000000) ≤
        8435292963 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_3_2048 :
    (115048153 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 2048 : ℚ)) ≤ (4601926121 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 230097118183 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 2048) (mid := 230097118183 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1_512 :
    (6135884649 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 512 : ℚ)) ≤ (122717693 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 306796157577 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 512) (mid := 306796157577 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_3_1280 :
    (7363041249 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 1280 : ℚ)) ≤ (5890433 / 800000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 368155389093 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 1280) (mid := 368155389093 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_3_1024 :
    (4601877391 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 1024 : ℚ)) ≤ (9203754783 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 230097118183 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 1024) (mid := 230097118183 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_3_640 :
    (14725683311 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 640 : ℚ)) ≤ (920355207 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 147262155637 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 640) (mid := 147262155637 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_5_1024 :
    (3834801571 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 1024 : ℚ)) ≤ (3067841257 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 766990393943 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 1024) (mid := 766990393943 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_7_1280 :
    (1717973963 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 1280 : ℚ)) ≤ (17179739631 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 6711165947 / 781250000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 1280) (mid := 6711165947 / 781250000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_3_512 :
    (3681345981 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 512 : ℚ)) ≤ (9203364953 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 920388472731 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 512) (mid := 920388472731 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_13_2048 :
    (19940428551 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 2048 : ℚ)) ≤ (2492553569 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 498543756063 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 2048) (mid := 498543756063 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1_128 :
    (12270614261 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 128 : ℚ)) ≤ (24541228523 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 1227184630309 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 128) (mid := 1227184630309 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_1280 :
    (1687173887 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 1280 : ℚ)) ≤ (26994782193 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 1349903093339 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 1280) (mid := 1349903093339 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_2048 :
    (7285377191 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 2048 : ℚ)) ≤ (5828301753 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 1457281748491 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 2048) (mid := 1457281748491 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_320 :
    (29448173247 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 320 : ℚ)) ≤ (460127707 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 147262155637 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 320) (mid := 147262155637 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_5_512 :
    (3834350397 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 512 : ℚ)) ≤ (30674803177 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 766990393943 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 512) (mid := 766990393943 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_1280 :
    (31901386909 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 1280 : ℚ)) ≤ (3190138691 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 1595340019401 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 1280) (mid := 1595340019401 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_1024 :
    (33741171851 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 1024 : ℚ)) ≤ (8435292963 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 843689433337 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 1024) (mid := 843689433337 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_1 :
    (34354408399 / 1000000000000 ≤
        2 * sinPoly (6711165947 / 390625000000) *
          cosPoly (6711165947 / 390625000000) ∧
      2 * sinPoly (6711165947 / 390625000000) *
          cosPoly (6711165947 / 390625000000) ≤
        85886021 / 2500000000) ∧
    (36807222941 / 1000000000000 ≤
        2 * sinPoly (1840776945463 / 100000000000000) *
          cosPoly (1840776945463 / 100000000000000) ∧
      2 * sinPoly (1840776945463 / 100000000000000) *
          cosPoly (1840776945463 / 100000000000000) ≤
        18403611471 / 500000000000) ∧
    (39872927587 / 1000000000000 ≤
        2 * sinPoly (1994175024251 / 100000000000000) *
          cosPoly (1994175024251 / 100000000000000) ∧
      2 * sinPoly (1994175024251 / 100000000000000) *
          cosPoly (1994175024251 / 100000000000000) ≤
        9968231897 / 250000000000) ∧
    (20856086039 / 500000000000 ≤
        2 * sinPoly (521553467881 / 25000000000000) *
          cosPoly (521553467881 / 25000000000000) ∧
      2 * sinPoly (521553467881 / 25000000000000) *
          cosPoly (521553467881 / 25000000000000) ≤
        41712172079 / 1000000000000) ∧
    (21469128467 / 500000000000 ≤
        2 * sinPoly (6711165947 / 312500000000) *
          cosPoly (6711165947 / 312500000000) ∧
      2 * sinPoly (6711165947 / 312500000000) *
          cosPoly (6711165947 / 312500000000) ≤
        8587651387 / 200000000000) ∧
    (22235385927 / 500000000000 ≤
        2 * sinPoly (1112136071217 / 50000000000000) *
          cosPoly (1112136071217 / 50000000000000) ∧
      2 * sinPoly (1112136071217 / 50000000000000) *
          cosPoly (1112136071217 / 50000000000000) ≤
        8894154371 / 200000000000) ∧
    (13415884413 / 250000000000 ≤
        2 * sinPoly (6711165947 / 250000000000) *
          cosPoly (6711165947 / 250000000000) ∧
      2 * sinPoly (6711165947 / 250000000000) *
          cosPoly (6711165947 / 250000000000) ≤
        53663537653 / 1000000000000) ∧
    (55195244349 / 1000000000000 ≤
        2 * sinPoly (1380582709097 / 50000000000000) *
          cosPoly (1380582709097 / 50000000000000) ∧
      2 * sinPoly (1380582709097 / 50000000000000) *
          cosPoly (1380582709097 / 50000000000000) ≤
        1103904887 / 20000000000) ∧
    (28210258183 / 500000000000 ≤
        2 * sinPoly (282252464971 / 10000000000000) *
          cosPoly (282252464971 / 10000000000000) ∧
      2 * sinPoly (282252464971 / 10000000000000) *
          cosPoly (282252464971 / 10000000000000) ≤
        56420516367 / 1000000000000) ∧
    (116516529 / 2000000000 ≤
        2 * sinPoly (2914563496983 / 100000000000000) *
          cosPoly (2914563496983 / 100000000000000) ∧
      2 * sinPoly (2914563496983 / 100000000000000) *
          cosPoly (2914563496983 / 100000000000000) ≤
        58258264501 / 1000000000000) ∧
    (58870803651 / 1000000000000 ≤
        2 * sinPoly (147262155637 / 5000000000000) *
          cosPoly (147262155637 / 5000000000000) ∧
      2 * sinPoly (147262155637 / 5000000000000) *
          cosPoly (147262155637 / 5000000000000) ≤
        14717700913 / 250000000000) ∧
    (30660368151 / 500000000000 ≤
        2 * sinPoly (3067961575771 / 100000000000000) *
          cosPoly (3067961575771 / 100000000000000) ∧
      2 * sinPoly (3067961575771 / 100000000000000) *
          cosPoly (3067961575771 / 100000000000000) ≤
        61320736303 / 1000000000000) ∧
    (63770299561 / 1000000000000 ≤
        2 * sinPoly (1595340019401 / 50000000000000) *
          cosPoly (1595340019401 / 50000000000000) ∧
      2 * sinPoly (1595340019401 / 50000000000000) *
          cosPoly (1595340019401 / 50000000000000) ≤
        31885149781 / 500000000000) ∧
    (64382630929 / 1000000000000 ≤
        2 * sinPoly (20133497841 / 625000000000) *
          cosPoly (20133497841 / 625000000000) ∧
      2 * sinPoly (20133497841 / 625000000000) *
          cosPoly (20133497841 / 625000000000) ≤
        6438263093 / 100000000000) ∧
    (66219478673 / 1000000000000 ≤
        2 * sinPoly (3313398501833 / 100000000000000) *
          cosPoly (3313398501833 / 100000000000000) ∧
      2 * sinPoly (3313398501833 / 100000000000000) *
          cosPoly (3313398501833 / 100000000000000) ≤
        33109739337 / 500000000000) ∧
    (67443919563 / 1000000000000 ≤
        2 * sinPoly (843689433337 / 25000000000000) *
          cosPoly (843689433337 / 25000000000000) ∧
      2 * sinPoly (843689433337 / 25000000000000) *
          cosPoly (843689433337 / 25000000000000) ≤
        16860979891 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_7_640 :
    (34354408399 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 640 : ℚ)) ≤ (85886021 / 2500000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 6711165947 / 390625000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 640) (mid := 6711165947 / 390625000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_3_256 :
    (36807222941 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 256 : ℚ)) ≤ (18403611471 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1840776945463 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 256) (mid := 1840776945463 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_13_1024 :
    (39872927587 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 1024 : ℚ)) ≤ (9968231897 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1994175024251 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 1024) (mid := 1994175024251 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_17_1280 :
    (20856086039 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 1280 : ℚ)) ≤ (41712172079 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 521553467881 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 1280) (mid := 521553467881 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_7_512 :
    (21469128467 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 512 : ℚ)) ≤ (8587651387 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 6711165947 / 312500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 512) (mid := 6711165947 / 312500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_29_2048 :
    (22235385927 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 2048 : ℚ)) ≤ (8894154371 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1112136071217 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 2048) (mid := 1112136071217 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_35_2048 :
    (13415884413 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 2048 : ℚ)) ≤ (53663537653 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 6711165947 / 250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 2048) (mid := 6711165947 / 250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_9_512 :
    (55195244349 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (9 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (9 / 512 : ℚ)) ≤ (1103904887 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1380582709097 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 9 / 512) (mid := 1380582709097 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_23_1280 :
    (28210258183 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 1280 : ℚ)) ≤ (56420516367 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 282252464971 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 1280) (mid := 282252464971 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_1024 :
    (116516529 / 2000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 1024 : ℚ)) ≤ (58258264501 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 2914563496983 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 1024) (mid := 2914563496983 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_160 :
    (58870803651 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 160 : ℚ)) ≤ (14717700913 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 147262155637 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 160) (mid := 147262155637 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_5_256 :
    (30660368151 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 256 : ℚ)) ≤ (61320736303 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 3067961575771 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 256) (mid := 3067961575771 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_640 :
    (63770299561 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 640 : ℚ)) ≤ (31885149781 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1595340019401 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 640) (mid := 1595340019401 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_21_1024 :
    (64382630929 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 1024 : ℚ)) ≤ (6438263093 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 20133497841 / 625000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 1024) (mid := 20133497841 / 625000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_1280 :
    (66219478673 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 1280 : ℚ)) ≤ (33109739337 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 3313398501833 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 1280) (mid := 3313398501833 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_512 :
    (67443919563 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 512 : ℚ)) ≤ (16860979891 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 843689433337 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 512) (mid := 843689433337 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_2 :
    (17167064721 / 250000000000 ≤
        2 * sinPoly (6711165947 / 195312500000) *
          cosPoly (6711165947 / 195312500000) ∧
      2 * sinPoly (6711165947 / 195312500000) *
          cosPoly (6711165947 / 195312500000) ≤
        13733651777 / 200000000000) ∧
    (17243581907 / 250000000000 ≤
        2 * sinPoly (3451456772743 / 100000000000000) *
          cosPoly (3451456772743 / 100000000000000) ∧
      2 * sinPoly (3451456772743 / 100000000000000) *
          cosPoly (3451456772743 / 100000000000000) ≤
        68974327629 / 1000000000000) ∧
    (35558312721 / 500000000000 ≤
        2 * sinPoly (711767085579 / 20000000000000) *
          cosPoly (711767085579 / 20000000000000) ∧
      2 * sinPoly (711767085579 / 20000000000000) *
          cosPoly (711767085579 / 20000000000000) ≤
        71116625443 / 1000000000000) ∧
    (73564563599 / 1000000000000 ≤
        2 * sinPoly (1840776945463 / 50000000000000) *
          cosPoly (1840776945463 / 50000000000000) ∧
      2 * sinPoly (1840776945463 / 50000000000000) *
          cosPoly (1840776945463 / 50000000000000) ≤
        183911409 / 2500000000) ∧
    (2442288801 / 31250000000 ≤
        2 * sinPoly (977912752277 / 25000000000000) *
          cosPoly (977912752277 / 25000000000000) ∧
      2 * sinPoly (977912752277 / 25000000000000) *
          cosPoly (977912752277 / 25000000000000) ≤
        78153241633 / 1000000000000) ∧
    (79682437971 / 1000000000000 ≤
        2 * sinPoly (3988350048503 / 100000000000000) *
          cosPoly (3988350048503 / 100000000000000) ∧
      2 * sinPoly (3988350048503 / 100000000000000) *
          cosPoly (3988350048503 / 100000000000000) ≤
        19920609493 / 250000000000) ∧
    (40452830107 / 500000000000 ≤
        2 * sinPoly (2024854640009 / 50000000000000) *
          cosPoly (2024854640009 / 50000000000000) ∧
      2 * sinPoly (2024854640009 / 50000000000000) *
          cosPoly (2024854640009 / 50000000000000) ≤
        16181132043 / 200000000000) ∧
    (82740264549 / 1000000000000 ≤
        2 * sinPoly (4141748127291 / 100000000000000) *
          cosPoly (4141748127291 / 100000000000000) ∧
      2 * sinPoly (4141748127291 / 100000000000000) *
          cosPoly (4141748127291 / 100000000000000) ≤
        1654805291 / 20000000000) ∧
    (83351737331 / 1000000000000 ≤
        2 * sinPoly (4172427743049 / 100000000000000) *
          cosPoly (4172427743049 / 100000000000000) ∧
      2 * sinPoly (4172427743049 / 100000000000000) *
          cosPoly (4172427743049 / 100000000000000) ≤
        20837934333 / 250000000000) ∧
    (44426776291 / 500000000000 ≤
        2 * sinPoly (1112136071217 / 25000000000000) *
          cosPoly (1112136071217 / 25000000000000) ∧
      2 * sinPoly (1112136071217 / 25000000000000) *
          cosPoly (1112136071217 / 25000000000000) ≤
        88853552583 / 1000000000000) ∧
    (9068689713 / 100000000000 ≤
        2 * sinPoly (4540583132141 / 100000000000000) *
          cosPoly (4540583132141 / 100000000000000) ∧
      2 * sinPoly (4540583132141 / 100000000000000) *
          cosPoly (4540583132141 / 100000000000000) ≤
        90686897131 / 1000000000000) ∧
    (91908956497 / 1000000000000 ≤
        2 * sinPoly (4601942363657 / 100000000000000) *
          cosPoly (4601942363657 / 100000000000000) ∧
      2 * sinPoly (4601942363657 / 100000000000000) *
          cosPoly (4601942363657 / 100000000000000) ≤
        45954478249 / 500000000000) ∧
    (18687267169 / 200000000000 ≤
        2 * sinPoly (4678641403051 / 100000000000000) *
          cosPoly (4678641403051 / 100000000000000) ∧
      2 * sinPoly (4678641403051 / 100000000000000) *
          cosPoly (4678641403051 / 100000000000000) ≤
        46718167923 / 500000000000) ∧
    (51297934511 / 500000000000 ≤
        2 * sinPoly (5138835639417 / 100000000000000) *
          cosPoly (5138835639417 / 100000000000000) ∧
      2 * sinPoly (5138835639417 / 100000000000000) *
          cosPoly (5138835639417 / 100000000000000) ≤
        102595869023 / 1000000000000) ∧
    (6507602117 / 62500000000 ≤
        2 * sinPoly (5215534678811 / 100000000000000) *
          cosPoly (5215534678811 / 100000000000000) ∧
      2 * sinPoly (5215534678811 / 100000000000000) *
          cosPoly (5215534678811 / 100000000000000) ≤
        104121633873 / 1000000000000) ∧
    (52671034759 / 500000000000 ≤
        2 * sinPoly (5276893910327 / 100000000000000) *
          cosPoly (5276893910327 / 100000000000000) ∧
      2 * sinPoly (5276893910327 / 100000000000000) *
          cosPoly (5276893910327 / 100000000000000) ≤
        105342069519 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_7_320 :
    (17167064721 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 320 : ℚ)) ≤ (13733651777 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 6711165947 / 195312500000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 320) (mid := 6711165947 / 195312500000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_45_2048 :
    (17243581907 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 2048 : ℚ)) ≤ (68974327629 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 3451456772743 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 2048) (mid := 3451456772743 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_29_1280 :
    (35558312721 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 1280 : ℚ)) ≤ (71116625443 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 711767085579 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 1280) (mid := 711767085579 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_3_128 :
    (73564563599 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 128 : ℚ)) ≤ (183911409 / 2500000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 1840776945463 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 128) (mid := 1840776945463 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_51_2048 :
    (2442288801 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 2048 : ℚ)) ≤ (78153241633 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 977912752277 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 2048) (mid := 977912752277 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_13_512 :
    (79682437971 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 512 : ℚ)) ≤ (19920609493 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 3988350048503 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 512) (mid := 3988350048503 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_33_1280 :
    (40452830107 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 1280 : ℚ)) ≤ (16181132043 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 2024854640009 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 1280) (mid := 2024854640009 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_27_1024 :
    (82740264549 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 1024 : ℚ)) ≤ (1654805291 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 4141748127291 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 1024) (mid := 4141748127291 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_17_640 :
    (83351737331 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 640 : ℚ)) ≤ (20837934333 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 4172427743049 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 640) (mid := 4172427743049 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_29_1024 :
    (44426776291 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 1024 : ℚ)) ≤ (88853552583 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 1112136071217 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 1024) (mid := 1112136071217 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_37_1280 :
    (9068689713 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 1280 : ℚ)) ≤ (90686897131 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 4540583132141 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 1280) (mid := 4540583132141 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_15_512 :
    (91908956497 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (15 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (15 / 512 : ℚ)) ≤ (45954478249 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 4601942363657 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 15 / 512) (mid := 4601942363657 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_61_2048 :
    (18687267169 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (61 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (61 / 2048 : ℚ)) ≤ (46718167923 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 4678641403051 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 2048) (mid := 4678641403051 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_2048 :
    (51297934511 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 2048 : ℚ)) ≤ (102595869023 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 5138835639417 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 2048) (mid := 5138835639417 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_17_512 :
    (6507602117 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 512 : ℚ)) ≤ (104121633873 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 5215534678811 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 512) (mid := 5215534678811 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_1280 :
    (52671034759 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 1280 : ℚ)) ≤ (105342069519 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 5276893910327 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 1280) (mid := 5276893910327 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_3 :
    (26793106239 / 250000000000 ≤
        2 * sinPoly (6711165947 / 125000000000) *
          cosPoly (6711165947 / 125000000000) ∧
      2 * sinPoly (6711165947 / 125000000000) *
          cosPoly (6711165947 / 125000000000) ≤
        107172424957 / 1000000000000) ∧
    (56330643787 / 500000000000 ≤
        2 * sinPoly (5645049299419 / 100000000000000) *
          cosPoly (5645049299419 / 100000000000000) ∧
      2 * sinPoly (5645049299419 / 100000000000000) *
          cosPoly (5645049299419 / 100000000000000) ≤
        4506451503 / 40000000000) ∧
    (113270952177 / 1000000000000 ≤
        2 * sinPoly (5675728915177 / 100000000000000) *
          cosPoly (5675728915177 / 100000000000000) ∧
      2 * sinPoly (5675728915177 / 100000000000000) *
          cosPoly (5675728915177 / 100000000000000) ≤
        56635476089 / 500000000000) ∧
    (14387461149 / 125000000000 ≤
        2 * sinPoly (115355355249 / 2000000000000) *
          cosPoly (115355355249 / 2000000000000) ∧
      2 * sinPoly (115355355249 / 2000000000000) *
          cosPoly (115355355249 / 2000000000000) ≤
        115099689193 / 1000000000000) ∧
    (116318630911 / 1000000000000 ≤
        2 * sinPoly (1165825398793 / 20000000000000) *
          cosPoly (1165825398793 / 20000000000000) ∧
      2 * sinPoly (1165825398793 / 20000000000000) *
          cosPoly (1165825398793 / 20000000000000) ≤
        113592413 / 976562500) ∧
    (29460515377 / 250000000000 ≤
        2 * sinPoly (73822825417 / 1250000000000) *
          cosPoly (73822825417 / 1250000000000) ∧
      2 * sinPoly (73822825417 / 1250000000000) *
          cosPoly (73822825417 / 1250000000000) ≤
        117842061509 / 1000000000000) ∧
    (122410675199 / 1000000000000 ≤
        2 * sinPoly (6135923151543 / 100000000000000) *
          cosPoly (6135923151543 / 100000000000000) ∧
      2 * sinPoly (6135923151543 / 100000000000000) *
          cosPoly (6135923151543 / 100000000000000) ≤
        4781667 / 39062500) ∧
    (62423107659 / 500000000000 ≤
        2 * sinPoly (6258641614573 / 100000000000000) *
          cosPoly (6258641614573 / 100000000000000) ∧
      2 * sinPoly (6258641614573 / 100000000000000) *
          cosPoly (6258641614573 / 100000000000000) ≤
        124846215319 / 1000000000000) ∧
    (7936043531 / 62500000000 ≤
        2 * sinPoly (254640810789 / 4000000000000) *
          cosPoly (254640810789 / 4000000000000) ∧
      2 * sinPoly (254640810789 / 4000000000000) *
          cosPoly (254640810789 / 4000000000000) ≤
        126976696497 / 1000000000000) ∧
    (127281003373 / 1000000000000 ≤
        2 * sinPoly (1595340019401 / 25000000000000) *
          cosPoly (1595340019401 / 25000000000000) ∧
      2 * sinPoly (1595340019401 / 25000000000000) *
          cosPoly (1595340019401 / 25000000000000) ≤
        63640501687 / 500000000000) ∧
    (128498110793 / 1000000000000 ≤
        2 * sinPoly (20133497841 / 312500000000) *
          cosPoly (20133497841 / 312500000000) ∧
      2 * sinPoly (20133497841 / 312500000000) *
          cosPoly (20133497841 / 312500000000) ≤
        64249055397 / 500000000000) ∧
    (129715024697 / 1000000000000 ≤
        2 * sinPoly (1300815708127 / 20000000000000) *
          cosPoly (1300815708127 / 20000000000000) ∧
      2 * sinPoly (1300815708127 / 20000000000000) *
          cosPoly (1300815708127 / 20000000000000) ≤
        64857512349 / 500000000000) ∧
    (65770014351 / 500000000000 ≤
        2 * sinPoly (1649029346977 / 25000000000000) *
          cosPoly (1649029346977 / 25000000000000) ∧
      2 * sinPoly (1649029346977 / 25000000000000) *
          cosPoly (1649029346977 / 25000000000000) ≤
        131540028703 / 1000000000000) ∧
    (33037066157 / 250000000000 ≤
        2 * sinPoly (3313398501833 / 50000000000000) *
          cosPoly (3313398501833 / 50000000000000) ∧
      2 * sinPoly (3313398501833 / 50000000000000) *
          cosPoly (3313398501833 / 50000000000000) ≤
        132148264629 / 1000000000000) ∧
    (134580708507 / 1000000000000 ≤
        2 * sinPoly (6749515466697 / 100000000000000) *
          cosPoly (6749515466697 / 100000000000000) ∧
      2 * sinPoly (6749515466697 / 100000000000000) *
          cosPoly (6749515466697 / 100000000000000) ≤
        33645177127 / 250000000000) ∧
    (137012341681 / 1000000000000 ≤
        2 * sinPoly (6711165947 / 97656250000) *
          cosPoly (6711165947 / 97656250000) ∧
      2 * sinPoly (6711165947 / 97656250000) *
          cosPoly (6711165947 / 97656250000) ≤
        68506170841 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_35_1024 :
    (26793106239 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 1024 : ℚ)) ≤ (107172424957 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 6711165947 / 125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 1024) (mid := 6711165947 / 125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_23_640 :
    (56330643787 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 640 : ℚ)) ≤ (4506451503 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 5645049299419 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 640) (mid := 5645049299419 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_37_1024 :
    (113270952177 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 1024 : ℚ)) ≤ (56635476089 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 5675728915177 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 1024) (mid := 5675728915177 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_47_1280 :
    (14387461149 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 1280 : ℚ)) ≤ (115099689193 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 115355355249 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 1280) (mid := 115355355249 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_19_512 :
    (116318630911 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 512 : ℚ)) ≤ (113592413 / 976562500 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 1165825398793 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 512) (mid := 1165825398793 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_77_2048 :
    (29460515377 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 2048 : ℚ)) ≤ (117842061509 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 73822825417 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 2048) (mid := 73822825417 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_5_128 :
    (122410675199 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 128 : ℚ)) ≤ (4781667 / 39062500 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 6135923151543 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 128) (mid := 6135923151543 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_51_1280 :
    (62423107659 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 1280 : ℚ)) ≤ (124846215319 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 6258641614573 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 1280) (mid := 6258641614573 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_83_2048 :
    (7936043531 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 2048 : ℚ)) ≤ (126976696497 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 254640810789 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 2048) (mid := 254640810789 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_320 :
    (127281003373 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 320 : ℚ)) ≤ (63640501687 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 1595340019401 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 320) (mid := 1595340019401 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_21_512 :
    (128498110793 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 512 : ℚ)) ≤ (64249055397 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 20133497841 / 312500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 512) (mid := 20133497841 / 312500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_53_1280 :
    (129715024697 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 1280 : ℚ)) ≤ (64857512349 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 1300815708127 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 1280) (mid := 1300815708127 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_1024 :
    (65770014351 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 1024 : ℚ)) ≤ (131540028703 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 1649029346977 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 1024) (mid := 1649029346977 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_640 :
    (33037066157 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 640 : ℚ)) ≤ (132148264629 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 3313398501833 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 640) (mid := 3313398501833 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_256 :
    (134580708507 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 256 : ℚ)) ≤ (33645177127 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 6749515466697 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 256) (mid := 6749515466697 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_7_160 :
    (137012341681 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 160 : ℚ)) ≤ (68506170841 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 6711165947 / 97656250000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 160) (mid := 6711165947 / 97656250000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
