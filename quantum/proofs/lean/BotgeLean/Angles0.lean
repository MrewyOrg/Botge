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
    (337473211 / 50000000000 ≤
        2 * sinPoly (67495154667 / 20000000000000) *
          cosPoly (67495154667 / 20000000000000) ∧
      2 * sinPoly (67495154667 / 20000000000000) *
          cosPoly (67495154667 / 20000000000000) ≤
        6749464221 / 1000000000000) ∧
    (7363041249 / 1000000000000 ≤
        2 * sinPoly (368155389093 / 100000000000000) *
          cosPoly (368155389093 / 100000000000000) ∧
      2 * sinPoly (368155389093 / 100000000000000) *
          cosPoly (368155389093 / 100000000000000) ≤
        5890433 / 800000000) ∧
    (7976615507 / 1000000000000 ≤
        2 * sinPoly (7976700097 / 2000000000000) *
          cosPoly (7976700097 / 2000000000000) ∧
      2 * sinPoly (7976700097 / 2000000000000) *
          cosPoly (7976700097 / 2000000000000) ≤
        1994153877 / 250000000000) ∧
    (8590186761 / 1000000000000 ≤
        2 * sinPoly (6711165947 / 1562500000000) *
          cosPoly (6711165947 / 1562500000000) ∧
      2 * sinPoly (6711165947 / 1562500000000) *
          cosPoly (6711165947 / 1562500000000) ≤
        4295093381 / 500000000000) ∧
    (4601877391 / 500000000000 ≤
        2 * sinPoly (230097118183 / 50000000000000) *
          cosPoly (230097118183 / 50000000000000) ∧
      2 * sinPoly (230097118183 / 50000000000000) *
          cosPoly (230097118183 / 50000000000000) ≤
        9203754783 / 1000000000000) ∧
    (2454307657 / 200000000000 ≤
        2 * sinPoly (306796157577 / 50000000000000) *
          cosPoly (306796157577 / 50000000000000) ∧
      2 * sinPoly (306796157577 / 50000000000000) *
          cosPoly (306796157577 / 50000000000000) ≤
        6135769143 / 500000000000) ∧
    (6749310481 / 500000000000 ≤
        2 * sinPoly (67495154667 / 10000000000000) *
          cosPoly (67495154667 / 10000000000000) ∧
      2 * sinPoly (67495154667 / 10000000000000) *
          cosPoly (67495154667 / 10000000000000) ≤
        13498620963 / 1000000000000) ∧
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
    (15952723483 / 1000000000000 ≤
        2 * sinPoly (797670009701 / 100000000000000) *
          cosPoly (797670009701 / 100000000000000) ∧
      2 * sinPoly (797670009701 / 100000000000000) *
          cosPoly (797670009701 / 100000000000000) ≤
        3988180871 / 250000000000) ∧
    (662649387 / 40000000000 ≤
        2 * sinPoly (414174812729 / 50000000000000) *
          cosPoly (414174812729 / 50000000000000) ∧
      2 * sinPoly (414174812729 / 50000000000000) *
          cosPoly (414174812729 / 50000000000000) ≤
        4141558669 / 250000000000) ∧
    (1717973963 / 100000000000 ≤
        2 * sinPoly (6711165947 / 781250000000) *
          cosPoly (6711165947 / 781250000000) ∧
      2 * sinPoly (6711165947 / 781250000000) *
          cosPoly (6711165947 / 781250000000) ≤
        17179739631 / 1000000000000) ∧
    (17793238117 / 1000000000000 ≤
        2 * sinPoly (444854428487 / 50000000000000) *
          cosPoly (444854428487 / 50000000000000) ∧
      2 * sinPoly (444854428487 / 50000000000000) *
          cosPoly (444854428487 / 50000000000000) ≤
        8896619059 / 500000000000) ∧
    (3681345981 / 200000000000 ≤
        2 * sinPoly (920388472731 / 100000000000000) *
          cosPoly (920388472731 / 100000000000000) ∧
      2 * sinPoly (920388472731 / 100000000000000) *
          cosPoly (920388472731 / 100000000000000) ≤
        9203364953 / 500000000000) :=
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

theorem sinIv_11_5120 :
    (337473211 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 5120 : ℚ)) ≤ (6749464221 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 67495154667 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 5120) (mid := 67495154667 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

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
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_13_5120 :
    (7976615507 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 5120 : ℚ)) ≤ (1994153877 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 7976700097 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 5120) (mid := 7976700097 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_7_2560 :
    (8590186761 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 2560 : ℚ)) ≤ (4295093381 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 6711165947 / 1562500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 2560) (mid := 6711165947 / 1562500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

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
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1_256 :
    (2454307657 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 256 : ℚ)) ≤ (6135769143 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 306796157577 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 256) (mid := 306796157577 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_11_2560 :
    (6749310481 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 2560 : ℚ)) ≤ (13498620963 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 67495154667 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 2560) (mid := 67495154667 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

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
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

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
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_2560 :
    (15952723483 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 2560 : ℚ)) ≤ (3988180871 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 797670009701 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 2560) (mid := 797670009701 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_5120 :
    (662649387 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 5120 : ℚ)) ≤ (4141558669 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 414174812729 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 5120) (mid := 414174812729 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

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
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_29_5120 :
    (17793238117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 5120 : ℚ)) ≤ (8896619059 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_0
  refine sin_interval (mid := 444854428487 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 5120) (mid := 444854428487 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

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
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_1 :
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
    (31288100933 / 1000000000000 ≤
        2 * sinPoly (1564660403643 / 100000000000000) *
          cosPoly (1564660403643 / 100000000000000) ∧
      2 * sinPoly (1564660403643 / 100000000000000) *
          cosPoly (1564660403643 / 100000000000000) ≤
        15644050467 / 500000000000) ∧
    (31901386909 / 1000000000000 ≤
        2 * sinPoly (1595340019401 / 100000000000000) *
          cosPoly (1595340019401 / 100000000000000) ∧
      2 * sinPoly (1595340019401 / 100000000000000) *
          cosPoly (1595340019401 / 100000000000000) ≤
        3190138691 / 100000000000) ∧
    (260117287 / 8000000000 ≤
        2 * sinPoly (1626019635159 / 100000000000000) *
          cosPoly (1626019635159 / 100000000000000) ∧
      2 * sinPoly (1626019635159 / 100000000000000) *
          cosPoly (1626019635159 / 100000000000000) ≤
        8128665219 / 250000000000) ∧
    (33127922599 / 1000000000000 ≤
        2 * sinPoly (414174812729 / 25000000000000) *
          cosPoly (414174812729 / 25000000000000) ∧
      2 * sinPoly (414174812729 / 25000000000000) *
          cosPoly (414174812729 / 25000000000000) ≤
        165639613 / 5000000000) ∧
    (33741171851 / 1000000000000 ≤
        2 * sinPoly (843689433337 / 50000000000000) *
          cosPoly (843689433337 / 50000000000000) ∧
      2 * sinPoly (843689433337 / 50000000000000) *
          cosPoly (843689433337 / 50000000000000) ≤
        8435292963 / 250000000000) ∧
    (34354408399 / 1000000000000 ≤
        2 * sinPoly (6711165947 / 390625000000) *
          cosPoly (6711165947 / 390625000000) ∧
      2 * sinPoly (6711165947 / 390625000000) *
          cosPoly (6711165947 / 390625000000) ≤
        85886021 / 2500000000) ∧
    (17790421231 / 500000000000 ≤
        2 * sinPoly (1779417713947 / 100000000000000) *
          cosPoly (1779417713947 / 100000000000000) ∧
      2 * sinPoly (1779417713947 / 100000000000000) *
          cosPoly (1779417713947 / 100000000000000) ≤
        35580842463 / 1000000000000) ∧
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
    (10121506101 / 250000000000 ≤
        2 * sinPoly (2024854640009 / 100000000000000) *
          cosPoly (2024854640009 / 100000000000000) ∧
      2 * sinPoly (2024854640009 / 100000000000000) *
          cosPoly (2024854640009 / 100000000000000) ≤
        8097204881 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_13_2048 :
    (19940428551 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 2048 : ℚ)) ≤ (2492553569 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 498543756063 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 2048) (mid := 498543756063 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1_128 :
    (12270614261 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 128 : ℚ)) ≤ (24541228523 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1227184630309 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 128) (mid := 1227184630309 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_11_1280 :
    (1687173887 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 1280 : ℚ)) ≤ (26994782193 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1349903093339 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 1280) (mid := 1349903093339 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_19_2048 :
    (7285377191 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 2048 : ℚ)) ≤ (5828301753 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1457281748491 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 2048) (mid := 1457281748491 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_3_320 :
    (29448173247 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 320 : ℚ)) ≤ (460127707 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 147262155637 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 320) (mid := 147262155637 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_5_512 :
    (3834350397 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 512 : ℚ)) ≤ (30674803177 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 766990393943 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 512) (mid := 766990393943 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_51_5120 :
    (31288100933 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 5120 : ℚ)) ≤ (15644050467 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1564660403643 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 5120) (mid := 1564660403643 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_13_1280 :
    (31901386909 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 1280 : ℚ)) ≤ (3190138691 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1595340019401 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 1280) (mid := 1595340019401 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_53_5120 :
    (260117287 / 8000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 5120 : ℚ)) ≤ (8128665219 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1626019635159 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 5120) (mid := 1626019635159 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_2560 :
    (33127922599 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 2560 : ℚ)) ≤ (165639613 / 5000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 414174812729 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 2560) (mid := 414174812729 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_1024 :
    (33741171851 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 1024 : ℚ)) ≤ (8435292963 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 843689433337 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 1024) (mid := 843689433337 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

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
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_29_2560 :
    (17790421231 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 2560 : ℚ)) ≤ (35580842463 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 1779417713947 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 2560) (mid := 1779417713947 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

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
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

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
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_33_2560 :
    (10121506101 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 2560 : ℚ)) ≤ (8097204881 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_1
  refine sin_interval (mid := 2024854640009 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 2560) (mid := 2024854640009 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_2 :
    (20549552989 / 500000000000 ≤
        2 * sinPoly (2055534255767 / 100000000000000) *
          cosPoly (2055534255767 / 100000000000000) ∧
      2 * sinPoly (2055534255767 / 100000000000000) *
          cosPoly (2055534255767 / 100000000000000) ≤
        41099105979 / 1000000000000) ∧
    (20856086039 / 500000000000 ≤
        2 * sinPoly (521553467881 / 25000000000000) *
          cosPoly (521553467881 / 25000000000000) ∧
      2 * sinPoly (521553467881 / 25000000000000) *
          cosPoly (521553467881 / 25000000000000) ≤
        41712172079 / 1000000000000) ∧
    (21162611237 / 500000000000 ≤
        2 * sinPoly (1058446743641 / 50000000000000) *
          cosPoly (1058446743641 / 50000000000000) ∧
      2 * sinPoly (1058446743641 / 50000000000000) *
          cosPoly (1058446743641 / 50000000000000) ≤
        1693008899 / 40000000000) ∧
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
    (49067674327 / 1000000000000 ≤
        2 * sinPoly (2454369260617 / 100000000000000) *
          cosPoly (2454369260617 / 100000000000000) ∧
      2 * sinPoly (2454369260617 / 100000000000000) *
          cosPoly (2454369260617 / 100000000000000) ≤
        6133459291 / 125000000000) ∧
    (13415884413 / 250000000000 ≤
        2 * sinPoly (6711165947 / 250000000000) *
          cosPoly (6711165947 / 250000000000) ∧
      2 * sinPoly (6711165947 / 250000000000) *
          cosPoly (6711165947 / 250000000000) ≤
        53663537653 / 1000000000000) ∧
    (53969889209 / 1000000000000 ≤
        2 * sinPoly (2699806186679 / 100000000000000) *
          cosPoly (2699806186679 / 100000000000000) ∧
      2 * sinPoly (2699806186679 / 100000000000000) *
          cosPoly (2699806186679 / 100000000000000) ≤
        5396988921 / 100000000000) ∧
    (55195244349 / 1000000000000 ≤
        2 * sinPoly (1380582709097 / 50000000000000) *
          cosPoly (1380582709097 / 50000000000000) ∧
      2 * sinPoly (1380582709097 / 50000000000000) *
          cosPoly (1380582709097 / 50000000000000) ≤
        1103904887 / 20000000000) ∧
    (55807890863 / 1000000000000 ≤
        2 * sinPoly (87245157311 / 3125000000000) *
          cosPoly (87245157311 / 3125000000000) ∧
      2 * sinPoly (87245157311 / 3125000000000) *
          cosPoly (87245157311 / 3125000000000) ≤
        3487993179 / 62500000000) ∧
    (28210258183 / 500000000000 ≤
        2 * sinPoly (282252464971 / 10000000000000) *
          cosPoly (282252464971 / 10000000000000) ∧
      2 * sinPoly (282252464971 / 10000000000000) *
          cosPoly (282252464971 / 10000000000000) ≤
        56420516367 / 1000000000000) ∧
    (57033120627 / 1000000000000 ≤
        2 * sinPoly (2853204265467 / 100000000000000) *
          cosPoly (2853204265467 / 100000000000000) ∧
      2 * sinPoly (2853204265467 / 100000000000000) *
          cosPoly (2853204265467 / 100000000000000) ≤
        14258280157 / 250000000000) ∧
    (11529140683 / 200000000000 ≤
        2 * sinPoly (115355355249 / 4000000000000) *
          cosPoly (115355355249 / 4000000000000) ∧
      2 * sinPoly (115355355249 / 4000000000000) *
          cosPoly (115355355249 / 4000000000000) ≤
        7205712927 / 125000000000) ∧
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
        61320736303 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_67_5120 :
    (20549552989 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 5120 : ℚ)) ≤ (41099105979 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 2055534255767 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 5120) (mid := 2055534255767 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_17_1280 :
    (20856086039 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 1280 : ℚ)) ≤ (41712172079 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 521553467881 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 1280) (mid := 521553467881 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_69_5120 :
    (21162611237 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 5120 : ℚ)) ≤ (1693008899 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 1058446743641 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 5120) (mid := 1058446743641 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_7_512 :
    (21469128467 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 512 : ℚ)) ≤ (8587651387 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 6711165947 / 312500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 512) (mid := 6711165947 / 312500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_29_2048 :
    (22235385927 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 2048 : ℚ)) ≤ (8894154371 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 1112136071217 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 2048) (mid := 1112136071217 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1_64 :
    (49067674327 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 64 : ℚ)) ≤ (6133459291 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 2454369260617 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 64) (mid := 2454369260617 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_35_2048 :
    (13415884413 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 2048 : ℚ)) ≤ (53663537653 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 6711165947 / 250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 2048) (mid := 6711165947 / 250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_11_640 :
    (53969889209 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 640 : ℚ)) ≤ (5396988921 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 2699806186679 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 640) (mid := 2699806186679 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_9_512 :
    (55195244349 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (9 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (9 / 512 : ℚ)) ≤ (1103904887 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 1380582709097 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 9 / 512) (mid := 1380582709097 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_91_5120 :
    (55807890863 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 5120 : ℚ)) ≤ (3487993179 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 87245157311 / 3125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 5120) (mid := 87245157311 / 3125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_23_1280 :
    (28210258183 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 1280 : ℚ)) ≤ (56420516367 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 282252464971 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 1280) (mid := 282252464971 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_93_5120 :
    (57033120627 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 5120 : ℚ)) ≤ (14258280157 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 2853204265467 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 5120) (mid := 2853204265467 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_47_2560 :
    (11529140683 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 2560 : ℚ)) ≤ (7205712927 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 115355355249 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 2560) (mid := 115355355249 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_1024 :
    (116516529 / 2000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 1024 : ℚ)) ≤ (58258264501 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 2914563496983 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 1024) (mid := 2914563496983 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_160 :
    (58870803651 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 160 : ℚ)) ≤ (14717700913 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 147262155637 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 160) (mid := 147262155637 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_5_256 :
    (30660368151 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 256 : ℚ)) ≤ (61320736303 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_2
  refine sin_interval (mid := 3067961575771 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 256) (mid := 3067961575771 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_3 :
    (15636391257 / 250000000000 ≤
        2 * sinPoly (3129320807287 / 100000000000000) *
          cosPoly (3129320807287 / 100000000000000) ∧
      2 * sinPoly (3129320807287 / 100000000000000) *
          cosPoly (3129320807287 / 100000000000000) ≤
        62545565029 / 1000000000000) ∧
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
    (32497469029 / 500000000000 ≤
        2 * sinPoly (1626019635159 / 50000000000000) *
          cosPoly (1626019635159 / 50000000000000) ∧
      2 * sinPoly (1626019635159 / 50000000000000) *
          cosPoly (1626019635159 / 50000000000000) ≤
        64994938059 / 1000000000000) ∧
    (16401805179 / 250000000000 ≤
        2 * sinPoly (131308755443 / 4000000000000) *
          cosPoly (131308755443 / 4000000000000) ∧
      2 * sinPoly (131308755443 / 4000000000000) *
          cosPoly (131308755443 / 4000000000000) ≤
        65607220717 / 1000000000000) ∧
    (66219478673 / 1000000000000 ≤
        2 * sinPoly (3313398501833 / 100000000000000) *
          cosPoly (3313398501833 / 100000000000000) ∧
      2 * sinPoly (3313398501833 / 100000000000000) *
          cosPoly (3313398501833 / 100000000000000) ≤
        33109739337 / 500000000000) ∧
    (66831711699 / 1000000000000 ≤
        2 * sinPoly (3344078117591 / 100000000000000) *
          cosPoly (3344078117591 / 100000000000000) ∧
      2 * sinPoly (3344078117591 / 100000000000000) *
          cosPoly (3344078117591 / 100000000000000) ≤
        668317117 / 10000000000) ∧
    (67443919563 / 1000000000000 ≤
        2 * sinPoly (843689433337 / 25000000000000) *
          cosPoly (843689433337 / 25000000000000) ∧
      2 * sinPoly (843689433337 / 25000000000000) *
          cosPoly (843689433337 / 25000000000000) ≤
        16860979891 / 250000000000) ∧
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
    (5018379013 / 62500000000 ≤
        2 * sinPoly (200951483213 / 5000000000000) *
          cosPoly (200951483213 / 5000000000000) ∧
      2 * sinPoly (200951483213 / 5000000000000) *
          cosPoly (200951483213 / 5000000000000) ≤
        80294064209 / 1000000000000) ∧
    (40452830107 / 500000000000 ≤
        2 * sinPoly (2024854640009 / 50000000000000) *
          cosPoly (2024854640009 / 50000000000000) ∧
      2 * sinPoly (2024854640009 / 50000000000000) *
          cosPoly (2024854640009 / 50000000000000) ≤
        16181132043 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_51_2560 :
    (15636391257 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 2560 : ℚ)) ≤ (62545565029 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 3129320807287 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 2560) (mid := 3129320807287 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_13_640 :
    (63770299561 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 640 : ℚ)) ≤ (31885149781 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 1595340019401 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 640) (mid := 1595340019401 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_21_1024 :
    (64382630929 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 1024 : ℚ)) ≤ (6438263093 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 20133497841 / 625000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 1024) (mid := 20133497841 / 625000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_53_2560 :
    (32497469029 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 2560 : ℚ)) ≤ (64994938059 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 1626019635159 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 2560) (mid := 1626019635159 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_107_5120 :
    (16401805179 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 5120 : ℚ)) ≤ (65607220717 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 131308755443 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 5120) (mid := 131308755443 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_27_1280 :
    (66219478673 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 1280 : ℚ)) ≤ (33109739337 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 3313398501833 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 1280) (mid := 3313398501833 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_109_5120 :
    (66831711699 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 5120 : ℚ)) ≤ (668317117 / 10000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 3344078117591 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 5120) (mid := 3344078117591 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_11_512 :
    (67443919563 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 512 : ℚ)) ≤ (16860979891 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 843689433337 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 512) (mid := 843689433337 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_7_320 :
    (17167064721 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 320 : ℚ)) ≤ (13733651777 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 6711165947 / 195312500000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 320) (mid := 6711165947 / 195312500000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_45_2048 :
    (17243581907 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 2048 : ℚ)) ≤ (68974327629 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 3451456772743 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 2048) (mid := 3451456772743 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_29_1280 :
    (35558312721 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 1280 : ℚ)) ≤ (71116625443 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 711767085579 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 1280) (mid := 711767085579 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_128 :
    (73564563599 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 128 : ℚ)) ≤ (183911409 / 2500000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 1840776945463 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 128) (mid := 1840776945463 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_51_2048 :
    (2442288801 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 2048 : ℚ)) ≤ (78153241633 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 977912752277 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 2048) (mid := 977912752277 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_512 :
    (79682437971 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 512 : ℚ)) ≤ (19920609493 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 3988350048503 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 512) (mid := 3988350048503 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_131_5120 :
    (5018379013 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 5120 : ℚ)) ≤ (80294064209 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 200951483213 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 5120) (mid := 200951483213 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_33_1280 :
    (40452830107 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 1280 : ℚ)) ≤ (16181132043 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_3
  refine sin_interval (mid := 2024854640009 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 1280) (mid := 2024854640009 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
