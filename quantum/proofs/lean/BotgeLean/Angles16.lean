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
theorem sinCenters_64 :
    (950961666311 / 1000000000000 ≤
        2 * sinPoly (62816513263917 / 100000000000000) *
          cosPoly (62816513263917 / 100000000000000) ∧
      2 * sinPoly (62816513263917 / 100000000000000) *
          cosPoly (62816513263917 / 100000000000000) ≤
        118870208289 / 125000000000) ∧
    (951435020969 / 1000000000000 ≤
        2 * sinPoly (62893212303311 / 100000000000000) *
          cosPoly (62893212303311 / 100000000000000) ∧
      2 * sinPoly (62893212303311 / 100000000000000) *
          cosPoly (62893212303311 / 100000000000000) ≤
        95143502097 / 100000000000) ∧
    (118952967003 / 125000000000 ≤
        2 * sinPoly (62923891919069 / 100000000000000) *
          cosPoly (62923891919069 / 100000000000000) ∧
      2 * sinPoly (62923891919069 / 100000000000000) *
          cosPoly (62923891919069 / 100000000000000) ≤
        38064949441 / 40000000000) ∧
    (475906046399 / 500000000000 ≤
        2 * sinPoly (62954571534827 / 100000000000000) *
          cosPoly (62954571534827 / 100000000000000) ∧
      2 * sinPoly (62954571534827 / 100000000000000) *
          cosPoly (62954571534827 / 100000000000000) ≤
        951812092799 / 1000000000000) ∧
    (952000091219 / 1000000000000 ≤
        2 * sinPoly (7873156393823 / 12500000000000) *
          cosPoly (7873156393823 / 12500000000000) ∧
      2 * sinPoly (7873156393823 / 12500000000000) *
          cosPoly (7873156393823 / 12500000000000) ≤
        47600004561 / 50000000000) ∧
    (952187731217 / 1000000000000 ≤
        2 * sinPoly (31507965383171 / 50000000000000) *
          cosPoly (31507965383171 / 50000000000000) ∧
      2 * sinPoly (31507965383171 / 50000000000000) *
          cosPoly (31507965383171 / 50000000000000) ≤
        476093865609 / 500000000000) ∧
    (952375012719 / 1000000000000 ≤
        2 * sinPoly (630466103821 / 1000000000000) *
          cosPoly (630466103821 / 1000000000000) ∧
      2 * sinPoly (630466103821 / 1000000000000) *
          cosPoly (630466103821 / 1000000000000) ≤
        11904687659 / 12500000000) ∧
    (952561935657 / 1000000000000 ≤
        2 * sinPoly (31538644998929 / 50000000000000) *
          cosPoly (31538644998929 / 50000000000000) ∧
      2 * sinPoly (31538644998929 / 50000000000000) *
          cosPoly (31538644998929 / 50000000000000) ≤
        476280967829 / 500000000000) ∧
    (952934705557 / 1000000000000 ≤
        2 * sinPoly (63138649229373 / 100000000000000) *
          cosPoly (63138649229373 / 100000000000000) ∧
      2 * sinPoly (63138649229373 / 100000000000000) *
          cosPoly (63138649229373 / 100000000000000) ≤
        476467352779 / 500000000000) ∧
    (476653020177 / 500000000000 ≤
        2 * sinPoly (7900001057611 / 12500000000000) *
          cosPoly (7900001057611 / 12500000000000) ∧
      2 * sinPoly (7900001057611 / 12500000000000) *
          cosPoly (7900001057611 / 12500000000000) ≤
        190661208071 / 200000000000) ∧
    (954228095109 / 1000000000000 ≤
        2 * sinPoly (63353406539677 / 100000000000000) *
          cosPoly (63353406539677 / 100000000000000) ∧
      2 * sinPoly (63353406539677 / 100000000000000) *
          cosPoly (63353406539677 / 100000000000000) ≤
        95422809511 / 100000000000) ∧
    (954411428549 / 1000000000000 ≤
        2 * sinPoly (12676817231087 / 20000000000000) *
          cosPoly (12676817231087 / 20000000000000) ∧
      2 * sinPoly (12676817231087 / 20000000000000) *
          cosPoly (12676817231087 / 20000000000000) ≤
        19088228571 / 20000000000) ∧
    (954594402657 / 1000000000000 ≤
        2 * sinPoly (7926845721399 / 12500000000000) *
          cosPoly (7926845721399 / 12500000000000) ∧
      2 * sinPoly (7926845721399 / 12500000000000) *
          cosPoly (7926845721399 / 12500000000000) ≤
        477297201329 / 500000000000) ∧
    (477388508683 / 500000000000 ≤
        2 * sinPoly (1268908907739 / 2000000000000) *
          cosPoly (1268908907739 / 2000000000000) ∧
      2 * sinPoly (1268908907739 / 2000000000000) *
          cosPoly (1268908907739 / 2000000000000) ≤
        954777017367 / 1000000000000) ∧
    (238739818151 / 250000000000 ≤
        2 * sinPoly (15869031250677 / 25000000000000) *
          cosPoly (15869031250677 / 25000000000000) ∧
      2 * sinPoly (15869031250677 / 25000000000000) *
          cosPoly (15869031250677 / 25000000000000) ≤
        190991854521 / 200000000000) ∧
    (191028233661 / 200000000000 ≤
        2 * sinPoly (31753402309233 / 50000000000000) *
          cosPoly (31753402309233 / 50000000000000) ∧
      2 * sinPoly (31753402309233 / 50000000000000) *
          cosPoly (31753402309233 / 50000000000000) ≤
        477570584153 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_819_2048 :
    (950961666311 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (819 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (819 / 2048 : ℚ)) ≤ (118870208289 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 62816513263917 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 819 / 2048) (mid := 62816513263917 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_205_512 :
    (951435020969 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (205 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (205 / 512 : ℚ)) ≤ (95143502097 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 62893212303311 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 205 / 512) (mid := 62893212303311 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_2051_5120 :
    (118952967003 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2051 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2051 / 5120 : ℚ)) ≤ (38064949441 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 62923891919069 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2051 / 5120) (mid := 62923891919069 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_513_1280 :
    (475906046399 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (513 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (513 / 1280 : ℚ)) ≤ (951812092799 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 62954571534827 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 513 / 1280) (mid := 62954571534827 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_2053_5120 :
    (952000091219 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2053 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2053 / 5120 : ℚ)) ≤ (47600004561 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 7873156393823 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2053 / 5120) (mid := 7873156393823 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1027_2560 :
    (952187731217 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1027 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1027 / 2560 : ℚ)) ≤ (476093865609 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 31507965383171 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1027 / 2560) (mid := 31507965383171 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_411_1024 :
    (952375012719 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (411 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (411 / 1024 : ℚ)) ≤ (11904687659 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 630466103821 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 411 / 1024) (mid := 630466103821 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_257_640 :
    (952561935657 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (257 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (257 / 640 : ℚ)) ≤ (476280967829 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 31538644998929 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 257 / 640) (mid := 31538644998929 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1029_2560 :
    (952934705557 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1029 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1029 / 2560 : ℚ)) ≤ (476467352779 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 63138649229373 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1029 / 2560) (mid := 63138649229373 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_103_256 :
    (476653020177 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 256 : ℚ)) ≤ (190661208071 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 7900001057611 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 256) (mid := 7900001057611 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_413_1024 :
    (954228095109 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (413 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (413 / 1024 : ℚ)) ≤ (95422809511 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 63353406539677 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 413 / 1024) (mid := 63353406539677 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1033_2560 :
    (954411428549 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1033 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1033 / 2560 : ℚ)) ≤ (19088228571 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 12676817231087 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1033 / 2560) (mid := 12676817231087 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2067_5120 :
    (954594402657 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2067 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2067 / 5120 : ℚ)) ≤ (477297201329 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 7926845721399 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2067 / 5120) (mid := 7926845721399 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_517_1280 :
    (477388508683 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (517 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (517 / 1280 : ℚ)) ≤ (954777017367 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 1268908907739 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 517 / 1280) (mid := 1268908907739 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2069_5120 :
    (238739818151 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2069 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2069 / 5120 : ℚ)) ≤ (190991854521 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 15869031250677 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2069 / 5120) (mid := 15869031250677 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_207_512 :
    (191028233661 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (207 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (207 / 512 : ℚ)) ≤ (477570584153 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_64
  refine sin_interval (mid := 31753402309233 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 207 / 512) (mid := 31753402309233 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_65 :
    (95559433413 / 100000000000 ≤
        2 * sinPoly (3179175182893 / 5000000000000) *
          cosPoly (3179175182893 / 5000000000000) ∧
      2 * sinPoly (3179175182893 / 5000000000000) *
          cosPoly (3179175182893 / 5000000000000) ≤
        955594334131 / 1000000000000) ∧
    (477896507399 / 500000000000 ≤
        2 * sinPoly (63617251235193 / 100000000000000) *
          cosPoly (63617251235193 / 100000000000000) ∧
      2 * sinPoly (63617251235193 / 100000000000000) *
          cosPoly (63617251235193 / 100000000000000) ≤
        955793014799 / 1000000000000) ∧
    (239235083933 / 250000000000 ≤
        2 * sinPoly (63813600776043 / 100000000000000) *
          cosPoly (63813600776043 / 100000000000000) ∧
      2 * sinPoly (63813600776043 / 100000000000000) *
          cosPoly (63813600776043 / 100000000000000) ≤
        956940335733 / 1000000000000) ∧
    (59891629463 / 62500000000 ≤
        2 * sinPoly (32021848947113 / 50000000000000) *
          cosPoly (32021848947113 / 50000000000000) ∧
      2 * sinPoly (32021848947113 / 50000000000000) *
          cosPoly (32021848947113 / 50000000000000) ≤
        958266071409 / 1000000000000) ∧
    (191740694979 / 200000000000 ≤
        2 * sinPoly (3206019846681 / 5000000000000) *
          cosPoly (3206019846681 / 5000000000000) ∧
      2 * sinPoly (3206019846681 / 5000000000000) *
          cosPoly (3206019846681 / 5000000000000) ≤
        59918967181 / 62500000000) ∧
    (95887780469 / 100000000000 ≤
        2 * sinPoly (32075538274689 / 50000000000000) *
          cosPoly (32075538274689 / 50000000000000) ∧
      2 * sinPoly (32075538274689 / 50000000000000) *
          cosPoly (32075538274689 / 50000000000000) ≤
        958877804691 / 1000000000000) ∧
    (959051773471 / 1000000000000 ≤
        2 * sinPoly (12836351233027 / 20000000000000) *
          cosPoly (12836351233027 / 20000000000000) ∧
      2 * sinPoly (12836351233027 / 20000000000000) *
          cosPoly (12836351233027 / 20000000000000) ≤
        29970367921 / 31250000000) ∧
    (479612690587 / 500000000000 ≤
        2 * sinPoly (64212435780893 / 100000000000000) *
          cosPoly (64212435780893 / 100000000000000) ∧
      2 * sinPoly (64212435780893 / 100000000000000) *
          cosPoly (64212435780893 / 100000000000000) ≤
        38369015247 / 40000000000) ∧
    (239849656933 / 250000000000 ≤
        2 * sinPoly (64243115396651 / 100000000000000) *
          cosPoly (64243115396651 / 100000000000000) ∧
      2 * sinPoly (64243115396651 / 100000000000000) *
          cosPoly (64243115396651 / 100000000000000) ≤
        959398627733 / 1000000000000) ∧
    (959571513081 / 1000000000000 ≤
        2 * sinPoly (8034224376551 / 12500000000000) *
          cosPoly (8034224376551 / 12500000000000) ∧
      2 * sinPoly (8034224376551 / 12500000000000) *
          cosPoly (8034224376551 / 12500000000000) ≤
        479785756541 / 500000000000) ∧
    (239936009289 / 250000000000 ≤
        2 * sinPoly (32152237314083 / 50000000000000) *
          cosPoly (32152237314083 / 50000000000000) ∧
      2 * sinPoly (32152237314083 / 50000000000000) *
          cosPoly (32152237314083 / 50000000000000) ≤
        959744037157 / 1000000000000) ∧
    (192086103883 / 200000000000 ≤
        2 * sinPoly (64427193091197 / 100000000000000) *
          cosPoly (64427193091197 / 100000000000000) ∧
      2 * sinPoly (64427193091197 / 100000000000000) *
          cosPoly (64427193091197 / 100000000000000) ≤
        120053814927 / 125000000000) ∧
    (60048224451 / 62500000000 ≤
        2 * sinPoly (8061069040339 / 12500000000000) *
          cosPoly (8061069040339 / 12500000000000) ∧
      2 * sinPoly (8061069040339 / 12500000000000) *
          cosPoly (8061069040339 / 12500000000000) ≤
        960771591217 / 1000000000000) ∧
    (60069451007 / 62500000000 ≤
        2 * sinPoly (16137477888557 / 25000000000000) *
          cosPoly (16137477888557 / 25000000000000) ∧
      2 * sinPoly (16137477888557 / 25000000000000) *
          cosPoly (16137477888557 / 25000000000000) ≤
        961111216113 / 1000000000000) ∧
    (961280485811 / 1000000000000 ≤
        2 * sinPoly (12916118233997 / 20000000000000) *
          cosPoly (12916118233997 / 20000000000000) ∧
      2 * sinPoly (12916118233997 / 20000000000000) *
          cosPoly (12916118233997 / 20000000000000) ≤
        240320121453 / 250000000000) ∧
    (120181174199 / 125000000000 ≤
        2 * sinPoly (64611270785743 / 100000000000000) *
          cosPoly (64611270785743 / 100000000000000) ∧
      2 * sinPoly (64611270785743 / 100000000000000) *
          cosPoly (64611270785743 / 100000000000000) ≤
        961449393593 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_829_2048 :
    (95559433413 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (829 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (829 / 2048 : ℚ)) ≤ (955594334131 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 3179175182893 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 829 / 2048) (mid := 3179175182893 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_81_200 :
    (477896507399 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (81 / 200 : ℚ)) ∧
      Real.sin (Real.pi * (81 / 200 : ℚ)) ≤ (955793014799 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 63617251235193 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 81 / 200) (mid := 63617251235193 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_13_32 :
    (239235083933 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 32 : ℚ)) ≤ (956940335733 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 63813600776043 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 32) (mid := 63813600776043 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_835_2048 :
    (59891629463 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (835 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (835 / 2048 : ℚ)) ≤ (958266071409 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 32021848947113 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 835 / 2048) (mid := 32021848947113 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_209_512 :
    (191740694979 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (209 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (209 / 512 : ℚ)) ≤ (59918967181 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 3206019846681 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 209 / 512) (mid := 3206019846681 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_2091_5120 :
    (95887780469 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2091 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2091 / 5120 : ℚ)) ≤ (958877804691 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 32075538274689 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2091 / 5120) (mid := 32075538274689 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_523_1280 :
    (959051773471 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (523 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (523 / 1280 : ℚ)) ≤ (29970367921 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 12836351233027 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 523 / 1280) (mid := 12836351233027 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_2093_5120 :
    (479612690587 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2093 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2093 / 5120 : ℚ)) ≤ (38369015247 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 64212435780893 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2093 / 5120) (mid := 64212435780893 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1047_2560 :
    (239849656933 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1047 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1047 / 2560 : ℚ)) ≤ (959398627733 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 64243115396651 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1047 / 2560) (mid := 64243115396651 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_419_1024 :
    (959571513081 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (419 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (419 / 1024 : ℚ)) ≤ (479785756541 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 8034224376551 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 419 / 1024) (mid := 8034224376551 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_131_320 :
    (239936009289 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 320 : ℚ)) ≤ (959744037157 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 32152237314083 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 320) (mid := 32152237314083 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_105_256 :
    (192086103883 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (105 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (105 / 256 : ℚ)) ≤ (120053814927 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 64427193091197 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 105 / 256) (mid := 64427193091197 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1051_2560 :
    (60048224451 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1051 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1051 / 2560 : ℚ)) ≤ (960771591217 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 8061069040339 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1051 / 2560) (mid := 8061069040339 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_263_640 :
    (60069451007 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (263 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (263 / 640 : ℚ)) ≤ (961111216113 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 16137477888557 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 263 / 640) (mid := 16137477888557 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_421_1024 :
    (961280485811 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (421 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (421 / 1024 : ℚ)) ≤ (240320121453 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 12916118233997 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 421 / 1024) (mid := 12916118233997 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1053_2560 :
    (120181174199 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1053 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1053 / 2560 : ℚ)) ≤ (961449393593 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_65
  refine sin_interval (mid := 64611270785743 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1053 / 2560) (mid := 64611270785743 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_66 :
    (15025280303 / 15625000000 ≤
        2 * sinPoly (64641950401501 / 100000000000000) *
          cosPoly (64641950401501 / 100000000000000) ∧
      2 * sinPoly (64641950401501 / 100000000000000) *
          cosPoly (64641950401501 / 100000000000000) ≤
        961617939393 / 1000000000000) ∧
    (480893061573 / 500000000000 ≤
        2 * sinPoly (64672630017259 / 100000000000000) *
          cosPoly (64672630017259 / 100000000000000) ∧
      2 * sinPoly (64672630017259 / 100000000000000) *
          cosPoly (64672630017259 / 100000000000000) ≤
        961786123147 / 1000000000000) ∧
    (961953944793 / 1000000000000 ≤
        2 * sinPoly (8087913704127 / 12500000000000) *
          cosPoly (8087913704127 / 12500000000000) ∧
      2 * sinPoly (8087913704127 / 12500000000000) *
          cosPoly (8087913704127 / 12500000000000) ≤
        480976972397 / 500000000000) ∧
    (962121404269 / 1000000000000 ≤
        2 * sinPoly (32366994624387 / 50000000000000) *
          cosPoly (32366994624387 / 50000000000000) ∧
      2 * sinPoly (32366994624387 / 50000000000000) *
          cosPoly (32366994624387 / 50000000000000) ≤
        96212140427 / 100000000000) ∧
    (962455236453 / 1000000000000 ≤
        2 * sinPoly (64795348480289 / 100000000000000) *
          cosPoly (64795348480289 / 100000000000000) ∧
      2 * sinPoly (64795348480289 / 100000000000000) *
          cosPoly (64795348480289 / 100000000000000) ≤
        481227618227 / 500000000000) ∧
    (240634617011 / 250000000000 ≤
        2 * sinPoly (8101336036021 / 12500000000000) *
          cosPoly (8101336036021 / 12500000000000) ∧
      2 * sinPoly (8101336036021 / 12500000000000) *
          cosPoly (8101336036021 / 12500000000000) ≤
        192507693609 / 200000000000) ∧
    (192755213159 / 200000000000 ≤
        2 * sinPoly (65040785406351 / 100000000000000) *
          cosPoly (65040785406351 / 100000000000000) ∧
      2 * sinPoly (65040785406351 / 100000000000000) *
          cosPoly (65040785406351 / 100000000000000) ≤
        240944016449 / 250000000000) ∧
    (964427773873 / 1000000000000 ≤
        2 * sinPoly (32581751934691 / 50000000000000) *
          cosPoly (32581751934691 / 50000000000000) ∧
      2 * sinPoly (32581751934691 / 50000000000000) *
          cosPoly (32581751934691 / 50000000000000) ≤
        482213886937 / 500000000000) ∧
    (482496626427 / 500000000000 ≤
        2 * sinPoly (32635441262267 / 50000000000000) *
          cosPoly (32635441262267 / 50000000000000) ∧
      2 * sinPoly (32635441262267 / 50000000000000) *
          cosPoly (32635441262267 / 50000000000000) ≤
        192998650571 / 200000000000) ∧
    (965073672311 / 1000000000000 ≤
        2 * sinPoly (65286222332413 / 100000000000000) *
          cosPoly (65286222332413 / 100000000000000) ∧
      2 * sinPoly (65286222332413 / 100000000000000) *
          cosPoly (65286222332413 / 100000000000000) ≤
        120634209039 / 125000000000) ∧
    (965394441697 / 1000000000000 ≤
        2 * sinPoly (8168447695491 / 12500000000000) *
          cosPoly (8168447695491 / 12500000000000) ∧
      2 * sinPoly (8168447695491 / 12500000000000) *
          cosPoly (8168447695491 / 12500000000000) ≤
        482697220849 / 500000000000) ∧
    (48277714061 / 50000000000 ≤
        2 * sinPoly (32689130589843 / 50000000000000) *
          cosPoly (32689130589843 / 50000000000000) ∧
      2 * sinPoly (32689130589843 / 50000000000000) *
          cosPoly (32689130589843 / 50000000000000) ≤
        965554281221 / 1000000000000) ∧
    (965713757217 / 1000000000000 ≤
        2 * sinPoly (16352235198861 / 25000000000000) *
          cosPoly (16352235198861 / 25000000000000) ∧
      2 * sinPoly (16352235198861 / 25000000000000) *
          cosPoly (16352235198861 / 25000000000000) ≤
        482856878609 / 500000000000) ∧
    (482936434813 / 500000000000 ≤
        2 * sinPoly (65439620411201 / 100000000000000) *
          cosPoly (65439620411201 / 100000000000000) ∧
      2 * sinPoly (65439620411201 / 100000000000000) *
          cosPoly (65439620411201 / 100000000000000) ≤
        965872869627 / 1000000000000) ∧
    (966031618389 / 1000000000000 ≤
        2 * sinPoly (65470300026959 / 100000000000000) *
          cosPoly (65470300026959 / 100000000000000) ∧
      2 * sinPoly (65470300026959 / 100000000000000) *
          cosPoly (65470300026959 / 100000000000000) ≤
        96603161839 / 100000000000) ∧
    (193238000689 / 200000000000 ≤
        2 * sinPoly (65500979642717 / 100000000000000) *
          cosPoly (65500979642717 / 100000000000000) ∧
      2 * sinPoly (65500979642717 / 100000000000000) *
          cosPoly (65500979642717 / 100000000000000) ≤
        483095001723 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_2107_5120 :
    (15025280303 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2107 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2107 / 5120 : ℚ)) ≤ (961617939393 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 64641950401501 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2107 / 5120) (mid := 64641950401501 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_527_1280 :
    (480893061573 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (527 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (527 / 1280 : ℚ)) ≤ (961786123147 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 64672630017259 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 527 / 1280) (mid := 64672630017259 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_2109_5120 :
    (961953944793 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2109 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2109 / 5120 : ℚ)) ≤ (480976972397 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 8087913704127 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2109 / 5120) (mid := 8087913704127 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_211_512 :
    (962121404269 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 512 : ℚ)) ≤ (96212140427 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 32366994624387 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 512) (mid := 32366994624387 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_33_80 :
    (962455236453 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 80 : ℚ)) ≤ (481227618227 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 64795348480289 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 80) (mid := 64795348480289 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_845_2048 :
    (240634617011 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (845 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (845 / 2048 : ℚ)) ≤ (192507693609 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 8101336036021 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 845 / 2048) (mid := 8101336036021 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_53_128 :
    (192755213159 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 128 : ℚ)) ≤ (240944016449 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 65040785406351 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 128) (mid := 65040785406351 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_531_1280 :
    (964427773873 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (531 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (531 / 1280 : ℚ)) ≤ (482213886937 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 32581751934691 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 531 / 1280) (mid := 32581751934691 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_851_2048 :
    (482496626427 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (851 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (851 / 2048 : ℚ)) ≤ (192998650571 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 32635441262267 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 851 / 2048) (mid := 32635441262267 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_133_320 :
    (965073672311 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 320 : ℚ)) ≤ (120634209039 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 65286222332413 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 320) (mid := 65286222332413 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_213_512 :
    (965394441697 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 512 : ℚ)) ≤ (482697220849 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 8168447695491 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 512) (mid := 8168447695491 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2131_5120 :
    (48277714061 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2131 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2131 / 5120 : ℚ)) ≤ (965554281221 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 32689130589843 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2131 / 5120) (mid := 32689130589843 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_533_1280 :
    (965713757217 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (533 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (533 / 1280 : ℚ)) ≤ (482856878609 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 16352235198861 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 533 / 1280) (mid := 16352235198861 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2133_5120 :
    (482936434813 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2133 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2133 / 5120 : ℚ)) ≤ (965872869627 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 65439620411201 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2133 / 5120) (mid := 65439620411201 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1067_2560 :
    (966031618389 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1067 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1067 / 2560 : ℚ)) ≤ (96603161839 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 65470300026959 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1067 / 2560) (mid := 65470300026959 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_427_1024 :
    (193238000689 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (427 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (427 / 1024 : ℚ)) ≤ (483095001723 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_66
  refine sin_interval (mid := 65500979642717 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 427 / 1024) (mid := 65500979642717 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_67 :
    (193269604947 / 200000000000 ≤
        2 * sinPoly (2621266370339 / 4000000000000) *
          cosPoly (2621266370339 / 4000000000000) ∧
      2 * sinPoly (2621266370339 / 4000000000000) *
          cosPoly (2621266370339 / 4000000000000) ≤
        30198375773 / 31250000000) ∧
    (483331487889 / 500000000000 ≤
        2 * sinPoly (6559301848999 / 10000000000000) *
          cosPoly (6559301848999 / 10000000000000) ∧
      2 * sinPoly (6559301848999 / 10000000000000) *
          cosPoly (6559301848999 / 10000000000000) ≤
        966662975779 / 1000000000000) ∧
    (241744117761 / 250000000000 ≤
        2 * sinPoly (13130875544301 / 20000000000000) *
          cosPoly (13130875544301 / 20000000000000) ∧
      2 * sinPoly (13130875544301 / 20000000000000) *
          cosPoly (13130875544301 / 20000000000000) ≤
        193395294209 / 200000000000) ∧
    (24189977309 / 25000000000 ≤
        2 * sinPoly (8222137023067 / 12500000000000) *
          cosPoly (8222137023067 / 12500000000000) ∧
      2 * sinPoly (8222137023067 / 12500000000000) *
          cosPoly (8222137023067 / 12500000000000) ≤
        967599092361 / 1000000000000) ∧
    (967753837093 / 1000000000000 ≤
        2 * sinPoly (32903887900147 / 50000000000000) *
          cosPoly (32903887900147 / 50000000000000) ∧
      2 * sinPoly (32903887900147 / 50000000000000) *
          cosPoly (32903887900147 / 50000000000000) ≤
        483876918547 / 500000000000) ∧
    (967908217471 / 1000000000000 ≤
        2 * sinPoly (16459613854013 / 25000000000000) *
          cosPoly (16459613854013 / 25000000000000) ∧
      2 * sinPoly (16459613854013 / 25000000000000) *
          cosPoly (16459613854013 / 25000000000000) ≤
        7561782949 / 7812500000) ∧
    (242015558359 / 250000000000 ≤
        2 * sinPoly (65869135031809 / 100000000000000) *
          cosPoly (65869135031809 / 100000000000000) ∧
      2 * sinPoly (65869135031809 / 100000000000000) *
          cosPoly (65869135031809 / 100000000000000) ≤
        968062233437 / 1000000000000) ∧
    (96821588493 / 100000000000 ≤
        2 * sinPoly (65899814647567 / 100000000000000) *
          cosPoly (65899814647567 / 100000000000000) ∧
      2 * sinPoly (65899814647567 / 100000000000000) *
          cosPoly (65899814647567 / 100000000000000) ≤
        968215884931 / 1000000000000) ∧
    (193673834379 / 200000000000 ≤
        2 * sinPoly (2637219770533 / 4000000000000) *
          cosPoly (2637219770533 / 4000000000000) ∧
      2 * sinPoly (2637219770533 / 4000000000000) *
          cosPoly (2637219770533 / 4000000000000) ≤
        121046146487 / 125000000000) ∧
    (484261047137 / 500000000000 ≤
        2 * sinPoly (65961173879083 / 100000000000000) *
          cosPoly (65961173879083 / 100000000000000) ∧
      2 * sinPoly (65961173879083 / 100000000000000) *
          cosPoly (65961173879083 / 100000000000000) ≤
        38740883771 / 40000000000) ∧
    (968826845041 / 1000000000000 ≤
        2 * sinPoly (33011266555299 / 50000000000000) *
          cosPoly (33011266555299 / 50000000000000) ∧
      2 * sinPoly (33011266555299 / 50000000000000) *
          cosPoly (33011266555299 / 50000000000000) ≤
        484413422521 / 500000000000) ∧
    (121112850597 / 125000000000 ≤
        2 * sinPoly (66037872918477 / 100000000000000) *
          cosPoly (66037872918477 / 100000000000000) ∧
      2 * sinPoly (66037872918477 / 100000000000000) *
          cosPoly (66037872918477 / 100000000000000) ≤
        968902804777 / 1000000000000) ∧
    (485015626597 / 500000000000 ≤
        2 * sinPoly (3313398501833 / 5000000000000) *
          cosPoly (3313398501833 / 5000000000000) ∧
      2 * sinPoly (3313398501833 / 5000000000000) *
          cosPoly (3313398501833 / 5000000000000) ≤
        194006250639 / 200000000000) ∧
    (971139158449 / 1000000000000 ≤
        2 * sinPoly (66498067154843 / 100000000000000) *
          cosPoly (66498067154843 / 100000000000000) ∧
      2 * sinPoly (66498067154843 / 100000000000000) *
          cosPoly (66498067154843 / 100000000000000) ≤
        19422783169 / 20000000000) ∧
    (485751945493 / 500000000000 ≤
        2 * sinPoly (66574766194237 / 100000000000000) *
          cosPoly (66574766194237 / 100000000000000) ∧
      2 * sinPoly (66574766194237 / 100000000000000) *
          cosPoly (66574766194237 / 100000000000000) ≤
        971503890987 / 1000000000000) ∧
    (242912285989 / 250000000000 ≤
        2 * sinPoly (13321089161999 / 20000000000000) *
          cosPoly (13321089161999 / 20000000000000) ∧
      2 * sinPoly (13321089161999 / 20000000000000) *
          cosPoly (13321089161999 / 20000000000000) ≤
        971649143957 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_267_640 :
    (193269604947 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (267 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (267 / 640 : ℚ)) ≤ (30198375773 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 2621266370339 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 267 / 640) (mid := 2621266370339 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1069_2560 :
    (483331487889 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1069 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1069 / 2560 : ℚ)) ≤ (966662975779 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 6559301848999 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1069 / 2560) (mid := 6559301848999 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_107_256 :
    (241744117761 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 256 : ℚ)) ≤ (193395294209 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 13130875544301 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 256) (mid := 13130875544301 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_67_160 :
    (24189977309 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 160 : ℚ)) ≤ (967599092361 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 8222137023067 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 160) (mid := 8222137023067 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_429_1024 :
    (967753837093 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (429 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (429 / 1024 : ℚ)) ≤ (483876918547 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 32903887900147 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 429 / 1024) (mid := 32903887900147 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1073_2560 :
    (967908217471 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1073 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1073 / 2560 : ℚ)) ≤ (7561782949 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 16459613854013 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1073 / 2560) (mid := 16459613854013 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_2147_5120 :
    (242015558359 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2147 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2147 / 5120 : ℚ)) ≤ (968062233437 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 65869135031809 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2147 / 5120) (mid := 65869135031809 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_537_1280 :
    (96821588493 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (537 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (537 / 1280 : ℚ)) ≤ (968215884931 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 65899814647567 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 537 / 1280) (mid := 65899814647567 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_2149_5120 :
    (193673834379 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2149 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2149 / 5120 : ℚ)) ≤ (121046146487 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 2637219770533 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2149 / 5120) (mid := 2637219770533 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_215_512 :
    (484261047137 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (215 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (215 / 512 : ℚ)) ≤ (38740883771 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 65961173879083 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 215 / 512) (mid := 65961173879083 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_269_640 :
    (968826845041 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 640 : ℚ)) ≤ (484413422521 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 33011266555299 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 640) (mid := 33011266555299 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_861_2048 :
    (121112850597 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (861 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (861 / 2048 : ℚ)) ≤ (968902804777 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 66037872918477 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 861 / 2048) (mid := 66037872918477 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_64 :
    (485015626597 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 64 : ℚ)) ≤ (194006250639 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 3313398501833 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 64) (mid := 3313398501833 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_867_2048 :
    (971139158449 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (867 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (867 / 2048 : ℚ)) ≤ (19422783169 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 66498067154843 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 867 / 2048) (mid := 66498067154843 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_217_512 :
    (485751945493 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (217 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (217 / 512 : ℚ)) ≤ (971503890987 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 66574766194237 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 217 / 512) (mid := 66574766194237 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2171_5120 :
    (242912285989 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2171 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2171 / 5120 : ℚ)) ≤ (971649143957 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_67
  refine sin_interval (mid := 13321089161999 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2171 / 5120) (mid := 13321089161999 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
