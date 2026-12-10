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
theorem sinCenters_36 :
    (117167376489 / 125000000000 ≤
        2 * sinPoly (60745639200271 / 100000000000000) *
          cosPoly (60745639200271 / 100000000000000) ∧
      2 * sinPoly (60745639200271 / 100000000000000) *
          cosPoly (60745639200271 / 100000000000000) ≤
        937339011913 / 1000000000000) ∧
    (938403534063 / 1000000000000 ≤
        2 * sinPoly (3044951863953 / 5000000000000) *
          cosPoly (3044951863953 / 5000000000000) ∧
      2 * sinPoly (3044951863953 / 5000000000000) *
          cosPoly (3044951863953 / 5000000000000) ≤
        58650220879 / 62500000000) ∧
    (939038008337 / 1000000000000 ≤
        2 * sinPoly (60991076126333 / 100000000000000) *
          cosPoly (60991076126333 / 100000000000000) ∧
      2 * sinPoly (60991076126333 / 100000000000000) *
          cosPoly (60991076126333 / 100000000000000) ≤
        469519004169 / 500000000000) ∧
    (469729611801 / 500000000000 ≤
        2 * sinPoly (61052435357849 / 100000000000000) *
          cosPoly (61052435357849 / 100000000000000) ∧
      2 * sinPoly (61052435357849 / 100000000000000) *
          cosPoly (61052435357849 / 100000000000000) ≤
        939459223603 / 1000000000000) ∧
    (469991876517 / 500000000000 ≤
        2 * sinPoly (61129134397243 / 100000000000000) *
          cosPoly (61129134397243 / 100000000000000) ∧
      2 * sinPoly (61129134397243 / 100000000000000) *
          cosPoly (61129134397243 / 100000000000000) ≤
        187996750607 / 200000000000) ∧
    (471542218733 / 500000000000 ≤
        2 * sinPoly (7698666079201 / 12500000000000) *
          cosPoly (7698666079201 / 12500000000000) ∧
      2 * sinPoly (7698666079201 / 12500000000000) *
          cosPoly (7698666079201 / 12500000000000) ≤
        943084437467 / 1000000000000) ∧
    (943593458161 / 1000000000000 ≤
        2 * sinPoly (61666027673003 / 100000000000000) *
          cosPoly (61666027673003 / 100000000000000) ∧
      2 * sinPoly (61666027673003 / 100000000000000) *
          cosPoly (61666027673003 / 100000000000000) ≤
        471796729081 / 500000000000) ∧
    (58999942257 / 62500000000 ≤
        2 * sinPoly (30863693452259 / 50000000000000) *
          cosPoly (30863693452259 / 50000000000000) ∧
      2 * sinPoly (30863693452259 / 50000000000000) *
          cosPoly (30863693452259 / 50000000000000) ≤
        943999076113 / 1000000000000) ∧
    (944604837261 / 1000000000000 ≤
        2 * sinPoly (61819425751791 / 100000000000000) *
          cosPoly (61819425751791 / 100000000000000) ∧
      2 * sinPoly (61819425751791 / 100000000000000) *
          cosPoly (61819425751791 / 100000000000000) ≤
        472302418631 / 500000000000) ∧
    (472403023233 / 500000000000 ≤
        2 * sinPoly (61850105367549 / 100000000000000) *
          cosPoly (61850105367549 / 100000000000000) ∧
      2 * sinPoly (61850105367549 / 100000000000000) *
          cosPoly (61850105367549 / 100000000000000) ≤
        944806046467 / 1000000000000) ∧
    (47280366269 / 50000000000 ≤
        2 * sinPoly (3098641191529 / 5000000000000) *
          cosPoly (3098641191529 / 5000000000000) ∧
      2 * sinPoly (3098641191529 / 5000000000000) *
          cosPoly (3098641191529 / 5000000000000) ≤
        945607325381 / 1000000000000) ∧
    (473201454013 / 500000000000 ≤
        2 * sinPoly (62095542293611 / 100000000000000) *
          cosPoly (62095542293611 / 100000000000000) ∧
      2 * sinPoly (62095542293611 / 100000000000000) *
          cosPoly (62095542293611 / 100000000000000) ≤
        946402908027 / 1000000000000) ∧
    (946600913083 / 1000000000000 ≤
        2 * sinPoly (7765777738671 / 12500000000000) *
          cosPoly (7765777738671 / 12500000000000) ∧
      2 * sinPoly (7765777738671 / 12500000000000) *
          cosPoly (7765777738671 / 12500000000000) ≤
        236650228271 / 250000000000) ∧
    (947192789611 / 1000000000000 ≤
        2 * sinPoly (31109130378321 / 50000000000000) *
          cosPoly (31109130378321 / 50000000000000) ∧
      2 * sinPoly (31109130378321 / 50000000000000) *
          cosPoly (31109130378321 / 50000000000000) ≤
        236798197403 / 250000000000) ∧
    (947585591017 / 1000000000000 ≤
        2 * sinPoly (62279619988157 / 100000000000000) *
          cosPoly (62279619988157 / 100000000000000) ∧
      2 * sinPoly (62279619988157 / 100000000000000) *
          cosPoly (62279619988157 / 100000000000000) ≤
        473792795509 / 500000000000) ∧
    (947976965377 / 1000000000000 ≤
        2 * sinPoly (7792622402459 / 12500000000000) *
          cosPoly (7792622402459 / 12500000000000) ∧
      2 * sinPoly (7792622402459 / 12500000000000) *
          cosPoly (7792622402459 / 12500000000000) ≤
        473988482689 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_99_256 :
    (117167376489 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (99 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (99 / 256 : ℚ)) ≤ (937339011913 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 60745639200271 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 99 / 256) (mid := 60745639200271 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_397_1024 :
    (938403534063 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (397 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (397 / 1024 : ℚ)) ≤ (58650220879 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 3044951863953 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 397 / 1024) (mid := 3044951863953 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_497_1280 :
    (939038008337 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (497 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (497 / 1280 : ℚ)) ≤ (469519004169 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 60991076126333 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 497 / 1280) (mid := 60991076126333 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_199_512 :
    (469729611801 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (199 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (199 / 512 : ℚ)) ≤ (939459223603 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 61052435357849 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 199 / 512) (mid := 61052435357849 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_797_2048 :
    (469991876517 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (797 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (797 / 2048 : ℚ)) ≤ (187996750607 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 61129134397243 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 797 / 2048) (mid := 61129134397243 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_803_2048 :
    (471542218733 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (803 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (803 / 2048 : ℚ)) ≤ (943084437467 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 7698666079201 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 803 / 2048) (mid := 7698666079201 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_201_512 :
    (943593458161 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (201 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (201 / 512 : ℚ)) ≤ (471796729081 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 61666027673003 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 201 / 512) (mid := 61666027673003 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_503_1280 :
    (58999942257 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (503 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (503 / 1280 : ℚ)) ≤ (943999076113 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 30863693452259 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 503 / 1280) (mid := 30863693452259 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_403_1024 :
    (944604837261 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (403 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (403 / 1024 : ℚ)) ≤ (472302418631 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 61819425751791 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 403 / 1024) (mid := 61819425751791 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_63_160 :
    (472403023233 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 160 : ℚ)) ≤ (944806046467 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 61850105367549 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 160) (mid := 61850105367549 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_101_256 :
    (47280366269 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (101 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (101 / 256 : ℚ)) ≤ (945607325381 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 3098641191529 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 101 / 256) (mid := 3098641191529 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_253_640 :
    (473201454013 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 640 : ℚ)) ≤ (946402908027 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 62095542293611 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 640) (mid := 62095542293611 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_405_1024 :
    (946600913083 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (405 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (405 / 1024 : ℚ)) ≤ (236650228271 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 7765777738671 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 405 / 1024) (mid := 7765777738671 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_507_1280 :
    (947192789611 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (507 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (507 / 1280 : ℚ)) ≤ (236798197403 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 31109130378321 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 507 / 1280) (mid := 31109130378321 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_203_512 :
    (947585591017 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (203 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (203 / 512 : ℚ)) ≤ (473792795509 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 62279619988157 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 203 / 512) (mid := 62279619988157 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_127_320 :
    (947976965377 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 320 : ℚ)) ≤ (473988482689 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 7792622402459 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 320) (mid := 7792622402459 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_37 :
    (474037292961 / 500000000000 ≤
        2 * sinPoly (62356319027551 / 100000000000000) *
          cosPoly (62356319027551 / 100000000000000) ∧
      2 * sinPoly (62356319027551 / 100000000000000) *
          cosPoly (62356319027551 / 100000000000000) ≤
        948074585923 / 1000000000000) ∧
    (948755430601 / 1000000000000 ≤
        2 * sinPoly (62463697682703 / 100000000000000) *
          cosPoly (62463697682703 / 100000000000000) ∧
      2 * sinPoly (62463697682703 / 100000000000000) *
          cosPoly (62463697682703 / 100000000000000) ≤
        474377715301 / 500000000000) ∧
    (949528180593 / 1000000000000 ≤
        2 * sinPoly (31293208072867 / 50000000000000) *
          cosPoly (31293208072867 / 50000000000000) ∧
      2 * sinPoly (31293208072867 / 50000000000000) *
          cosPoly (31293208072867 / 50000000000000) ≤
        474764090297 / 500000000000) ∧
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
    (475906046399 / 500000000000 ≤
        2 * sinPoly (62954571534827 / 100000000000000) *
          cosPoly (62954571534827 / 100000000000000) ∧
      2 * sinPoly (62954571534827 / 100000000000000) *
          cosPoly (62954571534827 / 100000000000000) ≤
        951812092799 / 1000000000000) ∧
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
    (954228095109 / 1000000000000 ≤
        2 * sinPoly (63353406539677 / 100000000000000) *
          cosPoly (63353406539677 / 100000000000000) ∧
      2 * sinPoly (63353406539677 / 100000000000000) *
          cosPoly (63353406539677 / 100000000000000) ≤
        95422809511 / 100000000000) ∧
    (477388508683 / 500000000000 ≤
        2 * sinPoly (1268908907739 / 2000000000000) *
          cosPoly (1268908907739 / 2000000000000) ∧
      2 * sinPoly (1268908907739 / 2000000000000) *
          cosPoly (1268908907739 / 2000000000000) ≤
        954777017367 / 1000000000000) ∧
    (191028233661 / 200000000000 ≤
        2 * sinPoly (31753402309233 / 50000000000000) *
          cosPoly (31753402309233 / 50000000000000) ∧
      2 * sinPoly (31753402309233 / 50000000000000) *
          cosPoly (31753402309233 / 50000000000000) ≤
        477570584153 / 500000000000) ∧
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
        59918967181 / 62500000000) :=
  by
  decide +kernel

theorem sinIv_813_2048 :
    (474037292961 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (813 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (813 / 2048 : ℚ)) ≤ (948074585923 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 62356319027551 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 813 / 2048) (mid := 62356319027551 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_509_1280 :
    (948755430601 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (509 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (509 / 1280 : ℚ)) ≤ (474377715301 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 62463697682703 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 509 / 1280) (mid := 62463697682703 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_51_128 :
    (949528180593 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 128 : ℚ)) ≤ (474764090297 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 31293208072867 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 128) (mid := 31293208072867 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_819_2048 :
    (950961666311 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (819 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (819 / 2048 : ℚ)) ≤ (118870208289 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 62816513263917 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 819 / 2048) (mid := 62816513263917 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_205_512 :
    (951435020969 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (205 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (205 / 512 : ℚ)) ≤ (95143502097 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 62893212303311 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 205 / 512) (mid := 62893212303311 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_513_1280 :
    (475906046399 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (513 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (513 / 1280 : ℚ)) ≤ (951812092799 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 62954571534827 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 513 / 1280) (mid := 62954571534827 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_411_1024 :
    (952375012719 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (411 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (411 / 1024 : ℚ)) ≤ (11904687659 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_37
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
  have h := sinCenters_37
  refine sin_interval (mid := 31538644998929 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 257 / 640) (mid := 31538644998929 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_413_1024 :
    (954228095109 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (413 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (413 / 1024 : ℚ)) ≤ (95422809511 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 63353406539677 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 413 / 1024) (mid := 63353406539677 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_517_1280 :
    (477388508683 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (517 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (517 / 1280 : ℚ)) ≤ (954777017367 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 1268908907739 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 517 / 1280) (mid := 1268908907739 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_207_512 :
    (191028233661 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (207 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (207 / 512 : ℚ)) ≤ (477570584153 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 31753402309233 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 207 / 512) (mid := 31753402309233 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_829_2048 :
    (95559433413 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (829 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (829 / 2048 : ℚ)) ≤ (955594334131 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 3179175182893 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 829 / 2048) (mid := 3179175182893 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_81_200 :
    (477896507399 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (81 / 200 : ℚ)) ∧
      Real.sin (Real.pi * (81 / 200 : ℚ)) ≤ (955793014799 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 63617251235193 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 81 / 200) (mid := 63617251235193 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_32 :
    (239235083933 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 32 : ℚ)) ≤ (956940335733 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 63813600776043 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 32) (mid := 63813600776043 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_835_2048 :
    (59891629463 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (835 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (835 / 2048 : ℚ)) ≤ (958266071409 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 32021848947113 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 835 / 2048) (mid := 32021848947113 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_209_512 :
    (191740694979 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (209 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (209 / 512 : ℚ)) ≤ (59918967181 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 3206019846681 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 209 / 512) (mid := 3206019846681 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_38 :
    (959051773471 / 1000000000000 ≤
        2 * sinPoly (12836351233027 / 20000000000000) *
          cosPoly (12836351233027 / 20000000000000) ∧
      2 * sinPoly (12836351233027 / 20000000000000) *
          cosPoly (12836351233027 / 20000000000000) ≤
        29970367921 / 31250000000) ∧
    (959571513081 / 1000000000000 ≤
        2 * sinPoly (8034224376551 / 12500000000000) *
          cosPoly (8034224376551 / 12500000000000) ∧
      2 * sinPoly (8034224376551 / 12500000000000) *
          cosPoly (8034224376551 / 12500000000000) ≤
        479785756541 / 500000000000) ∧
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
    (480893061573 / 500000000000 ≤
        2 * sinPoly (64672630017259 / 100000000000000) *
          cosPoly (64672630017259 / 100000000000000) ∧
      2 * sinPoly (64672630017259 / 100000000000000) *
          cosPoly (64672630017259 / 100000000000000) ≤
        961786123147 / 1000000000000) ∧
    (962121404269 / 1000000000000 ≤
        2 * sinPoly (32366994624387 / 50000000000000) *
          cosPoly (32366994624387 / 50000000000000) ∧
      2 * sinPoly (32366994624387 / 50000000000000) *
          cosPoly (32366994624387 / 50000000000000) ≤
        96212140427 / 100000000000) ∧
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
    (965713757217 / 1000000000000 ≤
        2 * sinPoly (16352235198861 / 25000000000000) *
          cosPoly (16352235198861 / 25000000000000) ∧
      2 * sinPoly (16352235198861 / 25000000000000) *
          cosPoly (16352235198861 / 25000000000000) ≤
        482856878609 / 500000000000) ∧
    (193238000689 / 200000000000 ≤
        2 * sinPoly (65500979642717 / 100000000000000) *
          cosPoly (65500979642717 / 100000000000000) ∧
      2 * sinPoly (65500979642717 / 100000000000000) *
          cosPoly (65500979642717 / 100000000000000) ≤
        483095001723 / 500000000000) ∧
    (193269604947 / 200000000000 ≤
        2 * sinPoly (2621266370339 / 4000000000000) *
          cosPoly (2621266370339 / 4000000000000) ∧
      2 * sinPoly (2621266370339 / 4000000000000) *
          cosPoly (2621266370339 / 4000000000000) ≤
        30198375773 / 31250000000) ∧
    (241744117761 / 250000000000 ≤
        2 * sinPoly (13130875544301 / 20000000000000) *
          cosPoly (13130875544301 / 20000000000000) ∧
      2 * sinPoly (13130875544301 / 20000000000000) *
          cosPoly (13130875544301 / 20000000000000) ≤
        193395294209 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_523_1280 :
    (959051773471 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (523 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (523 / 1280 : ℚ)) ≤ (29970367921 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 12836351233027 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 523 / 1280) (mid := 12836351233027 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_419_1024 :
    (959571513081 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (419 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (419 / 1024 : ℚ)) ≤ (479785756541 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 8034224376551 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 419 / 1024) (mid := 8034224376551 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_263_640 :
    (60069451007 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (263 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (263 / 640 : ℚ)) ≤ (961111216113 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 16137477888557 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 263 / 640) (mid := 16137477888557 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_421_1024 :
    (961280485811 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (421 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (421 / 1024 : ℚ)) ≤ (240320121453 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 12916118233997 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 421 / 1024) (mid := 12916118233997 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_527_1280 :
    (480893061573 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (527 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (527 / 1280 : ℚ)) ≤ (961786123147 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 64672630017259 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 527 / 1280) (mid := 64672630017259 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_211_512 :
    (962121404269 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 512 : ℚ)) ≤ (96212140427 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 32366994624387 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 512) (mid := 32366994624387 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_845_2048 :
    (240634617011 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (845 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (845 / 2048 : ℚ)) ≤ (192507693609 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 8101336036021 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 845 / 2048) (mid := 8101336036021 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_53_128 :
    (192755213159 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 128 : ℚ)) ≤ (240944016449 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 65040785406351 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 128) (mid := 65040785406351 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_531_1280 :
    (964427773873 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (531 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (531 / 1280 : ℚ)) ≤ (482213886937 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 32581751934691 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 531 / 1280) (mid := 32581751934691 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_851_2048 :
    (482496626427 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (851 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (851 / 2048 : ℚ)) ≤ (192998650571 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 32635441262267 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 851 / 2048) (mid := 32635441262267 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_133_320 :
    (965073672311 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 320 : ℚ)) ≤ (120634209039 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 65286222332413 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 320) (mid := 65286222332413 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_213_512 :
    (965394441697 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 512 : ℚ)) ≤ (482697220849 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 8168447695491 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 512) (mid := 8168447695491 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_533_1280 :
    (965713757217 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (533 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (533 / 1280 : ℚ)) ≤ (482856878609 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 16352235198861 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 533 / 1280) (mid := 16352235198861 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_427_1024 :
    (193238000689 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (427 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (427 / 1024 : ℚ)) ≤ (483095001723 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 65500979642717 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 427 / 1024) (mid := 65500979642717 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_267_640 :
    (193269604947 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (267 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (267 / 640 : ℚ)) ≤ (30198375773 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 2621266370339 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 267 / 640) (mid := 2621266370339 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_107_256 :
    (241744117761 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 256 : ℚ)) ≤ (193395294209 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 13130875544301 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 256) (mid := 13130875544301 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_39 :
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
    (96821588493 / 100000000000 ≤
        2 * sinPoly (65899814647567 / 100000000000000) *
          cosPoly (65899814647567 / 100000000000000) ∧
      2 * sinPoly (65899814647567 / 100000000000000) *
          cosPoly (65899814647567 / 100000000000000) ≤
        968215884931 / 1000000000000) ∧
    (484261047137 / 500000000000 ≤
        2 * sinPoly (65961173879083 / 100000000000000) *
          cosPoly (65961173879083 / 100000000000000) ∧
      2 * sinPoly (65961173879083 / 100000000000000) *
          cosPoly (65961173879083 / 100000000000000) ≤
        38740883771 / 40000000000) ∧
    (121112850597 / 125000000000 ≤
        2 * sinPoly (66037872918477 / 100000000000000) *
          cosPoly (66037872918477 / 100000000000000) ∧
      2 * sinPoly (66037872918477 / 100000000000000) *
          cosPoly (66037872918477 / 100000000000000) ≤
        968902804777 / 1000000000000) ∧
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
    (194358806221 / 200000000000 ≤
        2 * sinPoly (8329515678219 / 12500000000000) *
          cosPoly (8329515678219 / 12500000000000) ∧
      2 * sinPoly (8329515678219 / 12500000000000) *
          cosPoly (8329515678219 / 12500000000000) ≤
        485897015553 / 500000000000) ∧
    (486113248539 / 500000000000 ≤
        2 * sinPoly (2669126570921 / 4000000000000) *
          cosPoly (2669126570921 / 4000000000000) ∧
      2 * sinPoly (2669126570921 / 4000000000000) *
          cosPoly (2669126570921 / 4000000000000) ≤
        972226497079 / 1000000000000) ∧
    (972369920397 / 1000000000000 ≤
        2 * sinPoly (66758843888783 / 100000000000000) *
          cosPoly (66758843888783 / 100000000000000) ∧
      2 * sinPoly (66758843888783 / 100000000000000) *
          cosPoly (66758843888783 / 100000000000000) ≤
        486184960199 / 500000000000) ∧
    (194587990441 / 200000000000 ≤
        2 * sinPoly (33440781175907 / 50000000000000) *
          cosPoly (33440781175907 / 50000000000000) ∧
      2 * sinPoly (33440781175907 / 50000000000000) *
          cosPoly (33440781175907 / 50000000000000) ≤
        486469976103 / 500000000000) ∧
    (194700824619 / 200000000000 ≤
        2 * sinPoly (13400856162969 / 20000000000000) *
          cosPoly (13400856162969 / 20000000000000) ∧
      2 * sinPoly (13400856162969 / 20000000000000) *
          cosPoly (13400856162969 / 20000000000000) ≤
        121688015387 / 125000000000) ∧
    (19472884993 / 20000000000 ≤
        2 * sinPoly (67034960430603 / 100000000000000) *
          cosPoly (67034960430603 / 100000000000000) ∧
      2 * sinPoly (67034960430603 / 100000000000000) *
          cosPoly (67034960430603 / 100000000000000) ≤
        973644249651 / 1000000000000) ∧
    (974062429669 / 1000000000000 ≤
        2 * sinPoly (16781749819469 / 25000000000000) *
          cosPoly (16781749819469 / 25000000000000) ∧
      2 * sinPoly (16781749819469 / 25000000000000) *
          cosPoly (16781749819469 / 25000000000000) ≤
        97406242967 / 100000000000) ∧
    (194867876557 / 200000000000 ≤
        2 * sinPoly (67188358509391 / 100000000000000) *
          cosPoly (67188358509391 / 100000000000000) ∧
      2 * sinPoly (67188358509391 / 100000000000000) *
          cosPoly (67188358509391 / 100000000000000) ≤
        487169691393 / 500000000000) ∧
    (243653717141 / 250000000000 ≤
        2 * sinPoly (67249717740907 / 100000000000000) *
          cosPoly (67249717740907 / 100000000000000) ∧
      2 * sinPoly (67249717740907 / 100000000000000) *
          cosPoly (67249717740907 / 100000000000000) ≤
        194922973713 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_67_160 :
    (24189977309 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 160 : ℚ)) ≤ (967599092361 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 8222137023067 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 160) (mid := 8222137023067 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_429_1024 :
    (967753837093 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (429 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (429 / 1024 : ℚ)) ≤ (483876918547 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 32903887900147 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 429 / 1024) (mid := 32903887900147 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_537_1280 :
    (96821588493 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (537 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (537 / 1280 : ℚ)) ≤ (968215884931 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 65899814647567 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 537 / 1280) (mid := 65899814647567 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_215_512 :
    (484261047137 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (215 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (215 / 512 : ℚ)) ≤ (38740883771 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 65961173879083 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 215 / 512) (mid := 65961173879083 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_861_2048 :
    (121112850597 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (861 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (861 / 2048 : ℚ)) ≤ (968902804777 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 66037872918477 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 861 / 2048) (mid := 66037872918477 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_867_2048 :
    (971139158449 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (867 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (867 / 2048 : ℚ)) ≤ (19422783169 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 66498067154843 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 867 / 2048) (mid := 66498067154843 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_217_512 :
    (485751945493 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (217 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (217 / 512 : ℚ)) ≤ (971503890987 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 66574766194237 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 217 / 512) (mid := 66574766194237 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_543_1280 :
    (194358806221 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (543 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (543 / 1280 : ℚ)) ≤ (485897015553 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 8329515678219 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 543 / 1280) (mid := 8329515678219 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_435_1024 :
    (486113248539 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (435 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (435 / 1024 : ℚ)) ≤ (972226497079 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 2669126570921 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 435 / 1024) (mid := 2669126570921 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_17_40 :
    (972369920397 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 40 : ℚ)) ≤ (486184960199 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 66758843888783 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 40) (mid := 66758843888783 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_256 :
    (194587990441 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 256 : ℚ)) ≤ (486469976103 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 33440781175907 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 256) (mid := 33440781175907 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_273_640 :
    (194700824619 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (273 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (273 / 640 : ℚ)) ≤ (121688015387 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 13400856162969 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 273 / 640) (mid := 13400856162969 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_437_1024 :
    (19472884993 / 20000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (437 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (437 / 1024 : ℚ)) ≤ (973644249651 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 67034960430603 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 437 / 1024) (mid := 67034960430603 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_547_1280 :
    (974062429669 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (547 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (547 / 1280 : ℚ)) ≤ (97406242967 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 16781749819469 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 547 / 1280) (mid := 16781749819469 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_219_512 :
    (194867876557 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (219 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (219 / 512 : ℚ)) ≤ (487169691393 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 67188358509391 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 219 / 512) (mid := 67188358509391 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_137_320 :
    (243653717141 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (137 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (137 / 320 : ℚ)) ≤ (194922973713 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 67249717740907 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 137 / 320) (mid := 67249717740907 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
