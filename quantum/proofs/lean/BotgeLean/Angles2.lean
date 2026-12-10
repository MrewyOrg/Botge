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
    (272621355449 / 1000000000000 ≤
        2 * sinPoly (13805827090971 / 100000000000000) *
          cosPoly (13805827090971 / 100000000000000) ∧
      2 * sinPoly (13805827090971 / 100000000000000) *
          cosPoly (13805827090971 / 100000000000000) ≤
        5452427109 / 20000000000) ∧
    (273801850471 / 1000000000000 ≤
        2 * sinPoly (6933593161243 / 50000000000000) *
          cosPoly (6933593161243 / 50000000000000) ∧
      2 * sinPoly (6933593161243 / 50000000000000) *
          cosPoly (6933593161243 / 50000000000000) ≤
        34225231309 / 125000000000) ∧
    (27557181931 / 100000000000 ≤
        2 * sinPoly (13959225169759 / 100000000000000) *
          cosPoly (13959225169759 / 100000000000000) ∧
      2 * sinPoly (13959225169759 / 100000000000000) *
          cosPoly (13959225169759 / 100000000000000) ≤
        275571819311 / 1000000000000) ∧
    (69040400429 / 250000000000 ≤
        2 * sinPoly (13989904785517 / 100000000000000) *
          cosPoly (13989904785517 / 100000000000000) ∧
      2 * sinPoly (13989904785517 / 100000000000000) *
          cosPoly (13989904785517 / 100000000000000) ≤
        276161601717 / 1000000000000) ∧
    (11258597517 / 40000000000 ≤
        2 * sinPoly (1783252665917 / 12500000000000) *
          cosPoly (1783252665917 / 12500000000000) ∧
      2 * sinPoly (1783252665917 / 12500000000000) *
          cosPoly (1783252665917 / 12500000000000) ≤
        140732468963 / 500000000000) ∧
    (14161540859 / 50000000000 ≤
        2 * sinPoly (1435806017461 / 10000000000000) *
          cosPoly (1435806017461 / 10000000000000) ∧
      2 * sinPoly (1435806017461 / 10000000000000) *
          cosPoly (1435806017461 / 10000000000000) ≤
        283230817181 / 1000000000000) ∧
    (284407537211 / 1000000000000 ≤
        2 * sinPoly (115355355249 / 800000000000) *
          cosPoly (115355355249 / 800000000000) ∧
      2 * sinPoly (115355355249 / 800000000000) *
          cosPoly (115355355249 / 800000000000) ≤
        71101884303 / 250000000000) ∧
    (285877834727 / 1000000000000 ≤
        2 * sinPoly (14496118445519 / 100000000000000) *
          cosPoly (14496118445519 / 100000000000000) ∧
      2 * sinPoly (14496118445519 / 100000000000000) *
          cosPoly (14496118445519 / 100000000000000) ≤
        35734729341 / 125000000000) ∧
    (145142338627 / 500000000000 ≤
        2 * sinPoly (7363107781851 / 50000000000000) *
          cosPoly (7363107781851 / 50000000000000) ∧
      2 * sinPoly (7363107781851 / 50000000000000) *
          cosPoly (7363107781851 / 50000000000000) ≤
        58056935451 / 200000000000) ∧
    (18377520327 / 62500000000 ≤
        2 * sinPoly (1865320638069 / 12500000000000) *
          cosPoly (1865320638069 / 12500000000000) ∧
      2 * sinPoly (1865320638069 / 12500000000000) *
          cosPoly (1865320638069 / 12500000000000) ≤
        294040325233 / 1000000000000) ∧
    (14734268609 / 50000000000 ≤
        2 * sinPoly (2991262536377 / 20000000000000) *
          cosPoly (2991262536377 / 20000000000000) ∧
      2 * sinPoly (2991262536377 / 20000000000000) *
          cosPoly (2991262536377 / 20000000000000) ≤
        294685372181 / 1000000000000) ∧
    (296150888243 / 1000000000000 ≤
        2 * sinPoly (15033011721279 / 100000000000000) *
          cosPoly (15033011721279 / 100000000000000) ∧
      2 * sinPoly (15033011721279 / 100000000000000) *
          cosPoly (15033011721279 / 100000000000000) ≤
        74037722061 / 250000000000) ∧
    (37165349939 / 125000000000 ≤
        2 * sinPoly (3018874190559 / 20000000000000) *
          cosPoly (3018874190559 / 20000000000000) ∧
      2 * sinPoly (3018874190559 / 20000000000000) *
          cosPoly (3018874190559 / 20000000000000) ≤
        297322799513 / 1000000000000) ∧
    (74769956577 / 250000000000 ≤
        2 * sinPoly (3796602450017 / 25000000000000) *
          cosPoly (3796602450017 / 25000000000000) ∧
      2 * sinPoly (3796602450017 / 25000000000000) *
          cosPoly (3796602450017 / 25000000000000) ≤
        299079826309 / 1000000000000) ∧
    (15217240119 / 50000000000 ≤
        2 * sinPoly (15462526341887 / 100000000000000) *
          cosPoly (15462526341887 / 100000000000000) ∧
      2 * sinPoly (15462526341887 / 100000000000000) *
          cosPoly (15462526341887 / 100000000000000) ≤
        304344802381 / 1000000000000) ∧
    (60985845947 / 200000000000 ≤
        2 * sinPoly (3098641191529 / 20000000000000) *
          cosPoly (3098641191529 / 20000000000000) ∧
      2 * sinPoly (3098641191529 / 20000000000000) *
          cosPoly (3098641191529 / 20000000000000) ≤
        38116153717 / 125000000000) :=
  by
  decide +kernel

theorem sinIv_45_512 :
    (272621355449 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 512 : ℚ)) ≤ (5452427109 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 13805827090971 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 512) (mid := 13805827090971 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_113_1280 :
    (273801850471 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 1280 : ℚ)) ≤ (34225231309 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 6933593161243 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 1280) (mid := 6933593161243 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_91_1024 :
    (27557181931 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 1024 : ℚ)) ≤ (275571819311 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 13959225169759 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 1024) (mid := 13959225169759 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_57_640 :
    (69040400429 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 640 : ℚ)) ≤ (276161601717 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 13989904785517 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 640) (mid := 13989904785517 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_93_1024 :
    (11258597517 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 1024 : ℚ)) ≤ (140732468963 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 1783252665917 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 1024) (mid := 1783252665917 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_117_1280 :
    (14161540859 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 1280 : ℚ)) ≤ (283230817181 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 1435806017461 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 1280) (mid := 1435806017461 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_47_512 :
    (284407537211 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 512 : ℚ)) ≤ (71101884303 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 115355355249 / 800000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 512) (mid := 115355355249 / 800000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_189_2048 :
    (285877834727 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 2048 : ℚ)) ≤ (35734729341 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 14496118445519 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 2048) (mid := 14496118445519 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_3_32 :
    (145142338627 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 32 : ℚ)) ≤ (58056935451 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 7363107781851 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 32) (mid := 7363107781851 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_200 :
    (18377520327 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 200 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 200 : ℚ)) ≤ (294040325233 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 1865320638069 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 200) (mid := 1865320638069 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_195_2048 :
    (14734268609 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (195 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (195 / 2048 : ℚ)) ≤ (294685372181 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 2991262536377 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 195 / 2048) (mid := 2991262536377 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_49_512 :
    (296150888243 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (49 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (49 / 512 : ℚ)) ≤ (74037722061 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 15033011721279 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 49 / 512) (mid := 15033011721279 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_123_1280 :
    (37165349939 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 1280 : ℚ)) ≤ (297322799513 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 3018874190559 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 1280) (mid := 3018874190559 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_99_1024 :
    (74769956577 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (99 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (99 / 1024 : ℚ)) ≤ (299079826309 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 3796602450017 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 99 / 1024) (mid := 3796602450017 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_63_640 :
    (15217240119 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 640 : ℚ)) ≤ (304344802381 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 15462526341887 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 640) (mid := 15462526341887 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_101_1024 :
    (60985845947 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (101 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (101 / 1024 : ℚ)) ≤ (38116153717 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_8
  refine sin_interval (mid := 3098641191529 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 101 / 1024) (mid := 3098641191529 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_9 :
    (76670455523 / 250000000000 ≤
        2 * sinPoly (7792622402459 / 50000000000000) *
          cosPoly (7792622402459 / 50000000000000) ∧
      2 * sinPoly (7792622402459 / 50000000000000) *
          cosPoly (7792622402459 / 50000000000000) ≤
        306681822093 / 1000000000000) ∧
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
    (64132930483 / 200000000000 ≤
        2 * sinPoly (16321555583103 / 100000000000000) *
          cosPoly (16321555583103 / 100000000000000) ∧
      2 * sinPoly (16321555583103 / 100000000000000) *
          cosPoly (16321555583103 / 100000000000000) ≤
        2505192597 / 7812500000) ∧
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
        163815089781 / 500000000000) ∧
    (328209843579 / 1000000000000 ≤
        2 * sinPoly (16720390587953 / 100000000000000) *
          cosPoly (16720390587953 / 100000000000000) ∧
      2 * sinPoly (16720390587953 / 100000000000000) *
          cosPoly (16720390587953 / 100000000000000) ≤
        16410492179 / 50000000000) ∧
    (329948093341 / 1000000000000 ≤
        2 * sinPoly (16812429435227 / 100000000000000) *
          cosPoly (16812429435227 / 100000000000000) ∧
      2 * sinPoly (16812429435227 / 100000000000000) *
          cosPoly (16812429435227 / 100000000000000) ≤
        164974046671 / 500000000000) ∧
    (331106305759 / 1000000000000 ≤
        2 * sinPoly (8436894333371 / 50000000000000) *
          cosPoly (8436894333371 / 50000000000000) ∧
      2 * sinPoly (8436894333371 / 50000000000000) *
          cosPoly (8436894333371 / 50000000000000) ≤
        2069414411 / 6250000000) :=
  by
  decide +kernel

theorem sinIv_127_1280 :
    (76670455523 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 1280 : ℚ)) ≤ (306681822093 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 7792622402459 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 1280) (mid := 7792622402459 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_51_512 :
    (307849640041 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 512 : ℚ)) ≤ (153924820021 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 7823302018217 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 512) (mid := 7823302018217 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_205_2048 :
    (38663595039 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (205 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (205 / 2048 : ℚ)) ≤ (309308760313 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 3930825768957 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 205 / 2048) (mid := 3930825768957 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_13_128 :
    (156840870199 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 128 : ℚ)) ≤ (313681740399 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 15953400194011 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 128) (mid := 15953400194011 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_131_1280 :
    (316011286039 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 1280 : ℚ)) ≤ (7900282151 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 8038059328521 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 1280) (mid := 8038059328521 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_211_2048 :
    (63609615477 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 2048 : ℚ)) ≤ (159024038693 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 8091748656097 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 2048) (mid := 8091748656097 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_33_320 :
    (79584732013 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 320 : ℚ)) ≤ (318338928053 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 2024854640009 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 320) (mid := 2024854640009 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_53_512 :
    (9984438463 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 512 : ℚ)) ≤ (319502030817 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 4065049087897 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 512) (mid := 4065049087897 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_133_1280 :
    (64132930483 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 1280 : ℚ)) ≤ (2505192597 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 16321555583103 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 1280) (mid := 16321555583103 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_107_1024 :
    (322407678801 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 1024 : ℚ)) ≤ (161203839401 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 2051699303797 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 1024) (mid := 2051699303797 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_640 :
    (322988445117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 640 : ℚ)) ≤ (161494222559 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 8222137023067 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 640) (mid := 8222137023067 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_256 :
    (162655146081 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 256 : ℚ)) ≤ (325310292163 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 3313398501833 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 256) (mid := 3313398501833 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_17_160 :
    (327630179561 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 160 : ℚ)) ≤ (163815089781 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 4172427743049 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 160) (mid := 4172427743049 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_1024 :
    (328209843579 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 1024 : ℚ)) ≤ (16410492179 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 16720390587953 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 1024) (mid := 16720390587953 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_137_1280 :
    (329948093341 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (137 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (137 / 1280 : ℚ)) ≤ (164974046671 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 16812429435227 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 137 / 1280) (mid := 16812429435227 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_55_512 :
    (331106305759 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (55 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (55 / 512 : ℚ)) ≤ (2069414411 / 6250000000 : ℚ) + angleErr := by
  have h := sinCenters_9
  refine sin_interval (mid := 8436894333371 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 55 / 512) (mid := 8436894333371 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_10 :
    (166276684933 / 500000000000 ≤
        2 * sinPoly (2118810963267 / 12500000000000) *
          cosPoly (2118810963267 / 12500000000000) ∧
      2 * sinPoly (2118810963267 / 12500000000000) *
          cosPoly (2118810963267 / 12500000000000) ≤
        332553369867 / 1000000000000) ∧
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
    (171906674461 / 500000000000 ≤
        2 * sinPoly (4387185053353 / 25000000000000) *
          cosPoly (4387185053353 / 25000000000000) ∧
      2 * sinPoly (4387185053353 / 25000000000000) *
          cosPoly (4387185053353 / 25000000000000) ≤
        343813348923 / 1000000000000) ∧
    (345541324963 / 1000000000000 ≤
        2 * sinPoly (3528155812137 / 20000000000000) *
          cosPoly (3528155812137 / 20000000000000) ∧
      2 * sinPoly (3528155812137 / 20000000000000) *
          cosPoly (3528155812137 / 20000000000000) ≤
        86385331241 / 250000000000) ∧
    (348418680249 / 1000000000000 ≤
        2 * sinPoly (17794177139473 / 100000000000000) *
          cosPoly (17794177139473 / 100000000000000) ∧
      2 * sinPoly (17794177139473 / 100000000000000) *
          cosPoly (17794177139473 / 100000000000000) ≤
        1393674721 / 4000000000) ∧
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
    (88253904049 / 250000000000 ≤
        2 * sinPoly (3607922813107 / 20000000000000) *
          cosPoly (3607922813107 / 20000000000000) ∧
      2 * sinPoly (3607922813107 / 20000000000000) *
          cosPoly (3607922813107 / 20000000000000) ≤
        353015616197 / 1000000000000) ∧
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
        73122599561 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_221_2048 :
    (166276684933 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (221 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (221 / 2048 : ℚ)) ≤ (332553369867 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 2118810963267 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 221 / 2048) (mid := 2118810963267 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_227_2048 :
    (4265240029 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 2048 : ℚ)) ≤ (341219202321 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 8705340971251 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 2048) (mid := 8705340971251 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_57_512 :
    (342660717311 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 512 : ℚ)) ≤ (1338518427 / 3906250000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 2185922622737 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 512) (mid := 2185922622737 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_143_1280 :
    (171906674461 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (143 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (143 / 1280 : ℚ)) ≤ (343813348923 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 4387185053353 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 143 / 1280) (mid := 4387185053353 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_115_1024 :
    (345541324963 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (115 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (115 / 1024 : ℚ)) ≤ (86385331241 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 3528155812137 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 115 / 1024) (mid := 3528155812137 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_29_256 :
    (348418680249 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 256 : ℚ)) ≤ (1393674721 / 4000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 17794177139473 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 256) (mid := 17794177139473 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_73_640 :
    (350718204573 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 640 : ℚ)) ≤ (175359102287 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 2239611950313 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 640) (mid := 2239611950313 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_117_1024 :
    (70258551217 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 1024 : ℚ)) ≤ (175646378043 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 8973787609131 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 1024) (mid := 8973787609131 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_147_1280 :
    (88253904049 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 1280 : ℚ)) ≤ (353015616197 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 3607922813107 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 1280) (mid := 3607922813107 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_59_512 :
    (17708176271 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (59 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (59 / 512 : ℚ)) ≤ (354163525421 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 18100973297051 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 59 / 512) (mid := 18100973297051 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_37_320 :
    (2220693133 / 6250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 320 : ℚ)) ≤ (355310901281 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 9081166264283 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 320) (mid := 9081166264283 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_237_2048 :
    (44449707713 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 2048 : ℚ)) ≤ (71119532341 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 3635534467289 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 2048) (mid := 3635534467289 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_149_1280 :
    (357604045997 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 1280 : ℚ)) ≤ (178802022999 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 18285050991597 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 1280) (mid := 18285050991597 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_15_128 :
    (179947518267 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (15 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (15 / 128 : ℚ)) ≤ (71979007307 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 4601942363657 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 15 / 128) (mid := 4601942363657 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_243_2048 :
    (364184789567 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 2048 : ℚ)) ≤ (5690387337 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 18637866572811 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 2048) (mid := 18637866572811 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_61_512 :
    (91403249451 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (61 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (61 / 512 : ℚ)) ≤ (73122599561 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_10
  refine sin_interval (mid := 3742913122441 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 512) (mid := 3742913122441 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_11 :
    (366754945123 / 1000000000000 ≤
        2 * sinPoly (469398121093 / 2500000000000) *
          cosPoly (469398121093 / 2500000000000) ∧
      2 * sinPoly (469398121093 / 2500000000000) *
          cosPoly (469398121093 / 2500000000000) ≤
        91688736281 / 250000000000) ∧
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
    (374164062971 / 1000000000000 ≤
        2 * sinPoly (19174759848571 / 100000000000000) *
          cosPoly (19174759848571 / 100000000000000) ∧
      2 * sinPoly (19174759848571 / 100000000000000) *
          cosPoly (19174759848571 / 100000000000000) ≤
        93541015743 / 250000000000) ∧
    (93967623911 / 250000000000 ≤
        2 * sinPoly (4816699673961 / 25000000000000) *
          cosPoly (4816699673961 / 25000000000000) ∧
      2 * sinPoly (4816699673961 / 25000000000000) *
          cosPoly (4816699673961 / 25000000000000) ≤
        75174099129 / 200000000000) ∧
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
        77386201103 / 200000000000) ∧
    (194172523349 / 500000000000 ≤
        2 * sinPoly (19941750242513 / 100000000000000) *
          cosPoly (19941750242513 / 100000000000000) ∧
      2 * sinPoly (19941750242513 / 100000000000000) *
          cosPoly (19941750242513 / 100000000000000) ≤
        388345046699 / 1000000000000) ∧
    (19473781093 / 50000000000 ≤
        2 * sinPoly (20003109474029 / 100000000000000) *
          cosPoly (20003109474029 / 100000000000000) ∧
      2 * sinPoly (20003109474029 / 100000000000000) *
          cosPoly (20003109474029 / 100000000000000) ≤
        389475621861 / 1000000000000) ∧
    (195585192151 / 500000000000 ≤
        2 * sinPoly (10047574160651 / 50000000000000) *
          cosPoly (10047574160651 / 50000000000000) ∧
      2 * sinPoly (10047574160651 / 50000000000000) *
          cosPoly (10047574160651 / 50000000000000) ≤
        391170384303 / 1000000000000) ∧
    (396246695891 / 1000000000000 ≤
        2 * sinPoly (20371264863121 / 100000000000000) *
          cosPoly (20371264863121 / 100000000000000) ∧
      2 * sinPoly (20371264863121 / 100000000000000) *
          cosPoly (20371264863121 / 100000000000000) ≤
        99061673973 / 250000000000) ∧
    (49601248427 / 125000000000 ≤
        2 * sinPoly (20401944478879 / 100000000000000) *
          cosPoly (20401944478879 / 100000000000000) ∧
      2 * sinPoly (20401944478879 / 100000000000000) *
          cosPoly (20401944478879 / 100000000000000) ≤
        396809987417 / 1000000000000) ∧
    (398498964761 / 1000000000000 ≤
        2 * sinPoly (2561747915769 / 12500000000000) *
          cosPoly (2561747915769 / 12500000000000) ∧
      2 * sinPoly (2561747915769 / 12500000000000) *
          cosPoly (2561747915769 / 12500000000000) ≤
        199249482381 / 500000000000) ∧
    (79924839969 / 200000000000 ≤
        2 * sinPoly (5138835639417 / 25000000000000) *
          cosPoly (5138835639417 / 25000000000000) ∧
      2 * sinPoly (5138835639417 / 25000000000000) *
          cosPoly (5138835639417 / 25000000000000) ≤
        199812099923 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_153_1280 :
    (366754945123 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (153 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (153 / 1280 : ℚ)) ≤ (91688736281 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 469398121093 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 153 / 1280) (mid := 469398121093 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_123_1024 :
    (368466829953 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 1024 : ℚ)) ≤ (184233414977 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 18867963690993 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 1024) (mid := 18867963690993 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_77_640 :
    (46129647633 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 640 : ℚ)) ≤ (73807436213 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 18898643306751 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 640) (mid := 18898643306751 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_125_1024 :
    (374164062971 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (125 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (125 / 1024 : ℚ)) ≤ (93541015743 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 19174759848571 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 125 / 1024) (mid := 19174759848571 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_157_1280 :
    (93967623911 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 1280 : ℚ)) ≤ (75174099129 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 4816699673961 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 1280) (mid := 4816699673961 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_63_512 :
    (47125926277 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 512 : ℚ)) ≤ (377007410217 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 19328157927359 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 512) (mid := 19328157927359 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_253_2048 :
    (47303469351 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 2048 : ℚ)) ≤ (378427754809 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 19404856966753 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 2048) (mid := 19404856966753 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1_8 :
    (76536686473 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 8 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 8 : ℚ)) ≤ (191341716183 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 2454369260617 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 8) (mid := 2454369260617 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_259_2048 :
    (193465502757 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (259 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (259 / 2048 : ℚ)) ≤ (77386201103 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 19865051203119 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 259 / 2048) (mid := 19865051203119 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_65_512 :
    (194172523349 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (65 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (65 / 512 : ℚ)) ≤ (388345046699 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 19941750242513 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 65 / 512) (mid := 19941750242513 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_163_1280 :
    (19473781093 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 1280 : ℚ)) ≤ (389475621861 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 20003109474029 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 1280) (mid := 20003109474029 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_131_1024 :
    (195585192151 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 1024 : ℚ)) ≤ (391170384303 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 10047574160651 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 1024) (mid := 10047574160651 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_83_640 :
    (396246695891 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 640 : ℚ)) ≤ (99061673973 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 20371264863121 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 640) (mid := 20371264863121 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_133_1024 :
    (49601248427 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 1024 : ℚ)) ≤ (396809987417 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 20401944478879 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 1024) (mid := 20401944478879 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_167_1280 :
    (398498964761 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (167 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (167 / 1280 : ℚ)) ≤ (199249482381 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 2561747915769 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 167 / 1280) (mid := 2561747915769 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_512 :
    (79924839969 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 512 : ℚ)) ≤ (199812099923 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_11
  refine sin_interval (mid := 5138835639417 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 512) (mid := 5138835639417 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
