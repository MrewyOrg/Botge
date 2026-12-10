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
    (103871198033 / 200000000000 ≤
        2 * sinPoly (6826214506091 / 25000000000000) *
          cosPoly (6826214506091 / 25000000000000) ∧
      2 * sinPoly (6826214506091 / 25000000000000) *
          cosPoly (6826214506091 / 25000000000000) ≤
        259677995083 / 500000000000) ∧
    (520404299261 / 1000000000000 ≤
        2 * sinPoly (684155431397 / 2500000000000) *
          cosPoly (684155431397 / 2500000000000) ∧
      2 * sinPoly (684155431397 / 2500000000000) *
          cosPoly (684155431397 / 2500000000000) ≤
        260202149631 / 500000000000) ∧
    (521975292937 / 1000000000000 ≤
        2 * sinPoly (27458256103153 / 100000000000000) *
          cosPoly (27458256103153 / 100000000000000) ∧
      2 * sinPoly (27458256103153 / 100000000000000) *
          cosPoly (27458256103153 / 100000000000000) ≤
        260987646469 / 500000000000) ∧
    (104499712943 / 200000000000 ≤
        2 * sinPoly (27488935718911 / 100000000000000) *
          cosPoly (27488935718911 / 100000000000000) ∧
      2 * sinPoly (27488935718911 / 100000000000000) *
          cosPoly (27488935718911 / 100000000000000) ≤
        130624641179 / 250000000000) ∧
    (262294841339 / 500000000000 ≤
        2 * sinPoly (13805827090971 / 50000000000000) *
          cosPoly (13805827090971 / 50000000000000) ∧
      2 * sinPoly (13805827090971 / 50000000000000) *
          cosPoly (13805827090971 / 50000000000000) ≤
        524589682679 / 1000000000000) ∧
    (526677640551 / 1000000000000 ≤
        2 * sinPoly (6933593161243 / 25000000000000) *
          cosPoly (6933593161243 / 25000000000000) ∧
      2 * sinPoly (6933593161243 / 25000000000000) *
          cosPoly (6933593161243 / 25000000000000) ≤
        65834705069 / 125000000000) ∧
    (527199134781 / 1000000000000 ≤
        2 * sinPoly (2776505226073 / 10000000000000) *
          cosPoly (2776505226073 / 10000000000000) ∧
      2 * sinPoly (2776505226073 / 10000000000000) *
          cosPoly (2776505226073 / 10000000000000) ≤
        263599567391 / 500000000000) ∧
    (264381212879 / 500000000000 ≤
        2 * sinPoly (27857091108003 / 100000000000000) *
          cosPoly (27857091108003 / 100000000000000) ∧
      2 * sinPoly (27857091108003 / 100000000000000) *
          cosPoly (27857091108003 / 100000000000000) ≤
        528762425759 / 1000000000000) ∧
    (264901812343 / 500000000000 ≤
        2 * sinPoly (27918450339519 / 100000000000000) *
          cosPoly (27918450339519 / 100000000000000) ∧
      2 * sinPoly (27918450339519 / 100000000000000) *
          cosPoly (27918450339519 / 100000000000000) ≤
        529803624687 / 1000000000000) ∧
    (530844025739 / 1000000000000 ≤
        2 * sinPoly (13989904785517 / 50000000000000) *
          cosPoly (13989904785517 / 50000000000000) ∧
      2 * sinPoly (13989904785517 / 50000000000000) *
          cosPoly (13989904785517 / 50000000000000) ≤
        26542201287 / 50000000000) ∧
    (531104001151 / 1000000000000 ≤
        2 * sinPoly (27995149378913 / 100000000000000) *
          cosPoly (27995149378913 / 100000000000000) ∧
      2 * sinPoly (27995149378913 / 100000000000000) *
          cosPoly (27995149378913 / 100000000000000) ≤
        4149250009 / 7812500000) ∧
    (106584485591 / 200000000000 ≤
        2 * sinPoly (5620505606813 / 20000000000000) *
          cosPoly (5620505606813 / 20000000000000) ∧
      2 * sinPoly (5620505606813 / 20000000000000) *
          cosPoly (5620505606813 / 20000000000000) ≤
        133230606989 / 250000000000) ∧
    (534997619887 / 1000000000000 ≤
        2 * sinPoly (3528155812137 / 12500000000000) *
          cosPoly (3528155812137 / 12500000000000) ∧
      2 * sinPoly (3528155812137 / 12500000000000) *
          cosPoly (3528155812137 / 12500000000000) ≤
        33437351243 / 62500000000) ∧
    (538879908531 / 1000000000000 ≤
        2 * sinPoly (28455343615279 / 100000000000000) *
          cosPoly (28455343615279 / 100000000000000) ∧
      2 * sinPoly (28455343615279 / 100000000000000) *
          cosPoly (28455343615279 / 100000000000000) ≤
        134719977133 / 250000000000) ∧
    (540171472729 / 1000000000000 ≤
        2 * sinPoly (28532042654673 / 100000000000000) *
          cosPoly (28532042654673 / 100000000000000) ∧
      2 * sinPoly (28532042654673 / 100000000000000) *
          cosPoly (28532042654673 / 100000000000000) ≤
        54017147273 / 100000000000) ∧
    (27060190453 / 50000000000 ≤
        2 * sinPoly (7148350471547 / 25000000000000) *
          cosPoly (7148350471547 / 25000000000000) ∧
      2 * sinPoly (7148350471547 / 25000000000000) *
          cosPoly (7148350471547 / 25000000000000) ≤
        541203809061 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_89_512 :
    (103871198033 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (89 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (89 / 512 : ℚ)) ≤ (259677995083 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 6826214506091 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 89 / 512) (mid := 6826214506091 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_223_1280 :
    (520404299261 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (223 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (223 / 1280 : ℚ)) ≤ (260202149631 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 684155431397 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 223 / 1280) (mid := 684155431397 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_179_1024 :
    (521975292937 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (179 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (179 / 1024 : ℚ)) ≤ (260987646469 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 27458256103153 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 179 / 1024) (mid := 27458256103153 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_7_40 :
    (104499712943 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 40 : ℚ)) ≤ (130624641179 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 27488935718911 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 40) (mid := 27488935718911 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_45_256 :
    (262294841339 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 256 : ℚ)) ≤ (524589682679 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 13805827090971 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 256) (mid := 13805827090971 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_113_640 :
    (526677640551 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 640 : ℚ)) ≤ (65834705069 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 6933593161243 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 640) (mid := 6933593161243 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_181_1024 :
    (527199134781 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (181 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (181 / 1024 : ℚ)) ≤ (263599567391 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 2776505226073 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 181 / 1024) (mid := 2776505226073 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_227_1280 :
    (264381212879 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 1280 : ℚ)) ≤ (528762425759 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 27857091108003 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 1280) (mid := 27857091108003 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_91_512 :
    (264901812343 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 512 : ℚ)) ≤ (529803624687 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 27918450339519 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 512) (mid := 27918450339519 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_57_320 :
    (530844025739 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 320 : ℚ)) ≤ (26542201287 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 13989904785517 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 320) (mid := 13989904785517 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_365_2048 :
    (531104001151 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (365 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (365 / 2048 : ℚ)) ≤ (4149250009 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 27995149378913 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 365 / 2048) (mid := 27995149378913 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_229_1280 :
    (106584485591 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 1280 : ℚ)) ≤ (133230606989 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 5620505606813 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 1280) (mid := 5620505606813 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_23_128 :
    (534997619887 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 128 : ℚ)) ≤ (33437351243 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 3528155812137 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 128) (mid := 3528155812137 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_371_2048 :
    (538879908531 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (371 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (371 / 2048 : ℚ)) ≤ (134719977133 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 28455343615279 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 371 / 2048) (mid := 28455343615279 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_93_512 :
    (540171472729 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 512 : ℚ)) ≤ (54017147273 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 28532042654673 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 512) (mid := 28532042654673 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_233_1280 :
    (27060190453 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (233 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (233 / 1280 : ℚ)) ≤ (541203809061 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_16
  refine sin_interval (mid := 7148350471547 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 233 / 1280) (mid := 7148350471547 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_17 :
    (16960962027 / 31250000000 ≤
        2 * sinPoly (28685440733461 / 100000000000000) *
          cosPoly (28685440733461 / 100000000000000) ∧
      2 * sinPoly (28685440733461 / 100000000000000) *
          cosPoly (28685440733461 / 100000000000000) ≤
        108550156973 / 200000000000) ∧
    (271633017519 / 500000000000 ≤
        2 * sinPoly (28716120349219 / 100000000000000) *
          cosPoly (28716120349219 / 100000000000000) ∧
      2 * sinPoly (28716120349219 / 100000000000000) *
          cosPoly (28716120349219 / 100000000000000) ≤
        543266035039 / 1000000000000) ∧
    (547894059173 / 1000000000000 ≤
        2 * sinPoly (28992236891039 / 100000000000000) *
          cosPoly (28992236891039 / 100000000000000) ∧
      2 * sinPoly (28992236891039 / 100000000000000) *
          cosPoly (28992236891039 / 100000000000000) ≤
        273947029587 / 500000000000) ∧
    (109886605563 / 200000000000 ≤
        2 * sinPoly (3635534467289 / 12500000000000) *
          cosPoly (3635534467289 / 12500000000000) ∧
      2 * sinPoly (3635534467289 / 12500000000000) *
          cosPoly (3635534467289 / 12500000000000) ≤
        68679128477 / 125000000000) ∧
    (68807246617 / 125000000000 ≤
        2 * sinPoly (29145634969827 / 100000000000000) *
          cosPoly (29145634969827 / 100000000000000) ∧
      2 * sinPoly (29145634969827 / 100000000000000) *
          cosPoly (29145634969827 / 100000000000000) ≤
        550457972937 / 1000000000000) ∧
    (137934497101 / 250000000000 ≤
        2 * sinPoly (29222334009221 / 100000000000000) *
          cosPoly (29222334009221 / 100000000000000) ∧
      2 * sinPoly (29222334009221 / 100000000000000) *
          cosPoly (29222334009221 / 100000000000000) ≤
        110347597681 / 200000000000) ∧
    (555570233019 / 1000000000000 ≤
        2 * sinPoly (7363107781851 / 25000000000000) *
          cosPoly (7363107781851 / 25000000000000) ∧
      2 * sinPoly (7363107781851 / 25000000000000) *
          cosPoly (7363107781851 / 25000000000000) ≤
        27778511651 / 50000000000) ∧
    (559390711859 / 1000000000000 ≤
        2 * sinPoly (29682528245587 / 100000000000000) *
          cosPoly (29682528245587 / 100000000000000) ∧
      2 * sinPoly (29682528245587 / 100000000000000) *
          cosPoly (29682528245587 / 100000000000000) ≤
        27969535593 / 50000000000) ∧
    (560661576197 / 1000000000000 ≤
        2 * sinPoly (29759227284981 / 100000000000000) *
          cosPoly (29759227284981 / 100000000000000) ∧
      2 * sinPoly (29759227284981 / 100000000000000) *
          cosPoly (29759227284981 / 100000000000000) ≤
        280330788099 / 500000000000) ∧
    (561677317921 / 1000000000000 ≤
        2 * sinPoly (29820586516497 / 100000000000000) *
          cosPoly (29820586516497 / 100000000000000) ∧
      2 * sinPoly (29820586516497 / 100000000000000) *
          cosPoly (29820586516497 / 100000000000000) ≤
        280838658961 / 500000000000) ∧
    (563199344013 / 1000000000000 ≤
        2 * sinPoly (2991262536377 / 10000000000000) *
          cosPoly (2991262536377 / 10000000000000) ∧
      2 * sinPoly (2991262536377 / 10000000000000) *
          cosPoly (2991262536377 / 10000000000000) ≤
        281599672007 / 500000000000) ∧
    (22710158057 / 40000000000 ≤
        2 * sinPoly (30188741905589 / 100000000000000) *
          cosPoly (30188741905589 / 100000000000000) ∧
      2 * sinPoly (30188741905589 / 100000000000000) *
          cosPoly (30188741905589 / 100000000000000) ≤
        283876975713 / 500000000000) ∧
    (56825895267 / 100000000000 ≤
        2 * sinPoly (30219421521347 / 100000000000000) *
          cosPoly (30219421521347 / 100000000000000) ∧
      2 * sinPoly (30219421521347 / 100000000000000) *
          cosPoly (30219421521347 / 100000000000000) ≤
        568258952671 / 1000000000000) ∧
    (14244316799 / 25000000000 ≤
        2 * sinPoly (1515573018431 / 5000000000000) *
          cosPoly (1515573018431 / 5000000000000) ∧
      2 * sinPoly (1515573018431 / 5000000000000) *
          cosPoly (1515573018431 / 5000000000000) ≤
        569772671961 / 1000000000000) ∧
    (285390372943 / 500000000000 ≤
        2 * sinPoly (3796602450017 / 12500000000000) *
          cosPoly (3796602450017 / 12500000000000) ∧
      2 * sinPoly (3796602450017 / 12500000000000) *
          cosPoly (3796602450017 / 12500000000000) ≤
        570780745887 / 1000000000000) ∧
    (143009907331 / 250000000000 ≤
        2 * sinPoly (3044951863953 / 10000000000000) *
          cosPoly (3044951863953 / 10000000000000) ∧
      2 * sinPoly (3044951863953 / 10000000000000) *
          cosPoly (3044951863953 / 10000000000000) ≤
        22881585173 / 40000000000) :=
  by
  decide +kernel

theorem sinIv_187_1024 :
    (16960962027 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 1024 : ℚ)) ≤ (108550156973 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 28685440733461 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 1024) (mid := 28685440733461 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_117_640 :
    (271633017519 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 640 : ℚ)) ≤ (543266035039 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 28716120349219 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 640) (mid := 28716120349219 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_189_1024 :
    (547894059173 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 1024 : ℚ)) ≤ (273947029587 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 28992236891039 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 1024) (mid := 28992236891039 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_237_1280 :
    (109886605563 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 1280 : ℚ)) ≤ (68679128477 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 3635534467289 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 1280) (mid := 3635534467289 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_95_512 :
    (68807246617 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (95 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (95 / 512 : ℚ)) ≤ (550457972937 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 29145634969827 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 95 / 512) (mid := 29145634969827 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_381_2048 :
    (137934497101 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (381 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (381 / 2048 : ℚ)) ≤ (110347597681 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 29222334009221 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 381 / 2048) (mid := 29222334009221 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_3_16 :
    (555570233019 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 16 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 16 : ℚ)) ≤ (27778511651 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 7363107781851 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 16) (mid := 7363107781851 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_387_2048 :
    (559390711859 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (387 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (387 / 2048 : ℚ)) ≤ (27969535593 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 29682528245587 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 387 / 2048) (mid := 29682528245587 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_97_512 :
    (560661576197 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 512 : ℚ)) ≤ (280330788099 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 29759227284981 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 512) (mid := 29759227284981 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_243_1280 :
    (561677317921 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 1280 : ℚ)) ≤ (280838658961 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 29820586516497 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 1280) (mid := 29820586516497 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_195_1024 :
    (563199344013 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (195 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (195 / 1024 : ℚ)) ≤ (281599672007 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 2991262536377 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 195 / 1024) (mid := 2991262536377 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_123_640 :
    (22710158057 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 640 : ℚ)) ≤ (283876975713 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 30188741905589 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 640) (mid := 30188741905589 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_197_1024 :
    (56825895267 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (197 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (197 / 1024 : ℚ)) ≤ (568258952671 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 30219421521347 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 197 / 1024) (mid := 30219421521347 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_247_1280 :
    (14244316799 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (247 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (247 / 1280 : ℚ)) ≤ (569772671961 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 1515573018431 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 247 / 1280) (mid := 1515573018431 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_99_512 :
    (285390372943 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (99 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (99 / 512 : ℚ)) ≤ (570780745887 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 3796602450017 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 99 / 512) (mid := 3796602450017 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_397_2048 :
    (143009907331 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (397 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (397 / 2048 : ℚ)) ≤ (22881585173 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_17
  refine sin_interval (mid := 3044951863953 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 397 / 2048) (mid := 3044951863953 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_18 :
    (575808191417 / 1000000000000 ≤
        2 * sinPoly (30679615757713 / 100000000000000) *
          cosPoly (30679615757713 / 100000000000000) ∧
      2 * sinPoly (30679615757713 / 100000000000000) *
          cosPoly (30679615757713 / 100000000000000) ≤
        287904095709 / 500000000000) ∧
    (577813110123 / 1000000000000 ≤
        2 * sinPoly (3850291777593 / 12500000000000) *
          cosPoly (3850291777593 / 12500000000000) ∧
      2 * sinPoly (3850291777593 / 12500000000000) *
          cosPoly (3850291777593 / 12500000000000) ≤
        144453277531 / 250000000000) ∧
    (579564559139 / 1000000000000 ≤
        2 * sinPoly (3863714109487 / 12500000000000) *
          cosPoly (3863714109487 / 12500000000000) ∧
      2 * sinPoly (3863714109487 / 12500000000000) *
          cosPoly (3863714109487 / 12500000000000) ≤
        28978227957 / 50000000000) ∧
    (289907274063 / 500000000000 ≤
        2 * sinPoly (1237002107351 / 4000000000000) *
          cosPoly (1237002107351 / 4000000000000) ∧
      2 * sinPoly (1237002107351 / 4000000000000) *
          cosPoly (1237002107351 / 4000000000000) ≤
        579814548127 / 1000000000000) ∧
    (116162791619 / 200000000000 ≤
        2 * sinPoly (3098641191529 / 10000000000000) *
          cosPoly (3098641191529 / 10000000000000) ∧
      2 * sinPoly (3098641191529 / 10000000000000) *
          cosPoly (3098641191529 / 10000000000000) ≤
        36300872381 / 62500000000) ∧
    (581812493369 / 1000000000000 ≤
        2 * sinPoly (6209554229361 / 20000000000000) *
          cosPoly (6209554229361 / 20000000000000) ∧
      2 * sinPoly (6209554229361 / 20000000000000) *
          cosPoly (6209554229361 / 20000000000000) ≤
        58181249337 / 100000000000) ∧
    (583308652937 / 1000000000000 ≤
        2 * sinPoly (31139809994079 / 100000000000000) *
          cosPoly (31139809994079 / 100000000000000) ∧
      2 * sinPoly (31139809994079 / 100000000000000) *
          cosPoly (31139809994079 / 100000000000000) ≤
        291654326469 / 500000000000) ∧
    (583806933817 / 1000000000000 ≤
        2 * sinPoly (7792622402459 / 25000000000000) *
          cosPoly (7792622402459 / 25000000000000) ∧
      2 * sinPoly (7792622402459 / 25000000000000) *
          cosPoly (7792622402459 / 25000000000000) ≤
        291903466909 / 500000000000) ∧
    (36612366091 / 62500000000 ≤
        2 * sinPoly (31293208072867 / 100000000000000) *
          cosPoly (31293208072867 / 100000000000000) ∧
      2 * sinPoly (31293208072867 / 100000000000000) *
          cosPoly (31293208072867 / 100000000000000) ≤
        585797857457 / 1000000000000) ∧
    (294140774111 / 500000000000 ≤
        2 * sinPoly (3930825768957 / 12500000000000) *
          cosPoly (3930825768957 / 12500000000000) ∧
      2 * sinPoly (3930825768957 / 12500000000000) *
          cosPoly (3930825768957 / 12500000000000) ≤
        588281548223 / 1000000000000) ∧
    (589769106353 / 1000000000000 ≤
        2 * sinPoly (31538644998929 / 100000000000000) *
          cosPoly (31538644998929 / 100000000000000) ∧
      2 * sinPoly (31538644998929 / 100000000000000) *
          cosPoly (31538644998929 / 100000000000000) ≤
        294884553177 / 500000000000) ∧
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
    (749236623 / 1250000000 ≤
        2 * sinPoly (8034224376551 / 25000000000000) *
          cosPoly (8034224376551 / 25000000000000) ∧
      2 * sinPoly (8034224376551 / 25000000000000) *
          cosPoly (8034224376551 / 25000000000000) ≤
        599389298401 / 1000000000000) ∧
    (600616479383 / 1000000000000 ≤
        2 * sinPoly (16106798272799 / 50000000000000) *
          cosPoly (16106798272799 / 50000000000000) ∧
      2 * sinPoly (16106798272799 / 50000000000000) *
          cosPoly (16106798272799 / 50000000000000) ≤
        75077059923 / 125000000000) ∧
    (300798603363 / 500000000000 ≤
        2 * sinPoly (16137477888557 / 50000000000000) *
          cosPoly (16137477888557 / 50000000000000) ∧
      2 * sinPoly (16137477888557 / 50000000000000) *
          cosPoly (16137477888557 / 50000000000000) ≤
        601597206727 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_25_128 :
    (575808191417 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (25 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (25 / 128 : ℚ)) ≤ (287904095709 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 30679615757713 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 25 / 128) (mid := 30679615757713 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_251_1280 :
    (577813110123 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (251 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (251 / 1280 : ℚ)) ≤ (144453277531 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 3850291777593 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 251 / 1280) (mid := 3850291777593 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_403_2048 :
    (579564559139 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (403 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (403 / 2048 : ℚ)) ≤ (28978227957 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 3863714109487 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 403 / 2048) (mid := 3863714109487 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_63_320 :
    (289907274063 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 320 : ℚ)) ≤ (579814548127 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 1237002107351 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 320) (mid := 1237002107351 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_101_512 :
    (116162791619 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (101 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (101 / 512 : ℚ)) ≤ (36300872381 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 3098641191529 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 101 / 512) (mid := 3098641191529 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_253_1280 :
    (581812493369 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 1280 : ℚ)) ≤ (58181249337 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 6209554229361 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 1280) (mid := 6209554229361 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_203_1024 :
    (583308652937 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (203 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (203 / 1024 : ℚ)) ≤ (291654326469 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 31139809994079 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 203 / 1024) (mid := 31139809994079 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_127_640 :
    (583806933817 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 640 : ℚ)) ≤ (291903466909 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 7792622402459 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 640) (mid := 7792622402459 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_51_256 :
    (36612366091 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 256 : ℚ)) ≤ (585797857457 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 31293208072867 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 256) (mid := 31293208072867 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_205_1024 :
    (294140774111 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (205 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (205 / 1024 : ℚ)) ≤ (588281548223 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 3930825768957 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 205 / 1024) (mid := 3930825768957 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_257_1280 :
    (589769106353 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (257 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (257 / 1280 : ℚ)) ≤ (294884553177 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 31538644998929 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 257 / 1280) (mid := 31538644998929 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_103_512 :
    (295379850929 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 512 : ℚ)) ≤ (590759701859 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 7900001057611 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 512) (mid := 7900001057611 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_413_2048 :
    (295998347481 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (413 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (413 / 2048 : ℚ)) ≤ (591996694963 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 15838351634919 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 413 / 2048) (mid := 15838351634919 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_419_2048 :
    (749236623 / 1250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (419 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (419 / 2048 : ℚ)) ≤ (599389298401 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 8034224376551 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 419 / 2048) (mid := 8034224376551 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_105_512 :
    (600616479383 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (105 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (105 / 512 : ℚ)) ≤ (75077059923 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 16106798272799 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 105 / 512) (mid := 16106798272799 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_263_1280 :
    (300798603363 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (263 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (263 / 1280 : ℚ)) ≤ (601597206727 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_18
  refine sin_interval (mid := 16137477888557 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 263 / 1280) (mid := 16137477888557 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_19 :
    (30153329927 / 50000000000 ≤
        2 * sinPoly (32366994624387 / 100000000000000) *
          cosPoly (32366994624387 / 100000000000000) ∧
      2 * sinPoly (32366994624387 / 100000000000000) *
          cosPoly (32366994624387 / 100000000000000) ≤
        603066598541 / 1000000000000) ∧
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
    (60941028589 / 100000000000 ≤
        2 * sinPoly (32765829629237 / 100000000000000) *
          cosPoly (32765829629237 / 100000000000000) ∧
      2 * sinPoly (32765829629237 / 100000000000000) *
          cosPoly (32765829629237 / 100000000000000) ≤
        609410285891 / 1000000000000) ∧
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
    (620057211763 / 1000000000000 ≤
        2 * sinPoly (33440781175907 / 100000000000000) *
          cosPoly (33440781175907 / 100000000000000) ∧
      2 * sinPoly (33440781175907 / 100000000000000) *
          cosPoly (33440781175907 / 100000000000000) ≤
        155014302941 / 250000000000) ∧
    (621019540421 / 1000000000000 ≤
        2 * sinPoly (16751070203711 / 50000000000000) *
          cosPoly (16751070203711 / 50000000000000) ∧
      2 * sinPoly (16751070203711 / 50000000000000) *
          cosPoly (16751070203711 / 50000000000000) ≤
        310509770211 / 500000000000) ∧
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
        622941390559 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_211_1024 :
    (30153329927 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 1024 : ℚ)) ≤ (603066598541 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 32366994624387 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 1024) (mid := 32366994624387 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_33_160 :
    (603555941953 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 160 : ℚ)) ≤ (301777970977 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 6479534848029 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 160) (mid := 6479534848029 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_53_256 :
    (151377760351 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 256 : ℚ)) ≤ (121102208281 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 4065049087897 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 256) (mid := 4065049087897 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_133_640 :
    (607462493301 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 640 : ℚ)) ≤ (303731246651 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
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
  have h := sinCenters_19
  refine sin_interval (mid := 8168447695491 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 1024) (mid := 8168447695491 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_267_1280 :
    (60941028589 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (267 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (267 / 1280 : ℚ)) ≤ (609410285891 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 32765829629237 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 267 / 1280) (mid := 32765829629237 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_107_512 :
    (152595701569 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 512 : ℚ)) ≤ (610382806277 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 32827188860753 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 512) (mid := 32827188860753 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_67_320 :
    (152838601859 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 320 : ℚ)) ≤ (611354407437 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 8222137023067 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 320) (mid := 8222137023067 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_429_2048 :
    (305798581963 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (429 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (429 / 2048 : ℚ)) ≤ (611597163927 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 32903887900147 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 429 / 2048) (mid := 32903887900147 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_269_1280 :
    (613294846229 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 1280 : ℚ)) ≤ (61329484623 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 33011266555299 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 1280) (mid := 33011266555299 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_128 :
    (30761579529 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 128 : ℚ)) ≤ (615231590581 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 3313398501833 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 128) (mid := 3313398501833 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_435_2048 :
    (15471324699 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (435 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (435 / 2048 : ℚ)) ≤ (618852987961 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 33364082136513 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 435 / 2048) (mid := 33364082136513 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_512 :
    (620057211763 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 512 : ℚ)) ≤ (155014302941 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 33440781175907 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 512) (mid := 33440781175907 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_273_1280 :
    (621019540421 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (273 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (273 / 1280 : ℚ)) ≤ (310509770211 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 16751070203711 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 273 / 1280) (mid := 16751070203711 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_219_1024 :
    (311230639687 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (219 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (219 / 1024 : ℚ)) ≤ (995938047 / 1600000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 4199272406837 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 219 / 1024) (mid := 4199272406837 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_137_640 :
    (311470695279 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (137 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (137 / 640 : ℚ)) ≤ (622941390559 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_19
  refine sin_interval (mid := 33624858870453 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 137 / 640) (mid := 33624858870453 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
