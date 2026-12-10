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
theorem sinCenters_28 :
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
    (131408514353 / 250000000000 ≤
        2 * sinPoly (27673013413457 / 100000000000000) *
          cosPoly (27673013413457 / 100000000000000) ∧
      2 * sinPoly (27673013413457 / 100000000000000) *
          cosPoly (27673013413457 / 100000000000000) ≤
        525634057413 / 1000000000000) ∧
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
    (527720430523 / 1000000000000 ≤
        2 * sinPoly (3474466484561 / 12500000000000) *
          cosPoly (3474466484561 / 12500000000000) ∧
      2 * sinPoly (3474466484561 / 12500000000000) *
          cosPoly (3474466484561 / 12500000000000) ≤
        131930107631 / 250000000000) ∧
    (528241527581 / 1000000000000 ≤
        2 * sinPoly (13913205746123 / 50000000000000) *
          cosPoly (13913205746123 / 50000000000000) ∧
      2 * sinPoly (13913205746123 / 50000000000000) *
          cosPoly (13913205746123 / 50000000000000) ≤
        264120763791 / 500000000000) ∧
    (264381212879 / 500000000000 ≤
        2 * sinPoly (27857091108003 / 100000000000000) *
          cosPoly (27857091108003 / 100000000000000) ∧
      2 * sinPoly (27857091108003 / 100000000000000) *
          cosPoly (27857091108003 / 100000000000000) ≤
        528762425759 / 1000000000000) ∧
    (264641562429 / 500000000000 ≤
        2 * sinPoly (27887770723761 / 100000000000000) *
          cosPoly (27887770723761 / 100000000000000) ∧
      2 * sinPoly (27887770723761 / 100000000000000) *
          cosPoly (27887770723761 / 100000000000000) ≤
        529283124859 / 1000000000000) ∧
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
        134719977133 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_179_1024 :
    (521975292937 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (179 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (179 / 1024 : ℚ)) ≤ (260987646469 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 27458256103153 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 179 / 1024) (mid := 27458256103153 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_7_40 :
    (104499712943 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 40 : ℚ)) ≤ (130624641179 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 27488935718911 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 40) (mid := 27488935718911 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_45_256 :
    (262294841339 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 256 : ℚ)) ≤ (524589682679 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 13805827090971 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 256) (mid := 13805827090971 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_451_2560 :
    (131408514353 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (451 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (451 / 2560 : ℚ)) ≤ (525634057413 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 27673013413457 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 451 / 2560) (mid := 27673013413457 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_113_640 :
    (526677640551 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 640 : ℚ)) ≤ (65834705069 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 6933593161243 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 640) (mid := 6933593161243 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_181_1024 :
    (527199134781 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (181 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (181 / 1024 : ℚ)) ≤ (263599567391 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 2776505226073 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 181 / 1024) (mid := 2776505226073 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_453_2560 :
    (527720430523 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (453 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (453 / 2560 : ℚ)) ≤ (131930107631 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 3474466484561 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 453 / 2560) (mid := 3474466484561 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_907_5120 :
    (528241527581 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (907 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (907 / 5120 : ℚ)) ≤ (264120763791 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 13913205746123 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 907 / 5120) (mid := 13913205746123 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_227_1280 :
    (264381212879 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 1280 : ℚ)) ≤ (528762425759 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 27857091108003 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 1280) (mid := 27857091108003 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_909_5120 :
    (264641562429 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (909 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (909 / 5120 : ℚ)) ≤ (529283124859 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 27887770723761 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 909 / 5120) (mid := 27887770723761 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_91_512 :
    (264901812343 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 512 : ℚ)) ≤ (529803624687 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 27918450339519 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 512) (mid := 27918450339519 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_57_320 :
    (530844025739 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 320 : ℚ)) ≤ (26542201287 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 13989904785517 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 320) (mid := 13989904785517 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_365_2048 :
    (531104001151 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (365 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (365 / 2048 : ℚ)) ≤ (4149250009 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 27995149378913 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 365 / 2048) (mid := 27995149378913 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_229_1280 :
    (106584485591 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 1280 : ℚ)) ≤ (133230606989 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 5620505606813 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 1280) (mid := 5620505606813 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_23_128 :
    (534997619887 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 128 : ℚ)) ≤ (33437351243 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 3528155812137 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 128) (mid := 3528155812137 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_371_2048 :
    (538879908531 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (371 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (371 / 2048 : ℚ)) ≤ (134719977133 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 28455343615279 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 371 / 2048) (mid := 28455343615279 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_29 :
    (539138322911 / 1000000000000 ≤
        2 * sinPoly (14235341711579 / 50000000000000) *
          cosPoly (14235341711579 / 50000000000000) ∧
      2 * sinPoly (14235341711579 / 50000000000000) *
          cosPoly (14235341711579 / 50000000000000) ≤
        16848072591 / 31250000000) ∧
    (540171472729 / 1000000000000 ≤
        2 * sinPoly (28532042654673 / 100000000000000) *
          cosPoly (28532042654673 / 100000000000000) ∧
      2 * sinPoly (28532042654673 / 100000000000000) *
          cosPoly (28532042654673 / 100000000000000) ≤
        54017147273 / 100000000000) ∧
    (270343871339 / 500000000000 ≤
        2 * sinPoly (28562722270431 / 100000000000000) *
          cosPoly (28562722270431 / 100000000000000) ∧
      2 * sinPoly (28562722270431 / 100000000000000) *
          cosPoly (28562722270431 / 100000000000000) ≤
        540687742679 / 1000000000000) ∧
    (27060190453 / 50000000000 ≤
        2 * sinPoly (7148350471547 / 25000000000000) *
          cosPoly (7148350471547 / 25000000000000) ∧
      2 * sinPoly (7148350471547 / 25000000000000) *
          cosPoly (7148350471547 / 25000000000000) ≤
        541203809061 / 1000000000000) ∧
    (541719671681 / 1000000000000 ≤
        2 * sinPoly (14312040750973 / 50000000000000) *
          cosPoly (14312040750973 / 50000000000000) ∧
      2 * sinPoly (14312040750973 / 50000000000000) *
          cosPoly (14312040750973 / 50000000000000) ≤
        270859835841 / 500000000000) ∧
    (542235330347 / 1000000000000 ≤
        2 * sinPoly (3581845139713 / 12500000000000) *
          cosPoly (3581845139713 / 12500000000000) ∧
      2 * sinPoly (3581845139713 / 12500000000000) *
          cosPoly (3581845139713 / 12500000000000) ≤
        135558832587 / 250000000000) ∧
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
    (27214796079 / 50000000000 ≤
        2 * sinPoly (5755495916147 / 20000000000000) *
          cosPoly (5755495916147 / 20000000000000) ∧
      2 * sinPoly (5755495916147 / 20000000000000) *
          cosPoly (5755495916147 / 20000000000000) ≤
        544295921581 / 1000000000000) ∧
    (272662494211 / 500000000000 ≤
        2 * sinPoly (115355355249 / 400000000000) *
          cosPoly (115355355249 / 400000000000) ∧
      2 * sinPoly (115355355249 / 400000000000) *
          cosPoly (115355355249 / 400000000000) ≤
        545324988423 / 1000000000000) ∧
    (547894059173 / 1000000000000 ≤
        2 * sinPoly (28992236891039 / 100000000000000) *
          cosPoly (28992236891039 / 100000000000000) ∧
      2 * sinPoly (28992236891039 / 100000000000000) *
          cosPoly (28992236891039 / 100000000000000) ≤
        273947029587 / 500000000000) ∧
    (548407255257 / 1000000000000 ≤
        2 * sinPoly (7255729126699 / 25000000000000) *
          cosPoly (7255729126699 / 25000000000000) ∧
      2 * sinPoly (7255729126699 / 25000000000000) *
          cosPoly (7255729126699 / 25000000000000) ≤
        274203627629 / 500000000000) ∧
    (548920244869 / 1000000000000 ≤
        2 * sinPoly (14526798061277 / 50000000000000) *
          cosPoly (14526798061277 / 50000000000000) ∧
      2 * sinPoly (14526798061277 / 50000000000000) *
          cosPoly (14526798061277 / 50000000000000) ≤
        54892024487 / 100000000000) ∧
    (109886605563 / 200000000000 ≤
        2 * sinPoly (3635534467289 / 12500000000000) *
          cosPoly (3635534467289 / 12500000000000) ∧
      2 * sinPoly (3635534467289 / 12500000000000) *
          cosPoly (3635534467289 / 12500000000000) ≤
        68679128477 / 125000000000) ∧
    (549945603901 / 1000000000000 ≤
        2 * sinPoly (29114955354069 / 100000000000000) *
          cosPoly (29114955354069 / 100000000000000) ∧
      2 * sinPoly (29114955354069 / 100000000000000) *
          cosPoly (29114955354069 / 100000000000000) ≤
        274972801951 / 500000000000) ∧
    (68807246617 / 125000000000 ≤
        2 * sinPoly (29145634969827 / 100000000000000) *
          cosPoly (29145634969827 / 100000000000000) ∧
      2 * sinPoly (29145634969827 / 100000000000000) *
          cosPoly (29145634969827 / 100000000000000) ≤
        550457972937 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_29_160 :
    (539138322911 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 160 : ℚ)) ≤ (16848072591 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 14235341711579 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 160) (mid := 14235341711579 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_93_512 :
    (540171472729 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 512 : ℚ)) ≤ (54017147273 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 28532042654673 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 512) (mid := 28532042654673 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_931_5120 :
    (270343871339 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (931 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (931 / 5120 : ℚ)) ≤ (540687742679 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 28562722270431 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 931 / 5120) (mid := 28562722270431 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_233_1280 :
    (27060190453 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (233 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (233 / 1280 : ℚ)) ≤ (541203809061 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 7148350471547 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 233 / 1280) (mid := 7148350471547 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_933_5120 :
    (541719671681 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (933 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (933 / 5120 : ℚ)) ≤ (270859835841 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 14312040750973 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 933 / 5120) (mid := 14312040750973 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_467_2560 :
    (542235330347 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (467 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (467 / 2560 : ℚ)) ≤ (135558832587 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 3581845139713 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 467 / 2560) (mid := 3581845139713 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_187_1024 :
    (16960962027 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 1024 : ℚ)) ≤ (108550156973 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 28685440733461 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 1024) (mid := 28685440733461 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_117_640 :
    (271633017519 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 640 : ℚ)) ≤ (543266035039 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 28716120349219 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 640) (mid := 28716120349219 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_469_2560 :
    (27214796079 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (469 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (469 / 2560 : ℚ)) ≤ (544295921581 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 5755495916147 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 469 / 2560) (mid := 5755495916147 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_47_256 :
    (272662494211 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 256 : ℚ)) ≤ (545324988423 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 115355355249 / 400000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 256) (mid := 115355355249 / 400000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_189_1024 :
    (547894059173 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 1024 : ℚ)) ≤ (273947029587 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 28992236891039 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 1024) (mid := 28992236891039 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_473_2560 :
    (548407255257 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (473 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (473 / 2560 : ℚ)) ≤ (274203627629 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 7255729126699 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 473 / 2560) (mid := 7255729126699 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_947_5120 :
    (548920244869 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (947 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (947 / 5120 : ℚ)) ≤ (54892024487 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 14526798061277 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 947 / 5120) (mid := 14526798061277 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_237_1280 :
    (109886605563 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 1280 : ℚ)) ≤ (68679128477 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 3635534467289 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 1280) (mid := 3635534467289 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_949_5120 :
    (549945603901 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (949 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (949 / 5120 : ℚ)) ≤ (274972801951 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 29114955354069 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 949 / 5120) (mid := 29114955354069 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_95_512 :
    (68807246617 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (95 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (95 / 512 : ℚ)) ≤ (550457972937 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 29145634969827 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 95 / 512) (mid := 29145634969827 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_30 :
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
    (280584776349 / 500000000000 ≤
        2 * sinPoly (29789906900739 / 100000000000000) *
          cosPoly (29789906900739 / 100000000000000) ∧
      2 * sinPoly (29789906900739 / 100000000000000) *
          cosPoly (29789906900739 / 100000000000000) ≤
        561169552699 / 1000000000000) ∧
    (561677317921 / 1000000000000 ≤
        2 * sinPoly (29820586516497 / 100000000000000) *
          cosPoly (29820586516497 / 100000000000000) ∧
      2 * sinPoly (29820586516497 / 100000000000000) *
          cosPoly (29820586516497 / 100000000000000) ≤
        280838658961 / 500000000000) ∧
    (140546217919 / 250000000000 ≤
        2 * sinPoly (5970253226451 / 20000000000000) *
          cosPoly (5970253226451 / 20000000000000) ∧
      2 * sinPoly (5970253226451 / 20000000000000) *
          cosPoly (5970253226451 / 20000000000000) ≤
        562184871677 / 1000000000000) ∧
    (56269221377 / 100000000000 ≤
        2 * sinPoly (7470486437003 / 25000000000000) *
          cosPoly (7470486437003 / 25000000000000) ∧
      2 * sinPoly (7470486437003 / 25000000000000) *
          cosPoly (7470486437003 / 25000000000000) ≤
        562692213771 / 1000000000000) ∧
    (563199344013 / 1000000000000 ≤
        2 * sinPoly (2991262536377 / 10000000000000) *
          cosPoly (2991262536377 / 10000000000000) ∧
      2 * sinPoly (2991262536377 / 10000000000000) *
          cosPoly (2991262536377 / 10000000000000) ≤
        281599672007 / 500000000000) ∧
    (565731810783 / 1000000000000 ≤
        2 * sinPoly (30066023442559 / 100000000000000) *
          cosPoly (30066023442559 / 100000000000000) ∧
      2 * sinPoly (30066023442559 / 100000000000000) *
          cosPoly (30066023442559 / 100000000000000) ≤
        17679119087 / 31250000000) ∧
    (566743307857 / 1000000000000 ≤
        2 * sinPoly (15063691337037 / 50000000000000) *
          cosPoly (15063691337037 / 50000000000000) ∧
      2 * sinPoly (15063691337037 / 50000000000000) *
          cosPoly (15063691337037 / 50000000000000) ≤
        283371653929 / 500000000000) ∧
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
    (568763739967 / 1000000000000 ≤
        2 * sinPoly (6050020227421 / 20000000000000) *
          cosPoly (6050020227421 / 20000000000000) ∧
      2 * sinPoly (6050020227421 / 20000000000000) *
          cosPoly (6050020227421 / 20000000000000) ≤
        8886933437 / 15625000000) ∧
    (569268313127 / 1000000000000 ≤
        2 * sinPoly (30280780752863 / 100000000000000) *
          cosPoly (30280780752863 / 100000000000000) ∧
      2 * sinPoly (30280780752863 / 100000000000000) *
          cosPoly (30280780752863 / 100000000000000) ≤
        71158539141 / 125000000000) ∧
    (14244316799 / 25000000000 ≤
        2 * sinPoly (1515573018431 / 5000000000000) *
          cosPoly (1515573018431 / 5000000000000) ∧
      2 * sinPoly (1515573018431 / 5000000000000) *
          cosPoly (1515573018431 / 5000000000000) ≤
        569772671961 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_381_2048 :
    (137934497101 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (381 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (381 / 2048 : ℚ)) ≤ (110347597681 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 29222334009221 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 381 / 2048) (mid := 29222334009221 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_3_16 :
    (555570233019 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 16 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 16 : ℚ)) ≤ (27778511651 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 7363107781851 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 16) (mid := 7363107781851 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_387_2048 :
    (559390711859 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (387 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (387 / 2048 : ℚ)) ≤ (27969535593 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 29682528245587 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 387 / 2048) (mid := 29682528245587 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_97_512 :
    (560661576197 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 512 : ℚ)) ≤ (280330788099 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 29759227284981 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 512) (mid := 29759227284981 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_971_5120 :
    (280584776349 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (971 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (971 / 5120 : ℚ)) ≤ (561169552699 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 29789906900739 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 971 / 5120) (mid := 29789906900739 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_243_1280 :
    (561677317921 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 1280 : ℚ)) ≤ (280838658961 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 29820586516497 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 1280) (mid := 29820586516497 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_973_5120 :
    (140546217919 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (973 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (973 / 5120 : ℚ)) ≤ (562184871677 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 5970253226451 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 973 / 5120) (mid := 5970253226451 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_487_2560 :
    (56269221377 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (487 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (487 / 2560 : ℚ)) ≤ (562692213771 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 7470486437003 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 487 / 2560) (mid := 7470486437003 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_195_1024 :
    (563199344013 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (195 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (195 / 1024 : ℚ)) ≤ (281599672007 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 2991262536377 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 195 / 1024) (mid := 2991262536377 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_49_256 :
    (565731810783 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (49 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (49 / 256 : ℚ)) ≤ (17679119087 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 30066023442559 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 49 / 256) (mid := 30066023442559 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_491_2560 :
    (566743307857 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (491 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (491 / 2560 : ℚ)) ≤ (283371653929 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 15063691337037 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 491 / 2560) (mid := 15063691337037 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_123_640 :
    (22710158057 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 640 : ℚ)) ≤ (283876975713 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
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
  have h := sinCenters_30
  refine sin_interval (mid := 30219421521347 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 197 / 1024) (mid := 30219421521347 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_493_2560 :
    (568763739967 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (493 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (493 / 2560 : ℚ)) ≤ (8886933437 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 6050020227421 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 493 / 2560) (mid := 6050020227421 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_987_5120 :
    (569268313127 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (987 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (987 / 5120 : ℚ)) ≤ (71158539141 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 30280780752863 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 987 / 5120) (mid := 30280780752863 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_247_1280 :
    (14244316799 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (247 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (247 / 1280 : ℚ)) ≤ (569772671961 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 1515573018431 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 247 / 1280) (mid := 1515573018431 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_31 :
    (570276816277 / 1000000000000 ≤
        2 * sinPoly (15171069992189 / 50000000000000) *
          cosPoly (15171069992189 / 50000000000000) ∧
      2 * sinPoly (15171069992189 / 50000000000000) *
          cosPoly (15171069992189 / 50000000000000) ≤
        285138408139 / 500000000000) ∧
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
        22881585173 / 40000000000) ∧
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
    (581313335163 / 1000000000000 ≤
        2 * sinPoly (3877136441381 / 12500000000000) *
          cosPoly (3877136441381 / 12500000000000) ∧
      2 * sinPoly (3877136441381 / 12500000000000) *
          cosPoly (3877136441381 / 12500000000000) ≤
        145328333791 / 250000000000) ∧
    (581812493369 / 1000000000000 ≤
        2 * sinPoly (6209554229361 / 20000000000000) *
          cosPoly (6209554229361 / 20000000000000) ∧
      2 * sinPoly (6209554229361 / 20000000000000) *
          cosPoly (6209554229361 / 20000000000000) ≤
        58181249337 / 100000000000) ∧
    (23292457301 / 40000000000 ≤
        2 * sinPoly (31078450762563 / 100000000000000) *
          cosPoly (31078450762563 / 100000000000000) ∧
      2 * sinPoly (31078450762563 / 100000000000000) *
          cosPoly (31078450762563 / 100000000000000) ≤
        291155716263 / 500000000000) ∧
    (145702538111 / 250000000000 ≤
        2 * sinPoly (31109130378321 / 100000000000000) *
          cosPoly (31109130378321 / 100000000000000) ∧
      2 * sinPoly (31109130378321 / 100000000000000) *
          cosPoly (31109130378321 / 100000000000000) ≤
        116562030489 / 200000000000) ∧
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
    (146200708997 / 250000000000 ≤
        2 * sinPoly (3903981105169 / 12500000000000) *
          cosPoly (3903981105169 / 12500000000000) ∧
      2 * sinPoly (3903981105169 / 12500000000000) *
          cosPoly (3903981105169 / 12500000000000) ≤
        584802835989 / 1000000000000) ∧
    (36612366091 / 62500000000 ≤
        2 * sinPoly (31293208072867 / 100000000000000) *
          cosPoly (31293208072867 / 100000000000000) ∧
      2 * sinPoly (31293208072867 / 100000000000000) *
          cosPoly (31293208072867 / 100000000000000) ≤
        585797857457 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_989_5120 :
    (570276816277 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (989 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (989 / 5120 : ℚ)) ≤ (285138408139 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 15171069992189 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 989 / 5120) (mid := 15171069992189 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_99_512 :
    (285390372943 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (99 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (99 / 512 : ℚ)) ≤ (570780745887 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 3796602450017 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 99 / 512) (mid := 3796602450017 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_397_2048 :
    (143009907331 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (397 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (397 / 2048 : ℚ)) ≤ (22881585173 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 3044951863953 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 397 / 2048) (mid := 3044951863953 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_25_128 :
    (575808191417 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (25 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (25 / 128 : ℚ)) ≤ (287904095709 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 30679615757713 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 25 / 128) (mid := 30679615757713 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_251_1280 :
    (577813110123 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (251 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (251 / 1280 : ℚ)) ≤ (144453277531 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 3850291777593 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 251 / 1280) (mid := 3850291777593 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_403_2048 :
    (579564559139 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (403 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (403 / 2048 : ℚ)) ≤ (28978227957 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 3863714109487 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 403 / 2048) (mid := 3863714109487 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_63_320 :
    (289907274063 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 320 : ℚ)) ≤ (579814548127 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 1237002107351 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 320) (mid := 1237002107351 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_101_512 :
    (116162791619 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (101 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (101 / 512 : ℚ)) ≤ (36300872381 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 3098641191529 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 101 / 512) (mid := 3098641191529 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1011_5120 :
    (581313335163 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1011 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1011 / 5120 : ℚ)) ≤ (145328333791 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 3877136441381 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1011 / 5120) (mid := 3877136441381 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_253_1280 :
    (581812493369 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 1280 : ℚ)) ≤ (58181249337 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 6209554229361 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 1280) (mid := 6209554229361 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1013_5120 :
    (23292457301 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1013 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1013 / 5120 : ℚ)) ≤ (291155716263 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 31078450762563 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1013 / 5120) (mid := 31078450762563 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_507_2560 :
    (145702538111 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (507 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (507 / 2560 : ℚ)) ≤ (116562030489 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 31109130378321 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 507 / 2560) (mid := 31109130378321 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_203_1024 :
    (583308652937 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (203 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (203 / 1024 : ℚ)) ≤ (291654326469 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 31139809994079 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 203 / 1024) (mid := 31139809994079 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_127_640 :
    (583806933817 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 640 : ℚ)) ≤ (291903466909 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 7792622402459 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 640) (mid := 7792622402459 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_509_2560 :
    (146200708997 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (509 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (509 / 2560 : ℚ)) ≤ (584802835989 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 3903981105169 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 509 / 2560) (mid := 3903981105169 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_51_256 :
    (36612366091 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 256 : ℚ)) ≤ (585797857457 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 31293208072867 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 256) (mid := 31293208072867 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
