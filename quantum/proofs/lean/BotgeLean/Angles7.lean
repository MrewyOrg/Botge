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
    (162807265941 / 200000000000 ≤
        2 * sinPoly (9510680884891 / 20000000000000) *
          cosPoly (9510680884891 / 20000000000000) ∧
      2 * sinPoly (9510680884891 / 20000000000000) *
          cosPoly (9510680884891 / 20000000000000) ≤
        407018164853 / 500000000000) ∧
    (814748482527 / 1000000000000 ≤
        2 * sinPoly (4761476365597 / 10000000000000) *
          cosPoly (4761476365597 / 10000000000000) ∧
      2 * sinPoly (4761476365597 / 10000000000000) *
          cosPoly (4761476365597 / 10000000000000) ≤
        25460890079 / 31250000000) ∧
    (25466447783 / 31250000000 ≤
        2 * sinPoly (47630103463849 / 100000000000000) *
          cosPoly (47630103463849 / 100000000000000) ∧
      2 * sinPoly (47630103463849 / 100000000000000) *
          cosPoly (47630103463849 / 100000000000000) ≤
        814926329057 / 1000000000000) ∧
    (81616910611 / 100000000000 ≤
        2 * sinPoly (47737482119001 / 100000000000000) *
          cosPoly (47737482119001 / 100000000000000) ∧
      2 * sinPoly (47737482119001 / 100000000000000) *
          cosPoly (47737482119001 / 100000000000000) ≤
        816169106111 / 1000000000000) ∧
    (817584813151 / 1000000000000 ≤
        2 * sinPoly (2991262536377 / 6250000000000) *
          cosPoly (2991262536377 / 6250000000000) ∧
      2 * sinPoly (2991262536377 / 6250000000000) *
          cosPoly (2991262536377 / 6250000000000) ≤
        25549525411 / 31250000000) ∧
    (820225982569 / 1000000000000 ≤
        2 * sinPoly (9618059540043 / 20000000000000) *
          cosPoly (9618059540043 / 20000000000000) ∧
      2 * sinPoly (9618059540043 / 20000000000000) *
          cosPoly (9618059540043 / 20000000000000) ≤
        82022598257 / 100000000000) ∧
    (821102514991 / 1000000000000 ≤
        2 * sinPoly (48166996739609 / 100000000000000) *
          cosPoly (48166996739609 / 100000000000000) ∧
      2 * sinPoly (48166996739609 / 100000000000000) *
          cosPoly (48166996739609 / 100000000000000) ≤
        51318907187 / 62500000000) ∧
    (821802349891 / 1000000000000 ≤
        2 * sinPoly (385826847769 / 800000000000) *
          cosPoly (385826847769 / 800000000000) ∧
      2 * sinPoly (385826847769 / 800000000000) *
          cosPoly (385826847769 / 800000000000) ≤
        205450587473 / 250000000000) ∧
    (6582798251 / 8000000000 ≤
        2 * sinPoly (24160197409199 / 50000000000000) *
          cosPoly (24160197409199 / 50000000000000) ∧
      2 * sinPoly (24160197409199 / 50000000000000) *
          cosPoly (24160197409199 / 50000000000000) ≤
        6428513917 / 7812500000) ∧
    (41159915289 / 50000000000 ≤
        2 * sinPoly (9670214886831 / 20000000000000) *
          cosPoly (9670214886831 / 20000000000000) ∧
      2 * sinPoly (9670214886831 / 20000000000000) *
          cosPoly (9670214886831 / 20000000000000) ≤
        823198305781 / 1000000000000) ∧
    (165264212569 / 200000000000 ≤
        2 * sinPoly (1945087639039 / 4000000000000) *
          cosPoly (1945087639039 / 4000000000000) ∧
      2 * sinPoly (1945087639039 / 4000000000000) *
          cosPoly (1945087639039 / 4000000000000) ≤
        413160531423 / 500000000000) ∧
    (16547127733 / 20000000000 ≤
        2 * sinPoly (3044951863953 / 6250000000000) *
          cosPoly (3044951863953 / 6250000000000) ∧
      2 * sinPoly (3044951863953 / 6250000000000) *
          cosPoly (3044951863953 / 6250000000000) ≤
        827356386651 / 1000000000000) ∧
    (828045045257 / 1000000000000 ≤
        2 * sinPoly (48780589054763 / 100000000000000) *
          cosPoly (48780589054763 / 100000000000000) ∧
      2 * sinPoly (48780589054763 / 100000000000000) *
          cosPoly (48780589054763 / 100000000000000) ≤
        414022522629 / 500000000000) ∧
    (828904114771 / 1000000000000 ≤
        2 * sinPoly (24428644047079 / 50000000000000) *
          cosPoly (24428644047079 / 50000000000000) ∧
      2 * sinPoly (24428644047079 / 50000000000000) *
          cosPoly (24428644047079 / 50000000000000) ≤
        207226028693 / 250000000000) ∧
    (415734806151 / 500000000000 ≤
        2 * sinPoly (49087385212341 / 100000000000000) *
          cosPoly (49087385212341 / 100000000000000) ∧
      2 * sinPoly (49087385212341 / 100000000000000) *
          cosPoly (49087385212341 / 100000000000000) ≤
        831469612303 / 1000000000000) ∧
    (417008750553 / 500000000000 ≤
        2 * sinPoly (49317482330523 / 100000000000000) *
          cosPoly (49317482330523 / 100000000000000) ∧
      2 * sinPoly (49317482330523 / 100000000000000) *
          cosPoly (49317482330523 / 100000000000000) ≤
        834017501107 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_155_512 :
    (162807265941 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (155 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (155 / 512 : ℚ)) ≤ (407018164853 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 9510680884891 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 155 / 512) (mid := 9510680884891 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_97_320 :
    (814748482527 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 320 : ℚ)) ≤ (25460890079 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 4761476365597 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 320) (mid := 4761476365597 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_621_2048 :
    (25466447783 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (621 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (621 / 2048 : ℚ)) ≤ (814926329057 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 47630103463849 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 621 / 2048) (mid := 47630103463849 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_389_1280 :
    (81616910611 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (389 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (389 / 1280 : ℚ)) ≤ (816169106111 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 47737482119001 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 389 / 1280) (mid := 47737482119001 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_39_128 :
    (817584813151 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (39 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (39 / 128 : ℚ)) ≤ (25549525411 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 2991262536377 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 39 / 128) (mid := 2991262536377 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_627_2048 :
    (820225982569 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (627 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (627 / 2048 : ℚ)) ≤ (82022598257 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 9618059540043 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 627 / 2048) (mid := 9618059540043 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_157_512 :
    (821102514991 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 512 : ℚ)) ≤ (51318907187 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 48166996739609 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 512) (mid := 48166996739609 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_393_1280 :
    (821802349891 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (393 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (393 / 1280 : ℚ)) ≤ (205450587473 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 385826847769 / 800000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 393 / 1280) (mid := 385826847769 / 800000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_315_1024 :
    (6582798251 / 8000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (315 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (315 / 1024 : ℚ)) ≤ (6428513917 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 24160197409199 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 315 / 1024) (mid := 24160197409199 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_197_640 :
    (41159915289 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (197 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (197 / 640 : ℚ)) ≤ (823198305781 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 9670214886831 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 197 / 640) (mid := 9670214886831 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_317_1024 :
    (165264212569 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (317 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (317 / 1024 : ℚ)) ≤ (413160531423 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 1945087639039 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 317 / 1024) (mid := 1945087639039 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_397_1280 :
    (16547127733 / 20000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (397 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (397 / 1280 : ℚ)) ≤ (827356386651 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 3044951863953 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 397 / 1280) (mid := 3044951863953 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_159_512 :
    (828045045257 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (159 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (159 / 512 : ℚ)) ≤ (414022522629 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 48780589054763 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 159 / 512) (mid := 48780589054763 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_637_2048 :
    (828904114771 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (637 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (637 / 2048 : ℚ)) ≤ (207226028693 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 24428644047079 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 637 / 2048) (mid := 24428644047079 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_5_16 :
    (415734806151 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 16 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 16 : ℚ)) ≤ (831469612303 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 49087385212341 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 16) (mid := 49087385212341 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_643_2048 :
    (417008750553 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (643 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (643 / 2048 : ℚ)) ≤ (834017501107 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_28
  refine sin_interval (mid := 49317482330523 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 643 / 2048) (mid := 49317482330523 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_29 :
    (417431437493 / 500000000000 ≤
        2 * sinPoly (24697090684959 / 50000000000000) *
          cosPoly (24697090684959 / 50000000000000) ∧
      2 * sinPoly (24697090684959 / 50000000000000) *
          cosPoly (24697090684959 / 50000000000000) ≤
        834862874987 / 1000000000000) ∧
    (104442219967 / 125000000000 ≤
        2 * sinPoly (49455540601433 / 100000000000000) *
          cosPoly (49455540601433 / 100000000000000) ∧
      2 * sinPoly (49455540601433 / 100000000000000) *
          cosPoly (49455540601433 / 100000000000000) ≤
        835537759737 / 1000000000000) ∧
    (836547727223 / 1000000000000 ≤
        2 * sinPoly (24773789724353 / 50000000000000) *
          cosPoly (24773789724353 / 50000000000000) ∧
      2 * sinPoly (24773789724353 / 50000000000000) *
          cosPoly (24773789724353 / 50000000000000) ≤
        104568465903 / 125000000000) ∧
    (419780304199 / 500000000000 ≤
        2 * sinPoly (24911847995263 / 50000000000000) *
          cosPoly (24911847995263 / 50000000000000) ∧
      2 * sinPoly (24911847995263 / 50000000000000) *
          cosPoly (24911847995263 / 50000000000000) ≤
        839560608399 / 1000000000000) ∧
    (167978758839 / 200000000000 ≤
        2 * sinPoly (49854375606283 / 100000000000000) *
          cosPoly (49854375606283 / 100000000000000) ∧
      2 * sinPoly (49854375606283 / 100000000000000) *
          cosPoly (49854375606283 / 100000000000000) ≤
        209973448549 / 250000000000) ∧
    (84089145379 / 100000000000 ≤
        2 * sinPoly (12486603613389 / 25000000000000) *
          cosPoly (12486603613389 / 25000000000000) ∧
      2 * sinPoly (12486603613389 / 25000000000000) *
          cosPoly (12486603613389 / 25000000000000) ≤
        840891453791 / 1000000000000) ∧
    (210388744359 / 250000000000 ≤
        2 * sinPoly (3125485855317 / 6250000000000) *
          cosPoly (3125485855317 / 6250000000000) ∧
      2 * sinPoly (3125485855317 / 6250000000000) *
          cosPoly (3125485855317 / 6250000000000) ≤
        841554977437 / 1000000000000) ∧
    (842382599643 / 1000000000000 ≤
        2 * sinPoly (25042236362233 / 50000000000000) *
          cosPoly (25042236362233 / 50000000000000) ∧
      2 * sinPoly (25042236362233 / 50000000000000) *
          cosPoly (25042236362233 / 50000000000000) ≤
        210595649911 / 250000000000) ∧
    (844853565249 / 1000000000000 ≤
        2 * sinPoly (50314569842649 / 100000000000000) *
          cosPoly (50314569842649 / 100000000000000) ∧
      2 * sinPoly (50314569842649 / 100000000000000) *
          cosPoly (50314569842649 / 100000000000000) ≤
        3379414261 / 4000000000) ∧
    (52885256311 / 62500000000 ≤
        2 * sinPoly (630466103821 / 1250000000000) *
          cosPoly (630466103821 / 1250000000000) ∧
      2 * sinPoly (630466103821 / 1250000000000) *
          cosPoly (630466103821 / 1250000000000) ≤
        846164100977 / 1000000000000) ∧
    (169461327737 / 200000000000 ≤
        2 * sinPoly (789760421263 / 1562500000000) *
          cosPoly (789760421263 / 1562500000000) ∧
      2 * sinPoly (789760421263 / 1562500000000) *
          cosPoly (789760421263 / 1562500000000) ≤
        423653319343 / 500000000000) ∧
    (423734769737 / 500000000000 ≤
        2 * sinPoly (50560006768711 / 100000000000000) *
          cosPoly (50560006768711 / 100000000000000) ∧
      2 * sinPoly (50560006768711 / 100000000000000) *
          cosPoly (50560006768711 / 100000000000000) ≤
        33898781579 / 40000000000) ∧
    (848120344803 / 1000000000000 ≤
        2 * sinPoly (25310683000113 / 50000000000000) *
          cosPoly (25310683000113 / 50000000000000) ∧
      2 * sinPoly (25310683000113 / 50000000000000) *
          cosPoly (25310683000113 / 50000000000000) ≤
        212030086201 / 250000000000) ∧
    (424384936439 / 500000000000 ≤
        2 * sinPoly (25341362615871 / 50000000000000) *
          cosPoly (25341362615871 / 50000000000000) ∧
      2 * sinPoly (25341362615871 / 50000000000000) *
          cosPoly (25341362615871 / 50000000000000) ≤
        848769872879 / 1000000000000) ∧
    (106217721 / 125000000 ≤
        2 * sinPoly (10154952815803 / 20000000000000) *
          cosPoly (10154952815803 / 20000000000000) ∧
      2 * sinPoly (10154952815803 / 20000000000000) *
          cosPoly (10154952815803 / 20000000000000) ≤
        849741768001 / 1000000000000) ∧
    (212516273339 / 250000000000 ≤
        2 * sinPoly (12701360923693 / 25000000000000) *
          cosPoly (12701360923693 / 25000000000000) ∧
      2 * sinPoly (12701360923693 / 25000000000000) *
          cosPoly (12701360923693 / 25000000000000) ≤
        850065093357 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_161_512 :
    (417431437493 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (161 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (161 / 512 : ℚ)) ≤ (834862874987 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 24697090684959 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 161 / 512) (mid := 24697090684959 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_403_1280 :
    (104442219967 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (403 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (403 / 1280 : ℚ)) ≤ (835537759737 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 49455540601433 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 403 / 1280) (mid := 49455540601433 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_323_1024 :
    (836547727223 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (323 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (323 / 1024 : ℚ)) ≤ (104568465903 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 24773789724353 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 323 / 1024) (mid := 24773789724353 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_203_640 :
    (419780304199 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (203 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (203 / 640 : ℚ)) ≤ (839560608399 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 24911847995263 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 203 / 640) (mid := 24911847995263 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_325_1024 :
    (167978758839 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (325 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (325 / 1024 : ℚ)) ≤ (209973448549 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 49854375606283 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 325 / 1024) (mid := 49854375606283 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_407_1280 :
    (84089145379 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (407 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (407 / 1280 : ℚ)) ≤ (840891453791 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 12486603613389 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 407 / 1280) (mid := 12486603613389 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_163_512 :
    (210388744359 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 512 : ℚ)) ≤ (841554977437 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 3125485855317 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 512) (mid := 3125485855317 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_653_2048 :
    (842382599643 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (653 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (653 / 2048 : ℚ)) ≤ (210595649911 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 25042236362233 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 653 / 2048) (mid := 25042236362233 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_41_128 :
    (844853565249 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (41 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (41 / 128 : ℚ)) ≤ (3379414261 / 4000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 50314569842649 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 41 / 128) (mid := 50314569842649 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_411_1280 :
    (52885256311 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (411 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (411 / 1280 : ℚ)) ≤ (846164100977 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 630466103821 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 411 / 1280) (mid := 630466103821 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_659_2048 :
    (169461327737 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (659 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (659 / 2048 : ℚ)) ≤ (423653319343 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 789760421263 / 1562500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 659 / 2048) (mid := 789760421263 / 1562500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_103_320 :
    (423734769737 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 320 : ℚ)) ≤ (33898781579 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 50560006768711 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 320) (mid := 50560006768711 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_165_512 :
    (848120344803 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (165 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (165 / 512 : ℚ)) ≤ (212030086201 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 25310683000113 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 165 / 512) (mid := 25310683000113 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_413_1280 :
    (424384936439 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (413 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (413 / 1280 : ℚ)) ≤ (848769872879 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 25341362615871 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 413 / 1280) (mid := 25341362615871 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_331_1024 :
    (106217721 / 125000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (331 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (331 / 1024 : ℚ)) ≤ (849741768001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 10154952815803 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 331 / 1024) (mid := 10154952815803 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_207_640 :
    (212516273339 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (207 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (207 / 640 : ℚ)) ≤ (850065093357 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_29
  refine sin_interval (mid := 12701360923693 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 207 / 640) (mid := 12701360923693 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_30 :
    (170271038621 / 200000000000 ≤
        2 * sinPoly (50928162157803 / 100000000000000) *
          cosPoly (50928162157803 / 100000000000000) ∧
      2 * sinPoly (50928162157803 / 100000000000000) *
          cosPoly (50928162157803 / 100000000000000) ≤
        425677596553 / 500000000000) ∧
    (426320082177 / 500000000000 ≤
        2 * sinPoly (25525440310417 / 50000000000000) *
          cosPoly (25525440310417 / 50000000000000) ∧
      2 * sinPoly (25525440310417 / 50000000000000) *
          cosPoly (25525440310417 / 50000000000000) ≤
        170528032871 / 200000000000) ∧
    (85296060493 / 100000000000 ≤
        2 * sinPoly (3192597514787 / 6250000000000) *
          cosPoly (3192597514787 / 6250000000000) ∧
      2 * sinPoly (3192597514787 / 6250000000000) *
          cosPoly (3192597514787 / 6250000000000) ≤
        852960604931 / 1000000000000) ∧
    (426959999681 / 500000000000 ≤
        2 * sinPoly (10234719816773 / 20000000000000) *
          cosPoly (10234719816773 / 20000000000000) ∧
      2 * sinPoly (10234719816773 / 20000000000000) *
          cosPoly (10234719816773 / 20000000000000) ≤
        853919999363 / 1000000000000) ∧
    (170911597673 / 200000000000 ≤
        2 * sinPoly (2561747915769 / 5000000000000) *
          cosPoly (2561747915769 / 5000000000000) ∧
      2 * sinPoly (2561747915769 / 5000000000000) *
          cosPoly (2561747915769 / 5000000000000) ≤
        427278994183 / 500000000000) ∧
    (171070732947 / 200000000000 ≤
        2 * sinPoly (2052466294191 / 4000000000000) *
          cosPoly (2052466294191 / 4000000000000) ∧
      2 * sinPoly (2052466294191 / 4000000000000) *
          cosPoly (2052466294191 / 4000000000000) ≤
        26729802023 / 31250000000) ∧
    (860085390429 / 1000000000000 ≤
        2 * sinPoly (2588592579557 / 5000000000000) *
          cosPoly (2588592579557 / 5000000000000) ∧
      2 * sinPoly (2588592579557 / 5000000000000) *
          cosPoly (2588592579557 / 5000000000000) ≤
        86008539043 / 100000000000) ∧
    (860866938637 / 1000000000000 ≤
        2 * sinPoly (10369710126107 / 20000000000000) *
          cosPoly (10369710126107 / 20000000000000) ∧
      2 * sinPoly (10369710126107 / 20000000000000) *
          cosPoly (10369710126107 / 20000000000000) ≤
        430433469319 / 500000000000) ∧
    (430745359393 / 500000000000 ≤
        2 * sinPoly (1038198197241 / 2000000000000) *
          cosPoly (1038198197241 / 2000000000000) ∧
      2 * sinPoly (1038198197241 / 2000000000000) *
          cosPoly (1038198197241 / 2000000000000) ≤
        861490718787 / 1000000000000) ∧
    (862423956111 / 1000000000000 ≤
        2 * sinPoly (52001948709323 / 100000000000000) *
          cosPoly (52001948709323 / 100000000000000) ∧
      2 * sinPoly (52001948709323 / 100000000000000) *
          cosPoly (52001948709323 / 100000000000000) ≤
        53901497257 / 62500000000) ∧
    (862734385977 / 1000000000000 ≤
        2 * sinPoly (52032628325081 / 100000000000000) *
          cosPoly (52032628325081 / 100000000000000) ∧
      2 * sinPoly (52032628325081 / 100000000000000) *
          cosPoly (52032628325081 / 100000000000000) ≤
        431367192989 / 500000000000) ∧
    (863972856121 / 1000000000000 ≤
        2 * sinPoly (3259709174257 / 6250000000000) *
          cosPoly (3259709174257 / 6250000000000) ∧
      2 * sinPoly (3259709174257 / 6250000000000) *
          cosPoly (3259709174257 / 6250000000000) ≤
        431986428061 / 500000000000) ∧
    (865206121757 / 1000000000000 ≤
        2 * sinPoly (52278065251143 / 100000000000000) *
          cosPoly (52278065251143 / 100000000000000) ∧
      2 * sinPoly (52278065251143 / 100000000000000) *
          cosPoly (52278065251143 / 100000000000000) ≤
        432603060879 / 500000000000) ∧
    (86551362409 / 100000000000 ≤
        2 * sinPoly (523087448669 / 1000000000000) *
          cosPoly (523087448669 / 1000000000000) ∧
      2 * sinPoly (523087448669 / 1000000000000) *
          cosPoly (523087448669 / 1000000000000) ≤
        865513624091 / 1000000000000) ∧
    (173286835091 / 200000000000 ≤
        2 * sinPoly (26200391857087 / 50000000000000) *
          cosPoly (26200391857087 / 50000000000000) ∧
      2 * sinPoly (26200391857087 / 50000000000000) *
          cosPoly (26200391857087 / 50000000000000) ≤
        27076067983 / 31250000000) ∧
    (173409249103 / 200000000000 ≤
        2 * sinPoly (52462142945689 / 100000000000000) *
          cosPoly (52462142945689 / 100000000000000) ∧
      2 * sinPoly (52462142945689 / 100000000000000) *
          cosPoly (52462142945689 / 100000000000000) ≤
        216761561379 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_83_256 :
    (170271038621 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 256 : ℚ)) ≤ (425677596553 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 50928162157803 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 256) (mid := 50928162157803 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_13_40 :
    (426320082177 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 40 : ℚ)) ≤ (170528032871 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 25525440310417 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 40) (mid := 25525440310417 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_333_1024 :
    (85296060493 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (333 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (333 / 1024 : ℚ)) ≤ (852960604931 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 3192597514787 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 333 / 1024) (mid := 3192597514787 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_417_1280 :
    (426959999681 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (417 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (417 / 1280 : ℚ)) ≤ (853919999363 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 10234719816773 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 417 / 1280) (mid := 10234719816773 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_167_512 :
    (170911597673 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (167 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (167 / 512 : ℚ)) ≤ (427278994183 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 2561747915769 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 167 / 512) (mid := 2561747915769 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_669_2048 :
    (171070732947 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (669 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (669 / 2048 : ℚ)) ≤ (26729802023 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 2052466294191 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 669 / 2048) (mid := 2052466294191 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_675_2048 :
    (860085390429 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (675 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (675 / 2048 : ℚ)) ≤ (86008539043 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 2588592579557 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 675 / 2048) (mid := 2588592579557 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_169_512 :
    (860866938637 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (169 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (169 / 512 : ℚ)) ≤ (430433469319 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 10369710126107 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 169 / 512) (mid := 10369710126107 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_423_1280 :
    (430745359393 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (423 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (423 / 1280 : ℚ)) ≤ (861490718787 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 1038198197241 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 423 / 1280) (mid := 1038198197241 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_339_1024 :
    (862423956111 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (339 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (339 / 1024 : ℚ)) ≤ (53901497257 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 52001948709323 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 339 / 1024) (mid := 52001948709323 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_53_160 :
    (862734385977 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 160 : ℚ)) ≤ (431367192989 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 52032628325081 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 160) (mid := 52032628325081 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_85_256 :
    (863972856121 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (85 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (85 / 256 : ℚ)) ≤ (431986428061 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 3259709174257 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 85 / 256) (mid := 3259709174257 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_213_640 :
    (865206121757 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 640 : ℚ)) ≤ (432603060879 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 52278065251143 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 640) (mid := 52278065251143 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_341_1024 :
    (86551362409 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (341 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (341 / 1024 : ℚ)) ≤ (865513624091 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 523087448669 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 341 / 1024) (mid := 523087448669 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_427_1280 :
    (173286835091 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (427 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (427 / 1280 : ℚ)) ≤ (27076067983 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 26200391857087 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 427 / 1280) (mid := 26200391857087 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_171_512 :
    (173409249103 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 512 : ℚ)) ≤ (216761561379 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_30
  refine sin_interval (mid := 52462142945689 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 512) (mid := 52462142945689 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_31 :
    (867657009819 / 1000000000000 ≤
        2 * sinPoly (13130875544301 / 25000000000000) *
          cosPoly (13130875544301 / 25000000000000) ∧
      2 * sinPoly (13130875544301 / 25000000000000) *
          cosPoly (13130875544301 / 25000000000000) ≤
        43382850491 / 50000000000) ∧
    (867809496763 / 1000000000000 ≤
        2 * sinPoly (52538841985083 / 100000000000000) *
          cosPoly (52538841985083 / 100000000000000) ∧
      2 * sinPoly (52538841985083 / 100000000000000) *
          cosPoly (52538841985083 / 100000000000000) ≤
        216952374191 / 250000000000) ∧
    (434437308741 / 500000000000 ≤
        2 * sinPoly (10529244128047 / 20000000000000) *
          cosPoly (10529244128047 / 20000000000000) ∧
      2 * sinPoly (10529244128047 / 20000000000000) *
          cosPoly (10529244128047 / 20000000000000) ≤
        868874617483 / 1000000000000) ∧
    (217521747777 / 250000000000 ≤
        2 * sinPoly (26384469551633 / 50000000000000) *
          cosPoly (26384469551633 / 50000000000000) ∧
      2 * sinPoly (26384469551633 / 50000000000000) *
          cosPoly (26384469551633 / 50000000000000) ≤
        870086991109 / 1000000000000) ∧
    (436173029447 / 500000000000 ≤
        2 * sinPoly (52999036221449 / 100000000000000) *
          cosPoly (52999036221449 / 100000000000000) ∧
      2 * sinPoly (52999036221449 / 100000000000000) *
          cosPoly (52999036221449 / 100000000000000) ≤
        174469211779 / 200000000000) ∧
    (436547489209 / 500000000000 ≤
        2 * sinPoly (53075735260843 / 100000000000000) *
          cosPoly (53075735260843 / 100000000000000) ∧
      2 * sinPoly (53075735260843 / 100000000000000) *
          cosPoly (53075735260843 / 100000000000000) ≤
        873094978419 / 1000000000000) ∧
    (436846317449 / 500000000000 ≤
        2 * sinPoly (53137094492359 / 100000000000000) *
          cosPoly (53137094492359 / 100000000000000) ∧
      2 * sinPoly (53137094492359 / 100000000000000) *
          cosPoly (53137094492359 / 100000000000000) ≤
        873692634899 / 1000000000000) ∧
    (437293326139 / 500000000000 ≤
        2 * sinPoly (3326820833727 / 6250000000000) *
          cosPoly (3326820833727 / 6250000000000) ∧
      2 * sinPoly (3326820833727 / 6250000000000) *
          cosPoly (3326820833727 / 6250000000000) ≤
        874586652279 / 1000000000000) ∧
    (54680249979 / 62500000000 ≤
        2 * sinPoly (53259812955389 / 100000000000000) *
          cosPoly (53259812955389 / 100000000000000) ∧
      2 * sinPoly (53259812955389 / 100000000000000) *
          cosPoly (53259812955389 / 100000000000000) ≤
        174976799933 / 200000000000) ∧
    (877545290207 / 1000000000000 ≤
        2 * sinPoly (53535929497209 / 100000000000000) *
          cosPoly (53535929497209 / 100000000000000) ∧
      2 * sinPoly (53535929497209 / 100000000000000) *
          cosPoly (53535929497209 / 100000000000000) ≤
        27423290319 / 31250000000) ∧
    (219606611 / 250000000 ≤
        2 * sinPoly (26813984172241 / 50000000000000) *
          cosPoly (26813984172241 / 50000000000000) ∧
      2 * sinPoly (26813984172241 / 50000000000000) *
          cosPoly (26813984172241 / 50000000000000) ≤
        878426444001 / 1000000000000) ∧
    (219753056607 / 250000000000 ≤
        2 * sinPoly (53689327575997 / 100000000000000) *
          cosPoly (53689327575997 / 100000000000000) ∧
      2 * sinPoly (53689327575997 / 100000000000000) *
          cosPoly (53689327575997 / 100000000000000) ≤
        879012226429 / 1000000000000) ∧
    (1099678241 / 1250000000 ≤
        2 * sinPoly (1680188331731 / 3125000000000) *
          cosPoly (1680188331731 / 3125000000000) ∧
      2 * sinPoly (1680188331731 / 3125000000000) *
          cosPoly (1680188331731 / 3125000000000) ≤
        879742592801 / 1000000000000) ∧
    (220480316087 / 250000000000 ≤
        2 * sinPoly (2159844949343 / 4000000000000) *
          cosPoly (2159844949343 / 4000000000000) ∧
      2 * sinPoly (2159844949343 / 4000000000000) *
          cosPoly (2159844949343 / 4000000000000) ≤
        881921264349 / 1000000000000) ∧
    (110470703761 / 125000000000 ≤
        2 * sinPoly (6774059159303 / 12500000000000) *
          cosPoly (6774059159303 / 12500000000000) ∧
      2 * sinPoly (6774059159303 / 12500000000000) *
          cosPoly (6774059159303 / 12500000000000) ≤
        883765630089 / 1000000000000) ∧
    (110510157339 / 125000000000 ≤
        2 * sinPoly (54226220851757 / 100000000000000) *
          cosPoly (54226220851757 / 100000000000000) ∧
      2 * sinPoly (54226220851757 / 100000000000000) *
          cosPoly (54226220851757 / 100000000000000) ≤
        884081258713 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_107_320 :
    (867657009819 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 320 : ℚ)) ≤ (43382850491 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 13130875544301 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 320) (mid := 13130875544301 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_685_2048 :
    (867809496763 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (685 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (685 / 2048 : ℚ)) ≤ (216952374191 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 52538841985083 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 685 / 2048) (mid := 52538841985083 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_429_1280 :
    (434437308741 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (429 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (429 / 1280 : ℚ)) ≤ (868874617483 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 10529244128047 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 429 / 1280) (mid := 10529244128047 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_43_128 :
    (217521747777 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 128 : ℚ)) ≤ (870086991109 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 26384469551633 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 128) (mid := 26384469551633 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_691_2048 :
    (436173029447 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (691 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (691 / 2048 : ℚ)) ≤ (174469211779 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 52999036221449 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 691 / 2048) (mid := 52999036221449 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_173_512 :
    (436547489209 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 512 : ℚ)) ≤ (873094978419 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 53075735260843 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 512) (mid := 53075735260843 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_433_1280 :
    (436846317449 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (433 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (433 / 1280 : ℚ)) ≤ (873692634899 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 53137094492359 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 433 / 1280) (mid := 53137094492359 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_347_1024 :
    (437293326139 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (347 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (347 / 1024 : ℚ)) ≤ (874586652279 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 3326820833727 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 347 / 1024) (mid := 3326820833727 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_217_640 :
    (54680249979 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (217 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (217 / 640 : ℚ)) ≤ (174976799933 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 53259812955389 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 217 / 640) (mid := 53259812955389 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_349_1024 :
    (877545290207 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (349 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (349 / 1024 : ℚ)) ≤ (27423290319 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 53535929497209 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 349 / 1024) (mid := 53535929497209 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_437_1280 :
    (219606611 / 250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (437 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (437 / 1280 : ℚ)) ≤ (878426444001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 26813984172241 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 437 / 1280) (mid := 26813984172241 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_175_512 :
    (219753056607 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (175 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (175 / 512 : ℚ)) ≤ (879012226429 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 53689327575997 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 175 / 512) (mid := 53689327575997 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_701_2048 :
    (1099678241 / 1250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (701 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (701 / 2048 : ℚ)) ≤ (879742592801 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 1680188331731 / 3125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 701 / 2048) (mid := 1680188331731 / 3125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_32 :
    (220480316087 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 32 : ℚ)) ≤ (881921264349 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 2159844949343 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 32) (mid := 2159844949343 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_69_200 :
    (110470703761 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 200 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 200 : ℚ)) ≤ (883765630089 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 6774059159303 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 200) (mid := 6774059159303 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_707_2048 :
    (110510157339 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (707 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (707 / 2048 : ℚ)) ≤ (884081258713 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_31
  refine sin_interval (mid := 54226220851757 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 707 / 2048) (mid := 54226220851757 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
