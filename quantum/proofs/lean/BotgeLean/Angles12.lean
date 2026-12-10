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
theorem sinCenters_48 :
    (404508497187 / 500000000000 ≤
        2 * sinPoly (47123889803847 / 100000000000000) *
          cosPoly (47123889803847 / 100000000000000) ∧
      2 * sinPoly (47123889803847 / 100000000000000) *
          cosPoly (47123889803847 / 100000000000000) ≤
        1294427191 / 1600000000) ∧
    (202614299563 / 250000000000 ≤
        2 * sinPoly (23623304133439 / 50000000000000) *
          cosPoly (23623304133439 / 50000000000000) ∧
      2 * sinPoly (23623304133439 / 50000000000000) *
          cosPoly (23623304133439 / 50000000000000) ≤
        810457198253 / 1000000000000) ∧
    (202793867483 / 250000000000 ≤
        2 * sinPoly (47307967498393 / 100000000000000) *
          cosPoly (47307967498393 / 100000000000000) ∧
      2 * sinPoly (47307967498393 / 100000000000000) *
          cosPoly (47307967498393 / 100000000000000) ≤
        811175469933 / 1000000000000) ∧
    (202973129999 / 250000000000 ≤
        2 * sinPoly (47369326729909 / 100000000000000) *
          cosPoly (47369326729909 / 100000000000000) ∧
      2 * sinPoly (47369326729909 / 100000000000000) *
          cosPoly (47369326729909 / 100000000000000) ≤
        811892519997 / 1000000000000) ∧
    (162450117317 / 200000000000 ≤
        2 * sinPoly (23700003172833 / 50000000000000) *
          cosPoly (23700003172833 / 50000000000000) ∧
      2 * sinPoly (23700003172833 / 50000000000000) *
          cosPoly (23700003172833 / 50000000000000) ≤
        406125293293 / 500000000000) ∧
    (162521669473 / 200000000000 ≤
        2 * sinPoly (2964417872589 / 6250000000000) *
          cosPoly (2964417872589 / 6250000000000) ∧
      2 * sinPoly (2964417872589 / 6250000000000) *
          cosPoly (2964417872589 / 6250000000000) ≤
        406304173683 / 500000000000) ∧
    (812965802201 / 1000000000000 ≤
        2 * sinPoly (23730682788591 / 50000000000000) *
          cosPoly (23730682788591 / 50000000000000) ∧
      2 * sinPoly (23730682788591 / 50000000000000) *
          cosPoly (23730682788591 / 50000000000000) ≤
        406482901101 / 500000000000) ∧
    (10166536887 / 12500000000 ≤
        2 * sinPoly (47492045192939 / 100000000000000) *
          cosPoly (47492045192939 / 100000000000000) ∧
      2 * sinPoly (47492045192939 / 100000000000000) *
          cosPoly (47492045192939 / 100000000000000) ≤
        813322950961 / 1000000000000) ∧
    (406839896753 / 500000000000 ≤
        2 * sinPoly (47522724808697 / 100000000000000) *
          cosPoly (47522724808697 / 100000000000000) ∧
      2 * sinPoly (47522724808697 / 100000000000000) *
          cosPoly (47522724808697 / 100000000000000) ≤
        813679793507 / 1000000000000) ∧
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
        51318907187 / 62500000000) :=
  by
  decide +kernel

theorem sinIv_3_10 :
    (404508497187 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 10 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 10 : ℚ)) ≤ (1294427191 / 1600000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 47123889803847 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 10) (mid := 47123889803847 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_77_256 :
    (202614299563 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 256 : ℚ)) ≤ (810457198253 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 23623304133439 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 256) (mid := 23623304133439 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_771_2560 :
    (202793867483 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (771 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (771 / 2560 : ℚ)) ≤ (811175469933 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 47307967498393 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 771 / 2560) (mid := 47307967498393 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_193_640 :
    (202973129999 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (193 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (193 / 640 : ℚ)) ≤ (811892519997 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 47369326729909 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 193 / 640) (mid := 47369326729909 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_309_1024 :
    (162450117317 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (309 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (309 / 1024 : ℚ)) ≤ (406125293293 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 23700003172833 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 309 / 1024) (mid := 23700003172833 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_773_2560 :
    (162521669473 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (773 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (773 / 2560 : ℚ)) ≤ (406304173683 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 2964417872589 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 773 / 2560) (mid := 2964417872589 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1547_5120 :
    (812965802201 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1547 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1547 / 5120 : ℚ)) ≤ (406482901101 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 23730682788591 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1547 / 5120) (mid := 23730682788591 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_387_1280 :
    (10166536887 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (387 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (387 / 1280 : ℚ)) ≤ (813322950961 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 47492045192939 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 387 / 1280) (mid := 47492045192939 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1549_5120 :
    (406839896753 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1549 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1549 / 5120 : ℚ)) ≤ (813679793507 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 47522724808697 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1549 / 5120) (mid := 47522724808697 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_155_512 :
    (162807265941 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (155 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (155 / 512 : ℚ)) ≤ (407018164853 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 9510680884891 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 155 / 512) (mid := 9510680884891 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_97_320 :
    (814748482527 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 320 : ℚ)) ≤ (25460890079 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 4761476365597 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 320) (mid := 4761476365597 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_621_2048 :
    (25466447783 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (621 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (621 / 2048 : ℚ)) ≤ (814926329057 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 47630103463849 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 621 / 2048) (mid := 47630103463849 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_389_1280 :
    (81616910611 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (389 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (389 / 1280 : ℚ)) ≤ (816169106111 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 47737482119001 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 389 / 1280) (mid := 47737482119001 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_39_128 :
    (817584813151 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (39 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (39 / 128 : ℚ)) ≤ (25549525411 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 2991262536377 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 39 / 128) (mid := 2991262536377 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_627_2048 :
    (820225982569 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (627 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (627 / 2048 : ℚ)) ≤ (82022598257 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 9618059540043 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 627 / 2048) (mid := 9618059540043 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_157_512 :
    (821102514991 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 512 : ℚ)) ≤ (51318907187 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_48
  refine sin_interval (mid := 48166996739609 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 512) (mid := 48166996739609 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_49 :
    (821452587077 / 1000000000000 ≤
        2 * sinPoly (48197676355367 / 100000000000000) *
          cosPoly (48197676355367 / 100000000000000) ∧
      2 * sinPoly (48197676355367 / 100000000000000) *
          cosPoly (48197676355367 / 100000000000000) ≤
        410726293539 / 500000000000) ∧
    (821802349891 / 1000000000000 ≤
        2 * sinPoly (385826847769 / 800000000000) *
          cosPoly (385826847769 / 800000000000) ∧
      2 * sinPoly (385826847769 / 800000000000) *
          cosPoly (385826847769 / 800000000000) ≤
        205450587473 / 250000000000) ∧
    (822151803299 / 1000000000000 ≤
        2 * sinPoly (24129517793441 / 50000000000000) *
          cosPoly (24129517793441 / 50000000000000) ∧
      2 * sinPoly (24129517793441 / 50000000000000) *
          cosPoly (24129517793441 / 50000000000000) ≤
        8221518033 / 10000000000) ∧
    (822500947171 / 1000000000000 ≤
        2 * sinPoly (603621440033 / 1250000000000) *
          cosPoly (603621440033 / 1250000000000) ∧
      2 * sinPoly (603621440033 / 1250000000000) *
          cosPoly (603621440033 / 1250000000000) ≤
        205625236793 / 250000000000) ∧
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
    (823894424667 / 1000000000000 ≤
        2 * sinPoly (48412433665671 / 100000000000000) *
          cosPoly (48412433665671 / 100000000000000) ∧
      2 * sinPoly (48412433665671 / 100000000000000) *
          cosPoly (48412433665671 / 100000000000000) ≤
        205973606167 / 250000000000) ∧
    (164917860557 / 200000000000 ≤
        2 * sinPoly (24236896448593 / 50000000000000) *
          cosPoly (24236896448593 / 50000000000000) ∧
      2 * sinPoly (24236896448593 / 50000000000000) *
          cosPoly (24236896448593 / 50000000000000) ≤
        412294651393 / 500000000000) ∧
    (165264212569 / 200000000000 ≤
        2 * sinPoly (1945087639039 / 4000000000000) *
          cosPoly (1945087639039 / 4000000000000) ∧
      2 * sinPoly (1945087639039 / 4000000000000) *
          cosPoly (1945087639039 / 4000000000000) ≤
        413160531423 / 500000000000) ∧
    (41333324103 / 50000000000 ≤
        2 * sinPoly (48657870591733 / 100000000000000) *
          cosPoly (48657870591733 / 100000000000000) ∧
      2 * sinPoly (48657870591733 / 100000000000000) *
          cosPoly (48657870591733 / 100000000000000) ≤
        826666482061 / 1000000000000) ∧
    (413505795019 / 500000000000 ≤
        2 * sinPoly (4868855020749 / 10000000000000) *
          cosPoly (4868855020749 / 10000000000000) ∧
      2 * sinPoly (4868855020749 / 10000000000000) *
          cosPoly (4868855020749 / 10000000000000) ≤
        827011590039 / 1000000000000) ∧
    (16547127733 / 20000000000 ≤
        2 * sinPoly (3044951863953 / 6250000000000) *
          cosPoly (3044951863953 / 6250000000000) ∧
      2 * sinPoly (3044951863953 / 6250000000000) *
          cosPoly (3044951863953 / 6250000000000) ≤
        827356386651 / 1000000000000) ∧
    (827700871767 / 1000000000000 ≤
        2 * sinPoly (24374954719503 / 50000000000000) *
          cosPoly (24374954719503 / 50000000000000) ∧
      2 * sinPoly (24374954719503 / 50000000000000) *
          cosPoly (24374954719503 / 50000000000000) ≤
        103462608971 / 125000000000) ∧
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
        831469612303 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_1571_5120 :
    (821452587077 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1571 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1571 / 5120 : ℚ)) ≤ (410726293539 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 48197676355367 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1571 / 5120) (mid := 48197676355367 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_393_1280 :
    (821802349891 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (393 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (393 / 1280 : ℚ)) ≤ (205450587473 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 385826847769 / 800000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 393 / 1280) (mid := 385826847769 / 800000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1573_5120 :
    (822151803299 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1573 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1573 / 5120 : ℚ)) ≤ (8221518033 / 10000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 24129517793441 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1573 / 5120) (mid := 24129517793441 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_787_2560 :
    (822500947171 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (787 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (787 / 2560 : ℚ)) ≤ (205625236793 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 603621440033 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 787 / 2560) (mid := 603621440033 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_315_1024 :
    (6582798251 / 8000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (315 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (315 / 1024 : ℚ)) ≤ (6428513917 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 24160197409199 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 315 / 1024) (mid := 24160197409199 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_197_640 :
    (41159915289 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (197 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (197 / 640 : ℚ)) ≤ (823198305781 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 9670214886831 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 197 / 640) (mid := 9670214886831 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_789_2560 :
    (823894424667 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (789 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (789 / 2560 : ℚ)) ≤ (205973606167 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 48412433665671 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 789 / 2560) (mid := 48412433665671 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_79_256 :
    (164917860557 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (79 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (79 / 256 : ℚ)) ≤ (412294651393 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 24236896448593 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 79 / 256) (mid := 24236896448593 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_317_1024 :
    (165264212569 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (317 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (317 / 1024 : ℚ)) ≤ (413160531423 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 1945087639039 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 317 / 1024) (mid := 1945087639039 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_793_2560 :
    (41333324103 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (793 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (793 / 2560 : ℚ)) ≤ (826666482061 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 48657870591733 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 793 / 2560) (mid := 48657870591733 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1587_5120 :
    (413505795019 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1587 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1587 / 5120 : ℚ)) ≤ (827011590039 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 4868855020749 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1587 / 5120) (mid := 4868855020749 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_397_1280 :
    (16547127733 / 20000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (397 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (397 / 1280 : ℚ)) ≤ (827356386651 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 3044951863953 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 397 / 1280) (mid := 3044951863953 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1589_5120 :
    (827700871767 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1589 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1589 / 5120 : ℚ)) ≤ (103462608971 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 24374954719503 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1589 / 5120) (mid := 24374954719503 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_159_512 :
    (828045045257 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (159 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (159 / 512 : ℚ)) ≤ (414022522629 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 48780589054763 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 159 / 512) (mid := 48780589054763 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_637_2048 :
    (828904114771 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (637 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (637 / 2048 : ℚ)) ≤ (207226028693 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 24428644047079 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 637 / 2048) (mid := 24428644047079 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_5_16 :
    (415734806151 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 16 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 16 : ℚ)) ≤ (831469612303 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_49
  refine sin_interval (mid := 49087385212341 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 16) (mid := 49087385212341 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_50 :
    (417008750553 / 500000000000 ≤
        2 * sinPoly (49317482330523 / 100000000000000) *
          cosPoly (49317482330523 / 100000000000000) ∧
      2 * sinPoly (49317482330523 / 100000000000000) *
          cosPoly (49317482330523 / 100000000000000) ≤
        834017501107 / 1000000000000) ∧
    (417431437493 / 500000000000 ≤
        2 * sinPoly (24697090684959 / 50000000000000) *
          cosPoly (24697090684959 / 50000000000000) ∧
      2 * sinPoly (24697090684959 / 50000000000000) *
          cosPoly (24697090684959 / 50000000000000) ≤
        834862874987 / 1000000000000) ∧
    (417600237293 / 500000000000 ≤
        2 * sinPoly (1976994439427 / 4000000000000) *
          cosPoly (1976994439427 / 4000000000000) ∧
      2 * sinPoly (1976994439427 / 4000000000000) *
          cosPoly (1976994439427 / 4000000000000) ≤
        835200474587 / 1000000000000) ∧
    (104442219967 / 125000000000 ≤
        2 * sinPoly (49455540601433 / 100000000000000) *
          cosPoly (49455540601433 / 100000000000000) ∧
      2 * sinPoly (49455540601433 / 100000000000000) *
          cosPoly (49455540601433 / 100000000000000) ≤
        835537759737 / 1000000000000) ∧
    (83587473031 / 100000000000 ≤
        2 * sinPoly (49486220217191 / 100000000000000) *
          cosPoly (49486220217191 / 100000000000000) ∧
      2 * sinPoly (49486220217191 / 100000000000000) *
          cosPoly (49486220217191 / 100000000000000) ≤
        835874730311 / 1000000000000) ∧
    (418105693091 / 500000000000 ≤
        2 * sinPoly (12379224958237 / 25000000000000) *
          cosPoly (12379224958237 / 25000000000000) ∧
      2 * sinPoly (12379224958237 / 25000000000000) *
          cosPoly (12379224958237 / 25000000000000) ≤
        836211386183 / 1000000000000) ∧
    (836547727223 / 1000000000000 ≤
        2 * sinPoly (24773789724353 / 50000000000000) *
          cosPoly (24773789724353 / 50000000000000) ∧
      2 * sinPoly (24773789724353 / 50000000000000) *
          cosPoly (24773789724353 / 50000000000000) ≤
        104568465903 / 125000000000) ∧
    (419112352777 / 500000000000 ≤
        2 * sinPoly (9940195505499 / 20000000000000) *
          cosPoly (9940195505499 / 20000000000000) ∧
      2 * sinPoly (9940195505499 / 20000000000000) *
          cosPoly (9940195505499 / 20000000000000) ≤
        167644941111 / 200000000000) ∧
    (167778657731 / 200000000000 ≤
        2 * sinPoly (4976233675901 / 10000000000000) *
          cosPoly (4976233675901 / 10000000000000) ∧
      2 * sinPoly (4976233675901 / 10000000000000) *
          cosPoly (4976233675901 / 10000000000000) ≤
        52430830541 / 62500000000) ∧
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
    (840226663777 / 1000000000000 ≤
        2 * sinPoly (49885055222041 / 100000000000000) *
          cosPoly (49885055222041 / 100000000000000) ∧
      2 * sinPoly (49885055222041 / 100000000000000) *
          cosPoly (49885055222041 / 100000000000000) ≤
        420113331889 / 500000000000) ∧
    (840559217017 / 1000000000000 ≤
        2 * sinPoly (49915734837799 / 100000000000000) *
          cosPoly (49915734837799 / 100000000000000) ∧
      2 * sinPoly (49915734837799 / 100000000000000) *
          cosPoly (49915734837799 / 100000000000000) ≤
        420279608509 / 500000000000) ∧
    (84089145379 / 100000000000 ≤
        2 * sinPoly (12486603613389 / 25000000000000) *
          cosPoly (12486603613389 / 25000000000000) ∧
      2 * sinPoly (12486603613389 / 25000000000000) *
          cosPoly (12486603613389 / 25000000000000) ≤
        840891453791 / 1000000000000) ∧
    (210305843493 / 250000000000 ≤
        2 * sinPoly (24988547034657 / 50000000000000) *
          cosPoly (24988547034657 / 50000000000000) ∧
      2 * sinPoly (24988547034657 / 50000000000000) *
          cosPoly (24988547034657 / 50000000000000) ≤
        841223373973 / 1000000000000) ∧
    (210388744359 / 250000000000 ≤
        2 * sinPoly (3125485855317 / 6250000000000) *
          cosPoly (3125485855317 / 6250000000000) ∧
      2 * sinPoly (3125485855317 / 6250000000000) *
          cosPoly (3125485855317 / 6250000000000) ≤
        841554977437 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_643_2048 :
    (417008750553 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (643 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (643 / 2048 : ℚ)) ≤ (834017501107 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 49317482330523 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 643 / 2048) (mid := 49317482330523 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_161_512 :
    (417431437493 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (161 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (161 / 512 : ℚ)) ≤ (834862874987 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 24697090684959 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 161 / 512) (mid := 24697090684959 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1611_5120 :
    (417600237293 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1611 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1611 / 5120 : ℚ)) ≤ (835200474587 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 1976994439427 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1611 / 5120) (mid := 1976994439427 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_403_1280 :
    (104442219967 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (403 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (403 / 1280 : ℚ)) ≤ (835537759737 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 49455540601433 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 403 / 1280) (mid := 49455540601433 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1613_5120 :
    (83587473031 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1613 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1613 / 5120 : ℚ)) ≤ (835874730311 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 49486220217191 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1613 / 5120) (mid := 49486220217191 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_807_2560 :
    (418105693091 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (807 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (807 / 2560 : ℚ)) ≤ (836211386183 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 12379224958237 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 807 / 2560) (mid := 12379224958237 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_323_1024 :
    (836547727223 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (323 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (323 / 1024 : ℚ)) ≤ (104568465903 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 24773789724353 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 323 / 1024) (mid := 24773789724353 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_81_256 :
    (419112352777 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (81 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (81 / 256 : ℚ)) ≤ (167644941111 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 9940195505499 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 81 / 256) (mid := 9940195505499 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_811_2560 :
    (167778657731 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (811 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (811 / 2560 : ℚ)) ≤ (52430830541 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 4976233675901 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 811 / 2560) (mid := 4976233675901 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_203_640 :
    (419780304199 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (203 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (203 / 640 : ℚ)) ≤ (839560608399 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 24911847995263 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 203 / 640) (mid := 24911847995263 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_325_1024 :
    (167978758839 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (325 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (325 / 1024 : ℚ)) ≤ (209973448549 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 49854375606283 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 325 / 1024) (mid := 49854375606283 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_813_2560 :
    (840226663777 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (813 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (813 / 2560 : ℚ)) ≤ (420113331889 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 49885055222041 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 813 / 2560) (mid := 49885055222041 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1627_5120 :
    (840559217017 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1627 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1627 / 5120 : ℚ)) ≤ (420279608509 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 49915734837799 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1627 / 5120) (mid := 49915734837799 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_407_1280 :
    (84089145379 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (407 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (407 / 1280 : ℚ)) ≤ (840891453791 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 12486603613389 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 407 / 1280) (mid := 12486603613389 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1629_5120 :
    (210305843493 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1629 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1629 / 5120 : ℚ)) ≤ (841223373973 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 24988547034657 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1629 / 5120) (mid := 24988547034657 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_163_512 :
    (210388744359 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 512 : ℚ)) ≤ (841554977437 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_50
  refine sin_interval (mid := 3125485855317 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 512) (mid := 3125485855317 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_51 :
    (210554308429 / 250000000000 ≤
        2 * sinPoly (50069132916587 / 100000000000000) *
          cosPoly (50069132916587 / 100000000000000) ∧
      2 * sinPoly (50069132916587 / 100000000000000) *
          cosPoly (50069132916587 / 100000000000000) ≤
        842217233717 / 1000000000000) ∧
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
    (424222634279 / 500000000000 ≤
        2 * sinPoly (3165752850999 / 6250000000000) *
          cosPoly (3165752850999 / 6250000000000) ∧
      2 * sinPoly (3165752850999 / 6250000000000) *
          cosPoly (3165752850999 / 6250000000000) ≤
        848445268559 / 1000000000000) ∧
    (424384936439 / 500000000000 ≤
        2 * sinPoly (25341362615871 / 50000000000000) *
          cosPoly (25341362615871 / 50000000000000) ∧
      2 * sinPoly (25341362615871 / 50000000000000) *
          cosPoly (25341362615871 / 50000000000000) ≤
        848769872879 / 1000000000000) ∧
    (21227353941 / 25000000000 ≤
        2 * sinPoly (50713404847499 / 100000000000000) *
          cosPoly (50713404847499 / 100000000000000) ∧
      2 * sinPoly (50713404847499 / 100000000000000) *
          cosPoly (50713404847499 / 100000000000000) ≤
        849094157641 / 1000000000000) ∧
    (849418122721 / 1000000000000 ≤
        2 * sinPoly (50744084463257 / 100000000000000) *
          cosPoly (50744084463257 / 100000000000000) ∧
      2 * sinPoly (50744084463257 / 100000000000000) *
          cosPoly (50744084463257 / 100000000000000) ≤
        424709061361 / 500000000000) ∧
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
        850065093357 / 1000000000000) ∧
    (13292355997 / 15625000000 ≤
        2 * sinPoly (3179175182893 / 6250000000000) *
          cosPoly (3179175182893 / 6250000000000) ∧
      2 * sinPoly (3179175182893 / 6250000000000) *
          cosPoly (3179175182893 / 6250000000000) ≤
        850710783809 / 1000000000000) ∧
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
        170528032871 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_51_160 :
    (210554308429 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 160 : ℚ)) ≤ (842217233717 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 50069132916587 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 160) (mid := 50069132916587 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_653_2048 :
    (842382599643 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (653 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (653 / 2048 : ℚ)) ≤ (210595649911 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 25042236362233 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 653 / 2048) (mid := 25042236362233 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_41_128 :
    (844853565249 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (41 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (41 / 128 : ℚ)) ≤ (3379414261 / 4000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 50314569842649 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 41 / 128) (mid := 50314569842649 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_411_1280 :
    (52885256311 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (411 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (411 / 1280 : ℚ)) ≤ (846164100977 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 630466103821 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 411 / 1280) (mid := 630466103821 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_659_2048 :
    (169461327737 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (659 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (659 / 2048 : ℚ)) ≤ (423653319343 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 789760421263 / 1562500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 659 / 2048) (mid := 789760421263 / 1562500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_103_320 :
    (423734769737 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 320 : ℚ)) ≤ (33898781579 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 50560006768711 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 320) (mid := 50560006768711 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_165_512 :
    (848120344803 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (165 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (165 / 512 : ℚ)) ≤ (212030086201 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 25310683000113 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 165 / 512) (mid := 25310683000113 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1651_5120 :
    (424222634279 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1651 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1651 / 5120 : ℚ)) ≤ (848445268559 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 3165752850999 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1651 / 5120) (mid := 3165752850999 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_413_1280 :
    (424384936439 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (413 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (413 / 1280 : ℚ)) ≤ (848769872879 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 25341362615871 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 413 / 1280) (mid := 25341362615871 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1653_5120 :
    (21227353941 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1653 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1653 / 5120 : ℚ)) ≤ (849094157641 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 50713404847499 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1653 / 5120) (mid := 50713404847499 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_827_2560 :
    (849418122721 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (827 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (827 / 2560 : ℚ)) ≤ (424709061361 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 50744084463257 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 827 / 2560) (mid := 50744084463257 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_331_1024 :
    (106217721 / 125000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (331 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (331 / 1024 : ℚ)) ≤ (849741768001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 10154952815803 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 331 / 1024) (mid := 10154952815803 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_207_640 :
    (212516273339 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (207 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (207 / 640 : ℚ)) ≤ (850065093357 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 12701360923693 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 207 / 640) (mid := 12701360923693 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_829_2560 :
    (13292355997 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (829 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (829 / 2560 : ℚ)) ≤ (850710783809 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 3179175182893 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 829 / 2560) (mid := 3179175182893 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_83_256 :
    (170271038621 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 256 : ℚ)) ≤ (425677596553 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 50928162157803 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 256) (mid := 50928162157803 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_40 :
    (426320082177 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 40 : ℚ)) ≤ (170528032871 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_51
  refine sin_interval (mid := 25525440310417 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 40) (mid := 25525440310417 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
