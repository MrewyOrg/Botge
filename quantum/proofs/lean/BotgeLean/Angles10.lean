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
theorem sinCenters_40 :
    (710353346857 / 1000000000000 ≤
        2 * sinPoly (7900001057611 / 20000000000000) *
          cosPoly (7900001057611 / 20000000000000) ∧
      2 * sinPoly (7900001057611 / 20000000000000) *
          cosPoly (7900001057611 / 20000000000000) ≤
        355176673429 / 500000000000) ∧
    (142286439149 / 200000000000 ≤
        2 * sinPoly (791534086549 / 2000000000000) *
          cosPoly (791534086549 / 2000000000000) ∧
      2 * sinPoly (791534086549 / 2000000000000) *
          cosPoly (791534086549 / 2000000000000) ≤
        355716097873 / 500000000000) ∧
    (711863266703 / 1000000000000 ≤
        2 * sinPoly (39607383943207 / 100000000000000) *
          cosPoly (39607383943207 / 100000000000000) ∧
      2 * sinPoly (39607383943207 / 100000000000000) *
          cosPoly (39607383943207 / 100000000000000) ≤
        44491454169 / 62500000000) ∧
    (44518379353 / 62500000000 ≤
        2 * sinPoly (7927612711793 / 20000000000000) *
          cosPoly (7927612711793 / 20000000000000) ∧
      2 * sinPoly (7927612711793 / 20000000000000) *
          cosPoly (7927612711793 / 20000000000000) ≤
        712294069649 / 1000000000000) ∧
    (712724604417 / 1000000000000 ≤
        2 * sinPoly (39668743174723 / 100000000000000) *
          cosPoly (39668743174723 / 100000000000000) ∧
      2 * sinPoly (39668743174723 / 100000000000000) *
          cosPoly (39668743174723 / 100000000000000) ≤
        356362302209 / 500000000000) ∧
    (11143044857 / 15625000000 ≤
        2 * sinPoly (496242784881 / 1250000000000) *
          cosPoly (496242784881 / 1250000000000) ∧
      2 * sinPoly (496242784881 / 1250000000000) *
          cosPoly (496242784881 / 1250000000000) ≤
        713154870849 / 1000000000000) ∧
    (35679243439 / 50000000000 ≤
        2 * sinPoly (19865051203119 / 50000000000000) *
          cosPoly (19865051203119 / 50000000000000) ∧
      2 * sinPoly (19865051203119 / 50000000000000) *
          cosPoly (19865051203119 / 50000000000000) ≤
        713584868781 / 1000000000000) ∧
    (715730825283 / 1000000000000 ≤
        2 * sinPoly (39883500485027 / 100000000000000) *
          cosPoly (39883500485027 / 100000000000000) ∧
      2 * sinPoly (39883500485027 / 100000000000000) *
          cosPoly (39883500485027 / 100000000000000) ≤
        178932706321 / 250000000000) ∧
    (716587322729 / 1000000000000 ≤
        2 * sinPoly (19972429858271 / 50000000000000) *
          cosPoly (19972429858271 / 50000000000000) ∧
      2 * sinPoly (19972429858271 / 50000000000000) *
          cosPoly (19972429858271 / 50000000000000) ≤
        71658732273 / 100000000000) ∧
    (717442741007 / 1000000000000 ≤
        2 * sinPoly (20003109474029 / 50000000000000) *
          cosPoly (20003109474029 / 50000000000000) ∧
      2 * sinPoly (20003109474029 / 50000000000000) *
          cosPoly (20003109474029 / 50000000000000) ≤
        44840171313 / 62500000000) ∧
    (143574009011 / 200000000000 ≤
        2 * sinPoly (8007379712763 / 20000000000000) *
          cosPoly (8007379712763 / 20000000000000) ∧
      2 * sinPoly (8007379712763 / 20000000000000) *
          cosPoly (8007379712763 / 20000000000000) ≤
        5608359727 / 7812500000) ∧
    (718297078829 / 1000000000000 ≤
        2 * sinPoly (40067578179573 / 100000000000000) *
          cosPoly (40067578179573 / 100000000000000) ∧
      2 * sinPoly (40067578179573 / 100000000000000) *
          cosPoly (40067578179573 / 100000000000000) ≤
        71829707883 / 100000000000) ∧
    (718723842167 / 1000000000000 ≤
        2 * sinPoly (40098257795331 / 100000000000000) *
          cosPoly (40098257795331 / 100000000000000) ∧
      2 * sinPoly (40098257795331 / 100000000000000) *
          cosPoly (40098257795331 / 100000000000000) ≤
        89840480271 / 125000000000) ∧
    (719150334909 / 1000000000000 ≤
        2 * sinPoly (2508058588193 / 6250000000000) *
          cosPoly (2508058588193 / 6250000000000) ∧
      2 * sinPoly (2508058588193 / 6250000000000) *
          cosPoly (2508058588193 / 6250000000000) ≤
        71915033491 / 100000000000) ∧
    (719576556893 / 1000000000000 ≤
        2 * sinPoly (20079808513423 / 50000000000000) *
          cosPoly (20079808513423 / 50000000000000) ∧
      2 * sinPoly (20079808513423 / 50000000000000) *
          cosPoly (20079808513423 / 50000000000000) ≤
        359788278447 / 500000000000) ∧
    (720002507961 / 1000000000000 ≤
        2 * sinPoly (10047574160651 / 25000000000000) *
          cosPoly (10047574160651 / 25000000000000) ∧
      2 * sinPoly (10047574160651 / 25000000000000) *
          cosPoly (10047574160651 / 25000000000000) ≤
        360001253981 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_515_2048 :
    (710353346857 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (515 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (515 / 2048 : ℚ)) ≤ (355176673429 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 7900001057611 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 515 / 2048) (mid := 7900001057611 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_129_512 :
    (142286439149 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (129 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (129 / 512 : ℚ)) ≤ (355716097873 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 791534086549 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 129 / 512) (mid := 791534086549 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1291_5120 :
    (711863266703 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1291 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1291 / 5120 : ℚ)) ≤ (44491454169 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 39607383943207 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1291 / 5120) (mid := 39607383943207 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_323_1280 :
    (44518379353 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (323 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (323 / 1280 : ℚ)) ≤ (712294069649 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 7927612711793 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 323 / 1280) (mid := 7927612711793 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1293_5120 :
    (712724604417 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1293 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1293 / 5120 : ℚ)) ≤ (356362302209 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 39668743174723 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1293 / 5120) (mid := 39668743174723 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_647_2560 :
    (11143044857 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (647 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (647 / 2560 : ℚ)) ≤ (713154870849 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 496242784881 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 647 / 2560) (mid := 496242784881 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_259_1024 :
    (35679243439 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (259 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (259 / 1024 : ℚ)) ≤ (713584868781 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 19865051203119 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 259 / 1024) (mid := 19865051203119 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_65_256 :
    (715730825283 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (65 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (65 / 256 : ℚ)) ≤ (178932706321 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 39883500485027 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 65 / 256) (mid := 39883500485027 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_651_2560 :
    (716587322729 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (651 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (651 / 2560 : ℚ)) ≤ (71658732273 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 19972429858271 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 651 / 2560) (mid := 19972429858271 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_163_640 :
    (717442741007 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 640 : ℚ)) ≤ (44840171313 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 20003109474029 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 640) (mid := 20003109474029 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_261_1024 :
    (143574009011 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (261 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (261 / 1024 : ℚ)) ≤ (5608359727 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 8007379712763 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 261 / 1024) (mid := 8007379712763 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_653_2560 :
    (718297078829 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (653 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (653 / 2560 : ℚ)) ≤ (71829707883 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 40067578179573 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 653 / 2560) (mid := 40067578179573 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1307_5120 :
    (718723842167 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1307 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1307 / 5120 : ℚ)) ≤ (89840480271 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 40098257795331 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1307 / 5120) (mid := 40098257795331 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_327_1280 :
    (719150334909 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (327 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (327 / 1280 : ℚ)) ≤ (71915033491 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 2508058588193 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 327 / 1280) (mid := 2508058588193 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1309_5120 :
    (719576556893 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1309 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1309 / 5120 : ℚ)) ≤ (359788278447 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 20079808513423 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1309 / 5120) (mid := 20079808513423 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_131_512 :
    (720002507961 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 512 : ℚ)) ≤ (360001253981 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_40
  refine sin_interval (mid := 10047574160651 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 512) (mid := 10047574160651 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_41 :
    (360533099657 / 500000000000 ≤
        2 * sinPoly (20133497840999 / 50000000000000) *
          cosPoly (20133497840999 / 50000000000000) ∧
      2 * sinPoly (20133497840999 / 50000000000000) *
          cosPoly (20133497840999 / 50000000000000) ≤
        144213239863 / 200000000000) ∧
    (724247082951 / 1000000000000 ≤
        2 * sinPoly (40497092800181 / 100000000000000) *
          cosPoly (40497092800181 / 100000000000000) ∧
      2 * sinPoly (40497092800181 / 100000000000000) *
          cosPoly (40497092800181 / 100000000000000) ≤
        90530885369 / 125000000000) ∧
    (181484321741 / 250000000000 ≤
        2 * sinPoly (10154952815803 / 25000000000000) *
          cosPoly (10154952815803 / 25000000000000) ∧
      2 * sinPoly (10154952815803 / 25000000000000) *
          cosPoly (10154952815803 / 25000000000000) ≤
        145187457393 / 200000000000) ∧
    (363706314301 / 500000000000 ≤
        2 * sinPoly (10181797479591 / 25000000000000) *
          cosPoly (10181797479591 / 25000000000000) ∧
      2 * sinPoly (10181797479591 / 25000000000000) *
          cosPoly (10181797479591 / 25000000000000) ≤
        727412628603 / 1000000000000) ∧
    (22738222437 / 31250000000 ≤
        2 * sinPoly (40742529726243 / 100000000000000) *
          cosPoly (40742529726243 / 100000000000000) ∧
      2 * sinPoly (40742529726243 / 100000000000000) *
          cosPoly (40742529726243 / 100000000000000) ≤
        145524623597 / 200000000000) ∧
    (45529024403 / 62500000000 ≤
        2 * sinPoly (20401944478879 / 50000000000000) *
          cosPoly (20401944478879 / 50000000000000) ∧
      2 * sinPoly (20401944478879 / 50000000000000) *
          cosPoly (20401944478879 / 50000000000000) ≤
        728464390449 / 1000000000000) ∧
    (728884615363 / 1000000000000 ≤
        2 * sinPoly (10208642143379 / 25000000000000) *
          cosPoly (10208642143379 / 25000000000000) ∧
      2 * sinPoly (10208642143379 / 25000000000000) *
          cosPoly (10208642143379 / 25000000000000) ≤
        182221153841 / 250000000000) ∧
    (729304565857 / 1000000000000 ≤
        2 * sinPoly (40865248189273 / 100000000000000) *
          cosPoly (40865248189273 / 100000000000000) ∧
      2 * sinPoly (40865248189273 / 100000000000000) *
          cosPoly (40865248189273 / 100000000000000) ≤
        364652282929 / 500000000000) ∧
    (729724241771 / 1000000000000 ≤
        2 * sinPoly (40895927805031 / 100000000000000) *
          cosPoly (40895927805031 / 100000000000000) ∧
      2 * sinPoly (40895927805031 / 100000000000000) *
          cosPoly (40895927805031 / 100000000000000) ≤
        182431060443 / 250000000000) ∧
    (730143642947 / 1000000000000 ≤
        2 * sinPoly (40926607420789 / 100000000000000) *
          cosPoly (40926607420789 / 100000000000000) ∧
      2 * sinPoly (40926607420789 / 100000000000000) *
          cosPoly (40926607420789 / 100000000000000) ≤
        182535910737 / 250000000000) ∧
    (730562769227 / 1000000000000 ≤
        2 * sinPoly (40957287036547 / 100000000000000) *
          cosPoly (40957287036547 / 100000000000000) ∧
      2 * sinPoly (40957287036547 / 100000000000000) *
          cosPoly (40957287036547 / 100000000000000) ≤
        182640692307 / 250000000000) ∧
    (365490810227 / 500000000000 ≤
        2 * sinPoly (2561747915769 / 6250000000000) *
          cosPoly (2561747915769 / 6250000000000) ∧
      2 * sinPoly (2561747915769 / 6250000000000) *
          cosPoly (2561747915769 / 6250000000000) ≤
        146196324091 / 200000000000) ∧
    (182954624279 / 250000000000 ≤
        2 * sinPoly (2052466294191 / 5000000000000) *
          cosPoly (2052466294191 / 5000000000000) ∧
      2 * sinPoly (2052466294191 / 5000000000000) *
          cosPoly (2052466294191 / 5000000000000) ≤
        731818497117 / 1000000000000) ∧
    (91581783959 / 125000000000 ≤
        2 * sinPoly (8222137023067 / 20000000000000) *
          cosPoly (8222137023067 / 20000000000000) ∧
      2 * sinPoly (8222137023067 / 20000000000000) *
          cosPoly (8222137023067 / 20000000000000) ≤
        732654271673 / 1000000000000) ∧
    (146947775619 / 200000000000 ≤
        2 * sinPoly (10316020798531 / 25000000000000) *
          cosPoly (10316020798531 / 25000000000000) ∧
      2 * sinPoly (10316020798531 / 25000000000000) *
          cosPoly (10316020798531 / 25000000000000) ≤
        45921179881 / 62500000000) ∧
    (73515497013 / 100000000000 ≤
        2 * sinPoly (41294762809881 / 100000000000000) *
          cosPoly (41294762809881 / 100000000000000) ∧
      2 * sinPoly (41294762809881 / 100000000000000) *
          cosPoly (41294762809881 / 100000000000000) ≤
        735154970131 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_525_2048 :
    (360533099657 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (525 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (525 / 2048 : ℚ)) ≤ (144213239863 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 20133497840999 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 525 / 2048) (mid := 20133497840999 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_33_128 :
    (724247082951 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 128 : ℚ)) ≤ (90530885369 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 40497092800181 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 128) (mid := 40497092800181 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_331_1280 :
    (181484321741 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (331 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (331 / 1280 : ℚ)) ≤ (145187457393 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 10154952815803 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 331 / 1280) (mid := 10154952815803 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_531_2048 :
    (363706314301 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (531 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (531 / 2048 : ℚ)) ≤ (727412628603 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 10181797479591 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 531 / 2048) (mid := 10181797479591 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_83_320 :
    (22738222437 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 320 : ℚ)) ≤ (145524623597 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 40742529726243 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 320) (mid := 40742529726243 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_133_512 :
    (45529024403 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 512 : ℚ)) ≤ (728464390449 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 20401944478879 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 512) (mid := 20401944478879 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1331_5120 :
    (728884615363 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1331 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1331 / 5120 : ℚ)) ≤ (182221153841 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 10208642143379 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1331 / 5120) (mid := 10208642143379 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_333_1280 :
    (729304565857 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (333 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (333 / 1280 : ℚ)) ≤ (364652282929 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 40865248189273 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 333 / 1280) (mid := 40865248189273 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1333_5120 :
    (729724241771 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1333 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1333 / 5120 : ℚ)) ≤ (182431060443 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 40895927805031 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1333 / 5120) (mid := 40895927805031 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_667_2560 :
    (730143642947 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (667 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (667 / 2560 : ℚ)) ≤ (182535910737 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 40926607420789 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 667 / 2560) (mid := 40926607420789 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_267_1024 :
    (730562769227 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (267 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (267 / 1024 : ℚ)) ≤ (182640692307 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 40957287036547 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 267 / 1024) (mid := 40957287036547 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_167_640 :
    (365490810227 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (167 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (167 / 640 : ℚ)) ≤ (146196324091 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 2561747915769 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 167 / 640) (mid := 2561747915769 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_669_2560 :
    (182954624279 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (669 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (669 / 2560 : ℚ)) ≤ (731818497117 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 2052466294191 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 669 / 2560) (mid := 2052466294191 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_256 :
    (91581783959 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 256 : ℚ)) ≤ (732654271673 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 8222137023067 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 256) (mid := 8222137023067 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_269_1024 :
    (146947775619 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 1024 : ℚ)) ≤ (45921179881 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 10316020798531 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 1024) (mid := 10316020798531 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_673_2560 :
    (73515497013 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (673 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (673 / 2560 : ℚ)) ≤ (735154970131 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_41
  refine sin_interval (mid := 41294762809881 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 673 / 2560) (mid := 41294762809881 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_42 :
    (367785392691 / 500000000000 ≤
        2 * sinPoly (41325442425639 / 100000000000000) *
          cosPoly (41325442425639 / 100000000000000) ∧
      2 * sinPoly (41325442425639 / 100000000000000) *
          cosPoly (41325442425639 / 100000000000000) ≤
        735570785383 / 1000000000000) ∧
    (367993161847 / 500000000000 ≤
        2 * sinPoly (41356122041397 / 100000000000000) *
          cosPoly (41356122041397 / 100000000000000) ∧
      2 * sinPoly (41356122041397 / 100000000000000) *
          cosPoly (41356122041397 / 100000000000000) ≤
        147197264739 / 200000000000) ∧
    (46025099057 / 62500000000 ≤
        2 * sinPoly (8277360331431 / 20000000000000) *
          cosPoly (8277360331431 / 20000000000000) ∧
      2 * sinPoly (8277360331431 / 20000000000000) *
          cosPoly (8277360331431 / 20000000000000) ≤
        736401584913 / 1000000000000) ∧
    (736816568877 / 1000000000000 ≤
        2 * sinPoly (2588592579557 / 6250000000000) *
          cosPoly (2588592579557 / 6250000000000) ∧
      2 * sinPoly (2588592579557 / 6250000000000) *
          cosPoly (2588592579557 / 6250000000000) ≤
        368408284439 / 500000000000) ∧
    (184463203697 / 250000000000 ≤
        2 * sinPoly (41494180312307 / 100000000000000) *
          cosPoly (41494180312307 / 100000000000000) ∧
      2 * sinPoly (41494180312307 / 100000000000000) *
          cosPoly (41494180312307 / 100000000000000) ≤
        737852814789 / 1000000000000) ∧
    (370475562677 / 500000000000 ≤
        2 * sinPoly (41724277430489 / 100000000000000) *
          cosPoly (41724277430489 / 100000000000000) ∧
      2 * sinPoly (41724277430489 / 100000000000000) *
          cosPoly (41724277430489 / 100000000000000) ≤
        148190225071 / 200000000000) ∧
    (744033744179 / 1000000000000 ≤
        2 * sinPoly (655537102323 / 1562500000000) *
          cosPoly (655537102323 / 1562500000000) ∧
      2 * sinPoly (655537102323 / 1562500000000) *
          cosPoly (655537102323 / 1562500000000) ≤
        37201687209 / 50000000000) ∧
    (186059673143 / 250000000000 ≤
        2 * sinPoly (41969714356551 / 100000000000000) *
          cosPoly (41969714356551 / 100000000000000) ∧
      2 * sinPoly (41969714356551 / 100000000000000) *
          cosPoly (41969714356551 / 100000000000000) ≤
        744238692573 / 1000000000000) ∧
    (745057785441 / 1000000000000 ≤
        2 * sinPoly (42031073588067 / 100000000000000) *
          cosPoly (42031073588067 / 100000000000000) ∧
      2 * sinPoly (42031073588067 / 100000000000000) *
          cosPoly (42031073588067 / 100000000000000) ≤
        372528892721 / 500000000000) ∧
    (372733455593 / 500000000000 ≤
        2 * sinPoly (2628859575239 / 6250000000000) *
          cosPoly (2628859575239 / 6250000000000) ∧
      2 * sinPoly (2628859575239 / 6250000000000) *
          cosPoly (2628859575239 / 6250000000000) ≤
        745466911187 / 1000000000000) ∧
    (745875756267 / 1000000000000 ≤
        2 * sinPoly (21046216409791 / 50000000000000) *
          cosPoly (21046216409791 / 50000000000000) ∧
      2 * sinPoly (21046216409791 / 50000000000000) *
          cosPoly (21046216409791 / 50000000000000) ≤
        186468939067 / 250000000000) ∧
    (46642770033 / 62500000000 ≤
        2 * sinPoly (2106155621767 / 5000000000000) *
          cosPoly (2106155621767 / 5000000000000) ∧
      2 * sinPoly (2106155621767 / 5000000000000) *
          cosPoly (2106155621767 / 5000000000000) ≤
        746284320529 / 1000000000000) ∧
    (746692603817 / 1000000000000 ≤
        2 * sinPoly (42153792051097 / 100000000000000) *
          cosPoly (42153792051097 / 100000000000000) ∧
      2 * sinPoly (42153792051097 / 100000000000000) *
          cosPoly (42153792051097 / 100000000000000) ≤
        373346301909 / 500000000000) ∧
    (37355030299 / 50000000000 ≤
        2 * sinPoly (8436894333371 / 20000000000000) *
          cosPoly (8436894333371 / 20000000000000) ∧
      2 * sinPoly (8436894333371 / 20000000000000) *
          cosPoly (8436894333371 / 20000000000000) ≤
        747100605981 / 1000000000000) ∧
    (373754163431 / 500000000000 ≤
        2 * sinPoly (42215151282613 / 100000000000000) *
          cosPoly (42215151282613 / 100000000000000) ∧
      2 * sinPoly (42215151282613 / 100000000000000) *
          cosPoly (42215151282613 / 100000000000000) ≤
        747508326863 / 1000000000000) ∧
    (749136394523 / 1000000000000 ≤
        2 * sinPoly (10584467436411 / 25000000000000) *
          cosPoly (10584467436411 / 25000000000000) ∧
      2 * sinPoly (10584467436411 / 25000000000000) *
          cosPoly (10584467436411 / 25000000000000) ≤
        187284098631 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_1347_5120 :
    (367785392691 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1347 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1347 / 5120 : ℚ)) ≤ (735570785383 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 41325442425639 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1347 / 5120) (mid := 41325442425639 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_337_1280 :
    (367993161847 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (337 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (337 / 1280 : ℚ)) ≤ (147197264739 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 41356122041397 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 337 / 1280) (mid := 41356122041397 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1349_5120 :
    (46025099057 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1349 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1349 / 5120 : ℚ)) ≤ (736401584913 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 8277360331431 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1349 / 5120) (mid := 8277360331431 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_135_512 :
    (736816568877 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (135 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (135 / 512 : ℚ)) ≤ (368408284439 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 2588592579557 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 135 / 512) (mid := 2588592579557 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_541_2048 :
    (184463203697 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (541 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (541 / 2048 : ℚ)) ≤ (737852814789 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 41494180312307 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 541 / 2048) (mid := 41494180312307 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_17_64 :
    (370475562677 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 64 : ℚ)) ≤ (148190225071 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 41724277430489 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 64) (mid := 41724277430489 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_547_2048 :
    (744033744179 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (547 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (547 / 2048 : ℚ)) ≤ (37201687209 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 655537102323 / 1562500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 547 / 2048) (mid := 655537102323 / 1562500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_171_640 :
    (186059673143 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 640 : ℚ)) ≤ (744238692573 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 41969714356551 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 640) (mid := 41969714356551 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_137_512 :
    (745057785441 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (137 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (137 / 512 : ℚ)) ≤ (372528892721 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 42031073588067 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 137 / 512) (mid := 42031073588067 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1371_5120 :
    (372733455593 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1371 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1371 / 5120 : ℚ)) ≤ (745466911187 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 2628859575239 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1371 / 5120) (mid := 2628859575239 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_343_1280 :
    (745875756267 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (343 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (343 / 1280 : ℚ)) ≤ (186468939067 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 21046216409791 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 343 / 1280) (mid := 21046216409791 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1373_5120 :
    (46642770033 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1373 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1373 / 5120 : ℚ)) ≤ (746284320529 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 2106155621767 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1373 / 5120) (mid := 2106155621767 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_687_2560 :
    (746692603817 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (687 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (687 / 2560 : ℚ)) ≤ (373346301909 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 42153792051097 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 687 / 2560) (mid := 42153792051097 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_275_1024 :
    (37355030299 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (275 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (275 / 1024 : ℚ)) ≤ (747100605981 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 8436894333371 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 275 / 1024) (mid := 8436894333371 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_160 :
    (373754163431 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 160 : ℚ)) ≤ (747508326863 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 42215151282613 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 160) (mid := 42215151282613 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_69_256 :
    (749136394523 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 256 : ℚ)) ≤ (187284098631 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_42
  refine sin_interval (mid := 10584467436411 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 256) (mid := 10584467436411 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_43 :
    (749948736687 / 1000000000000 ≤
        2 * sinPoly (42399228977159 / 100000000000000) *
          cosPoly (42399228977159 / 100000000000000) ∧
      2 * sinPoly (42399228977159 / 100000000000000) *
          cosPoly (42399228977159 / 100000000000000) ≤
        46871796043 / 62500000000) ∧
    (375379974721 / 500000000000 ≤
        2 * sinPoly (1698423528347 / 4000000000000) *
          cosPoly (1698423528347 / 4000000000000) ∧
      2 * sinPoly (1698423528347 / 4000000000000) *
          cosPoly (1698423528347 / 4000000000000) ≤
        750759949443 / 1000000000000) ∧
    (751165131909 / 1000000000000 ≤
        2 * sinPoly (2655704239027 / 6250000000000) *
          cosPoly (2655704239027 / 6250000000000) ∧
      2 * sinPoly (2655704239027 / 6250000000000) *
          cosPoly (2655704239027 / 6250000000000) ≤
        75116513191 / 100000000000) ∧
    (375785015783 / 500000000000 ≤
        2 * sinPoly (4252194744019 / 10000000000000) *
          cosPoly (4252194744019 / 10000000000000) ∧
      2 * sinPoly (4252194744019 / 10000000000000) *
          cosPoly (4252194744019 / 10000000000000) ≤
        751570031567 / 1000000000000) ∧
    (37598732413 / 50000000000 ≤
        2 * sinPoly (10638156763987 / 25000000000000) *
          cosPoly (10638156763987 / 25000000000000) ∧
      2 * sinPoly (10638156763987 / 25000000000000) *
          cosPoly (10638156763987 / 25000000000000) ≤
        751974648261 / 1000000000000) ∧
    (752378981839 / 1000000000000 ≤
        2 * sinPoly (8516661334341 / 20000000000000) *
          cosPoly (8516661334341 / 20000000000000) ∧
      2 * sinPoly (8516661334341 / 20000000000000) *
          cosPoly (8516661334341 / 20000000000000) ≤
        9404737273 / 12500000000) ∧
    (752783032151 / 1000000000000 ≤
        2 * sinPoly (42613986287463 / 100000000000000) *
          cosPoly (42613986287463 / 100000000000000) ∧
      2 * sinPoly (42613986287463 / 100000000000000) *
          cosPoly (42613986287463 / 100000000000000) ≤
        94097879019 / 125000000000) ∧
    (753186799043 / 1000000000000 ≤
        2 * sinPoly (42644665903221 / 100000000000000) *
          cosPoly (42644665903221 / 100000000000000) ∧
      2 * sinPoly (42644665903221 / 100000000000000) *
          cosPoly (42644665903221 / 100000000000000) ≤
        188296699761 / 250000000000) ∧
    (753993481961 / 1000000000000 ≤
        2 * sinPoly (2669126570921 / 6250000000000) *
          cosPoly (2669126570921 / 6250000000000) ∧
      2 * sinPoly (2669126570921 / 6250000000000) *
          cosPoly (2669126570921 / 6250000000000) ≤
        376996740981 / 500000000000) ∧
    (188548743829 / 250000000000 ≤
        2 * sinPoly (8544272988523 / 20000000000000) *
          cosPoly (8544272988523 / 20000000000000) ∧
      2 * sinPoly (8544272988523 / 20000000000000) *
          cosPoly (8544272988523 / 20000000000000) ≤
        754194975317 / 1000000000000) ∧
    (755603440083 / 1000000000000 ≤
        2 * sinPoly (42828743597767 / 100000000000000) *
          cosPoly (42828743597767 / 100000000000000) ∧
      2 * sinPoly (42828743597767 / 100000000000000) *
          cosPoly (42828743597767 / 100000000000000) ≤
        188900860021 / 250000000000) ∧
    (378604423253 / 500000000000 ≤
        2 * sinPoly (21475731030399 / 50000000000000) *
          cosPoly (21475731030399 / 50000000000000) ∧
      2 * sinPoly (21475731030399 / 50000000000000) *
          cosPoly (21475731030399 / 50000000000000) ≤
        757208846507 / 1000000000000) ∧
    (760206681651 / 1000000000000 ≤
        2 * sinPoly (43181559178981 / 100000000000000) *
          cosPoly (43181559178981 / 100000000000000) ∧
      2 * sinPoly (43181559178981 / 100000000000000) *
          cosPoly (43181559178981 / 100000000000000) ≤
        190051670413 / 250000000000) ∧
    (950507457 / 1250000000 ≤
        2 * sinPoly (2159844949343 / 5000000000000) *
          cosPoly (2159844949343 / 5000000000000) ∧
      2 * sinPoly (2159844949343 / 5000000000000) *
          cosPoly (2159844949343 / 5000000000000) ≤
        760405965601 / 1000000000000) ∧
    (190300596371 / 250000000000 ≤
        2 * sinPoly (346066065747 / 800000000000) *
          cosPoly (346066065747 / 800000000000) ∧
      2 * sinPoly (346066065747 / 800000000000) *
          cosPoly (346066065747 / 800000000000) ≤
        152240477097 / 200000000000) ∧
    (761600165617 / 1000000000000 ≤
        2 * sinPoly (43288937834133 / 100000000000000) *
          cosPoly (43288937834133 / 100000000000000) ∧
      2 * sinPoly (43288937834133 / 100000000000000) *
          cosPoly (43288937834133 / 100000000000000) ≤
        380800082809 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_691_2560 :
    (749948736687 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (691 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (691 / 2560 : ℚ)) ≤ (46871796043 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 42399228977159 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 691 / 2560) (mid := 42399228977159 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_173_640 :
    (375379974721 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 640 : ℚ)) ≤ (750759949443 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 1698423528347 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 640) (mid := 1698423528347 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_277_1024 :
    (751165131909 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (277 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (277 / 1024 : ℚ)) ≤ (75116513191 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 2655704239027 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 277 / 1024) (mid := 2655704239027 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_693_2560 :
    (375785015783 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (693 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (693 / 2560 : ℚ)) ≤ (751570031567 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 4252194744019 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 693 / 2560) (mid := 4252194744019 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1387_5120 :
    (37598732413 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1387 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1387 / 5120 : ℚ)) ≤ (751974648261 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 10638156763987 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1387 / 5120) (mid := 10638156763987 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_347_1280 :
    (752378981839 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (347 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (347 / 1280 : ℚ)) ≤ (9404737273 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 8516661334341 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 347 / 1280) (mid := 8516661334341 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1389_5120 :
    (752783032151 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1389 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1389 / 5120 : ℚ)) ≤ (94097879019 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 42613986287463 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1389 / 5120) (mid := 42613986287463 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_139_512 :
    (753186799043 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (139 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (139 / 512 : ℚ)) ≤ (188296699761 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 42644665903221 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 139 / 512) (mid := 42644665903221 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_87_320 :
    (753993481961 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 320 : ℚ)) ≤ (376996740981 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 2669126570921 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 320) (mid := 2669126570921 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_557_2048 :
    (188548743829 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (557 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (557 / 2048 : ℚ)) ≤ (754194975317 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 8544272988523 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 557 / 2048) (mid := 8544272988523 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_349_1280 :
    (755603440083 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (349 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (349 / 1280 : ℚ)) ≤ (188900860021 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 42828743597767 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 349 / 1280) (mid := 42828743597767 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_35_128 :
    (378604423253 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 128 : ℚ)) ≤ (757208846507 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 21475731030399 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 128) (mid := 21475731030399 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_563_2048 :
    (760206681651 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (563 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (563 / 2048 : ℚ)) ≤ (190051670413 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 43181559178981 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 563 / 2048) (mid := 43181559178981 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_40 :
    (950507457 / 1250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 40 : ℚ)) ≤ (760405965601 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 2159844949343 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 40) (mid := 2159844949343 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_141_512 :
    (190300596371 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (141 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (141 / 512 : ℚ)) ≤ (152240477097 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 346066065747 / 800000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 141 / 512) (mid := 346066065747 / 800000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1411_5120 :
    (761600165617 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1411 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1411 / 5120 : ℚ)) ≤ (380800082809 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_43
  refine sin_interval (mid := 43288937834133 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1411 / 5120) (mid := 43288937834133 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
