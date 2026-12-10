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
theorem sinCenters_4 :
    (509482661 / 6250000000 ≤
        2 * sinPoly (127512152993 / 3125000000000) *
          cosPoly (127512152993 / 3125000000000) ∧
      2 * sinPoly (127512152993 / 3125000000000) *
          cosPoly (127512152993 / 3125000000000) ≤
        81517225761 / 1000000000000) ∧
    (16425752123 / 200000000000 ≤
        2 * sinPoly (2055534255767 / 50000000000000) *
          cosPoly (2055534255767 / 50000000000000) ∧
      2 * sinPoly (2055534255767 / 50000000000000) *
          cosPoly (2055534255767 / 50000000000000) ≤
        10266095077 / 125000000000) ∧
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
    (42287294261 / 500000000000 ≤
        2 * sinPoly (1058446743641 / 25000000000000) *
          cosPoly (1058446743641 / 25000000000000) ∧
      2 * sinPoly (1058446743641 / 25000000000000) *
          cosPoly (1058446743641 / 25000000000000) ≤
        84574588523 / 1000000000000) ∧
    (10724664043 / 125000000000 ≤
        2 * sinPoly (6711165947 / 156250000000) *
          cosPoly (6711165947 / 156250000000) ∧
      2 * sinPoly (6711165947 / 156250000000) *
          cosPoly (6711165947 / 156250000000) ≤
        17159462469 / 200000000000) ∧
    (44426776291 / 500000000000 ≤
        2 * sinPoly (1112136071217 / 25000000000000) *
          cosPoly (1112136071217 / 25000000000000) ∧
      2 * sinPoly (1112136071217 / 25000000000000) *
          cosPoly (1112136071217 / 25000000000000) ≤
        88853552583 / 1000000000000) ∧
    (89464701191 / 1000000000000 ≤
        2 * sinPoly (2239611950313 / 50000000000000) *
          cosPoly (2239611950313 / 50000000000000) ∧
      2 * sinPoly (2239611950313 / 50000000000000) *
          cosPoly (2239611950313 / 50000000000000) ≤
        11183087649 / 125000000000) ∧
    (90075816117 / 1000000000000 ≤
        2 * sinPoly (140934484887 / 3125000000000) *
          cosPoly (140934484887 / 3125000000000) ∧
      2 * sinPoly (140934484887 / 3125000000000) *
          cosPoly (140934484887 / 3125000000000) ≤
        45037908059 / 500000000000) ∧
    (9068689713 / 100000000000 ≤
        2 * sinPoly (4540583132141 / 100000000000000) *
          cosPoly (4540583132141 / 100000000000000) ∧
      2 * sinPoly (4540583132141 / 100000000000000) *
          cosPoly (4540583132141 / 100000000000000) ≤
        90686897131 / 1000000000000) ∧
    (11412243 / 125000000 ≤
        2 * sinPoly (4571262747899 / 100000000000000) *
          cosPoly (4571262747899 / 100000000000000) ∧
      2 * sinPoly (4571262747899 / 100000000000000) *
          cosPoly (4571262747899 / 100000000000000) ≤
        91297944001 / 1000000000000) ∧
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
    (98017140329 / 1000000000000 ≤
        2 * sinPoly (2454369260617 / 50000000000000) *
          cosPoly (2454369260617 / 50000000000000) ∧
      2 * sinPoly (2454369260617 / 50000000000000) *
          cosPoly (2454369260617 / 50000000000000) ≤
        9801714033 / 100000000000) ∧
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
        104121633873 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_133_5120 :
    (509482661 / 6250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 5120 : ℚ)) ≤ (81517225761 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 127512152993 / 3125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 5120) (mid := 127512152993 / 3125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_67_2560 :
    (16425752123 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 2560 : ℚ)) ≤ (10266095077 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 2055534255767 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 2560) (mid := 2055534255767 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_27_1024 :
    (82740264549 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 1024 : ℚ)) ≤ (1654805291 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 4141748127291 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 1024) (mid := 4141748127291 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_17_640 :
    (83351737331 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 640 : ℚ)) ≤ (20837934333 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 4172427743049 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 640) (mid := 4172427743049 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_69_2560 :
    (42287294261 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 2560 : ℚ)) ≤ (84574588523 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 1058446743641 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 2560) (mid := 1058446743641 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_7_256 :
    (10724664043 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 256 : ℚ)) ≤ (17159462469 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 6711165947 / 156250000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 256) (mid := 6711165947 / 156250000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_29_1024 :
    (44426776291 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 1024 : ℚ)) ≤ (88853552583 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 1112136071217 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 1024) (mid := 1112136071217 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_73_2560 :
    (89464701191 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 2560 : ℚ)) ≤ (11183087649 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 2239611950313 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 2560) (mid := 2239611950313 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_147_5120 :
    (90075816117 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 5120 : ℚ)) ≤ (45037908059 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 140934484887 / 3125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 5120) (mid := 140934484887 / 3125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_37_1280 :
    (9068689713 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 1280 : ℚ)) ≤ (90686897131 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 4540583132141 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 1280) (mid := 4540583132141 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_149_5120 :
    (11412243 / 125000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 5120 : ℚ)) ≤ (91297944001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 4571262747899 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 5120) (mid := 4571262747899 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_15_512 :
    (91908956497 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (15 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (15 / 512 : ℚ)) ≤ (45954478249 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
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
  have h := sinCenters_4
  refine sin_interval (mid := 4678641403051 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 2048) (mid := 4678641403051 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1_32 :
    (98017140329 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 32 : ℚ)) ≤ (9801714033 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 2454369260617 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 32) (mid := 2454369260617 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_67_2048 :
    (51297934511 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 2048 : ℚ)) ≤ (102595869023 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 5138835639417 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 2048) (mid := 5138835639417 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_17_512 :
    (6507602117 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (17 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (17 / 512 : ℚ)) ≤ (104121633873 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_4
  refine sin_interval (mid := 5215534678811 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 17 / 512) (mid := 5215534678811 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_5 :
    (10473187141 / 100000000000 ≤
        2 * sinPoly (5246214294569 / 100000000000000) *
          cosPoly (5246214294569 / 100000000000000) ∧
      2 * sinPoly (5246214294569 / 100000000000000) *
          cosPoly (5246214294569 / 100000000000000) ≤
        104731871411 / 1000000000000) ∧
    (52671034759 / 500000000000 ≤
        2 * sinPoly (5276893910327 / 100000000000000) *
          cosPoly (5276893910327 / 100000000000000) ∧
      2 * sinPoly (5276893910327 / 100000000000000) *
          cosPoly (5276893910327 / 100000000000000) ≤
        105342069519 / 1000000000000) ∧
    (26488056991 / 250000000000 ≤
        2 * sinPoly (1326893381521 / 25000000000000) *
          cosPoly (1326893381521 / 25000000000000) ∧
      2 * sinPoly (1326893381521 / 25000000000000) *
          cosPoly (1326893381521 / 25000000000000) ≤
        21190445593 / 200000000000) ∧
    (2664058663 / 25000000000 ≤
        2 * sinPoly (2669126570921 / 50000000000000) *
          cosPoly (2669126570921 / 50000000000000) ∧
      2 * sinPoly (2669126570921 / 50000000000000) *
          cosPoly (2669126570921 / 50000000000000) ≤
        106562346521 / 1000000000000) ∧
    (26793106239 / 250000000000 ≤
        2 * sinPoly (6711165947 / 125000000000) *
          cosPoly (6711165947 / 125000000000) ∧
      2 * sinPoly (6711165947 / 125000000000) *
          cosPoly (6711165947 / 125000000000) ≤
        107172424957 / 1000000000000) ∧
    (53891231521 / 500000000000 ≤
        2 * sinPoly (5399612373357 / 100000000000000) *
          cosPoly (5399612373357 / 100000000000000) ∧
      2 * sinPoly (5399612373357 / 100000000000000) *
          cosPoly (5399612373357 / 100000000000000) ≤
        107782463043 / 1000000000000) ∧
    (110222207293 / 1000000000000 ≤
        2 * sinPoly (1380582709097 / 25000000000000) *
          cosPoly (1380582709097 / 25000000000000) ∧
      2 * sinPoly (1380582709097 / 25000000000000) *
          cosPoly (1380582709097 / 25000000000000) ≤
        55111103647 / 500000000000) ∧
    (27860457837 / 250000000000 ≤
        2 * sinPoly (87245157311 / 1562500000000) *
          cosPoly (87245157311 / 1562500000000) ∧
      2 * sinPoly (87245157311 / 1562500000000) *
          cosPoly (87245157311 / 1562500000000) ≤
        111441831349 / 1000000000000) ∧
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
    (56940287067 / 500000000000 ≤
        2 * sinPoly (1141281706187 / 20000000000000) *
          cosPoly (1141281706187 / 20000000000000) ∧
      2 * sinPoly (1141281706187 / 20000000000000) *
          cosPoly (1141281706187 / 20000000000000) ≤
        22776114827 / 200000000000) ∧
    (22898030643 / 200000000000 ≤
        2 * sinPoly (1434272036673 / 25000000000000) *
          cosPoly (1434272036673 / 25000000000000) ∧
      2 * sinPoly (1434272036673 / 25000000000000) *
          cosPoly (1434272036673 / 25000000000000) ≤
        447227161 / 3906250000) ∧
    (14387461149 / 125000000000 ≤
        2 * sinPoly (115355355249 / 2000000000000) *
          cosPoly (115355355249 / 2000000000000) ∧
      2 * sinPoly (115355355249 / 2000000000000) *
          cosPoly (115355355249 / 2000000000000) ≤
        115099689193 / 1000000000000) ∧
    (57854590917 / 500000000000 ≤
        2 * sinPoly (181201480569 / 3125000000000) *
          cosPoly (181201480569 / 3125000000000) ∧
      2 * sinPoly (181201480569 / 3125000000000) *
          cosPoly (181201480569 / 3125000000000) ≤
        23141836367 / 200000000000) ∧
    (116318630911 / 1000000000000 ≤
        2 * sinPoly (1165825398793 / 20000000000000) *
          cosPoly (1165825398793 / 20000000000000) ∧
      2 * sinPoly (1165825398793 / 20000000000000) *
          cosPoly (1165825398793 / 20000000000000) ≤
        113592413 / 976562500) ∧
    (117537397457 / 1000000000000 ≤
        2 * sinPoly (5890486225481 / 100000000000000) *
          cosPoly (5890486225481 / 100000000000000) ∧
      2 * sinPoly (5890486225481 / 100000000000000) *
          cosPoly (5890486225481 / 100000000000000) ≤
        58768698729 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_171_5120 :
    (10473187141 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 5120 : ℚ)) ≤ (104731871411 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 5246214294569 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 5120) (mid := 5246214294569 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_43_1280 :
    (52671034759 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 1280 : ℚ)) ≤ (105342069519 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 5276893910327 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 1280) (mid := 5276893910327 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_173_5120 :
    (26488056991 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 5120 : ℚ)) ≤ (21190445593 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 1326893381521 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 5120) (mid := 1326893381521 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_87_2560 :
    (2664058663 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 2560 : ℚ)) ≤ (106562346521 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 2669126570921 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 2560) (mid := 2669126570921 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_35_1024 :
    (26793106239 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 1024 : ℚ)) ≤ (107172424957 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 6711165947 / 125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 1024) (mid := 6711165947 / 125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_11_320 :
    (53891231521 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 320 : ℚ)) ≤ (107782463043 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 5399612373357 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 320) (mid := 5399612373357 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_9_256 :
    (110222207293 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (9 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (9 / 256 : ℚ)) ≤ (55111103647 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 1380582709097 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 9 / 256) (mid := 1380582709097 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_91_2560 :
    (27860457837 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 2560 : ℚ)) ≤ (111441831349 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 87245157311 / 1562500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 2560) (mid := 87245157311 / 1562500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_23_640 :
    (56330643787 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 640 : ℚ)) ≤ (4506451503 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 5645049299419 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 640) (mid := 5645049299419 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_37_1024 :
    (113270952177 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 1024 : ℚ)) ≤ (56635476089 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 5675728915177 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 1024) (mid := 5675728915177 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_93_2560 :
    (56940287067 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 2560 : ℚ)) ≤ (22776114827 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 1141281706187 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 2560) (mid := 1141281706187 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_187_5120 :
    (22898030643 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 5120 : ℚ)) ≤ (447227161 / 3906250000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 1434272036673 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 5120) (mid := 1434272036673 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_47_1280 :
    (14387461149 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 1280 : ℚ)) ≤ (115099689193 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 115355355249 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 1280) (mid := 115355355249 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_189_5120 :
    (57854590917 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 5120 : ℚ)) ≤ (23141836367 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 181201480569 / 3125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 5120) (mid := 181201480569 / 3125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_512 :
    (116318630911 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 512 : ℚ)) ≤ (113592413 / 976562500 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 1165825398793 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 512) (mid := 1165825398793 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_80 :
    (117537397457 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 80 : ℚ)) ≤ (58768698729 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_5
  refine sin_interval (mid := 5890486225481 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 80) (mid := 5890486225481 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_6 :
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
    (129106592049 / 1000000000000 ≤
        2 * sinPoly (6473398924877 / 100000000000000) *
          cosPoly (6473398924877 / 100000000000000) ∧
      2 * sinPoly (6473398924877 / 100000000000000) *
          cosPoly (6473398924877 / 100000000000000) ≤
        2582131841 / 20000000000) ∧
    (129715024697 / 1000000000000 ≤
        2 * sinPoly (1300815708127 / 20000000000000) *
          cosPoly (1300815708127 / 20000000000000) ∧
      2 * sinPoly (1300815708127 / 20000000000000) *
          cosPoly (1300815708127 / 20000000000000) ≤
        64857512349 / 500000000000) ∧
    (32580852127 / 250000000000 ≤
        2 * sinPoly (6534758156393 / 100000000000000) *
          cosPoly (6534758156393 / 100000000000000) ∧
      2 * sinPoly (6534758156393 / 100000000000000) *
          cosPoly (6534758156393 / 100000000000000) ≤
        130323408509 / 1000000000000) ∧
    (130931743253 / 1000000000000 ≤
        2 * sinPoly (6565437772151 / 100000000000000) *
          cosPoly (6565437772151 / 100000000000000) ∧
      2 * sinPoly (6565437772151 / 100000000000000) *
          cosPoly (6565437772151 / 100000000000000) ≤
        65465871627 / 500000000000) ∧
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
    (133364586989 / 1000000000000 ≤
        2 * sinPoly (6688156235181 / 100000000000000) *
          cosPoly (6688156235181 / 100000000000000) ∧
      2 * sinPoly (6688156235181 / 100000000000000) *
          cosPoly (6688156235181 / 100000000000000) ≤
        13336458699 / 100000000000) ∧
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
        68506170841 / 500000000000) ∧
    (68810060793 / 500000000000 ≤
        2 * sinPoly (1380582709097 / 20000000000000) *
          cosPoly (1380582709097 / 20000000000000) ∧
      2 * sinPoly (1380582709097 / 20000000000000) *
          cosPoly (1380582709097 / 20000000000000) ≤
        137620121587 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_77_2048 :
    (29460515377 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 2048 : ℚ)) ≤ (117842061509 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 73822825417 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 2048) (mid := 73822825417 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_5_128 :
    (122410675199 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 128 : ℚ)) ≤ (4781667 / 39062500 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 6135923151543 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 128) (mid := 6135923151543 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_51_1280 :
    (62423107659 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 1280 : ℚ)) ≤ (124846215319 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 6258641614573 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 1280) (mid := 6258641614573 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_83_2048 :
    (7936043531 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 2048 : ℚ)) ≤ (126976696497 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 254640810789 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 2048) (mid := 254640810789 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_13_320 :
    (127281003373 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 320 : ℚ)) ≤ (63640501687 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 1595340019401 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 320) (mid := 1595340019401 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_21_512 :
    (128498110793 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 512 : ℚ)) ≤ (64249055397 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 20133497841 / 312500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 512) (mid := 20133497841 / 312500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_211_5120 :
    (129106592049 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 5120 : ℚ)) ≤ (2582131841 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 6473398924877 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 5120) (mid := 6473398924877 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_53_1280 :
    (129715024697 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 1280 : ℚ)) ≤ (64857512349 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 1300815708127 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 1280) (mid := 1300815708127 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_213_5120 :
    (32580852127 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 5120 : ℚ)) ≤ (130323408509 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 6534758156393 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 5120) (mid := 6534758156393 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_107_2560 :
    (130931743253 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 2560 : ℚ)) ≤ (65465871627 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 6565437772151 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 2560) (mid := 6565437772151 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_1024 :
    (65770014351 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 1024 : ℚ)) ≤ (131540028703 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 1649029346977 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 1024) (mid := 1649029346977 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_27_640 :
    (33037066157 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 640 : ℚ)) ≤ (132148264629 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 3313398501833 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 640) (mid := 3313398501833 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_2560 :
    (133364586989 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 2560 : ℚ)) ≤ (13336458699 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 6688156235181 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 2560) (mid := 6688156235181 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_256 :
    (134580708507 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 256 : ℚ)) ≤ (33645177127 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 6749515466697 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 256) (mid := 6749515466697 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_7_160 :
    (137012341681 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 160 : ℚ)) ≤ (68506170841 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 6711165947 / 97656250000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 160) (mid := 6711165947 / 97656250000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_45_1024 :
    (68810060793 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 1024 : ℚ)) ≤ (137620121587 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_6
  refine sin_interval (mid := 1380582709097 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 1024) (mid := 1380582709097 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_7 :
    (138227849677 / 1000000000000 ≤
        2 * sinPoly (6933593161243 / 100000000000000) *
          cosPoly (6933593161243 / 100000000000000) ∧
      2 * sinPoly (6933593161243 / 100000000000000) *
          cosPoly (6933593161243 / 100000000000000) ≤
        69113924839 / 500000000000) ∧
    (69417762863 / 500000000000 ≤
        2 * sinPoly (6964272777001 / 100000000000000) *
          cosPoly (6964272777001 / 100000000000000) ∧
      2 * sinPoly (6964272777001 / 100000000000000) *
          cosPoly (6964272777001 / 100000000000000) ≤
        138835525727 / 1000000000000) ∧
    (2178799211 / 15625000000 ≤
        2 * sinPoly (6994952392759 / 100000000000000) *
          cosPoly (6994952392759 / 100000000000000) ∧
      2 * sinPoly (6994952392759 / 100000000000000) *
          cosPoly (6994952392759 / 100000000000000) ≤
        27888629901 / 200000000000) ∧
    (70025360391 / 500000000000 ≤
        2 * sinPoly (1756408002129 / 25000000000000) *
          cosPoly (1756408002129 / 25000000000000) ∧
      2 * sinPoly (1756408002129 / 25000000000000) *
          cosPoly (1756408002129 / 25000000000000) ≤
        140050720783 / 1000000000000) ∧
    (35164559833 / 250000000000 ≤
        2 * sinPoly (3528155812137 / 50000000000000) *
          cosPoly (3528155812137 / 50000000000000) ∧
      2 * sinPoly (3528155812137 / 50000000000000) *
          cosPoly (3528155812137 / 50000000000000) ≤
        140658239333 / 1000000000000) ∧
    (35468279333 / 250000000000 ≤
        2 * sinPoly (7117670855789 / 100000000000000) *
          cosPoly (7117670855789 / 100000000000000) ∧
      2 * sinPoly (7117670855789 / 100000000000000) *
          cosPoly (7117670855789 / 100000000000000) ≤
        141873117333 / 1000000000000) ∧
    (142176803519 / 1000000000000 ≤
        2 * sinPoly (1783252665917 / 25000000000000) *
          cosPoly (1783252665917 / 25000000000000) ∧
      2 * sinPoly (1783252665917 / 25000000000000) *
          cosPoly (1783252665917 / 25000000000000) ≤
        444302511 / 3125000000) ∧
    (29346094891 / 200000000000 ≤
        2 * sinPoly (7363107781851 / 100000000000000) *
          cosPoly (7363107781851 / 100000000000000) ∧
      2 * sinPoly (7363107781851 / 100000000000000) *
          cosPoly (7363107781851 / 100000000000000) ≤
        18341309307 / 125000000000) ∧
    (151281037957 / 1000000000000 ≤
        2 * sinPoly (3796602450017 / 50000000000000) *
          cosPoly (3796602450017 / 50000000000000) ∧
      2 * sinPoly (3796602450017 / 50000000000000) *
          cosPoly (3796602450017 / 50000000000000) ≤
        75640518979 / 500000000000) ∧
    (76398592629 / 500000000000 ≤
        2 * sinPoly (1917475984857 / 25000000000000) *
          cosPoly (1917475984857 / 25000000000000) ∧
      2 * sinPoly (1917475984857 / 25000000000000) *
          cosPoly (1917475984857 / 25000000000000) ≤
        152797185259 / 1000000000000) ∧
    (30680708741 / 200000000000 ≤
        2 * sinPoly (3850291777593 / 50000000000000) *
          cosPoly (3850291777593 / 50000000000000) ∧
      2 * sinPoly (3850291777593 / 50000000000000) *
          cosPoly (3850291777593 / 50000000000000) ≤
        76701771853 / 500000000000) ∧
    (154009844397 / 1000000000000 ≤
        2 * sinPoly (60400493523 / 781250000000) *
          cosPoly (60400493523 / 781250000000) ∧
      2 * sinPoly (60400493523 / 781250000000) *
          cosPoly (60400493523 / 781250000000) ≤
        77004922199 / 500000000000) ∧
    (2415876361 / 15625000000 ≤
        2 * sinPoly (7761942786701 / 100000000000000) *
          cosPoly (7761942786701 / 100000000000000) ∧
      2 * sinPoly (7761942786701 / 100000000000000) *
          cosPoly (7761942786701 / 100000000000000) ≤
        30923217421 / 200000000000) ∧
    (155222271599 / 1000000000000 ≤
        2 * sinPoly (7792622402459 / 100000000000000) *
          cosPoly (7792622402459 / 100000000000000) ∧
      2 * sinPoly (7792622402459 / 100000000000000) *
          cosPoly (7792622402459 / 100000000000000) ≤
        388055679 / 2500000000) ∧
    (77914198827 / 500000000000 ≤
        2 * sinPoly (7823302018217 / 100000000000000) *
          cosPoly (7823302018217 / 100000000000000) ∧
      2 * sinPoly (7823302018217 / 100000000000000) *
          cosPoly (7823302018217 / 100000000000000) ≤
        31165679531 / 200000000000) ∧
    (158858143333 / 1000000000000 ≤
        2 * sinPoly (1595340019401 / 20000000000000) *
          cosPoly (1595340019401 / 20000000000000) ∧
      2 * sinPoly (1595340019401 / 20000000000000) *
          cosPoly (1595340019401 / 20000000000000) ≤
        79429071667 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_113_2560 :
    (138227849677 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 2560 : ℚ)) ≤ (69113924839 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 6933593161243 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 2560) (mid := 6933593161243 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_227_5120 :
    (69417762863 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 5120 : ℚ)) ≤ (138835525727 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 6964272777001 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 5120) (mid := 6964272777001 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_57_1280 :
    (2178799211 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 1280 : ℚ)) ≤ (27888629901 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 6994952392759 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 1280) (mid := 6994952392759 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_229_5120 :
    (70025360391 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 5120 : ℚ)) ≤ (140050720783 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 1756408002129 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 5120) (mid := 1756408002129 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_23_512 :
    (35164559833 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 512 : ℚ)) ≤ (140658239333 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 3528155812137 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 512) (mid := 3528155812137 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_29_640 :
    (35468279333 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 640 : ℚ)) ≤ (141873117333 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 7117670855789 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 640) (mid := 7117670855789 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_93_2048 :
    (142176803519 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 2048 : ℚ)) ≤ (444302511 / 3125000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 1783252665917 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 2048) (mid := 1783252665917 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_3_64 :
    (29346094891 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 64 : ℚ)) ≤ (18341309307 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 7363107781851 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 64) (mid := 7363107781851 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_99_2048 :
    (151281037957 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (99 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (99 / 2048 : ℚ)) ≤ (75640518979 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 3796602450017 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 99 / 2048) (mid := 3796602450017 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_25_512 :
    (76398592629 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (25 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (25 / 512 : ℚ)) ≤ (152797185259 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 1917475984857 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 25 / 512) (mid := 1917475984857 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_251_5120 :
    (30680708741 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (251 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (251 / 5120 : ℚ)) ≤ (76701771853 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 3850291777593 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 251 / 5120) (mid := 3850291777593 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_63_1280 :
    (154009844397 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 1280 : ℚ)) ≤ (77004922199 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 60400493523 / 781250000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 1280) (mid := 60400493523 / 781250000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_253_5120 :
    (2415876361 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 5120 : ℚ)) ≤ (30923217421 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 7761942786701 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 5120) (mid := 7761942786701 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_127_2560 :
    (155222271599 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 2560 : ℚ)) ≤ (388055679 / 2500000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 7792622402459 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 2560) (mid := 7792622402459 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_51_1024 :
    (77914198827 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 1024 : ℚ)) ≤ (31165679531 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 7823302018217 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 1024) (mid := 7823302018217 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_256 :
    (158858143333 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 256 : ℚ)) ≤ (79429071667 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_7
  refine sin_interval (mid := 1595340019401 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 256) (mid := 1595340019401 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
