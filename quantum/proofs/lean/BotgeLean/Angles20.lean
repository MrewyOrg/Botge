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
theorem sinCenters_80 :
    (499990587641 / 500000000000 ≤
        2 * sinPoly (9779127522771 / 12500000000000) *
          cosPoly (9779127522771 / 12500000000000) ∧
      2 * sinPoly (9779127522771 / 12500000000000) *
          cosPoly (9779127522771 / 12500000000000) ≤
        999981175283 / 1000000000000) ∧
    (999989411081 / 1000000000000 ≤
        2 * sinPoly (39154859610781 / 50000000000000) *
          cosPoly (39154859610781 / 50000000000000) ∧
      2 * sinPoly (39154859610781 / 50000000000000) *
          cosPoly (39154859610781 / 50000000000000) ≤
        499994705541 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_255_512 :
    (499990587641 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (255 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (255 / 512 : ℚ)) ≤ (999981175283 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_80
  refine sin_interval (mid := 9779127522771 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 255 / 512) (mid := 9779127522771 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1021_2048 :
    (999989411081 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1021 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (1021 / 2048 : ℚ)) ≤ (499994705541 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_80
  refine sin_interval (mid := 39154859610781 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1021 / 2048) (mid := 39154859610781 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1
  · exact h.2.2

end

end BotgeLean
