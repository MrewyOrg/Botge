/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertProfile316
public import BotgeLean.CertProfile973
public import BotgeLean.CertProfile976
public import BotgeLean.CertProfileBase

/-!
# Profile, comparison, floor, and tail certificates (`tab:evaluated`)

Re-exports all seven profile rows of `tab:evaluated`, the 6-decimal and partner-count theorems
(`eval_9_7_long`, `eval_shift_3_16`, `eval_shift_038`), the numeric analytic-floor enclosure
(`eval_floor_sinc_num`), `(10,2,6)` expected draws (`eval_expected_tau_10_2_6`), and the
256-attempt tail bound (`eval_tail_10_2_6_256`).
-/

namespace BotgeLean

@[expose] public section

/-- Six-decimal rows and partner count at `(9, 7, 3)` and `(9, 7, 6)`. -/
theorem eval_9_7_long :
    ((54108625 / 10000000 : ℝ) < pairInfo 9 7 3 ∧
        pairInfo 9 7 3 < 54108635 / 10000000) ∧
      ((15891365 / 10000000 : ℝ) < pairCondEnt 9 7 3 ∧
        pairCondEnt 9 7 3 < 15891375 / 10000000) ∧
      ((3008685 / 1000000 : ℝ) < (2 : ℝ) ^ pairCondEnt 9 7 3 ∧
        (2 : ℝ) ^ pairCondEnt 9 7 3 < 3008695 / 1000000) ∧
      ((50189835 / 10000000 : ℝ) < pairInfo 9 7 6 ∧
        pairInfo 9 7 6 < 50189845 / 10000000) :=
  ⟨eval_9_7_3_long.1, eval_9_7_3_long.2.1, eval_9_7_3_long.2.2, eval_9_7_6_long⟩

end

end BotgeLean
