/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Tactic.IntervalCases

/-!
# Logical cost (`prop:compile`)

The preparation uses `n_max` Hadamards, `n_min` controlled-NOT gates, two Fourier blocks of
`n_min (n_min + 1) / 2` gates each, and `n_min` diagonal phases. That is
`n_max + n_min² + 3 n_min` gates and depth `4 n_min + 1`.
-/

namespace BotgeLean

@[expose] public section

/-- Logical gate count before native compilation. -/
def gateCount (nmax nmin : ℕ) : ℕ :=
  nmax + nmin ^ 2 + 3 * nmin

/-- Logical depth of the wide Hadamards, the copy, and the `Q† D Q` sandwich. -/
def logicalDepth (nmin : ℕ) : ℕ :=
  4 * nmin + 1

/-- Numerator of the shift `s_L = (L + 9) / 40`. -/
def shiftNumerator (level : ℕ) : ℕ :=
  level + 9

theorem shift_top : shiftNumerator 6 = 15 := rfl

theorem shift_in_range (level : ℕ) (h1 : 1 ≤ level) (h6 : level ≤ 6) :
    10 ≤ shiftNumerator level ∧ shiftNumerator level ≤ 15 := by
  unfold shiftNumerator
  omega

/-- `prop:compile`: at most 79 gates and depth at most 29 on the admissible widths. -/
theorem prop_compile (nmax nmin : ℕ) (hmax : nmax ≤ 10) (hmin : nmin ≤ 7) (hle : nmin ≤ nmax)
    (hsum : nmax + nmin ≤ 16) : gateCount nmax nmin ≤ 79 ∧ logicalDepth nmin ≤ 29 := by
  interval_cases nmin <;> interval_cases nmax <;> first | omega | decide

theorem prop_compile_sharp : gateCount 9 7 = 79 ∧ logicalDepth 7 = 29 ∧ gateCount 10 6 = 64 := by
  decide

end

end BotgeLean
