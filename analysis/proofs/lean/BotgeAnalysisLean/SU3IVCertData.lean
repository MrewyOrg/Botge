/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

/-!
# Certified 6-Decimal Data for Part IV Integral Geometry (`prop:su3iv-certificate`)

Canonical 9-row table of signed `10⁻⁶` rational enclosures across Part IV:
- Rows 1–6: `SU(3)` Witten zetas `ζ^{(m)}(2g - 2)` for `g ∈ {2, 3, 4}`, `m ∈ {0, 1}`.
- Row 7: normalized interior-lobe Limaçon loop at `(A₁, A₂) = (1, 1)` (negative).
- Row 8: 8D `SU(3)` HCIZ integral `I_HCIZ(1; (2, 0, -2), (1, 0, -1))`.
- Row 9: rescaled twisted sphere kernel `10³ · K_{3/2}(z_ζ)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

/-- Signed `10⁻⁶` rational enclosure row for a Part IV certified observable. -/
structure SU3IVEvalRow where
  /-- 1-based row index (`1..9`). -/
  rowId : Nat
  /-- Observable family identifier exported to `spec.json`. -/
  kind : String
  /-- Strict lower endpoint numerator (`valLo / 10⁶ < value`). -/
  valLo : Int
  /-- Strict upper endpoint numerator (`value < valHi / 10⁶`). -/
  valHi : Int
  deriving DecidableEq

/-- Row 1: untwisted genus-2 Witten zeta `su3WittenZeta 0 2`. -/
def su3ivRow1 : SU3IVEvalRow := ⟨1, "witten_zeta", 1356457, 1356458⟩
/-- Row 2: twisted genus-2 Witten zeta `su3WittenZeta 1 2`. -/
def su3ivRow2 : SU3IVEvalRow := ⟨2, "witten_zeta", 887558, 887559⟩
/-- Row 3: untwisted genus-3 Witten zeta `su3WittenZeta 0 4`. -/
def su3ivRow3 : SU3IVEvalRow := ⟨3, "witten_zeta", 1026784, 1026785⟩
/-- Row 4: twisted genus-3 Witten zeta `su3WittenZeta 1 4`. -/
def su3ivRow4 : SU3IVEvalRow := ⟨4, "witten_zeta", 987284, 987285⟩
/-- Row 5: untwisted genus-4 Witten zeta `su3WittenZeta 0 6`. -/
def su3ivRow5 : SU3IVEvalRow := ⟨5, "witten_zeta", 1002792, 1002793⟩
/-- Row 6: twisted genus-4 Witten zeta `su3WittenZeta 1 6`. -/
def su3ivRow6 : SU3IVEvalRow := ⟨6, "witten_zeta", 998612, 998613⟩
/-- Row 7: normalized interior-lobe Limaçon loop at `(1, 1)` (negative). -/
def su3ivRow7 : SU3IVEvalRow := ⟨7, "limacon_loop", -69654, -69653⟩
/-- Row 8: 8D `SU(3)` HCIZ integral at `t = 1`, `a = (2, 0, -2)`, `b = (1, 0, -1)`. -/
def su3ivRow8 : SU3IVEvalRow := ⟨8, "hciz_integral", 2504524, 2504525⟩
/-- Row 9: rescaled twisted sphere kernel `1000 * su3HeatKernel (3 / 2) (su3CenterPow 1)`. -/
def su3ivRow9 : SU3IVEvalRow := ⟨9, "twisted_sphere", 1074332, 1074333⟩

/-- Ordered canonical list of all 9 Part IV certified rows for `spec.json` export. -/
def su3ivEvaluatedRows : List SU3IVEvalRow :=
  [ su3ivRow1, su3ivRow2, su3ivRow3, su3ivRow4, su3ivRow5,
    su3ivRow6, su3ivRow7, su3ivRow8, su3ivRow9 ]

end

end BotgeAnalysisLean
