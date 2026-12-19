/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Tactic.NormNum
public import BotgeOrbitalLean.FixedInterval
public import BotgeOrbitalLean.GascheauRouthStability
public import BotgeOrbitalLean.Params
public import BotgeOrbitalLean.YoshidaIntegrator

/-!
# Certified `2⁻⁸⁰` rational enclosures

Isolates all kernel-checked `2⁻⁸⁰` witness integers and interval proofs for:
* `2^(1/3)` and the Yoshida-4 weights `(w1, w0, c1, c2, d1, d2)`;
* `√2` and the equal-mass Gascheau-Routh growth rate `1 / √2`;
* `√(23/27)` and the critical Routh mass ratio `μ_R = (1 - √(23/27)) / 2`;
* exact pairwise distance roots and initial potential/energy bounds for `classic` and
  `unstable-lagrange`, alongside exact rational `H0 = -769/60` for `pythagorean`.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Scaled lower endpoint `⌊2^(1/3) · 2^80⌋`. -/
def cbrt2Lo : ℤ := 1523151087893883639709146

/-- Scaled lower endpoint `⌊√2 · 2^80⌋`. -/
def sqrt2Lo : ℤ := 1709679290002018430137083

/-- Scaled lower endpoint `⌊√(23/27) · 2^80⌋`. -/
def sqrt2327Lo : ℤ := 1115788006856518971169299

/-- Scaled lower endpoint `⌊√(16/5) · 2^80⌋`. -/
def sqrt165Lo : ℤ := 2162592249930367557325460

/-- Scaled lower endpoint `⌊√(13/5) · 2^80⌋`. -/
def sqrt135Lo : ℤ := 1949334311261243764220936

/-- Scaled lower endpoint `⌊√(37633/12544) · 2^80⌋`. -/
def sqrtLagLo : ℤ := 2093948762985484287701418

theorem cbrt2_enclosure_int : cbrtTwoOk cbrt2Lo (cbrt2Lo + 1) := by
  unfold cbrtTwoOk cbrt2Lo scaleInt scaleNat scaleExp
  norm_num

theorem sqrt2_enclosure_int : sqrtRatOk sqrt2Lo (sqrt2Lo + 1) 2 1 := by
  unfold sqrtRatOk sqrt2Lo scaleInt scaleNat scaleExp
  norm_num

theorem sqrt2327_enclosure_int : sqrtRatOk sqrt2327Lo (sqrt2327Lo + 1) 23 27 := by
  unfold sqrtRatOk sqrt2327Lo scaleInt scaleNat scaleExp
  norm_num

theorem sqrt165_enclosure_int : sqrtRatOk sqrt165Lo (sqrt165Lo + 1) 16 5 := by
  unfold sqrtRatOk sqrt165Lo scaleInt scaleNat scaleExp
  norm_num

theorem sqrt135_enclosure_int : sqrtRatOk sqrt135Lo (sqrt135Lo + 1) 13 5 := by
  unfold sqrtRatOk sqrt135Lo scaleInt scaleNat scaleExp
  norm_num

theorem sqrtLag_enclosure_int : sqrtRatOk sqrtLagLo (sqrtLagLo + 1) 37633 12544 := by
  unfold sqrtRatOk sqrtLagLo scaleInt scaleNat scaleExp
  norm_num

/-- Real `2⁻⁸⁰` enclosure of `2^(1/3)`. -/
theorem cbrt2_bounds :
    (cbrt2Lo : ℝ) / scaleR ≤ cbrt2R ∧ cbrt2R ≤ ((cbrt2Lo + 1 : ℤ) : ℝ) / scaleR :=
  cbrt2Two_aux where
  cbrt2Two_aux := cbrtTwoOk_sound (le_of_lt cbrt2R_pos) cbrt2R_cube cbrt2_enclosure_int

/-- Real `2⁻⁸⁰` enclosure of `√2`. -/
theorem sqrt2_bounds :
    (sqrt2Lo : ℝ) / scaleR ≤ Real.sqrt 2 ∧
      Real.sqrt 2 ≤ ((sqrt2Lo + 1 : ℤ) : ℝ) / scaleR := by
  simpa using sqrtRatOk_sound sqrt2_enclosure_int

/-- Real `2⁻⁸⁰` enclosure of `√(23/27)`. -/
theorem sqrt2327_bounds :
    (sqrt2327Lo : ℝ) / scaleR ≤ Real.sqrt (23 / 27) ∧
      Real.sqrt (23 / 27) ≤ ((sqrt2327Lo + 1 : ℤ) : ℝ) / scaleR := by
  simpa using sqrtRatOk_sound sqrt2327_enclosure_int

/-- Real `2⁻⁸⁰` enclosure of the Routh critical mass ratio `μ_R = (1 - √(23/27)) / 2`. -/
theorem routh_mu_enclosure :
    (1 - ((sqrt2327Lo + 1 : ℤ) : ℝ) / scaleR) / 2 ≤ routhCriticalMu ∧
      routhCriticalMu ≤ (1 - (sqrt2327Lo : ℝ) / scaleR) / 2 := by
  have ⟨hlo, hhi⟩ := sqrt2327_bounds
  unfold routhCriticalMu
  constructor <;> linarith

/-- Real `2⁻⁸⁰` enclosure of the Yoshida-4 leading weight `w1 = 1 / (2 - 2^(1/3))`. -/
theorem yoshida_w1_enclosure :
    1 / (2 - (cbrt2Lo : ℝ) / scaleR) ≤ yoshidaW1 ∧
      yoshidaW1 ≤ 1 / (2 - ((cbrt2Lo + 1 : ℤ) : ℝ) / scaleR) := by
  have ⟨hlo, hhi⟩ := cbrt2_bounds
  have hden_pos : 0 < 2 - ((cbrt2Lo + 1 : ℤ) : ℝ) / scaleR := by
    unfold cbrt2Lo scaleR scaleNat scaleExp
    norm_num
  have hden_c : 0 < 2 - cbrt2R := sub_pos.mpr cbrt2R_lt_two
  unfold yoshidaW1
  exact ⟨one_div_le_one_div_of_le hden_c (by linarith),
    one_div_le_one_div_of_le hden_pos (by linarith)⟩

/-- Real `2⁻⁸⁰` enclosure of the classic scenario initial potential `U0` and energy `H0`. -/
theorem classic_energy_enclosure :
    let uLo := scaleR / ((sqrt165Lo + 1 : ℤ) : ℝ) + 2 * scaleR / ((sqrt135Lo + 1 : ℤ) : ℝ)
    let uHi := scaleR / (sqrt165Lo : ℝ) + 2 * scaleR / (sqrt135Lo : ℝ)
    let u0 := 1 / Real.sqrt (16 / 5) + 2 / Real.sqrt (13 / 5)
    let h0 := (6 / 25 : ℝ) - u0
    uLo ≤ u0 ∧ u0 ≤ uHi ∧ (6 / 25 : ℝ) - uHi ≤ h0 ∧ h0 ≤ (6 / 25 : ℝ) - uLo := by
  have hs165 : (sqrt165Lo : ℝ) / scaleR ≤ Real.sqrt (16 / 5) ∧
      Real.sqrt (16 / 5) ≤ ((sqrt165Lo + 1 : ℤ) : ℝ) / scaleR := by
    simpa using sqrtRatOk_sound sqrt165_enclosure_int
  have hs135 : (sqrt135Lo : ℝ) / scaleR ≤ Real.sqrt (13 / 5) ∧
      Real.sqrt (13 / 5) ≤ ((sqrt135Lo + 1 : ℤ) : ℝ) / scaleR := by
    simpa using sqrtRatOk_sound sqrt135_enclosure_int
  have hpos165 : 0 < (sqrt165Lo : ℝ) / scaleR := by
    unfold sqrt165Lo scaleR scaleNat scaleExp; positivity
  have hpos135 : 0 < (sqrt135Lo : ℝ) / scaleR := by
    unfold sqrt135Lo scaleR scaleNat scaleExp; positivity
  have inv1 := inv_sqrt_bounds hpos165 hs165.1 hs165.2
  have inv2 := inv_sqrt_bounds hpos135 hs135.1 hs135.2
  have hS : scaleR ≠ 0 := ne_of_gt scaleR_pos
  have r1 : 1 / (((sqrt165Lo + 1 : ℤ) : ℝ) / scaleR) =
      scaleR / ((sqrt165Lo + 1 : ℤ) : ℝ) := by field_simp [hS]
  have r2 : 1 / ((sqrt165Lo : ℝ) / scaleR) = scaleR / (sqrt165Lo : ℝ) := by field_simp [hS]
  have r3 : 1 / (((sqrt135Lo + 1 : ℤ) : ℝ) / scaleR) =
      scaleR / ((sqrt135Lo + 1 : ℤ) : ℝ) := by field_simp [hS]
  have r4 : 1 / ((sqrt135Lo : ℝ) / scaleR) = scaleR / (sqrt135Lo : ℝ) := by field_simp [hS]
  rw [r1, r2] at inv1
  rw [r3, r4] at inv2
  have inv2' : 2 * scaleR / ((sqrt135Lo + 1 : ℤ) : ℝ) ≤ 2 / Real.sqrt (13 / 5) ∧
      2 / Real.sqrt (13 / 5) ≤ 2 * scaleR / (sqrt135Lo : ℝ) := by
    constructor
    · calc 2 * scaleR / ((sqrt135Lo + 1 : ℤ) : ℝ)
          = 2 * (scaleR / ((sqrt135Lo + 1 : ℤ) : ℝ)) := by ring
        _ ≤ 2 * (1 / Real.sqrt (13 / 5)) := by linarith [inv2.1]
        _ = 2 / Real.sqrt (13 / 5) := by ring
    · calc 2 / Real.sqrt (13 / 5)
          = 2 * (1 / Real.sqrt (13 / 5)) := by ring
        _ ≤ 2 * (scaleR / (sqrt135Lo : ℝ)) := by linarith [inv2.2]
        _ = 2 * scaleR / (sqrt135Lo : ℝ) := by ring
  refine ⟨by linarith [inv1.1, inv2'.1], by linarith [inv1.2, inv2'.2],
    by linarith [inv1.2, inv2'.2], by linarith [inv1.1, inv2'.1]⟩

/-- Real `2⁻⁸⁰` enclosure of the unstable-lagrange scenario initial potential `U0` and energy
`H0`. -/
theorem lagrange_energy_enclosure :
    let uLo := 2 * scaleR / ((sqrtLagLo + 1 : ℤ) : ℝ) + (56 / 97 : ℝ)
    let uHi := 2 * scaleR / (sqrtLagLo : ℝ) + (56 / 97 : ℝ)
    let u0 := 2 / Real.sqrt (37633 / 12544) + (56 / 97 : ℝ)
    let h0 := (1360469 / 1568000 : ℝ) - u0
    uLo ≤ u0 ∧ u0 ≤ uHi ∧
      (1360469 / 1568000 : ℝ) - uHi ≤ h0 ∧ h0 ≤ (1360469 / 1568000 : ℝ) - uLo := by
  have hsLag : (sqrtLagLo : ℝ) / scaleR ≤ Real.sqrt (37633 / 12544) ∧
      Real.sqrt (37633 / 12544) ≤ ((sqrtLagLo + 1 : ℤ) : ℝ) / scaleR := by
    simpa using sqrtRatOk_sound sqrtLag_enclosure_int
  have hposLag : 0 < (sqrtLagLo : ℝ) / scaleR := by
    unfold sqrtLagLo scaleR scaleNat scaleExp; positivity
  have inv1 := inv_sqrt_bounds hposLag hsLag.1 hsLag.2
  have hS : scaleR ≠ 0 := ne_of_gt scaleR_pos
  have r1 : 1 / (((sqrtLagLo + 1 : ℤ) : ℝ) / scaleR) =
      scaleR / ((sqrtLagLo + 1 : ℤ) : ℝ) := by field_simp [hS]
  have r2 : 1 / ((sqrtLagLo : ℝ) / scaleR) = scaleR / (sqrtLagLo : ℝ) := by field_simp [hS]
  rw [r1, r2] at inv1
  have inv1' : 2 * scaleR / ((sqrtLagLo + 1 : ℤ) : ℝ) ≤ 2 / Real.sqrt (37633 / 12544) ∧
      2 / Real.sqrt (37633 / 12544) ≤ 2 * scaleR / (sqrtLagLo : ℝ) := by
    constructor
    · calc 2 * scaleR / ((sqrtLagLo + 1 : ℤ) : ℝ)
          = 2 * (scaleR / ((sqrtLagLo + 1 : ℤ) : ℝ)) := by ring
        _ ≤ 2 * (1 / Real.sqrt (37633 / 12544)) := by linarith [inv1.1]
        _ = 2 / Real.sqrt (37633 / 12544) := by ring
    · calc 2 / Real.sqrt (37633 / 12544)
          = 2 * (1 / Real.sqrt (37633 / 12544)) := by ring
        _ ≤ 2 * (scaleR / (sqrtLagLo : ℝ)) := by linarith [inv1.2]
        _ = 2 * scaleR / (sqrtLagLo : ℝ) := by ring
  refine ⟨by linarith [inv1'.1], by linarith [inv1'.2],
    by linarith [inv1'.2], by linarith [inv1'.1]⟩

/-- Certificate bundle theorem matching `prop:orbital-certificate`. -/
theorem prop_orbital_certificate :
    cbrtTwoOk cbrt2Lo (cbrt2Lo + 1) ∧
      sqrtRatOk sqrt2Lo (sqrt2Lo + 1) 2 1 ∧
      sqrtRatOk sqrt2327Lo (sqrt2327Lo + 1) 23 27 ∧
      sqrtRatOk sqrt165Lo (sqrt165Lo + 1) 16 5 ∧
      sqrtRatOk sqrt135Lo (sqrt135Lo + 1) 13 5 ∧
      sqrtRatOk sqrtLagLo (sqrtLagLo + 1) 37633 12544 ∧
      pythagoreanU0 = 769 / 60 ∧
      pythagoreanH0 = -769 / 60 ∧
      0 < classicSpec.sundmanFloor ∧
      0 < unstableLagrangeSpec.sundmanFloor :=
  ⟨cbrt2_enclosure_int, sqrt2_enclosure_int, sqrt2327_enclosure_int, sqrt165_enclosure_int,
    sqrt135_enclosure_int, sqrtLag_enclosure_int, pythagorean_exact_energy.1,
    pythagorean_exact_energy.2, classic_sundman_floor_pos, unstableLagrange_sundman_floor_pos⟩

end

end BotgeOrbitalLean
