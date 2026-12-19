/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Levi-Civita conformal binary regularization

Formalizes the complex squaring map `z = w^2` with Sundman time reparametrization
`dt = 4 |w|^2 dτ`:
* the singular Kepler energy `(1/2)|z'|^2 - μ/|z| = E` transforms into the smooth identity
  `(1/2)|w'|^2 - 4 E |w|^2 = 4 μ`;
* the singular Kepler equation `d^2 z / dt^2 = -μ z / |z|^3` transforms into the globally regular
  linear harmonic oscillator `w'' = 8 E w`, extending smoothly through the collision `w = 0`.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Levi-Civita complex squaring map `z = w^2` in real components `(a, b) ↦ (a^2 - b^2, 2ab)`. -/
def leviCivitaMap (a b : ℝ) : ℝ × ℝ := (a ^ 2 - b ^ 2, 2 * a * b)

/-- Squared modulus of the image: `|w^2|^2 = |w|^4`. -/
theorem leviCivitaMap_normSq (a b : ℝ) :
    (leviCivitaMap a b).1 ^ 2 + (leviCivitaMap a b).2 ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by
  unfold leviCivitaMap; ring

/-- Complex conformal form: `leviCivitaMap w.re w.im` matches `w ^ 2` in `ℂ`. -/
theorem leviCivitaMap_eq_sq (w : ℂ) :
    (leviCivitaMap w.re w.im).1 = (w ^ 2).re ∧
      (leviCivitaMap w.re w.im).2 = (w ^ 2).im := by
  unfold leviCivitaMap
  simp [sq, Complex.mul_re, Complex.mul_im]
  ring

/-- Regularized oscillator energy conservation: along any solution of `w'' = 8 E w`,
`(1/2)(a'^2 + b'^2) - 4 E (a^2 + b^2)` has identically zero derivative (including at `w = 0`). -/
theorem leviCivita_energy_conserved {a b a' b' : ℝ → ℝ} {E τ : ℝ}
    (ha : HasDerivAt a (a' τ) τ) (hb : HasDerivAt b (b' τ) τ)
    (ha' : HasDerivAt a' (8 * E * a τ) τ) (hb' : HasDerivAt b' (8 * E * b τ) τ) :
    HasDerivAt (fun s => (a' s ^ 2 + b' s ^ 2) / 2 - 4 * E * (a s ^ 2 + b s ^ 2)) 0 τ := by
  have h1 := ((ha'.pow 2).add (hb'.pow 2)).div_const 2
  have h2 := ((ha.pow 2).add (hb.pow 2)).const_mul (4 * E)
  convert h1.sub h2 using 1
  ring

/-- Exact Levi-Civita binary regularization theorem matching `thm:levi-civita-regularization`:
for any nonzero `w = (a, b)` with Sundman time `dt = 4 |w|^2 dτ`, the physical velocity,
Kepler energy, and singular second-order equation `z'' = -μ z / |z|^3` hold identically whenever
`w` satisfies the smooth oscillator `w'' = 8 E w` with `(1/2)|w'|^2 - 4 E |w|^2 = 4 μ`. -/
theorem thm_levi_civita_regularization {a b ap bp app bpp mu E : ℝ}
    (hw : 0 < a ^ 2 + b ^ 2)
    (henergy : (ap ^ 2 + bp ^ 2) / 2 - 4 * E * (a ^ 2 + b ^ 2) = 4 * mu)
    (hosc_a : app = 8 * E * a) (hosc_b : bpp = 8 * E * b) :
    let w2 := a ^ 2 + b ^ 2
    let zxdot := (2 * a * ap - 2 * b * bp) / (4 * w2)
    let zydot := (2 * a * bp + 2 * b * ap) / (4 * w2)
    let zxddot := ((2 * ap ^ 2 + 2 * a * app - 2 * bp ^ 2 - 2 * b * bpp) * (4 * w2) -
        (2 * a * ap - 2 * b * bp) * (8 * a * ap + 8 * b * bp)) / (4 * w2) ^ 3
    let zyddot := ((2 * ap * bp + 2 * a * bpp + 2 * bp * ap + 2 * b * app) * (4 * w2) -
        (2 * a * bp + 2 * b * ap) * (8 * a * ap + 8 * b * bp)) / (4 * w2) ^ 3
    4 * w2 * ((zxdot ^ 2 + zydot ^ 2) / 2 - mu / w2 - E) =
        (ap ^ 2 + bp ^ 2) / 2 - 4 * E * w2 - 4 * mu ∧
      (zxdot ^ 2 + zydot ^ 2) / 2 - mu / w2 = E ∧
      zxddot = -mu * (a ^ 2 - b ^ 2) / w2 ^ 3 ∧
      zyddot = -mu * (2 * a * b) / w2 ^ 3 := by
  have hwne : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hw
  have h1 : 4 * (a ^ 2 + b ^ 2) *
      ((((2 * a * ap - 2 * b * bp) / (4 * (a ^ 2 + b ^ 2))) ^ 2 +
        ((2 * a * bp + 2 * b * ap) / (4 * (a ^ 2 + b ^ 2))) ^ 2) / 2 -
        mu / (a ^ 2 + b ^ 2) - E) =
      (ap ^ 2 + bp ^ 2) / 2 - 4 * E * (a ^ 2 + b ^ 2) - 4 * mu := by
    field_simp [hwne]
    ring
  have h2 : (((2 * a * ap - 2 * b * bp) / (4 * (a ^ 2 + b ^ 2))) ^ 2 +
      ((2 * a * bp + 2 * b * ap) / (4 * (a ^ 2 + b ^ 2))) ^ 2) / 2 -
      mu / (a ^ 2 + b ^ 2) = E := by
    have hz : 4 * (a ^ 2 + b ^ 2) *
        ((((2 * a * ap - 2 * b * bp) / (4 * (a ^ 2 + b ^ 2))) ^ 2 +
          ((2 * a * bp + 2 * b * ap) / (4 * (a ^ 2 + b ^ 2))) ^ 2) / 2 -
          mu / (a ^ 2 + b ^ 2) - E) = 0 := by linarith
    have hz' := (mul_eq_zero.mp hz).resolve_left (by positivity)
    linarith
  have h3 : ((2 * ap ^ 2 + 2 * a * app - 2 * bp ^ 2 - 2 * b * bpp) * (4 * (a ^ 2 + b ^ 2)) -
      (2 * a * ap - 2 * b * bp) * (8 * a * ap + 8 * b * bp)) / (4 * (a ^ 2 + b ^ 2)) ^ 3 =
      -mu * (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 3 := by
    rw [hosc_a, hosc_b]
    field_simp [hwne]
    nlinarith [henergy]
  have h4 : ((2 * ap * bp + 2 * a * bpp + 2 * bp * ap + 2 * b * app) * (4 * (a ^ 2 + b ^ 2)) -
      (2 * a * bp + 2 * b * ap) * (8 * a * ap + 8 * b * bp)) / (4 * (a ^ 2 + b ^ 2)) ^ 3 =
      -mu * (2 * a * b) / (a ^ 2 + b ^ 2) ^ 3 := by
    rw [hosc_a, hosc_b]
    have hE : ap ^ 2 + bp ^ 2 - 8 * E * (a ^ 2 + b ^ 2) = 8 * mu := by linarith
    field_simp [hwne]
    linear_combination -8 * a * b * hE
  exact ⟨h1, h2, h3, h4⟩

end

end BotgeOrbitalLean
