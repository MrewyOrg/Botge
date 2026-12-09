/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Rotation-form Fourier transform (`thm:qft-dft`)

`Q_{y x} = N^{-1/2} (ZMod.dft δ_x)(-bitrev y)`. The index `bitrev y` relabels the output wire.
That relabeling is not a layer of SWAP gates.
-/

namespace BotgeLean

@[expose] public section

/-- Reverse the lowest `n` bits of `y`. -/
def bitrev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, y => (y % 2) * 2 ^ n + bitrev n (y / 2)

/-- Mathlib's DFT sends a basis vector to the character `ω^{-x m}`. -/
theorem dft_delta {N : ℕ} [NeZero N] (x m : ZMod N) :
    (ZMod.dft (Pi.single x (1 : ℂ))) m = ZMod.stdAddChar (-(x * m)) := by
  rw [ZMod.dft_apply]
  simp [Pi.single_apply, smul_eq_mul]

/-- `N^{-1/2}` as a complex scale. -/
noncomputable def amplitudeScale (N : ℕ) : ℂ :=
  ((N : ℂ)⁻¹) ^ (1 / 2 : ℂ)

/-- One matrix entry of the rotation-form transform, already indexed by the reversed wire. -/
noncomputable def qftEntry {N : ℕ} [NeZero N] (y x : ZMod N) : ℂ :=
  amplitudeScale N * ZMod.stdAddChar (x * y)

/-- `thm:qft-dft`. Reading `ZMod.dft` at `-bitrev y` is the rotation-form entry. -/
theorem thm_qft_dft {n : ℕ} (x : ZMod (2 ^ n)) (y : ℕ) :
    qftEntry (N := 2 ^ n) (bitrev n y : ZMod (2 ^ n)) x =
      amplitudeScale (2 ^ n) *
        (ZMod.dft (Pi.single x (1 : ℂ))) (-(bitrev n y : ZMod (2 ^ n))) := by
  rw [qftEntry, dft_delta]
  rw [show -(x * -(bitrev n y : ZMod (2 ^ n))) = x * (bitrev n y : ZMod (2 ^ n)) by ring]

end

end BotgeLean
