/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel

/-!
# Certificate for proportional shift `3/16` (`tab:evaluated` comparison row)

Certifies the `N = 128` kernel entropy and `2^{H}` partner count at comparison shift `3/16`
used in Section 1 and `tab:evaluated`.
-/

namespace BotgeLean

@[expose] public section

private def checkComp316 : Bool :=
  let ws := fejerWeights 7 3 16
  let ent := kernelEntropyWs ws
  let part := ent.exp2
  allPos ws &&
    (0 ≤ ent.lo) &&
    ent.inStrictWindow 8471205 8471215 10000000 &&
    part.inStrictWindow 1798905 1798915 1000000

private theorem cert_comp316 : checkComp316 = true := by decide +kernel

/-- Kernel entropy and partner count at comparison shift `3/16` (narrow width `7`). -/
noncomputable def entShift316W7 : ℝ :=
  ∑ d ∈ Finset.range (2 ^ 7), negMulLogReal (fejer (2 ^ 7) ((d : ℝ) - 3 / 16))

/-- Bounds on entropy and effective partner count at shift `3/16` (narrow width `7`). -/
theorem eval_shift_3_16 :
    ((8471205 / 10000000 : ℝ) < entShift316W7 ∧ entShift316W7 < 8471215 / 10000000) ∧
      ((1798905 / 1000000 : ℝ) < (2 : ℝ) ^ entShift316W7 ∧
        (2 : ℝ) ^ entShift316W7 < 1798915 / 1000000) := by
  have h := cert_comp316
  simp only [checkComp316, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hval, h0⟩, he⟩, hp⟩
  have hentS := kernelEntropyWs_sound (n := 7) (num := 3) (den := 16)
    (by decide) (by decide) (by decide) hval
  have hpS := Fiv.exp2_sound hentS h0
  have heq : entShift316W7 =
      ∑ d ∈ Finset.range (2 ^ 7),
        negMulLogReal (fejer (2 ^ 7) ((d : ℝ) - ((3 : ℕ) : ℝ) / ((16 : ℕ) : ℝ))) := by
    unfold entShift316W7
    norm_num
  refine ⟨?_, ?_⟩
  · have hw := win_cast hentS (by decide) he (by push_cast; rfl) (by push_cast; rfl)
    rwa [← heq] at hw
  · have hw := win_cast hpS (by decide) hp (by push_cast; rfl) (by push_cast; rfl)
    rwa [← heq] at hw

end

end BotgeLean
