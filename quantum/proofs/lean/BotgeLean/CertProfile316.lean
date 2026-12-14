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

private theorem cert_nsq_316 : numSq316.encloses (sinPiIv 3 16).sq = true := by decide +kernel

private theorem cert_ws_316 :
    fejerWeightsRevCheck 128 3 16 numSq316 128 ws316 = true := by decide +kernel

private theorem cert_ent_316 : ent316.encloses (kernelEntropyWs ws316) = true := by decide +kernel

private def checkComp316 : Bool :=
  (0 ≤ ent316.lo) &&
    ent316.inStrictWindow 8471205 8471215 10000000 &&
    ent316.exp2.inStrictWindow 1798905 1798915 1000000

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
  rcases h with ⟨⟨h0, he⟩, hp⟩
  have hnsq : numSq316.contains (Real.sin (Real.pi * ((3 : ℝ) / 16)) ^ 2) := by
    have hraw := Fiv.sq_sound (sinPiIv_sound 3 (by decide : 0 < 16))
    exact Fiv.encloses_sound (by simpa using hraw) cert_nsq_316
  have hws : ListContainsRev (fun d => fejer (2 ^ 7) ((d : ℝ) - ((3 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)))
      (2 ^ 7) ws316 :=
    fejerWeightsRevCheck_sound (Nat.two_pow_pos 7) (by decide) (by decide) (by decide) hnsq
      128 ws316 cert_ws_316
  have hentWs : (kernelEntropyWs ws316).contains entShift316W7 := by
    have hs := entropyRev_sound hws
    have heq : entShift316W7 =
        ∑ d ∈ Finset.range (2 ^ 7),
          negMulLogReal (fejer (2 ^ 7) ((d : ℝ) - ((3 : ℕ) : ℝ) / ((16 : ℕ) : ℝ))) := by
      unfold entShift316W7
      norm_num
    rw [heq]
    exact hs
  have hentS : ent316.contains entShift316W7 := Fiv.encloses_sound hentWs cert_ent_316
  have hpS := Fiv.exp2_sound hentS h0
  exact ⟨win_cast hentS (by decide) he (by push_cast; rfl) (by push_cast; rfl),
    win_cast hpS (by decide) hp (by push_cast; rfl) (by push_cast; rfl)⟩

end

end BotgeLean
