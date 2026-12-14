/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertExtrema7A
public import BotgeLean.CertProfileBase

/-!
# Certificate for `(9, 7, 3)` (`tab:evaluated` profile, 6-decimal rows, and partner count)

Checks the `(9, 7, 3)` profile row, 6-decimal bounds, and partner count against the precomputed
witnesses `(kernelWs 7 3, kernelEntW 7 3)` certified in `CertExtrema7A`.
-/

namespace BotgeLean

@[expose] public section

private def checkProfile973 : Bool :=
  let ws := kernelWs 7 3
  let ent := kernelEntW 7 3
  let infoIv := (Fiv.ofNat 7).sub ent
  let normIv := infoIv.divNat 7
  let accIv := rectAcceptWs 9 7 ws
  let mpIv := minPointMassWs 9 ws
  let part := ent.exp2
  (0 ≤ ent.lo) &&
    infoIv.inStrictWindow 541085 541095 100000 &&
    normIv.inStrictWindow 77295 77305 100000 &&
    ent.inStrictWindow 158905 158915 100000 &&
    accIv.inStrictWindow 49715 49725 100000 &&
    mpIv.inStrictWindow 78025 78035 1000000000000 &&
    infoIv.inStrictWindow 54108625 54108635 10000000 &&
    ent.inStrictWindow 15891365 15891375 10000000 &&
    part.inStrictWindow 3008685 3008695 1000000

private theorem cert_973 : checkProfile973 = true := by decide +kernel

/-- Profile row `(9, 7, 3)` in `tab:evaluated`. -/
theorem profile_9_7_3 :
    ProfileRowSpec 9 7 3
      (541085 / 100000) (541095 / 100000)
      (77295 / 100000) (77305 / 100000)
      (158905 / 100000) (158915 / 100000)
      (49715 / 100000) (49725 / 100000)
      (78025 / 1000000000000) (78035 / 1000000000000) := by
  have h := cert_973
  simp only [checkProfile973, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, hiOk⟩, hinOk⟩, hhOk⟩, hpaOk⟩, hmpOk⟩, _⟩, _⟩, _⟩
  have hcert := kernelCertified_7_lo (L := 3) (by decide) (by decide)
  have hws :
      ListContainsRev (fun d => fejer (2 ^ 7) ((d : ℝ) - ((12 : ℕ) : ℝ) / ((40 : ℕ) : ℝ)))
        (2 ^ 7) (kernelWs 7 3) := by
    simpa [shiftVal, shiftNum, shiftDen] using hcert.1
  have hent := hcert.2
  have hinfoSound : ((Fiv.ofNat 7).sub (kernelEntW 7 3)).contains (pairInfo 9 7 3) := by
    have hsub := Fiv.sub_sound (Fiv.ofNat_sound 7) hent
    have heq : pairInfo 9 7 3 = ((7 : ℕ) : ℝ) - kernelEnt 7 3 := by simp [pairInfo]
    rw [heq]
    exact hsub
  have hnormSound :
      (((Fiv.ofNat 7).sub (kernelEntW 7 3)).divNat 7).contains (pairNormInfo 9 7 3) := by
    change _ ≤ _ ∧ _ ≤ _
    exact Fiv.divNat_sound hinfoSound (by decide : 0 < 7)
  have hcondSound : (kernelEntW 7 3).contains (pairCondEnt 9 7 3) := by
    simpa [pairCondEnt] using hent
  have hpaSound : (rectAcceptWs 9 7 (kernelWs 7 3)).contains (pairAcceptProb 9 7 3) := by
    have ha := rectAcceptWs_sound_of_contains (wide := 9) hws
    rw [← rectangleMass_eq_sum_rectCoeff 9 7 _ (by decide) (by decide)] at ha
    simpa [pairAcceptProb, shiftVal, shiftNum, shiftDen] using ha
  have hmpSound : (minPointMassWs 9 (kernelWs 7 3)).contains (pairMinProb 9 7 3) := by
    have hm := minPointMassWs_sound_of_contains (wide := 9) hws
    simpa [pairMinProb, kernelMinWeight, shiftVal, shiftNum, shiftDen] using hm
  refine ⟨win_cast hinfoSound (by decide) hiOk (by push_cast; rfl) (by push_cast; rfl),
    win_cast hnormSound (by decide) hinOk (by push_cast; rfl) (by push_cast; rfl),
    win_cast hcondSound (by decide) hhOk (by push_cast; rfl) (by push_cast; rfl),
    win_cast hpaSound (by decide) hpaOk (by push_cast; rfl) (by push_cast; rfl),
    win_cast hmpSound (by decide) hmpOk (by push_cast; rfl) (by push_cast; rfl)⟩

/-- Six-decimal rows and partner count at `(9, 7, 3)`. -/
theorem eval_9_7_3_long :
    ((54108625 / 10000000 : ℝ) < pairInfo 9 7 3 ∧
        pairInfo 9 7 3 < 54108635 / 10000000) ∧
      ((15891365 / 10000000 : ℝ) < pairCondEnt 9 7 3 ∧
        pairCondEnt 9 7 3 < 15891375 / 10000000) ∧
      ((3008685 / 1000000 : ℝ) < (2 : ℝ) ^ pairCondEnt 9 7 3 ∧
        (2 : ℝ) ^ pairCondEnt 9 7 3 < 3008695 / 1000000) := by
  have h := cert_973
  simp only [checkProfile973, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h0, _⟩, _⟩, _⟩, _⟩, _⟩, hi73⟩, he73⟩, hp73⟩
  have hent73 : (kernelEntW 7 3).contains (pairCondEnt 9 7 3) := by
    simpa [pairCondEnt] using (kernelCertified_7_lo (L := 3) (by decide) (by decide)).2
  have hi73S : ((Fiv.ofNat 7).sub (kernelEntW 7 3)).contains (pairInfo 9 7 3) := by
    have hsub := Fiv.sub_sound (Fiv.ofNat_sound 7)
      (kernelCertified_7_lo (L := 3) (by decide) (by decide)).2
    have heq : pairInfo 9 7 3 = ((7 : ℕ) : ℝ) - kernelEnt 7 3 := by simp [pairInfo]
    rw [heq]
    exact hsub
  have hp73S := Fiv.exp2_sound hent73 h0
  exact ⟨win_cast hi73S (by decide) hi73 (by push_cast; rfl) (by push_cast; rfl),
    win_cast hent73 (by decide) he73 (by push_cast; rfl) (by push_cast; rfl),
    win_cast hp73S (by decide) hp73 (by push_cast; rfl) (by push_cast; rfl)⟩

end

end BotgeLean
