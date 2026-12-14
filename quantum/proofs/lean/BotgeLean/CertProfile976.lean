/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertExtrema7B
public import BotgeLean.CertProfileBase

/-!
# Certificate for `(9, 7, 6)` (`tab:evaluated` profile and 6-decimal mutual information)

Checks the `(9, 7, 6)` profile row and 6-decimal mutual information against the precomputed
witnesses `(kernelWs 7 6, kernelEntW 7 6)` certified in `CertExtrema7B`.
-/

namespace BotgeLean

@[expose] public section

private def checkProfile976 : Bool :=
  let ws := kernelWs 7 6
  let ent := kernelEntW 7 6
  let infoIv := (Fiv.ofNat 7).sub ent
  let normIv := infoIv.divNat 7
  let accIv := rectAcceptWs 9 7 ws
  let mpIv := minPointMassWs 9 ws
  infoIv.inStrictWindow 501895 501905 100000 &&
    normIv.inStrictWindow 71695 71705 100000 &&
    ent.inStrictWindow 198095 198105 100000 &&
    accIv.inStrictWindow 49565 49575 100000 &&
    mpIv.inStrictWindow 101750 101850 1000000000000 &&
    infoIv.inStrictWindow 50189835 50189845 10000000

private theorem cert_976 : checkProfile976 = true := by decide +kernel

/-- Profile row `(9, 7, 6)` in `tab:evaluated`. -/
theorem profile_9_7_6 :
    ProfileRowSpec 9 7 6
      (501895 / 100000) (501905 / 100000)
      (71695 / 100000) (71705 / 100000)
      (198095 / 100000) (198105 / 100000)
      (49565 / 100000) (49575 / 100000)
      (10175 / 100000000000) (10185 / 100000000000) := by
  have h := cert_976
  simp only [checkProfile976, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hiOk, hinOk⟩, hhOk⟩, hpaOk⟩, hmpOk⟩, _⟩
  have hcert := kernelCertified_7_hi (L := 6) (by decide) (by decide)
  have hws :
      ListContainsRev (fun d => fejer (2 ^ 7) ((d : ℝ) - ((15 : ℕ) : ℝ) / ((40 : ℕ) : ℝ)))
        (2 ^ 7) (kernelWs 7 6) := by
    simpa [shiftVal, shiftNum, shiftDen] using hcert.1
  have hent := hcert.2
  have hinfoSound : ((Fiv.ofNat 7).sub (kernelEntW 7 6)).contains (pairInfo 9 7 6) := by
    have hsub := Fiv.sub_sound (Fiv.ofNat_sound 7) hent
    have heq : pairInfo 9 7 6 = ((7 : ℕ) : ℝ) - kernelEnt 7 6 := by simp [pairInfo]
    rw [heq]
    exact hsub
  have hnormSound :
      (((Fiv.ofNat 7).sub (kernelEntW 7 6)).divNat 7).contains (pairNormInfo 9 7 6) := by
    change _ ≤ _ ∧ _ ≤ _
    exact Fiv.divNat_sound hinfoSound (by decide : 0 < 7)
  have hcondSound : (kernelEntW 7 6).contains (pairCondEnt 9 7 6) := by
    simpa [pairCondEnt] using hent
  have hpaSound : (rectAcceptWs 9 7 (kernelWs 7 6)).contains (pairAcceptProb 9 7 6) := by
    have ha := rectAcceptWs_sound_of_contains (wide := 9) hws
    rw [← rectangleMass_eq_sum_rectCoeff 9 7 _ (by decide) (by decide)] at ha
    simpa [pairAcceptProb, shiftVal, shiftNum, shiftDen] using ha
  have hmpSound : (minPointMassWs 9 (kernelWs 7 6)).contains (pairMinProb 9 7 6) := by
    have hm := minPointMassWs_sound_of_contains (wide := 9) hws
    simpa [pairMinProb, kernelMinWeight, shiftVal, shiftNum, shiftDen] using hm
  refine ⟨win_cast hinfoSound (by decide) hiOk (by push_cast; rfl) (by push_cast; rfl),
    win_cast hnormSound (by decide) hinOk (by push_cast; rfl) (by push_cast; rfl),
    win_cast hcondSound (by decide) hhOk (by push_cast; rfl) (by push_cast; rfl),
    win_cast hpaSound (by decide) hpaOk (by push_cast; rfl) (by push_cast; rfl),
    win_cast hmpSound (by decide) hmpOk (by norm_num) (by norm_num)⟩

/-- Six-decimal mutual information at `(9, 7, 6)`. -/
theorem eval_9_7_6_long :
    (50189835 / 10000000 : ℝ) < pairInfo 9 7 6 ∧
      pairInfo 9 7 6 < 50189845 / 10000000 := by
  have h := cert_976
  simp only [checkProfile976, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hi76⟩
  have hcert := kernelCertified_7_hi (L := 6) (by decide) (by decide)
  have hi76S : ((Fiv.ofNat 7).sub (kernelEntW 7 6)).contains (pairInfo 9 7 6) := by
    have hsub := Fiv.sub_sound (Fiv.ofNat_sound 7) hcert.2
    have heq : pairInfo 9 7 6 = ((7 : ℕ) : ℝ) - kernelEnt 7 6 := by simp [pairInfo]
    rw [heq]
    exact hsub
  exact win_cast hi76S (by decide) hi76 (by push_cast; rfl) (by push_cast; rfl)

end

end BotgeLean
