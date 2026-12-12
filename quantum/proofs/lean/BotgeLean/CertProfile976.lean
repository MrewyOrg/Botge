/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertProfileBase

/-!
# Certificate for `(9, 7, 6)` (`tab:evaluated` profile and 6-decimal mutual information)

Evaluates the `N = 128` Fejér kernel and entropy at `(9, 7, 6)` once in a single kernel
`decide +kernel` check for both the 4-decimal profile row and the 6-decimal mutual information.
-/

namespace BotgeLean

@[expose] public section

private def checkProfile976 : Bool :=
  let ws := fejerWeights 7 15 40
  let ent := kernelEntropyWs ws
  let infoIv := (Fiv.ofNat 7).sub ent
  let normIv := infoIv.divNat 7
  let accIv := rectAcceptWs 9 7 ws
  let mpIv := minPointMassWs 9 ws
  allPos ws &&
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
  rcases h with ⟨⟨⟨⟨⟨⟨hvalid, hiOk⟩, hinOk⟩, hhOk⟩, hpaOk⟩, hmpOk⟩, _⟩
  have hvalid' : kernelWeightsValid 7 (shiftNum 6) shiftDen = true := hvalid
  have hent := kernelEntropyWs_sound (n := 7) (num := 15) (den := 40)
    (by decide) (by decide) (by decide) hvalid'
  have hinfoSound :
      ((Fiv.ofNat 7).sub (kernelEntropyWs (fejerWeights 7 15 40))).contains (pairInfo 9 7 6) := by
    have hsub := Fiv.sub_sound (Fiv.ofNat_sound 7) hent
    have heq : pairInfo 9 7 6 = ((7 : ℕ) : ℝ) -
        ∑ d ∈ Finset.range (2 ^ 7),
          negMulLogReal (fejer (2 ^ 7) ((d : ℝ) - ((15 : ℕ) : ℝ) / ((40 : ℕ) : ℝ))) := by
      simp [pairInfo, kernelEnt, shiftVal, shiftNum, shiftDen]
    rw [heq]
    exact hsub
  have hnormSound :
      (((Fiv.ofNat 7).sub (kernelEntropyWs (fejerWeights 7 15 40))).divNat 7).contains
        (pairNormInfo 9 7 6) := by
    change _ ≤ _ ∧ _ ≤ _
    exact Fiv.divNat_sound hinfoSound (by decide : 0 < 7)
  have hcondSound :
      (kernelEntropyWs (fejerWeights 7 15 40)).contains (pairCondEnt 9 7 6) := by
    simpa [pairCondEnt, kernelEnt, shiftVal, shiftNum, shiftDen] using hent
  have hpaSound :
      (rectAcceptWs 9 7 (fejerWeights 7 15 40)).contains (pairAcceptProb 9 7 6) := by
    have ha := rectAcceptWs_sound (wide := 9) (narrow := 7) (num := 15) (den := 40)
      (by decide) (by decide) (by decide) hvalid'
    rw [← rectangleMass_eq_sum_rectCoeff 9 7 _ (by decide) (by decide)] at ha
    simpa [pairAcceptProb, shiftVal, shiftNum, shiftDen] using ha
  have hmpSound :
      (minPointMassWs 9 (fejerWeights 7 15 40)).contains (pairMinProb 9 7 6) := by
    have hm := minPointMassWs_sound (wide := 9) (narrow := 7) (num := 15) (den := 40)
      (by decide) (by decide) (by decide) hvalid'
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
  rcases h with ⟨⟨⟨⟨⟨⟨hval, _⟩, _⟩, _⟩, _⟩, _⟩, hi76⟩
  have hent76 := kernelEntropyWs_sound (n := 7) (num := 15) (den := 40)
    (by decide) (by decide) (by decide) hval
  have hi76S := Fiv.sub_sound (Fiv.ofNat_sound 7) hent76
  have hi76eq : pairInfo 9 7 6 = ((7 : ℕ) : ℝ) -
      ∑ d ∈ Finset.range (2 ^ 7),
        negMulLogReal (fejer (2 ^ 7) ((d : ℝ) - ((15 : ℕ) : ℝ) / ((40 : ℕ) : ℝ))) := by
    simp [pairInfo, kernelEnt, shiftVal, shiftNum, shiftDen]
  have hw := win_cast hi76S (by decide) hi76 (by push_cast; rfl) (by push_cast; rfl)
  rwa [← hi76eq] at hw

end

end BotgeLean
