/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel
public import Mathlib.Tactic.IntervalCases

/-!
# Kernel and triple certificates for narrow width `6`

Certifies `NarrowLevelSpec 6 L` for every `1 ≤ L ≤ 6` via `decide +kernel`.
-/

namespace BotgeLean

@[expose] public section

private theorem cert_ws_6_1 :
    fejerWeightsRevCheck (2 ^ 6) (shiftNum 1) shiftDen (shiftNumSq 1) (2 ^ 6)
      (kernelWs 6 1) = true := by decide +kernel
private theorem cert_ws_6_2 :
    fejerWeightsRevCheck (2 ^ 6) (shiftNum 2) shiftDen (shiftNumSq 2) (2 ^ 6)
      (kernelWs 6 2) = true := by decide +kernel
private theorem cert_ws_6_3 :
    fejerWeightsRevCheck (2 ^ 6) (shiftNum 3) shiftDen (shiftNumSq 3) (2 ^ 6)
      (kernelWs 6 3) = true := by decide +kernel
private theorem cert_ws_6_4 :
    fejerWeightsRevCheck (2 ^ 6) (shiftNum 4) shiftDen (shiftNumSq 4) (2 ^ 6)
      (kernelWs 6 4) = true := by decide +kernel
private theorem cert_ws_6_5 :
    fejerWeightsRevCheck (2 ^ 6) (shiftNum 5) shiftDen (shiftNumSq 5) (2 ^ 6)
      (kernelWs 6 5) = true := by decide +kernel
private theorem cert_ws_6_6 :
    fejerWeightsRevCheck (2 ^ 6) (shiftNum 6) shiftDen (shiftNumSq 6) (2 ^ 6)
      (kernelWs 6 6) = true := by decide +kernel

private theorem cert_ent_6_1 :
    (kernelEntW 6 1).encloses (kernelEntropyWs (kernelWs 6 1)) = true := by decide +kernel
private theorem cert_ent_6_2 :
    (kernelEntW 6 2).encloses (kernelEntropyWs (kernelWs 6 2)) = true := by decide +kernel
private theorem cert_ent_6_3 :
    (kernelEntW 6 3).encloses (kernelEntropyWs (kernelWs 6 3)) = true := by decide +kernel
private theorem cert_ent_6_4 :
    (kernelEntW 6 4).encloses (kernelEntropyWs (kernelWs 6 4)) = true := by decide +kernel
private theorem cert_ent_6_5 :
    (kernelEntW 6 5).encloses (kernelEntropyWs (kernelWs 6 5)) = true := by decide +kernel
private theorem cert_ent_6_6 :
    (kernelEntW 6 6).encloses (kernelEntropyWs (kernelWs 6 6)) = true := by decide +kernel

private theorem cert_spec_6_1 :
    pairKernelCheckWs 6 1 (kernelWs 6 1) (kernelEntW 6 1) = true := by decide +kernel
private theorem cert_spec_6_2 :
    pairKernelCheckWs 6 2 (kernelWs 6 2) (kernelEntW 6 2) = true := by decide +kernel
private theorem cert_spec_6_3 :
    pairKernelCheckWs 6 3 (kernelWs 6 3) (kernelEntW 6 3) = true := by decide +kernel
private theorem cert_spec_6_4 :
    pairKernelCheckWs 6 4 (kernelWs 6 4) (kernelEntW 6 4) = true := by decide +kernel
private theorem cert_spec_6_5 :
    pairKernelCheckWs 6 5 (kernelWs 6 5) (kernelEntW 6 5) = true := by decide +kernel
private theorem cert_spec_6_6 :
    pairKernelCheckWs 6 6 (kernelWs 6 6) (kernelEntW 6 6) = true := by decide +kernel

/-- Verified witness certification at narrow width `6` across all levels `1 ≤ L ≤ 6`. -/
theorem kernelCertified_6 {L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6) : KernelCertified 6 L := by
  have hws :
      fejerWeightsRevCheck (2 ^ 6) (shiftNum L) shiftDen (shiftNumSq L) (2 ^ 6)
        (kernelWs 6 L) = true := by
    interval_cases L
    · exact cert_ws_6_1
    · exact cert_ws_6_2
    · exact cert_ws_6_3
    · exact cert_ws_6_4
    · exact cert_ws_6_5
    · exact cert_ws_6_6
  have hent : (kernelEntW 6 L).encloses (kernelEntropyWs (kernelWs 6 L)) = true := by
    interval_cases L
    · exact cert_ent_6_1
    · exact cert_ent_6_2
    · exact cert_ent_6_3
    · exact cert_ent_6_4
    · exact cert_ent_6_5
    · exact cert_ent_6_6
  exact kernelCertified_of_checks hL1 hL6 hws hent

/-- Verified specification at narrow width `6` across all levels `1 ≤ L ≤ 6`. -/
theorem narrowLevelSpec_6 {L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6) : NarrowLevelSpec 6 L := by
  have hok : pairKernelCheckWs 6 L (kernelWs 6 L) (kernelEntW 6 L) = true := by
    interval_cases L
    · exact cert_spec_6_1
    · exact cert_spec_6_2
    · exact cert_spec_6_3
    · exact cert_spec_6_4
    · exact cert_spec_6_5
    · exact cert_spec_6_6
  exact pairKernelCheckWs_sound (by decide) (by decide) hL6 (kernelCertified_6 hL1 hL6) hok

end

end BotgeLean
