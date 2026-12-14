/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel
public import Mathlib.Tactic.IntervalCases

/-!
# Kernel and triple certificates for narrow width `7`, levels `1..3`

Certifies `NarrowLevelSpec 7 L` for `L ∈ {1, 2, 3}` via `decide +kernel`.
-/

namespace BotgeLean

@[expose] public section

private theorem cert_ws_7_1 :
    fejerWeightsRevCheck (2 ^ 7) (shiftNum 1) shiftDen (shiftNumSq 1) (2 ^ 7)
      (kernelWs 7 1) = true := by decide +kernel
private theorem cert_ws_7_2 :
    fejerWeightsRevCheck (2 ^ 7) (shiftNum 2) shiftDen (shiftNumSq 2) (2 ^ 7)
      (kernelWs 7 2) = true := by decide +kernel
private theorem cert_ws_7_3 :
    fejerWeightsRevCheck (2 ^ 7) (shiftNum 3) shiftDen (shiftNumSq 3) (2 ^ 7)
      (kernelWs 7 3) = true := by decide +kernel

private theorem cert_ent_7_1 :
    (kernelEntW 7 1).encloses (kernelEntropyWs (kernelWs 7 1)) = true := by decide +kernel
private theorem cert_ent_7_2 :
    (kernelEntW 7 2).encloses (kernelEntropyWs (kernelWs 7 2)) = true := by decide +kernel
private theorem cert_ent_7_3 :
    (kernelEntW 7 3).encloses (kernelEntropyWs (kernelWs 7 3)) = true := by decide +kernel

private theorem cert_spec_7_1 :
    pairKernelCheckWs 7 1 (kernelWs 7 1) (kernelEntW 7 1) = true := by decide +kernel
private theorem cert_spec_7_2 :
    pairKernelCheckWs 7 2 (kernelWs 7 2) (kernelEntW 7 2) = true := by decide +kernel
private theorem cert_spec_7_3 :
    pairKernelCheckWs 7 3 (kernelWs 7 3) (kernelEntW 7 3) = true := by decide +kernel

/-- Verified witness certification at narrow width `7` across levels `1 ≤ L ≤ 3`. -/
theorem kernelCertified_7_lo {L : ℕ} (hL1 : 1 ≤ L) (hL3 : L ≤ 3) : KernelCertified 7 L := by
  have hws :
      fejerWeightsRevCheck (2 ^ 7) (shiftNum L) shiftDen (shiftNumSq L) (2 ^ 7)
        (kernelWs 7 L) = true := by
    interval_cases L
    · exact cert_ws_7_1
    · exact cert_ws_7_2
    · exact cert_ws_7_3
  have hent : (kernelEntW 7 L).encloses (kernelEntropyWs (kernelWs 7 L)) = true := by
    interval_cases L
    · exact cert_ent_7_1
    · exact cert_ent_7_2
    · exact cert_ent_7_3
  exact kernelCertified_of_checks hL1 (by omega) hws hent

/-- Verified specification at narrow width `7` across levels `1 ≤ L ≤ 3`. -/
theorem narrowLevelSpec_7_lo {L : ℕ} (hL1 : 1 ≤ L) (hL3 : L ≤ 3) : NarrowLevelSpec 7 L := by
  have hok : pairKernelCheckWs 7 L (kernelWs 7 L) (kernelEntW 7 L) = true := by
    interval_cases L
    · exact cert_spec_7_1
    · exact cert_spec_7_2
    · exact cert_spec_7_3
  exact pairKernelCheckWs_sound (by decide) (by decide) (by omega)
    (kernelCertified_7_lo hL1 hL3) hok

end

end BotgeLean
