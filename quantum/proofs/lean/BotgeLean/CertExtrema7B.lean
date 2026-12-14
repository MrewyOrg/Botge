/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel
public import Mathlib.Tactic.IntervalCases

/-!
# Kernel and triple certificates for narrow width `7`, levels `4..6`

Certifies `NarrowLevelSpec 7 L` for `L ∈ {4, 5, 6}` via `decide +kernel`.
-/

namespace BotgeLean

@[expose] public section

private theorem cert_ws_7_4 :
    fejerWeightsRevCheck (2 ^ 7) (shiftNum 4) shiftDen (shiftNumSq 4) (2 ^ 7)
      (kernelWs 7 4) = true := by decide +kernel
private theorem cert_ws_7_5 :
    fejerWeightsRevCheck (2 ^ 7) (shiftNum 5) shiftDen (shiftNumSq 5) (2 ^ 7)
      (kernelWs 7 5) = true := by decide +kernel
private theorem cert_ws_7_6 :
    fejerWeightsRevCheck (2 ^ 7) (shiftNum 6) shiftDen (shiftNumSq 6) (2 ^ 7)
      (kernelWs 7 6) = true := by decide +kernel

private theorem cert_ent_7_4 :
    (kernelEntW 7 4).encloses (kernelEntropyWs (kernelWs 7 4)) = true := by decide +kernel
private theorem cert_ent_7_5 :
    (kernelEntW 7 5).encloses (kernelEntropyWs (kernelWs 7 5)) = true := by decide +kernel
private theorem cert_ent_7_6 :
    (kernelEntW 7 6).encloses (kernelEntropyWs (kernelWs 7 6)) = true := by decide +kernel

private theorem cert_spec_7_4 :
    pairKernelCheckWs 7 4 (kernelWs 7 4) (kernelEntW 7 4) = true := by decide +kernel
private theorem cert_spec_7_5 :
    pairKernelCheckWs 7 5 (kernelWs 7 5) (kernelEntW 7 5) = true := by decide +kernel
private theorem cert_spec_7_6 :
    pairKernelCheckWs 7 6 (kernelWs 7 6) (kernelEntW 7 6) = true := by decide +kernel

/-- Verified witness certification at narrow width `7` across levels `4 ≤ L ≤ 6`. -/
theorem kernelCertified_7_hi {L : ℕ} (hL4 : 4 ≤ L) (hL6 : L ≤ 6) : KernelCertified 7 L := by
  have hws :
      fejerWeightsRevCheck (2 ^ 7) (shiftNum L) shiftDen (shiftNumSq L) (2 ^ 7)
        (kernelWs 7 L) = true := by
    interval_cases L
    · exact cert_ws_7_4
    · exact cert_ws_7_5
    · exact cert_ws_7_6
  have hent : (kernelEntW 7 L).encloses (kernelEntropyWs (kernelWs 7 L)) = true := by
    interval_cases L
    · exact cert_ent_7_4
    · exact cert_ent_7_5
    · exact cert_ent_7_6
  exact kernelCertified_of_checks (by omega) hL6 hws hent

/-- Verified specification at narrow width `7` across levels `4 ≤ L ≤ 6`. -/
theorem narrowLevelSpec_7_hi {L : ℕ} (hL4 : 4 ≤ L) (hL6 : L ≤ 6) : NarrowLevelSpec 7 L := by
  have hok : pairKernelCheckWs 7 L (kernelWs 7 L) (kernelEntW 7 L) = true := by
    interval_cases L
    · exact cert_spec_7_4
    · exact cert_spec_7_5
    · exact cert_spec_7_6
  exact pairKernelCheckWs_sound (by decide) (by decide) hL6
    (kernelCertified_7_hi hL4 hL6) hok

end

end BotgeLean
