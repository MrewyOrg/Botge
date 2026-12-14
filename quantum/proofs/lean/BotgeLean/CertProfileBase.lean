/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertExtrema6
public import BotgeLean.CertExtremaLo

/-!
# Shared profile helpers and small-width / floor / tail certificates (`tab:evaluated`)

Exports `ProfileRowSpec`, `checkProfileRowWs`, `checkProfileRowWs_sound`, the small/medium profile
rows (`(1,1,3)`, `(2,2,3)`, `(5,4,3)`, `(10,2,6)`, `(10,6,3)`), shift `0.38` width-2 design
comparison, analytic floor enclosure `> 0.307495` and `1/floor < 3.2521`, expected draws `1/p_A`
at `(10,2,6)`, and the 256-attempt tail bound `(1 - p_A)^256`.
-/

namespace BotgeLean

@[expose] public section

/-- Window bundle for one profile row `(nb, no, L)`. -/
def ProfileRowSpec (nb no L : ℕ)
    (iLo iHi inLo inHi hLo hHi paLo paHi mpLo mpHi : ℝ) : Prop :=
  (iLo < pairInfo nb no L ∧ pairInfo nb no L < iHi) ∧
    (inLo < pairNormInfo nb no L ∧ pairNormInfo nb no L < inHi) ∧
    (hLo < pairCondEnt nb no L ∧ pairCondEnt nb no L < hHi) ∧
    (paLo < pairAcceptProb nb no L ∧ pairAcceptProb nb no L < paHi) ∧
    (mpLo < pairMinProb nb no L ∧ pairMinProb nb no L < mpHi)

/-- Boolean fixed-point window checker for a `tab:evaluated` profile row using precomputed
`(ws, ent)`. -/
def checkProfileRowWs (nb no : ℕ) (ws : List Fiv) (ent : Fiv)
    (iLo iHi inLo inHi hLo hHi paLo paHi mpLo mpHi : ℤ) : Bool :=
  let wide := max nb no
  let narrow := min nb no
  let infoIv := (Fiv.ofNat narrow).sub ent
  let normIv := infoIv.divNat narrow
  let condIv := (Fiv.ofNat (no - narrow)).add ent
  let accIv := rectAcceptWs wide narrow ws
  let mpIv := minPointMassWs wide ws
  infoIv.inStrictWindow iLo iHi 100000 &&
    normIv.inStrictWindow inLo inHi 100000 &&
    condIv.inStrictWindow hLo hHi 100000 &&
    accIv.inStrictWindow paLo paHi 100000 &&
    mpIv.inStrictWindow mpLo mpHi 1000000000000

/-- Soundness bridge from `checkProfileRowWs` and `KernelCertified` to `ProfileRowSpec`. -/
theorem checkProfileRowWs_sound {nb no L : ℕ} (hadm : Admissible nb no L)
    (hcert : KernelCertified (min nb no) L)
    {iLo iHi inLo inHi hLo hHi paLo paHi mpLo mpHi : ℤ}
    {iLoR iHiR inLoR inHiR hLoR hHiR paLoR paHiR mpLoR mpHiR : ℝ}
    (hok :
      checkProfileRowWs nb no (kernelWs (min nb no) L) (kernelEntW (min nb no) L)
        iLo iHi inLo inHi hLo hHi paLo paHi mpLo mpHi = true)
    (hi1 : ((iLo : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = iLoR)
    (hi2 : ((iHi : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = iHiR)
    (hin1 : ((inLo : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = inLoR)
    (hin2 : ((inHi : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = inHiR)
    (hh1 : ((hLo : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = hLoR)
    (hh2 : ((hHi : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = hHiR)
    (hpa1 : ((paLo : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = paLoR)
    (hpa2 : ((paHi : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = paHiR)
    (hmp1 : ((mpLo : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) = mpLoR)
    (hmp2 : ((mpHi : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) = mpHiR) :
    ProfileRowSpec nb no L iLoR iHiR inLoR inHiR hLoR hHiR paLoR paHiR mpLoR mpHiR := by
  let wide := max nb no
  let narrow := min nb no
  unfold Admissible at hadm
  have hn1 : 1 ≤ narrow := by omega
  have hge : narrow ≤ wide := by omega
  simp only [checkProfileRowWs, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hiOk, hinOk⟩, hhOk⟩, hpaOk⟩, hmpOk⟩
  have hws :
      ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - (shiftNum L : ℝ) / shiftDen))
        (2 ^ narrow) (kernelWs narrow L) := by
    simpa [narrow, shiftVal] using hcert.1
  have hent : (kernelEntW narrow L).contains (kernelEnt narrow L) := hcert.2
  have hinfoSound : ((Fiv.ofNat narrow).sub (kernelEntW narrow L)).contains (pairInfo nb no L) := by
    change _ ≤ _ ∧ _ ≤ _
    exact Fiv.sub_sound (Fiv.ofNat_sound narrow) hent
  have hnormSound :
      (((Fiv.ofNat narrow).sub (kernelEntW narrow L)).divNat narrow).contains
        (pairNormInfo nb no L) := by
    change _ ≤ _ ∧ _ ≤ _
    exact Fiv.divNat_sound hinfoSound hn1
  have hcondSound :
      ((Fiv.ofNat (no - narrow)).add (kernelEntW narrow L)).contains (pairCondEnt nb no L) := by
    change _ ≤ _ ∧ _ ≤ _
    exact Fiv.add_sound (Fiv.ofNat_sound (no - narrow)) hent
  have hpaSound :
      (rectAcceptWs wide narrow (kernelWs narrow L)).contains (pairAcceptProb nb no L) := by
    have h := rectAcceptWs_sound_of_contains (wide := wide) hws
    rw [← rectangleMass_eq_sum_rectCoeff wide narrow _ hge hn1] at h
    simpa [pairAcceptProb, wide, narrow, shiftVal] using h
  have hmpSound :
      (minPointMassWs wide (kernelWs narrow L)).contains (pairMinProb nb no L) := by
    have h := minPointMassWs_sound_of_contains (wide := wide) hws
    simpa [pairMinProb, kernelMinWeight, wide, narrow, shiftVal] using h
  refine ⟨win_cast hinfoSound (by decide) hiOk hi1 hi2,
    win_cast hnormSound (by decide) hinOk hin1 hin2,
    win_cast hcondSound (by decide) hhOk hh1 hh2,
    win_cast hpaSound (by decide) hpaOk hpa1 hpa2,
    win_cast hmpSound (by decide) hmpOk hmp1 hmp2⟩

private theorem cert_prof_113 :
    checkProfileRowWs 1 1 (kernelWs 1 3) (kernelEntW 1 3) 26595 26605 26595 26605 73395 73405
      99999 100001 103050000000 103150000000 = true := by decide +kernel

private theorem cert_prof_223 :
    checkProfileRowWs 2 2 (kernelWs 2 3) (kernelEntW 2 3) 84935 84945 42465 42475 115055 115065
      68765 68775 10815000000 10825000000 = true := by decide +kernel

private theorem cert_prof_543 :
    checkProfileRowWs 5 4 (kernelWs 4 3) (kernelEntW 4 3) 251295 251305 62815 62825 148695 148705
      50755 50765 80165000 80175000 = true := by decide +kernel

private theorem cert_prof_1026 :
    checkProfileRowWs 10 2 (kernelWs 2 6) (kernelEntW 2 6) 58415 58425 29205 29215 141575 141585
      46895 46905 56885000 56895000 = true := by decide +kernel

private theorem cert_prof_1063 :
    checkProfileRowWs 10 6 (kernelWs 6 3) (kernelEntW 6 3) 442555 442565 73755 73765 157435
      157445 49335 49345 156050 156150 = true := by decide +kernel

/-- Profile row `(1, 1, 3)` in `tab:evaluated` (`p_A = 1` exact). -/
theorem profile_1_1_3 :
    ProfileRowSpec 1 1 3
      (26595 / 100000) (26605 / 100000)
      (26595 / 100000) (26605 / 100000)
      (73395 / 100000) (73405 / 100000)
      (99999 / 100000) (100001 / 100000)
      (10305 / 100000) (10315 / 100000) := by
  exact checkProfileRowWs_sound (nb := 1) (no := 1) (L := 3) (by unfold Admissible; decide)
    (kernelCertified_lo (n := 1) (L := 3) (by decide) (by decide) (by decide) (by decide))
    cert_prof_113
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by norm_num) (by norm_num)

/-- Profile row `(2, 2, 3)` in `tab:evaluated`. -/
theorem profile_2_2_3 :
    ProfileRowSpec 2 2 3
      (84935 / 100000) (84945 / 100000)
      (42465 / 100000) (42475 / 100000)
      (115055 / 100000) (115065 / 100000)
      (68765 / 100000) (68775 / 100000)
      (10815 / 1000000) (10825 / 1000000) := by
  exact checkProfileRowWs_sound (nb := 2) (no := 2) (L := 3) (by unfold Admissible; decide)
    (kernelCertified_lo (n := 2) (L := 3) (by decide) (by decide) (by decide) (by decide))
    cert_prof_223
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by norm_num) (by norm_num)

/-- Profile row `(5, 4, 3)` in `tab:evaluated`. -/
theorem profile_5_4_3 :
    ProfileRowSpec 5 4 3
      (251295 / 100000) (251305 / 100000)
      (62815 / 100000) (62825 / 100000)
      (148695 / 100000) (148705 / 100000)
      (50755 / 100000) (50765 / 100000)
      (80165 / 1000000000) (80175 / 1000000000) := by
  exact checkProfileRowWs_sound (nb := 5) (no := 4) (L := 3) (by unfold Admissible; decide)
    (kernelCertified_lo (n := 4) (L := 3) (by decide) (by decide) (by decide) (by decide))
    cert_prof_543
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by norm_num) (by norm_num)

/-- Profile row `(10, 2, 6)` in `tab:evaluated`. -/
theorem profile_10_2_6 :
    ProfileRowSpec 10 2 6
      (58415 / 100000) (58425 / 100000)
      (29205 / 100000) (29215 / 100000)
      (141575 / 100000) (141585 / 100000)
      (46895 / 100000) (46905 / 100000)
      (56885 / 1000000000) (56895 / 1000000000) := by
  exact checkProfileRowWs_sound (nb := 10) (no := 2) (L := 6) (by unfold Admissible; decide)
    (kernelCertified_lo (n := 2) (L := 6) (by decide) (by decide) (by decide) (by decide))
    cert_prof_1026
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by norm_num) (by norm_num)

/-- Profile row `(10, 6, 3)` in `tab:evaluated`. -/
theorem profile_10_6_3 :
    ProfileRowSpec 10 6 3
      (442555 / 100000) (442565 / 100000)
      (73755 / 100000) (73765 / 100000)
      (157435 / 100000) (157445 / 100000)
      (49335 / 100000) (49345 / 100000)
      (15605 / 100000000000) (15615 / 100000000000) := by
  exact checkProfileRowWs_sound (nb := 10) (no := 6) (L := 3) (by unfold Admissible; decide)
    (kernelCertified_6 (L := 3) (by decide) (by decide)) cert_prof_1063
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by norm_num) (by norm_num)

/-- Exact acceptance probability `1` at `(1, 1, 3)` (`mmin 1 = 2`). -/
theorem profile_1_1_3_accept_eq_one : pairAcceptProb 1 1 3 = 1 := by
  have hs : ∀ k : ℤ, shiftVal 3 ≠ k := by
    intro k hk
    have hk' : (shiftVal 3 : ℝ) = (k : ℝ) := hk
    have hlt0 : (0 : ℝ) < shiftVal 3 := by unfold shiftVal shiftNum shiftDen; norm_num
    have hlt1 : shiftVal 3 < 1 := by unfold shiftVal shiftNum shiftDen; norm_num
    have hkR0 : (0 : ℝ) < (k : ℝ) := hk'.symm ▸ hlt0
    have hkR1 : (k : ℝ) < 1 := hk'.symm ▸ hlt1
    have h0 : 0 < k := Int.cast_pos.mp hkR0
    have h1 : k < 1 := by exact_mod_cast hkR1
    omega
  change rectangleMass 1 1 (shiftVal 3) / ((2 ^ 1 : ℕ) : ℝ) = 1
  have hm : mmin 1 = 2 ^ 1 := by decide
  rw [← generalRectMass_mmin 1 1 (shiftVal 3), hm]
  exact generalRectMass_full_eq_one le_rfl hs

private def checkCompFast : Bool :=
  let ws38 := fejerWeights 2 19 50
  let ent38 := kernelEntropyWs ws38
  let norm38 := ((Fiv.ofNat 2).sub ent38).divNat 2
  let piAng := piIv.mul (Fiv.ofRat 3 8)
  let sinc38 := (sinPiIv 3 8).div piAng
  let fl := sinc38.sq.divNat 2
  let invFl := (Fiv.ofNat 1).div fl
  let ws1026 := fejerWeights 2 3 8
  let acc := rectAcceptWs 10 2 ws1026
  let invAcc := (Fiv.ofNat 1).div acc
  allPos ws38 &&
    norm38.inStrictWindow 2845 2855 10000 &&
    0 < piAng.lo &&
    0 < fl.lo &&
    fl.gtRat 307495 1000000 &&
    invFl.ltRat 32521 10000 &&
    allPos ws1026 &&
    0 < acc.lo &&
    invAcc.inStrictWindow 21320545 21320555 10000000

private theorem cert_compFast : checkCompFast = true := by decide +kernel

/-- Normalized mutual information `I / n` at design-probe shift `0.38 = 19/50` (width `2`). -/
noncomputable def normInfoShift038W2 : ℝ :=
  ((2 : ℝ) - ∑ d ∈ Finset.range (2 ^ 2),
    negMulLogReal (fejer (2 ^ 2) ((d : ℝ) - 19 / 50))) / 2

theorem eval_shift_038 :
    (2845 / 10000 : ℝ) < normInfoShift038W2 ∧ normInfoShift038W2 < 2855 / 10000 ∧
      normInfoShift038W2 < 29 / 100 := by
  have h := cert_compFast
  simp only [checkCompFast, Bool.and_eq_true, decide_eq_true_eq] at h
  have hval := h.1.1.1.1.1.1.1.1
  have hnOk := h.1.1.1.1.1.1.1.2
  have hentS := kernelEntropyWs_sound (n := 2) (num := 19) (den := 50)
    (by decide) (by decide) (by decide) hval
  have hnS := Fiv.divNat_sound (Fiv.sub_sound (Fiv.ofNat_sound 2) hentS) (by decide : 0 < 2)
  have hw := win_cast hnS (by decide) hnOk (by push_cast; rfl) (by push_cast; rfl)
  have heq : normInfoShift038W2 =
      ((2 : ℝ) - ∑ d ∈ Finset.range (2 ^ 2),
        negMulLogReal (fejer (2 ^ 2) ((d : ℝ) - ((19 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)))) /
      ((2 : ℕ) : ℝ) := by
    unfold normInfoShift038W2
    norm_num
  rw [heq]
  exact ⟨hw.1, hw.2, lt_trans hw.2 (by norm_num)⟩

/-- Numeric analytic-floor enclosure `(1/2) sinc^2(3π/8) > 0.307495` and `1/floor < 3.2521`. -/
theorem eval_floor_sinc_num :
    (307495 / 1000000 : ℝ) < (1 / 2) * (Real.sin (3 * Real.pi / 8) / (3 * Real.pi / 8)) ^ 2 ∧
      1 / ((1 / 2) * (Real.sin (3 * Real.pi / 8) / (3 * Real.pi / 8)) ^ 2) < 32521 / 10000 := by
  have h := cert_compFast
  simp only [checkCompFast, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_, hpiPos⟩, hflPos⟩, hflGt⟩, hinvLt⟩, _⟩, _⟩, _⟩
  have hpiAng : (piIv.mul (Fiv.ofRat 3 8)).contains (Real.pi * ((3 : ℝ) / 8)) :=
    Fiv.mul_sound piIv_sound (Fiv.ofRat_sound 3 (by decide))
  have hsincS : ((sinPiIv 3 8).div (piIv.mul (Fiv.ofRat 3 8))).contains
      (Real.sin (Real.pi * ((3 : ℝ) / 8)) / (Real.pi * ((3 : ℝ) / 8))) :=
    Fiv.div_sound (sinPiIv_sound 3 (by decide)) hpiAng hpiPos
  have hflS : ((((sinPiIv 3 8).div (piIv.mul (Fiv.ofRat 3 8))).sq).divNat 2).contains
      ((1 / 2 : ℝ) * (Real.sin (3 * Real.pi / 8) / (3 * Real.pi / 8)) ^ 2) := by
    have h1 := Fiv.divNat_sound (Fiv.sq_sound hsincS) (by decide : 0 < 2)
    have heq : (Real.sin (Real.pi * ((3 : ℝ) / 8)) / (Real.pi * ((3 : ℝ) / 8))) ^ 2 /
          ((2 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * (Real.sin (3 * Real.pi / 8) / (3 * Real.pi / 8)) ^ 2 := by
      have harg : Real.pi * ((3 : ℝ) / 8) = 3 * Real.pi / 8 := by ring
      rw [harg]
      ring
    rwa [heq] at h1
  have hinvS := Fiv.div_sound (Fiv.ofNat_sound 1) hflS hflPos
  refine ⟨gt_cast hflS (by decide) hflGt (by push_cast; rfl), ?_⟩
  simpa using lt_cast hinvS (by decide) hinvLt (by push_cast; rfl)

/-- Expected accepted draws `1 / p_A(10, 2, 6) ≈ 2.132055`. -/
theorem eval_expected_tau_10_2_6 :
    (21320545 / 10000000 : ℝ) < 1 / pairAcceptProb 10 2 6 ∧
      1 / pairAcceptProb 10 2 6 < 21320555 / 10000000 := by
  have h := cert_compFast
  simp only [checkCompFast, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨_, hval⟩, haccPos⟩, hinvOk⟩
  have haccS : (rectAcceptWs 10 2 (fejerWeights 2 3 8)).contains (pairAcceptProb 10 2 6) := by
    have hs := rectAcceptWs_sound (wide := 10) (narrow := 2) (num := 3) (den := 8)
      (by decide) (by decide) (by decide) hval
    rw [← rectangleMass_eq_sum_rectCoeff 10 2 _ (by decide) (by decide)] at hs
    have hsh : ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = shiftVal 6 := by
      unfold shiftVal shiftNum shiftDen
      norm_num
    rw [hsh] at hs
    exact hs
  have hinvS := Fiv.div_sound (Fiv.ofNat_sound 1) haccS haccPos
  simpa using win_cast hinvS (by decide) hinvOk (by push_cast; rfl) (by push_cast; rfl)

private theorem tail_256_nat :
    41465 * 10 ^ 2560 < 5309690076 ^ 256 * 10 ^ 75 ∧
      5309690079 ^ 256 * 10 ^ 75 < 41475 * 10 ^ 2560 := by
  decide +kernel

/-- Tail probability `(1 - p_A(10, 2, 6))^256 ≈ 4.147 × 10^-71`. -/
theorem eval_tail_10_2_6_256 :
    (41465 : ℝ) / 10 ^ 75 < (1 - pairAcceptProb 10 2 6) ^ 256 ∧
      (1 - pairAcceptProb 10 2 6) ^ 256 < (41475 : ℝ) / 10 ^ 75 := by
  have hrect : rectangleMass 10 2 (3 / 8) / 1024 = pairAcceptProb 10 2 6 := by
    simp [pairAcceptProb, shiftVal, shiftNum, shiftDen]
    norm_num
  have hacc := accept_10_2_6_rectangle
  rw [hrect] at hacc
  have hlo : (5309690076 / 10000000000 : ℝ) ≤ 1 - pairAcceptProb 10 2 6 := by linarith [hacc.2]
  have hhi : 1 - pairAcceptProb 10 2 6 ≤ (5309690079 / 10000000000 : ℝ) := by linarith [hacc.1]
  have hpowLo : (5309690076 / 10000000000 : ℝ) ^ 256 ≤ (1 - pairAcceptProb 10 2 6) ^ 256 :=
    pow_le_pow_left₀ (by norm_num) hlo 256
  have hpowHi : (1 - pairAcceptProb 10 2 6) ^ 256 ≤ (5309690079 / 10000000000 : ℝ) ^ 256 :=
    pow_le_pow_left₀ (le_trans (by norm_num) hlo) hhi 256
  have hnat := tail_256_nat
  have hR1 : ((41465 : ℝ) * 10 ^ 2560) < (5309690076 : ℝ) ^ 256 * 10 ^ 75 := by
    exact_mod_cast hnat.1
  have hR2 : (5309690079 : ℝ) ^ 256 * 10 ^ 75 < (41475 : ℝ) * 10 ^ 2560 := by
    exact_mod_cast hnat.2
  have htenPow : (10000000000 : ℝ) ^ 256 = (10 : ℝ) ^ 2560 := by
    rw [show (10000000000 : ℝ) = (10 : ℝ) ^ 10 by norm_num, ← pow_mul]
  have hq1 : (41465 : ℝ) / 10 ^ 75 < (5309690076 / 10000000000 : ℝ) ^ 256 := by
    rw [div_pow, htenPow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact hR1
  have hq2 : (5309690079 / 10000000000 : ℝ) ^ 256 < (41475 : ℝ) / 10 ^ 75 := by
    rw [div_pow, htenPow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact hR2
  exact ⟨lt_of_lt_of_le hq1 hpowLo, lt_of_le_of_lt hpowHi hq2⟩

end

end BotgeLean
