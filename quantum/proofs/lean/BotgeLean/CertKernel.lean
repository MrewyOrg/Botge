/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Budget
public import BotgeLean.CertData
public import BotgeLean.Quadrant

/-!
# Shared extrema and profile certification checkers

Provides real-valued target quantities (`kernelEnt`, `quadProb`, `pairAcceptProb`,
`pairInfo`, `pairNormInfo`, `pairCondEnt`, `pairMinProb`) defined directly from the mathematical
model, together with the witness-backed interval checker `pairKernelCheckWs` and its soundness
proof connecting every accepted boolean check to the corresponding real inequalities.
-/

namespace BotgeLean

@[expose] public section

/-- Canonical shift value `s_L = (L + 9) / 40` for schedule level `L`. -/
noncomputable def shiftVal (L : ℕ) : ℝ :=
  ((shiftNum L : ℕ) : ℝ) / (shiftDen : ℝ)

/-- Kernel entropy `H(q_{s_L})` at narrow width `n` and level `L`. -/
noncomputable def kernelEnt (n L : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (2 ^ n),
    negMulLogReal (fejer (2 ^ n) ((d : ℝ) - shiftVal L))

/-- Quadrant acceptance probability `P(Q)` at narrow width `n` and level `L`. -/
noncomputable def quadProb (n L : ℕ) : ℝ :=
  quadrantSum n (shiftVal L) / ((2 ^ n : ℕ) : ℝ)

/-- Minimum Fejér weight on `Fin (2^n)` at narrow width `n` and level `L`. -/
noncomputable def kernelMinWeight (n L : ℕ) : ℝ :=
  minPrefix (fun d => fejer (2 ^ n) ((d : ℝ) - shiftVal L)) (2 ^ n)

/-- Smallest retained rectangle acceptance `p_A` at `(nb, no, L)`. -/
noncomputable def pairAcceptProb (nb no L : ℕ) : ℝ :=
  rectangleMass (max nb no) (min nb no) (shiftVal L) / ((2 ^ max nb no : ℕ) : ℝ)

/-- Minimum outcome point mass `min P` at `(nb, no, L)`. -/
noncomputable def pairMinProb (nb no L : ℕ) : ℝ :=
  kernelMinWeight (min nb no) L / ((2 ^ max nb no : ℕ) : ℝ)

/-- Mutual information `I(B;O) = n_min - H(q_{s_L})` at `(nb, no, L)`. -/
noncomputable def pairInfo (nb no L : ℕ) : ℝ :=
  ((min nb no : ℕ) : ℝ) - kernelEnt (min nb no) L

/-- Normalized mutual information `I(B;O) / n_min` at `(nb, no, L)`. -/
noncomputable def pairNormInfo (nb no L : ℕ) : ℝ :=
  pairInfo nb no L / ((min nb no : ℕ) : ℝ)

/-- Conditional entropy `H(O | B)` at `(nb, no, L)`, accounting for slack when `nb < no`. -/
noncomputable def pairCondEnt (nb no L : ℕ) : ℝ :=
  ((no - min nb no : ℕ) : ℝ) + kernelEnt (min nb no) L

/-- Check acceptance, minimum point mass, and conditional entropy at `(wide, narrow, L)`. -/
def oneWideCheck (wide narrow L : ℕ) (ws : List Fiv) (ent : Fiv) : Bool :=
  let acc := rectAcceptWs wide narrow ws
  let accOk :=
    if wide = 10 ∧ narrow = 2 ∧ L = 6 then
      acc.inStrictWindow 4690305 4690315 10000000
    else
      acc.gtRat 4690315 10000000
  let mp := minPointMassWs wide ws
  let mpOk :=
    if wide = 9 ∧ narrow = 7 ∧ L = 1 then
      mp.inStrictWindow 59606885 59606895 1000000000000000
    else
      mp.gtRat 59606895 1000000000000000
  let condOk :=
    if wide ≤ 7 then
      let c := (Fiv.ofNat (wide - narrow)).add ent
      if wide = 7 ∧ narrow = 1 ∧ L = 6 then
        c.inStrictWindow 68916185 68916195 10000000
      else
        c.ltRat 68916185 10000000
    else
      true
  accOk && mpOk && condOk

/-- Check all `wide = narrow + j` (`j < k`) within `wide ≤ 10 ∧ wide + narrow ≤ 16`. -/
def wideChecksLoop (narrow L : ℕ) (ws : List Fiv) (ent : Fiv) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let wide := narrow + k
    let stepOk :=
      if wide ≤ 10 ∧ wide + narrow ≤ 16 then
        oneWideCheck wide narrow L ws ent
      else
        true
    stepOk && wideChecksLoop narrow L ws ent k

/-- Kernel check for precomputed `(ws, ent)` without recomputing `fejerWeights` or
`kernelEntropyWs`. -/
def pairKernelCheckWs (narrow L : ℕ) (ws : List Fiv) (ent : Fiv) : Bool :=
  let entOk :=
    if narrow = 1 ∧ L = 1 then
      ent.inStrictWindow 6008755 6008765 10000000
    else if narrow = 7 ∧ L = 6 then
      ent.inStrictWindow 19810155 19810165 10000000
    else
      ent.gtRat 6008765 10000000 && ent.ltRat 19810155 10000000
  let infoIv := (Fiv.ofNat narrow).sub ent
  let infoOk :=
    if narrow = 1 ∧ L = 6 then
      infoIv.inStrictWindow 1083805 1083815 10000000
    else
      infoIv.gtRat 1083815 10000000
  let normOk :=
    if narrow = 2 ∧ L = 6 then
      (infoIv.divNat 2).inStrictWindow 2920975 2920985 10000000
    else if 2 ≤ narrow then
      (infoIv.divNat narrow).gtRat 2920985 10000000
    else
      true
  let qa := quadAcceptWs narrow ws
  let qaOk :=
    if narrow = 1 ∧ L = 6 then
      qa.inStrictWindow 3456705 3456715 10000000
    else
      qa.gtRat 3456715 10000000
  let wOk := wideChecksLoop narrow L ws ent 11
  entOk && infoOk && normOk && qaOk && wOk

/-- Precomputed weights `kernelWs narrow L` and entropy `kernelEntW narrow L` validly enclose
the exact Fejér kernel and entropy at `(narrow, L)`. -/
def KernelCertified (narrow L : ℕ) : Prop :=
  ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - shiftVal L)) (2 ^ narrow)
      (kernelWs narrow L) ∧
    (kernelEntW narrow L).contains (kernelEnt narrow L)

/-- Narrow + wide-register checks for `(narrow, L)` bundled as a real-valued spec. -/
def NarrowLevelSpec (narrow L : ℕ) : Prop :=
  (if narrow = 1 ∧ L = 1 then
      (6008755 / 10000000 : ℝ) < kernelEnt narrow L ∧ kernelEnt narrow L < 6008765 / 10000000
    else if narrow = 7 ∧ L = 6 then
      (19810155 / 10000000 : ℝ) < kernelEnt narrow L ∧ kernelEnt narrow L < 19810165 / 10000000
    else
      (6008765 / 10000000 : ℝ) < kernelEnt narrow L ∧ kernelEnt narrow L < 19810155 / 10000000) ∧
  (if narrow = 1 ∧ L = 6 then
      (1083805 / 10000000 : ℝ) < (narrow : ℝ) - kernelEnt narrow L ∧
        (narrow : ℝ) - kernelEnt narrow L < 1083815 / 10000000
    else
      (1083815 / 10000000 : ℝ) < (narrow : ℝ) - kernelEnt narrow L) ∧
  (if narrow = 2 ∧ L = 6 then
      (2920975 / 10000000 : ℝ) < ((narrow : ℝ) - kernelEnt narrow L) / narrow ∧
        ((narrow : ℝ) - kernelEnt narrow L) / narrow < 2920985 / 10000000
    else if 2 ≤ narrow then
      (2920985 / 10000000 : ℝ) < ((narrow : ℝ) - kernelEnt narrow L) / narrow
    else True) ∧
  (if narrow = 1 ∧ L = 6 then
      (3456705 / 10000000 : ℝ) < quadProb narrow L ∧ quadProb narrow L < 3456715 / 10000000
    else
      (3456715 / 10000000 : ℝ) < quadProb narrow L) ∧
  (∀ wide : ℕ, narrow ≤ wide → wide ≤ 10 → wide + narrow ≤ 16 →
    (if wide = 10 ∧ narrow = 2 ∧ L = 6 then
        (4690305 / 10000000 : ℝ) <
            rectangleMass wide narrow (shiftVal L) / ((2 ^ wide : ℕ) : ℝ) ∧
          rectangleMass wide narrow (shiftVal L) / ((2 ^ wide : ℕ) : ℝ) <
            4690315 / 10000000
      else
        (4690315 / 10000000 : ℝ) <
          rectangleMass wide narrow (shiftVal L) / ((2 ^ wide : ℕ) : ℝ)) ∧
    (if wide = 9 ∧ narrow = 7 ∧ L = 1 then
        (59606885 / 1000000000000000 : ℝ) <
            kernelMinWeight narrow L / ((2 ^ wide : ℕ) : ℝ) ∧
          kernelMinWeight narrow L / ((2 ^ wide : ℕ) : ℝ) <
            59606895 / 1000000000000000
      else
        (59606895 / 1000000000000000 : ℝ) < kernelMinWeight narrow L / ((2 ^ wide : ℕ) : ℝ)) ∧
    (if wide ≤ 7 then
        if wide = 7 ∧ narrow = 1 ∧ L = 6 then
          (68916185 / 10000000 : ℝ) < ((wide - narrow : ℕ) : ℝ) + kernelEnt narrow L ∧
            ((wide - narrow : ℕ) : ℝ) + kernelEnt narrow L < 68916195 / 10000000
        else
          ((wide - narrow : ℕ) : ℝ) + kernelEnt narrow L < 68916185 / 10000000
      else True))

private theorem wideChecksLoop_sound {narrow L : ℕ} (ws : List Fiv) (ent : Fiv) :
    ∀ k : ℕ, wideChecksLoop narrow L ws ent k = true →
      ∀ wide : ℕ, narrow ≤ wide → wide < narrow + k → wide ≤ 10 → wide + narrow ≤ 16 →
        oneWideCheck wide narrow L ws ent = true
  | 0, _, _, _, hlt, _, _ => absurd hlt (by omega)
  | k + 1, hok, wide, hle, hlt, hw10, hsum => by
    simp only [wideChecksLoop, Bool.and_eq_true] at hok
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : wide < (narrow + k) + 1)) with
      hlt' | rfl
    · exact wideChecksLoop_sound ws ent k hok.2 wide hle hlt' hw10 hsum
    · simpa [hw10, hsum] using hok.1

private theorem shiftNum_pos (L : ℕ) : 0 < shiftNum L := by
  unfold shiftNum
  omega

private theorem shiftNum_lt_den {L : ℕ} (hL : L ≤ 6) : shiftNum L < shiftDen := by
  unfold shiftNum shiftDen
  omega

theorem win_cast {iv : Fiv} {x : ℝ} {lo hi : ℤ} {den : ℕ}
    (hx : iv.contains x) (hden : 0 < den) (hok : iv.inStrictWindow lo hi den = true)
    {loR hiR : ℝ} (hlo : ((lo : ℤ) : ℝ) / ((den : ℕ) : ℝ) = loR)
    (hhi : ((hi : ℤ) : ℝ) / ((den : ℕ) : ℝ) = hiR) :
    loR < x ∧ x < hiR := by
  have h := Fiv.inStrictWindow_sound hx hden hok
  rwa [hlo, hhi] at h

theorem gt_cast {iv : Fiv} {x : ℝ} {lo : ℤ} {den : ℕ}
    (hx : iv.contains x) (hden : 0 < den) (hok : iv.gtRat lo den = true)
    {loR : ℝ} (hlo : ((lo : ℤ) : ℝ) / ((den : ℕ) : ℝ) = loR) :
    loR < x := by
  have h := Fiv.gtRat_sound hx hden hok
  rwa [hlo] at h

theorem lt_cast {iv : Fiv} {x : ℝ} {hi : ℤ} {den : ℕ}
    (hx : iv.contains x) (hden : 0 < den) (hok : iv.ltRat hi den = true)
    {hiR : ℝ} (hhi : ((hi : ℤ) : ℝ) / ((den : ℕ) : ℝ) = hiR) :
    x < hiR := by
  have h := Fiv.ltRat_sound hx hden hok
  rwa [hhi] at h

private theorem cert_nsq_1 : (shiftNumSq 1).encloses (sinPiIv (shiftNum 1) shiftDen).sq = true := by
  decide +kernel
private theorem cert_nsq_2 : (shiftNumSq 2).encloses (sinPiIv (shiftNum 2) shiftDen).sq = true := by
  decide +kernel
private theorem cert_nsq_3 : (shiftNumSq 3).encloses (sinPiIv (shiftNum 3) shiftDen).sq = true := by
  decide +kernel
private theorem cert_nsq_4 : (shiftNumSq 4).encloses (sinPiIv (shiftNum 4) shiftDen).sq = true := by
  decide +kernel
private theorem cert_nsq_5 : (shiftNumSq 5).encloses (sinPiIv (shiftNum 5) shiftDen).sq = true := by
  decide +kernel
private theorem cert_nsq_6 : (shiftNumSq 6).encloses (sinPiIv (shiftNum 6) shiftDen).sq = true := by
  decide +kernel

/-- Soundness of the precomputed shift-sine-squared interval `shiftNumSq L` for `1 ≤ L ≤ 6`. -/
theorem shiftNumSq_sound {L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6) :
    (shiftNumSq L).contains (Real.sin (Real.pi * ((shiftNum L : ℝ) / shiftDen)) ^ 2) := by
  have hden : 0 < shiftDen := by decide
  have hraw :
      ((sinPiIv (shiftNum L) shiftDen).sq).contains
        (Real.sin (Real.pi * ((shiftNum L : ℝ) / shiftDen)) ^ 2) :=
    Fiv.sq_sound (sinPiIv_sound (shiftNum L) hden)
  have henc : (shiftNumSq L).encloses (sinPiIv (shiftNum L) shiftDen).sq = true := by
    rcases Nat.lt_or_eq_of_le hL6 with hL5 | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hL5) with hL4 | rfl
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hL4) with hL3 | rfl
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hL3) with hL2 | rfl
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hL2) with hL1' | rfl
            · have h1 : L = 1 := by omega
              subst h1
              exact cert_nsq_1
            · exact cert_nsq_2
          · exact cert_nsq_3
        · exact cert_nsq_4
      · exact cert_nsq_5
    · exact cert_nsq_6
  exact Fiv.encloses_sound hraw henc

theorem kernelCertified_of_checks {narrow L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6)
    (hws :
      fejerWeightsRevCheck (2 ^ narrow) (shiftNum L) shiftDen (shiftNumSq L) (2 ^ narrow)
        (kernelWs narrow L) = true)
    (hent : (kernelEntW narrow L).encloses (kernelEntropyWs (kernelWs narrow L)) = true) :
    KernelCertified narrow L := by
  have hden : 0 < shiftDen := by decide
  have hnum0 : 0 < shiftNum L := shiftNum_pos L
  have hnum1 : shiftNum L < shiftDen := shiftNum_lt_den hL6
  have hnsq := shiftNumSq_sound hL1 hL6
  have hrev :
      ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - shiftVal L)) (2 ^ narrow)
        (kernelWs narrow L) := by
    have h := fejerWeightsRevCheck_sound (Nat.two_pow_pos narrow) hden hnum0 hnum1 hnsq
      (2 ^ narrow) (kernelWs narrow L) hws
    simpa [shiftVal] using h
  have hent_ws : (kernelEntropyWs (kernelWs narrow L)).contains (kernelEnt narrow L) := by
    have h := entropyRev_sound hrev
    simpa [kernelEntropyWs, kernelEnt] using h
  exact ⟨hrev, Fiv.encloses_sound hent_ws hent⟩

theorem oneWideCheck_sound_of_contains {wide narrow L : ℕ} {ws : List Fiv} {ent : Fiv}
    (hn : 1 ≤ narrow) (hge : narrow ≤ wide)
    (hws : ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - shiftVal L)) (2 ^ narrow) ws)
    (hent : ent.contains (kernelEnt narrow L))
    (hok : oneWideCheck wide narrow L ws ent = true) :
    (if wide = 10 ∧ narrow = 2 ∧ L = 6 then
        (4690305 / 10000000 : ℝ) <
            rectangleMass wide narrow (shiftVal L) / ((2 ^ wide : ℕ) : ℝ) ∧
          rectangleMass wide narrow (shiftVal L) / ((2 ^ wide : ℕ) : ℝ) <
            4690315 / 10000000
      else
        (4690315 / 10000000 : ℝ) <
          rectangleMass wide narrow (shiftVal L) / ((2 ^ wide : ℕ) : ℝ)) ∧
    (if wide = 9 ∧ narrow = 7 ∧ L = 1 then
        (59606885 / 1000000000000000 : ℝ) < kernelMinWeight narrow L / ((2 ^ wide : ℕ) : ℝ) ∧
          kernelMinWeight narrow L / ((2 ^ wide : ℕ) : ℝ) < 59606895 / 1000000000000000
      else
        (59606895 / 1000000000000000 : ℝ) < kernelMinWeight narrow L / ((2 ^ wide : ℕ) : ℝ)) ∧
    (if wide ≤ 7 then
        if wide = 7 ∧ narrow = 1 ∧ L = 6 then
          (68916185 / 10000000 : ℝ) < ((wide - narrow : ℕ) : ℝ) + kernelEnt narrow L ∧
            ((wide - narrow : ℕ) : ℝ) + kernelEnt narrow L < 68916195 / 10000000
        else
          ((wide - narrow : ℕ) : ℝ) + kernelEnt narrow L < 68916185 / 10000000
      else True) := by
  simp only [oneWideCheck, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨haccOk, hmpOk⟩, hcondOk⟩
  have hws' :
      ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - (shiftNum L : ℝ) / shiftDen))
        (2 ^ narrow) ws := by
    simpa [shiftVal] using hws
  have haccSound :
      (rectAcceptWs wide narrow ws).contains
        (rectangleMass wide narrow (shiftVal L) / ((2 ^ wide : ℕ) : ℝ)) := by
    have h := rectAcceptWs_sound_of_contains (wide := wide) hws'
    rw [← rectangleMass_eq_sum_rectCoeff wide narrow _ hge hn] at h
    simpa [shiftVal] using h
  have hmpSound :
      (minPointMassWs wide ws).contains (kernelMinWeight narrow L / ((2 ^ wide : ℕ) : ℝ)) := by
    have h := minPointMassWs_sound_of_contains (wide := wide) hws'
    simpa [kernelMinWeight, shiftVal] using h
  refine ⟨?_, ?_, ?_⟩
  · split_ifs at haccOk ⊢
    · exact win_cast haccSound (by decide) haccOk (by push_cast; rfl) (by push_cast; rfl)
    · exact gt_cast haccSound (by decide) haccOk (by push_cast; rfl)
  · split_ifs at hmpOk ⊢
    · exact win_cast hmpSound (by decide) hmpOk (by push_cast; rfl) (by push_cast; rfl)
    · exact gt_cast hmpSound (by decide) hmpOk (by push_cast; rfl)
  · split_ifs at hcondOk ⊢
    · have hcSound := Fiv.add_sound (Fiv.ofNat_sound (wide - narrow)) hent
      exact win_cast hcSound (by decide) hcondOk (by push_cast; rfl) (by push_cast; rfl)
    · have hcSound := Fiv.add_sound (Fiv.ofNat_sound (wide - narrow)) hent
      exact lt_cast hcSound (by decide) hcondOk (by push_cast; rfl)

theorem pairKernelCheckWs_sound {narrow L : ℕ} (hn1 : 1 ≤ narrow) (_hn7 : narrow ≤ 7)
    (_hL6 : L ≤ 6) (hcert : KernelCertified narrow L)
    (hok : pairKernelCheckWs narrow L (kernelWs narrow L) (kernelEntW narrow L) = true) :
    NarrowLevelSpec narrow L := by
  simp only [pairKernelCheckWs, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hentOk, hinfoOk⟩, hnormOk⟩, hqaOk⟩, hwOk⟩
  have hws :
      ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - shiftVal L)) (2 ^ narrow)
        (kernelWs narrow L) := hcert.1
  have hws' :
      ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - (shiftNum L : ℝ) / shiftDen))
        (2 ^ narrow) (kernelWs narrow L) := by
    simpa [shiftVal] using hws
  have hent : (kernelEntW narrow L).contains (kernelEnt narrow L) := hcert.2
  have hinfoSound :
      ((Fiv.ofNat narrow).sub (kernelEntW narrow L)).contains ((narrow : ℝ) - kernelEnt narrow L) :=
    Fiv.sub_sound (Fiv.ofNat_sound narrow) hent
  have hqaSound : (quadAcceptWs narrow (kernelWs narrow L)).contains (quadProb narrow L) := by
    have h := quadAcceptWs_sound_of_contains hws'
    rw [← quadrantSum_eq_sum_quadCoeff narrow _ hn1] at h
    simpa [quadProb, shiftVal] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · split_ifs at hentOk ⊢
    · exact win_cast hent (by decide) hentOk (by push_cast; rfl) (by push_cast; rfl)
    · exact win_cast hent (by decide) hentOk (by push_cast; rfl) (by push_cast; rfl)
    · simp only [Bool.and_eq_true] at hentOk
      exact ⟨gt_cast hent (by decide) hentOk.1 (by push_cast; rfl),
        lt_cast hent (by decide) hentOk.2 (by push_cast; rfl)⟩
  · split_ifs at hinfoOk ⊢
    · exact win_cast hinfoSound (by decide) hinfoOk (by push_cast; rfl) (by push_cast; rfl)
    · exact gt_cast hinfoSound (by decide) hinfoOk (by push_cast; rfl)
  · split_ifs at hnormOk ⊢ with h26
    · have hdivSound := Fiv.divNat_sound hinfoSound (by decide : 0 < 2)
      have hw := win_cast hdivSound (by decide) hnormOk (by push_cast; rfl) (by push_cast; rfl)
      rcases h26 with ⟨rfl, _⟩
      exact hw
    · have hdivSound := Fiv.divNat_sound hinfoSound (by omega : 0 < narrow)
      exact gt_cast hdivSound (by decide) hnormOk (by push_cast; rfl)
  · split_ifs at hqaOk ⊢
    · exact win_cast hqaSound (by decide) hqaOk (by push_cast; rfl) (by push_cast; rfl)
    · exact gt_cast hqaSound (by decide) hqaOk (by push_cast; rfl)
  · intro wide hge _hw10 _hsum
    have hlt11 : wide < narrow + 11 := by omega
    have hw1 := wideChecksLoop_sound (kernelWs narrow L) (kernelEntW narrow L) 11 hwOk wide hge
      hlt11 _hw10 _hsum
    exact oneWideCheck_sound_of_contains hn1 hge hws hent hw1

end

end BotgeLean
