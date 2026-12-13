/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3CertBounds
public import BotgeAnalysisLean.SU3DCertData
public import BotgeAnalysisLean.SU3DMassGap

/-!
# Kernel-Checked D-Dimensional SU(3) Numerical Certificates (`prop:su3d-certificate`)

Certifies concrete `10⁻⁶` rational enclosures across all 6 strong-coupling `(D, β)` pairs
(`D = 3` at `β ∈ {1/1000, 1/500, 1/250}` and `D = 4` at `β ∈ {1/1000, 1/500, 1/400}`) for
`z₁(β)`, `η(β) = exp(β) / z₁(β) - 1`, `su3dStringTensionLB D β`, and `su3dGlueballGapLB D β`,
along with strong-coupling admissibility (`8 * Δ_D * e^{1/2} * η(β) < 1`) and positivity via
`decide +kernel` against precomputed `2⁻⁸⁰` witness enclosures (`SU3DCertData.lean`).
-/

namespace BotgeAnalysisLean

@[expose] public section

/-! ### Interval Enclosures for `exp(1 / 2)` and Plaquette Series Helpers -/

/-- Certified `2⁻⁸⁰` interval enclosure of `exp (1 / 2)`. -/
def su3dExpHalfIv : Fiv :=
  expUnitIv (Fiv.ofRat 1 2)

theorem su3dExpHalfIv_sound : su3dExpHalfIv.contains (Real.exp (1 / 2)) := by
  have hhalf : (Fiv.ofRat 1 2).contains ((1 : ℝ) / 2) := by
    simpa using Fiv.ofRat_sound 1 (by decide : 0 < 2)
  exact expUnitIv_sound hhalf (by norm_num)

private theorem su3d_tail_arg_le_eight {num den M : ℕ} (hden : 0 < den)
    (hbd : num ^ 2 ≤ 288 * den ^ 2 * (M + 1)) :
    |(((num : ℝ) / (3 * (den : ℝ))) / 2) ^ 2 / ((M : ℝ) + 1)| ≤ 8 := by
  have hnn : 0 ≤ (((num : ℝ) / (3 * (den : ℝ))) / 2) ^ 2 / ((M : ℝ) + 1) := by positivity
  rw [abs_of_nonneg hnn]
  have hd : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hm : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hsq : (((num : ℝ) / (3 * (den : ℝ))) / 2) ^ 2 / ((M : ℝ) + 1) =
      (num : ℝ) ^ 2 / (36 * (den : ℝ) ^ 2 * ((M : ℝ) + 1)) := by
    field_simp
    ring
  rw [hsq, div_le_iff₀ (by positivity)]
  have hbd' : (num : ℝ) ^ 2 ≤ 288 * (den : ℝ) ^ 2 * ((M : ℝ) + 1) := by exact_mod_cast hbd
  linarith

private theorem su3d_bessel_map_sound {bN bD : ℕ} (hbD : 0 < bD) {x : Fiv}
    (hx : x.contains ((bN : ℝ) / (3 * (bD : ℝ))))
    (ws : List (Fiv × ℕ)) (hok : besselListCheck bN bD 1 x 0 ws = true) :
    ∀ n : ℤ, n.natAbs < (ws.map (·.1)).length →
      ((ws.map (·.1))[n.natAbs]?.getD Fiv.zero).contains
        (besselI n ((bN : ℝ) / (3 * (bD : ℝ)))) := by
  intro n hn
  rw [List.length_map] at hn
  have hx' : x.contains (((1 * bN : ℕ) : ℝ) / (3 * (bD : ℝ))) := by simpa using hx
  have hnat : besselI n ((bN : ℝ) / (3 * (bD : ℝ))) =
      besselI (n.natAbs : ℤ) ((bN : ℝ) / (3 * (bD : ℝ))) := by
    rcases Int.natAbs_eq n with hm | hm
    · conv_lhs => rw [hm]
    · conv_lhs => rw [hm, besselI_neg]
  rw [hnat]
  have h0 := besselListCheck_sound hbD hx' 0 ws hok n.natAbs hn
  have hget : (ws.map (·.1))[n.natAbs]?.getD Fiv.zero =
      (ws[n.natAbs]?.getD (Fiv.zero, 0)).1 := by
    rw [List.getElem?_map]
    cases ws[n.natAbs]? <;> rfl
  rw [hget]
  simpa using h0

/-! ### Row Witness Verifier and Certified 6-Row Proposition (`prop:su3d-certificate`) -/

/-- Structural parameter and truncation length checks for one `D`-dimensional row. -/
def su3dBasicCheck (w : SU3DRowWitness) : Bool :=
  let r := w.row
  decide (3 ≤ r.dim) &&
  decide (0 < r.betaNum) &&
  decide (0 < r.betaDen) &&
  decide (r.betaNum ≤ r.betaDen) &&
  decide (r.betaNum ≤ 3 * r.betaDen * (w.m1 + 1)) &&
  decide (r.betaNum ^ 2 ≤ 288 * r.betaDen ^ 2 * (w.m1 + 1)) &&
  decide (w.m1 + 3 < w.ws1.length)

/-- Verify Bessel list `ws1`, Bars–Creutz tail bound `err1`, and plaquette witness `z1W`. -/
def su3dTableCheck (w : SU3DRowWitness) : Bool :=
  let r := w.row
  let x1 := Fiv.ofRat (r.betaNum : ℤ) (3 * r.betaDen)
  let ws1Iv := w.ws1.map (·.1)
  besselListCheck r.betaNum r.betaDen 1 x1 0 w.ws1 &&
  w.err1.encloses (barsCreutzErrIv w.m1 x1) &&
  w.z1W.encloses (su3CharCoeffIv ws1Iv 0 0 w.m1 w.err1)

/-- Full boolean checker for one certified `(D, β)` row witness. -/
def su3dWitnessCheck (w : SU3DRowWitness) : Bool :=
  let r := w.row
  let expBeta := expUnitIv (Fiv.ofRat (r.betaNum : ℤ) r.betaDen)
  let etaIv := (expBeta.div w.z1W).sub (Fiv.ofNat 1)
  let factor := ((Fiv.ofNat (plaqMaxDeg r.dim)).mul su3dExpHalfIv).mul etaIv
  let argSigma := factor.mulNat 8
  let argGap := factor.mulNat 5
  let sigmaIv := argSigma.log.neg
  let gapIv := (argGap.log.neg).mulNat 4
  su3dBasicCheck w &&
  su3dTableCheck w &&
  decide (0 < w.z1W.lo) &&
  decide (0 < argSigma.lo) &&
  decide (argSigma.hi < scaleInt) &&
  decide (0 < argGap.lo) &&
  decide (argGap.hi < scaleInt) &&
  decide (0 < sigmaIv.lo) &&
  decide (0 < gapIv.lo) &&
  w.z1W.inStrictWindow r.plaqZLo r.plaqZHi 1000000 &&
  etaIv.inStrictWindow r.etaLo r.etaHi 1000000 &&
  sigmaIv.inStrictWindow r.sigmaLBlo r.sigmaLBhi 1000000 &&
  gapIv.inStrictWindow r.massGapLBlo r.massGapLBhi 1000000

private theorem fiv_hi_lt_scaleInt_real {iv : Fiv} {x : ℝ} (hx : iv.contains x)
    (hlt : iv.hi < scaleInt) : x < 1 := by
  have hreal : (iv.hi : ℝ) < scaleR := by
    simpa [scaleInt_cast_real] using (Int.cast_lt (R := ℝ).mpr hlt)
  have hdiv : (iv.hi : ℝ) / scaleR < 1 := (div_lt_one scaleR_pos).mpr hreal
  exact hx.2.trans_lt hdiv

theorem su3dWitnessCheck_sound (w : SU3DRowWitness) (hok : su3dWitnessCheck w = true) :
    let r := w.row
    3 ≤ r.dim ∧ 0 < r.betaNum ∧ 0 < r.betaDen ∧
      let β : ℝ := (r.betaNum : ℝ) / (r.betaDen : ℝ)
      8 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 ∧
      5 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 ∧
      0 < su3dStringTensionLB r.dim β ∧
      0 < su3dGlueballGapLB r.dim β ∧
      ((r.plaqZLo : ℝ) / 1000000 < su3PlaqZ β ∧ su3PlaqZ β < (r.plaqZHi : ℝ) / 1000000) ∧
      ((r.etaLo : ℝ) / 1000000 < su3dEta β ∧ su3dEta β < (r.etaHi : ℝ) / 1000000) ∧
      ((r.sigmaLBlo : ℝ) / 1000000 < su3dStringTensionLB r.dim β ∧
        su3dStringTensionLB r.dim β < (r.sigmaLBhi : ℝ) / 1000000) ∧
      ((r.massGapLBlo : ℝ) / 1000000 < su3dGlueballGapLB r.dim β ∧
        su3dGlueballGapLB r.dim β < (r.massGapLBhi : ℝ) / 1000000) := by
  unfold su3dWitnessCheck at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbasic, htable⟩, hz1lo⟩, hargSLo⟩, hargSHi⟩, hargGLo⟩, hargGHi⟩,
      _hsigLo⟩, _hgapLo⟩, hwZ1⟩, hwEta⟩, hwSig⟩, hwGap⟩
  simp only [su3dBasicCheck, Bool.and_eq_true, decide_eq_true_eq] at hbasic
  rcases hbasic with ⟨⟨⟨⟨⟨⟨hdim, hbN⟩, hbD⟩, hbLe⟩, hx1M⟩, ha1⟩, hlen⟩
  simp only [su3dTableCheck, Bool.and_eq_true] at htable
  rcases htable with ⟨⟨hws1, herr1⟩, hz1⟩
  set r := w.row
  set β : ℝ := (r.betaNum : ℝ) / (r.betaDen : ℝ)
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hbN) (Nat.cast_pos.mpr hbD)
  have hβ_le_one : |β| ≤ 1 := by
    rw [abs_of_pos hβ_pos]
    exact (div_le_one (Nat.cast_pos.mpr hbD)).mpr (by exact_mod_cast hbLe)
  have hx1_eq : ((r.betaNum : ℤ) : ℝ) / ((3 * r.betaDen : ℕ) : ℝ) = β / 3 := by
    push_cast; dsimp [β]; ring
  have hx1 : (Fiv.ofRat (r.betaNum : ℤ) (3 * r.betaDen)).contains (β / 3) := by
    rw [← hx1_eq]; exact Fiv.ofRat_sound (r.betaNum : ℤ) (by omega)
  have hws1_s : ∀ n : ℤ, n.natAbs < (w.ws1.map (·.1)).length →
      ((w.ws1.map (·.1))[n.natAbs]?.getD Fiv.zero).contains (besselI n (β / 3)) := by
    have hx1' : (Fiv.ofRat (r.betaNum : ℤ) (3 * r.betaDen)).contains
        ((r.betaNum : ℝ) / (3 * (r.betaDen : ℝ))) := by
      have heq : (r.betaNum : ℝ) / (3 * (r.betaDen : ℝ)) = β / 3 := by dsimp [β]; ring
      rw [heq]; exact hx1
    simpa [show (r.betaNum : ℝ) / (3 * (r.betaDen : ℝ)) = β / 3 by dsimp [β]; ring] using
      su3d_bessel_map_sound hbD hx1' w.ws1 hws1
  have hx1M_real : β / 3 ≤ (w.m1 : ℝ) + 1 := by
    have hr : (r.betaNum : ℝ) ≤ 3 * (r.betaDen : ℝ) * ((w.m1 : ℝ) + 1) := by exact_mod_cast hx1M
    have hr' : (r.betaNum : ℝ) / (r.betaDen : ℝ) / 3 = (r.betaNum : ℝ) / (3 * (r.betaDen : ℝ)) := by
      ring
    dsimp [β]; rw [hr', div_le_iff₀ (by positivity)]; linarith
  have ha1_real : |((β / 3) / 2) ^ 2 / ((w.m1 : ℝ) + 1)| ≤ 8 := by
    have h1 := su3d_tail_arg_le_eight hbD ha1
    have hr' : (r.betaNum : ℝ) / (r.betaDen : ℝ) / 3 / 2 =
        (r.betaNum : ℝ) / (3 * (r.betaDen : ℝ)) / 2 := by ring
    dsimp [β]; rwa [hr']
  have herr1_s : w.err1.contains ((96 / 7 : ℝ) * besselTailEnv w.m1 (β / 3) ^ 3) :=
    Fiv.encloses_sound (barsCreutzErrIv_sound w.m1 hx1 ha1_real) herr1
  have hlen' : w.m1 + 0 + 0 + 3 < (w.ws1.map (·.1)).length := by
    rw [List.length_map]; omega
  have hz1_s : w.z1W.contains (su3PlaqZ β) := by
    have h00 : su3CharCoeff 0 0 β = su3PlaqZ β := rfl
    rw [← h00]
    exact Fiv.encloses_sound
      (su3CharCoeffIv_sound hws1_s hlen' hβ_pos.le hx1M_real herr1_s) hz1
  have hbeta_iv : (Fiv.ofRat (r.betaNum : ℤ) r.betaDen).contains β := by
    simpa [β] using Fiv.ofRat_sound (r.betaNum : ℤ) hbD
  have hexpBeta : (expUnitIv (Fiv.ofRat (r.betaNum : ℤ) r.betaDen)).contains (Real.exp β) :=
    expUnitIv_sound hbeta_iv hβ_le_one
  have heta_s : ((expUnitIv (Fiv.ofRat (r.betaNum : ℤ) r.betaDen)).div w.z1W |>.sub
      (Fiv.ofNat 1)).contains (su3dEta β) := by
    have h1 : (Fiv.ofNat 1).contains (1 : ℝ) := by simpa using Fiv.ofNat_sound 1
    simpa [su3dEta] using Fiv.sub_sound (Fiv.div_sound hexpBeta hz1_s hz1lo) h1
  have hfactor : (((Fiv.ofNat (plaqMaxDeg r.dim)).mul su3dExpHalfIv).mul
      ((expUnitIv (Fiv.ofRat (r.betaNum : ℤ) r.betaDen)).div w.z1W |>.sub (Fiv.ofNat 1))).contains
      ((plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β) :=
    Fiv.mul_sound (Fiv.mul_sound (Fiv.ofNat_sound _) su3dExpHalfIv_sound) heta_s
  have hargS_s : ((((Fiv.ofNat (plaqMaxDeg r.dim)).mul su3dExpHalfIv).mul
      ((expUnitIv (Fiv.ofRat (r.betaNum : ℤ) r.betaDen)).div w.z1W |>.sub
        (Fiv.ofNat 1))).mulNat 8).contains
      (8 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β) := by
    have hm := Fiv.mulNat_sound hfactor 8
    have heq : ((8 : ℕ) : ℝ) * ((plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β) =
        8 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β := by push_cast; ring
    rwa [heq] at hm
  have hargG_s : ((((Fiv.ofNat (plaqMaxDeg r.dim)).mul su3dExpHalfIv).mul
      ((expUnitIv (Fiv.ofRat (r.betaNum : ℤ) r.betaDen)).div w.z1W |>.sub
        (Fiv.ofNat 1))).mulNat 5).contains
      (5 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β) := by
    have hm := Fiv.mulNat_sound hfactor 5
    have heq : ((5 : ℕ) : ℝ) * ((plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β) =
        5 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β := by push_cast; ring
    rwa [heq] at hm
  have hstrongS : 8 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 :=
    fiv_hi_lt_scaleInt_real hargS_s hargSHi
  have hstrongG : 5 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 :=
    fiv_hi_lt_scaleInt_real hargG_s hargGHi
  have hsig_pos : 0 < su3dStringTensionLB r.dim β :=
    su3dStringTensionLB_pos (by omega) hβ_pos hstrongS
  have hgap_pos : 0 < su3dGlueballGapLB r.dim β :=
    su3dGlueballGapLB_pos hdim hβ_pos hstrongG
  have hsig_s := Fiv.neg_sound (Fiv.log_sound hargS_s hargSLo)
  have hsig_s' : ((((Fiv.ofNat (plaqMaxDeg r.dim)).mul su3dExpHalfIv).mul
      ((expUnitIv (Fiv.ofRat (r.betaNum : ℤ) r.betaDen)).div w.z1W |>.sub
        (Fiv.ofNat 1))).mulNat 8).log.neg.contains (su3dStringTensionLB r.dim β) := by
    simpa [su3dStringTensionLB] using hsig_s
  have hgap_s := Fiv.mulNat_sound (Fiv.neg_sound (Fiv.log_sound hargG_s hargGLo)) 4
  have hgap_s' : (((((Fiv.ofNat (plaqMaxDeg r.dim)).mul su3dExpHalfIv).mul
      ((expUnitIv (Fiv.ofRat (r.betaNum : ℤ) r.betaDen)).div w.z1W |>.sub
        (Fiv.ofNat 1))).mulNat 5).log.neg.mulNat 4).contains (su3dGlueballGapLB r.dim β) := by
    have heq : ((4 : ℕ) : ℝ) * -Real.log (5 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) *
        su3dEta β) = su3dGlueballGapLB r.dim β := by
      unfold su3dGlueballGapLB; push_cast; ring
    rwa [heq] at hgap_s
  have hden : 0 < 1000000 := by decide
  exact ⟨hdim, hbN, hbD, hstrongS, hstrongG, hsig_pos, hgap_pos,
    Fiv.inStrictWindow_sound hz1_s hden hwZ1,
    Fiv.inStrictWindow_sound heta_s hden hwEta,
    Fiv.inStrictWindow_sound hsig_s' hden hwSig,
    Fiv.inStrictWindow_sound hgap_s' hden hwGap⟩

private theorem su3dRowCheck_0 : su3dWitnessCheck su3dWitness0 = true := by decide +kernel
private theorem su3dRowCheck_1 : su3dWitnessCheck su3dWitness1 = true := by decide +kernel
private theorem su3dRowCheck_2 : su3dWitnessCheck su3dWitness2 = true := by decide +kernel
private theorem su3dRowCheck_3 : su3dWitnessCheck su3dWitness3 = true := by decide +kernel
private theorem su3dRowCheck_4 : su3dWitnessCheck su3dWitness4 = true := by decide +kernel
private theorem su3dRowCheck_5 : su3dWitnessCheck su3dWitness5 = true := by decide +kernel

theorem su3dWitnesses_check : su3dWitnesses.all su3dWitnessCheck = true := by
  simp [su3dWitnesses, su3dRowCheck_0, su3dRowCheck_1, su3dRowCheck_2, su3dRowCheck_3,
    su3dRowCheck_4, su3dRowCheck_5]

/-- Kernel-checked numerical certificate proposition for `D`-dimensional `SU(3)` strong
coupling (`prop:su3d-certificate`). -/
theorem prop_su3d_certificate :
    su3dEvaluatedRows.length = 6 ∧
      ∀ r ∈ su3dEvaluatedRows,
        3 ≤ r.dim ∧ 0 < r.betaNum ∧ 0 < r.betaDen ∧
          let β : ℝ := (r.betaNum : ℝ) / (r.betaDen : ℝ)
          8 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 ∧
          5 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 ∧
          0 < su3dStringTensionLB r.dim β ∧
          0 < su3dGlueballGapLB r.dim β ∧
          ((r.plaqZLo : ℝ) / 1000000 < su3PlaqZ β ∧ su3PlaqZ β < (r.plaqZHi : ℝ) / 1000000) ∧
          ((r.etaLo : ℝ) / 1000000 < su3dEta β ∧ su3dEta β < (r.etaHi : ℝ) / 1000000) ∧
          ((r.sigmaLBlo : ℝ) / 1000000 < su3dStringTensionLB r.dim β ∧
            su3dStringTensionLB r.dim β < (r.sigmaLBhi : ℝ) / 1000000) ∧
          ((r.massGapLBlo : ℝ) / 1000000 < su3dGlueballGapLB r.dim β ∧
            su3dGlueballGapLB r.dim β < (r.massGapLBhi : ℝ) / 1000000) := by
  refine ⟨by decide, ?_⟩
  intro r hr
  unfold su3dEvaluatedRows at hr
  rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
  exact su3dWitnessCheck_sound w (List.all_eq_true.mp su3dWitnesses_check w hw)

end

end BotgeAnalysisLean
