/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.FixedInterval
public import BotgeAnalysisLean.SU3BernoulliVolumes
public import BotgeAnalysisLean.SU3HCIZ
public import BotgeAnalysisLean.SU3IVCertData
public import BotgeAnalysisLean.SU3LoopObservables
public import BotgeAnalysisLean.SU3PoissonInstanton

/-!
# Kernel-Checked Part IV Numerical Certificates (`prop:su3iv-certificate`)

Certifies concrete signed `10⁻⁶` rational enclosures across all 9 Part IV rows (`SU3IVCertData`):
- Rows 1–6: `su3WittenZeta m (2g - 2)` via `((piIv.pow (6g - 6)).mulNat num).divNat den`
  (153-bit intermediate precision on Row 6, width `< 10⁻¹⁹`).
- Row 7: normalized interior-lobe Limaçon loop at `(1, 1)` (`(-0.069654, -0.069653)`).
- Row 8: 8D `SU(3)` HCIZ integral at `t = 1`, `a = (2, 0, -2)`, `b = (1, 0, -1)`.
- Row 9: `1000 * su3HeatKernel (3 / 2) (su3CenterPow 1)` via the leading `s = 1` shell
  (`exp(-16π²/9) = ((exp(-4π²/9))^2)^2`) plus symmetric `±10⁻¹⁸` tail from
  `su3TwistedSphere_32_tail_bound`.
-/

namespace BotgeAnalysisLean

@[expose] public section

/-! ### `2⁻⁸⁰` Interval Enclosures for Rows 1–9 -/

/-- Row 1 interval: `(4 / 2835) * π⁶`. -/
def su3ivIv1 : Fiv := ((piIv.pow 6).mulNat 4).divNat 2835
/-- Row 2 interval: `(212 / 229635) * π⁶`. -/
def su3ivIv2 : Fiv := ((piIv.pow 6).mulNat 212).divNat 229635
/-- Row 3 interval: `(304 / 273648375) * π¹²`. -/
def su3ivIv3 : Fiv := ((piIv.pow 12).mulNat 304).divNat 273648375
/-- Row 4 interval: `(17260336 / 16158662895375) * π¹²`. -/
def su3ivIv4 : Fiv := ((piIv.pow 12).mulNat 17260336).divNat 16158662895375
/-- Row 5 interval: `(131968 / 116937886440375) * π¹⁸`. -/
def su3ivIv5 : Fiv := ((piIv.pow 18).mulNat 131968).divNat 116937886440375
/-- Row 6 interval: `(5657109497216 / 5033792571928505760375) * π¹⁸`. -/
def su3ivIv6 : Fiv := ((piIv.pow 18).mulNat 5657109497216).divNat 5033792571928505760375

/-- Row 7 interval: `2 e^{-7/3} - e^{-4/3}`. -/
def su3ivIv7 : Fiv :=
  (((Fiv.ofRat (-7) 3).expPow8).mulNat 2).sub ((Fiv.ofRat (-4) 3).expPow8)

/-- Row 8 interval: `(e⁴ - 2 e² + 2 e⁻² - e⁻⁴) / 16`. -/
def su3ivIv8 : Fiv :=
  ((((Fiv.ofInt 4).expPow8.sub (((Fiv.ofInt 2).expPow8).mulNat 2)).add
    (((Fiv.ofInt (-2)).expPow8).mulNat 2)).sub ((Fiv.ofInt (-4)).expPow8)).divNat 16

/-- Row 9 interval: leading `s = 1` shell plus symmetric `±10⁻¹⁸` tail bound. -/
def su3ivIv9 : Fiv :=
  let pi2 := piIv.sq
  let pi4 := pi2.sq
  let expNeg16 := (((Fiv.ofRat (-4) 9).mul pi2).expPow8.sq).sq
  let pref := ((((Fiv.ofNat 3).sqrt.mul piIv).mul
    (expUnitIv (Fiv.ofRat 3 4))).mulNat 1024000).divNat 2187
  let poly := ((Fiv.ofRat 81 4).sub (pi2.mulNat 108)).add (pi4.mulNat 96)
  let leadIv := (pref.mul poly).mul expNeg16
  let e := Fiv.ofRat 1 (10 ^ 18)
  leadIv.add ⟨-e.hi, e.hi⟩

/-! ### Soundness Proofs -/

private theorem witten_iv_sound (num den k : ℕ) (hden : 0 < den) :
    (((piIv.pow k).mulNat num).divNat den).contains
      ((num : ℝ) / (den : ℝ) * Real.pi ^ k) := by
  have h := Fiv.divNat_sound (Fiv.mulNat_sound (Fiv.pow_sound piIv_sound k) num) hden
  have heq : (num : ℝ) * Real.pi ^ k / (den : ℝ) = (num : ℝ) / (den : ℝ) * Real.pi ^ k := by ring
  rwa [heq] at h

private theorem su3ivIv1_sound : su3ivIv1.contains (su3WittenZeta 0 2) := by
  rw [su3WittenZeta_zero_two]
  simpa [su3ivIv1] using witten_iv_sound 4 2835 6 (by decide)

private theorem su3ivIv2_sound : su3ivIv2.contains (su3WittenZeta 1 2) := by
  rw [su3WittenZeta_one_two]
  simpa [su3ivIv2] using witten_iv_sound 212 229635 6 (by decide)

private theorem su3ivIv3_sound : su3ivIv3.contains (su3WittenZeta 0 4) := by
  rw [su3WittenZeta_zero_four]
  simpa [su3ivIv3] using witten_iv_sound 304 273648375 12 (by decide)

private theorem su3ivIv4_sound : su3ivIv4.contains (su3WittenZeta 1 4) := by
  rw [su3WittenZeta_one_four]
  simpa [su3ivIv4] using witten_iv_sound 17260336 16158662895375 12 (by decide)

private theorem su3ivIv5_sound : su3ivIv5.contains (su3WittenZeta 0 6) := by
  rw [su3WittenZeta_zero_six]
  simpa [su3ivIv5] using witten_iv_sound 131968 116937886440375 18 (by decide)

private theorem su3ivIv6_sound : su3ivIv6.contains (su3WittenZeta 1 6) := by
  rw [su3WittenZeta_one_six]
  simpa [su3ivIv6] using witten_iv_sound 5657109497216 5033792571928505760375 18 (by decide)

private theorem su3ivIv7_sound :
    su3ivIv7.contains (((1 / 3 : ℂ) * su3LimaconTr 1 1).re) := by
  have hval : ((1 / 3 : ℂ) * su3LimaconTr 1 1).re =
      2 * Real.exp (-7 / 3) - Real.exp (-4 / 3) := by
    rw [su3LimaconTr_eq one_pos one_pos]
    have h1 : Complex.exp (-(2 / 3 : ℂ) * (1 : ℂ)) *
        (6 * Complex.exp (-(5 / 3 : ℂ) * (1 : ℂ)) - 3 * Complex.exp (-(2 / 3 : ℂ) * (1 : ℂ))) =
        6 * Complex.exp (-(7 / 3 : ℂ)) - 3 * Complex.exp (-(4 / 3 : ℂ)) := by
      have ea : Complex.exp (-(2 / 3 : ℂ) * 1) * Complex.exp (-(5 / 3 : ℂ) * 1) =
          Complex.exp (-(7 / 3 : ℂ)) := by rw [← Complex.exp_add]; congr 1; norm_num
      have eb : Complex.exp (-(2 / 3 : ℂ) * 1) * Complex.exp (-(2 / 3 : ℂ) * 1) =
          Complex.exp (-(4 / 3 : ℂ)) := by rw [← Complex.exp_add]; congr 1; norm_num
      linear_combination 6 * ea - 3 * eb
    simp only [Complex.ofReal_one]
    rw [h1]
    have hcast : ((1 / 3 : ℂ) * (6 * Complex.exp (-(7 / 3 : ℂ)) -
        3 * Complex.exp (-(4 / 3 : ℂ)))) =
        ((2 * Real.exp (-7 / 3) - Real.exp (-4 / 3) : ℝ) : ℂ) := by
      rw [show -(7 / 3 : ℂ) = ((-7 / 3 : ℝ) : ℂ) by push_cast; ring,
        show -(4 / 3 : ℂ) = ((-4 / 3 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hval]
  have h7 := Fiv.mulNat_sound
    (Fiv.expPow8_sound (Fiv.ofRat_sound (-7) (by decide : 0 < 3)) (by norm_num)) 2
  have h4 := Fiv.expPow8_sound (Fiv.ofRat_sound (-4) (by decide : 0 < 3)) (by norm_num)
  simpa [su3ivIv7] using Fiv.sub_sound h7 h4

private theorem su3ivIv8_sound :
    su3ivIv8.contains ((su3HCIZ 1 ![2, 0, -2] ![1, 0, -1]).re) := by
  rw [su3HCIZ_eval_row8, Complex.ofReal_re]
  have he4 := Fiv.expPow8_sound (Fiv.ofInt_sound 4) (by norm_num)
  have he2 := Fiv.mulNat_sound (Fiv.expPow8_sound (Fiv.ofInt_sound 2) (by norm_num)) 2
  have hem2 := Fiv.mulNat_sound (Fiv.expPow8_sound (Fiv.ofInt_sound (-2)) (by norm_num)) 2
  have hem4 := Fiv.expPow8_sound (Fiv.ofInt_sound (-4)) (by norm_num)
  have hnum := Fiv.sub_sound (Fiv.add_sound (Fiv.sub_sound he4 he2) hem2) hem4
  simpa [su3ivIv8] using Fiv.divNat_sound hnum (by decide : 0 < 16)

private theorem su3ivIv9_sound :
    su3ivIv9.contains (1000 * su3HeatKernel (3 / 2) (su3CenterPow 1)) := by
  have hpi2 := Fiv.sq_sound piIv_sound
  have hpi4 := Fiv.sq_sound hpi2
  have hpi4_eq : (Real.pi ^ 2) ^ 2 = Real.pi ^ 4 := by ring
  rw [hpi4_eq] at hpi4
  have hr_bd : |(-(4 : ℝ) / 9) * Real.pi ^ 2| ≤ 8 := by
    have hpi_hi : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [abs_le]; constructor <;> nlinarith
  have hm49 : (Fiv.ofRat (-4) 9).contains (-(4 : ℝ) / 9) := by
    simpa using Fiv.ofRat_sound (-4) (by decide : 0 < 9)
  have hexp4 := Fiv.expPow8_sound (Fiv.mul_sound hm49 hpi2) hr_bd
  have hexp16 := Fiv.sq_sound (Fiv.sq_sound hexp4)
  have hexp16_eq : ((Real.exp (-(4 : ℝ) / 9 * Real.pi ^ 2)) ^ 2) ^ 2 =
      Real.exp (-16 * Real.pi ^ 2 / 9) := by
    calc ((Real.exp (-(4 : ℝ) / 9 * Real.pi ^ 2)) ^ 2) ^ 2
        = (Real.exp (-(4 : ℝ) / 9 * Real.pi ^ 2)) ^ 4 := by ring
      _ = Real.exp ((4 : ℕ) * (-(4 : ℝ) / 9 * Real.pi ^ 2)) := (Real.exp_nat_mul _ 4).symm
      _ = Real.exp (-16 * Real.pi ^ 2 / 9) := by congr 1; push_cast; ring
  rw [hexp16_eq] at hexp16
  have hsqrt3 : (Fiv.ofNat 3).sqrt.contains (Real.sqrt 3) := by
    simpa using Fiv.sqrt_sound (Fiv.ofNat_sound 3) (by decide : 0 ≤ (Fiv.ofNat 3).lo)
  have h34 : (Fiv.ofRat 3 4).contains ((3 : ℝ) / 4) := by
    simpa using Fiv.ofRat_sound 3 (by decide : 0 < 4)
  have he34 := expUnitIv_sound h34 (by norm_num)
  have hpref := Fiv.divNat_sound
    (Fiv.mulNat_sound (Fiv.mul_sound (Fiv.mul_sound hsqrt3 piIv_sound) he34) 1024000)
    (by decide : 0 < 2187)
  have hpref_eq : ((1024000 : ℕ) : ℝ) * (Real.sqrt 3 * Real.pi * Real.exp (3 / 4)) /
      ((2187 : ℕ) : ℝ) =
      1000 * (8 * Real.sqrt 3 * Real.pi * Real.exp (3 / 4) / (3 / 2 : ℝ) ^ 7) := by
    push_cast; ring
  rw [hpref_eq] at hpref
  have h814 : (Fiv.ofRat 81 4).contains ((81 : ℝ) / 4) := by
    simpa using Fiv.ofRat_sound 81 (by decide : 0 < 4)
  have hpoly := Fiv.add_sound (Fiv.sub_sound h814 (Fiv.mulNat_sound hpi2 108))
    (Fiv.mulNat_sound hpi4 96)
  have hpoly_eq : (81 : ℝ) / 4 - ((108 : ℕ) : ℝ) * Real.pi ^ 2 + ((96 : ℕ) : ℝ) * Real.pi ^ 4 =
      81 / 4 - 108 * Real.pi ^ 2 + 96 * Real.pi ^ 4 := by push_cast; ring
  rw [hpoly_eq] at hpoly
  have hlead := Fiv.mul_sound (Fiv.mul_sound hpref hpoly) hexp16
  have hlead_eq :
      1000 * (8 * Real.sqrt 3 * Real.pi * Real.exp (3 / 4) / (3 / 2 : ℝ) ^ 7) *
          (81 / 4 - 108 * Real.pi ^ 2 + 96 * Real.pi ^ 4) *
          Real.exp (-16 * Real.pi ^ 2 / 9) = su3TwistedSphereLead32 := rfl
  rw [hlead_eq] at hlead
  have he_sound : (Fiv.ofRat 1 (10 ^ 18)).contains ((1 : ℝ) / 10 ^ 18) := by
    have h := Fiv.ofRat_sound 1 (by decide : 0 < 10 ^ 18)
    have heq : ((1 : ℤ) : ℝ) / ((10 ^ 18 : ℕ) : ℝ) = (1 : ℝ) / 10 ^ 18 := by norm_num
    rwa [heq] at h
  have htail := su3TwistedSphere_32_tail_bound
  have htail_iv : (⟨-(Fiv.ofRat 1 (10 ^ 18)).hi, (Fiv.ofRat 1 (10 ^ 18)).hi⟩ : Fiv).contains
      (1000 * su3HeatKernel (3 / 2) (su3CenterPow 1) - su3TwistedSphereLead32) := by
    rw [abs_lt] at htail
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_neg, neg_div]
      linarith [htail.1, he_sound.2]
    · exact htail.2.le.trans he_sound.2
  have hsum := Fiv.add_sound hlead htail_iv
  simpa [su3ivIv9, add_sub_cancel] using hsum

/-! ### Thunk-Isolated Kernel Checks (`decide +kernel`) -/

private theorem su3ivRowCheck_0 :
    su3ivIv1.inStrictWindow su3ivRow1.valLo su3ivRow1.valHi 1000000 = true := by decide +kernel
private theorem su3ivRowCheck_1 :
    su3ivIv2.inStrictWindow su3ivRow2.valLo su3ivRow2.valHi 1000000 = true := by decide +kernel
private theorem su3ivRowCheck_2 :
    su3ivIv3.inStrictWindow su3ivRow3.valLo su3ivRow3.valHi 1000000 = true := by decide +kernel
private theorem su3ivRowCheck_3 :
    su3ivIv4.inStrictWindow su3ivRow4.valLo su3ivRow4.valHi 1000000 = true := by decide +kernel
private theorem su3ivRowCheck_4 :
    su3ivIv5.inStrictWindow su3ivRow5.valLo su3ivRow5.valHi 1000000 = true := by decide +kernel
private theorem su3ivRowCheck_5 :
    su3ivIv6.inStrictWindow su3ivRow6.valLo su3ivRow6.valHi 1000000 = true := by decide +kernel
private theorem su3ivRowCheck_6 :
    su3ivIv7.inStrictWindow su3ivRow7.valLo su3ivRow7.valHi 1000000 = true := by decide +kernel
private theorem su3ivRowCheck_7 :
    su3ivIv8.inStrictWindow su3ivRow8.valLo su3ivRow8.valHi 1000000 = true := by decide +kernel
private theorem su3ivRowCheck_8 :
    su3ivIv9.inStrictWindow su3ivRow9.valLo su3ivRow9.valHi 1000000 = true := by decide +kernel

/-- Kernel-checked 9-row numerical certificate proposition for Part IV (`prop:su3iv-certificate`).
-/
theorem prop_su3iv_certificate :
    su3ivEvaluatedRows.length = 9 ∧
      ((su3ivRow1.valLo : ℝ) / 1000000 < su3WittenZeta 0 2 ∧
        su3WittenZeta 0 2 < (su3ivRow1.valHi : ℝ) / 1000000) ∧
      ((su3ivRow2.valLo : ℝ) / 1000000 < su3WittenZeta 1 2 ∧
        su3WittenZeta 1 2 < (su3ivRow2.valHi : ℝ) / 1000000) ∧
      ((su3ivRow3.valLo : ℝ) / 1000000 < su3WittenZeta 0 4 ∧
        su3WittenZeta 0 4 < (su3ivRow3.valHi : ℝ) / 1000000) ∧
      ((su3ivRow4.valLo : ℝ) / 1000000 < su3WittenZeta 1 4 ∧
        su3WittenZeta 1 4 < (su3ivRow4.valHi : ℝ) / 1000000) ∧
      ((su3ivRow5.valLo : ℝ) / 1000000 < su3WittenZeta 0 6 ∧
        su3WittenZeta 0 6 < (su3ivRow5.valHi : ℝ) / 1000000) ∧
      ((su3ivRow6.valLo : ℝ) / 1000000 < su3WittenZeta 1 6 ∧
        su3WittenZeta 1 6 < (su3ivRow6.valHi : ℝ) / 1000000) ∧
      ((su3ivRow7.valLo : ℝ) / 1000000 < ((1 / 3 : ℂ) * su3LimaconTr 1 1).re ∧
        ((1 / 3 : ℂ) * su3LimaconTr 1 1).re < (su3ivRow7.valHi : ℝ) / 1000000 ∧
        ((1 / 3 : ℂ) * su3LimaconTr 1 1).re < 0) ∧
      ((su3ivRow8.valLo : ℝ) / 1000000 < (su3HCIZ 1 ![2, 0, -2] ![1, 0, -1]).re ∧
        (su3HCIZ 1 ![2, 0, -2] ![1, 0, -1]).re < (su3ivRow8.valHi : ℝ) / 1000000) ∧
      ((su3ivRow9.valLo : ℝ) / 1000000 < 1000 * su3HeatKernel (3 / 2) (su3CenterPow 1) ∧
        1000 * su3HeatKernel (3 / 2) (su3CenterPow 1) < (su3ivRow9.valHi : ℝ) / 1000000) := by
  have hd : 0 < 1000000 := by decide
  have hr7 := Fiv.inStrictWindow_sound su3ivIv7_sound hd su3ivRowCheck_6
  refine ⟨by decide,
    Fiv.inStrictWindow_sound su3ivIv1_sound hd su3ivRowCheck_0,
    Fiv.inStrictWindow_sound su3ivIv2_sound hd su3ivRowCheck_1,
    Fiv.inStrictWindow_sound su3ivIv3_sound hd su3ivRowCheck_2,
    Fiv.inStrictWindow_sound su3ivIv4_sound hd su3ivRowCheck_3,
    Fiv.inStrictWindow_sound su3ivIv5_sound hd su3ivRowCheck_4,
    Fiv.inStrictWindow_sound su3ivIv6_sound hd su3ivRowCheck_5,
    ⟨hr7.1, hr7.2, hr7.2.trans (by norm_num [su3ivRow7])⟩,
    Fiv.inStrictWindow_sound su3ivIv8_sound hd su3ivRowCheck_7,
    Fiv.inStrictWindow_sound su3ivIv9_sound hd su3ivRowCheck_8⟩

end

end BotgeAnalysisLean
