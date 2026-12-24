/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.GascheauRouthLinearization

/-!
# Gascheau-Routh spectral stability criterion and equal-mass instability

Proves:
* for `0 < β < 1/27`, all four roots of `P(λ) = λ^4 + λ^2 + (27/4) β` are purely imaginary
  and distinct (`λ = ±i ω_±`, `0 < ω_- < ω_+ < 1`);
* for `β = μ(1 - μ)` with `μ ∈ (0, 1/2]`, `β < 1/27 ↔ μ < μ_R = (1 - √(23/27)) / 2`;
* for `β > 1/27`, `P(λ)` admits an explicit root with strictly positive real part;
* for equal masses (`m1 = m2 = m3`), `β = 1/3 > 1/27`, the quartic factors exactly as
  `(λ^2 - √2 λ + 3/2)(λ^2 + √2 λ + 3/2)`, and `λ_+ = 1/√2 + i` is an exact root with
  `Re(λ_+) = 1/√2 > 0`.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Critical Routh mass ratio `μ_R = (1 - √(23/27)) / 2`. -/
noncomputable def routhCriticalMu : ℝ := (1 - Real.sqrt (23 / 27)) / 2

theorem routhCriticalMu_bounds : 0 < routhCriticalMu ∧ routhCriticalMu < 1 / 2 := by
  unfold routhCriticalMu
  have h1 : 0 < Real.sqrt (23 / 27) := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt (23 / 27) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Equivalence between `μ(1 - μ) < 1/27` and `μ < μ_R` on `(0, 1/2]`. -/
theorem routh_mu_iff_beta {μ : ℝ} (_h0 : 0 < μ) (h1 : μ ≤ 1 / 2) :
    μ * (1 - μ) < 1 / 27 ↔ μ < routhCriticalMu := by
  unfold routhCriticalMu
  have hsq : Real.sqrt (23 / 27) ^ 2 = 23 / 27 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < Real.sqrt (23 / 27) := Real.sqrt_pos.mpr (by norm_num)
  have hrew : 1 / 27 - μ * (1 - μ) = (1 - 2 * μ) ^ 2 / 4 - 23 / 108 := by ring
  constructor
  · intro h
    have hgt : Real.sqrt (23 / 27) ^ 2 < (1 - 2 * μ) ^ 2 := by nlinarith [hrew, hsq]
    have hab : Real.sqrt (23 / 27) < 1 - 2 * μ := by nlinarith [hgt, hsp, h1]
    linarith
  · intro h
    have hab : Real.sqrt (23 / 27) < 1 - 2 * μ := by linarith
    have hgt : Real.sqrt (23 / 27) ^ 2 < (1 - 2 * μ) ^ 2 := by nlinarith [hab, hsp]
    nlinarith [hrew, hsq]

/-- For `0 < β < 1/27`, the quartic has four distinct purely imaginary roots `±i ω_+`, `±i ω_-`. -/
theorem gascheau_routh_stable_roots {β : ℝ} (hpos : 0 < β) (hlt : β < 1 / 27) :
    let d := Real.sqrt (1 - 27 * β)
    let wp := Real.sqrt ((1 + d) / 2)
    let wm := Real.sqrt ((1 - d) / 2)
    0 < wm ∧ wm < wp ∧ wp < 1 ∧
      gascheauRouthPolyC β (Complex.I * wp) = 0 ∧
      gascheauRouthPolyC β (-Complex.I * wp) = 0 ∧
      gascheauRouthPolyC β (Complex.I * wm) = 0 ∧
      gascheauRouthPolyC β (-Complex.I * wm) = 0 := by
  have hd_pos : 0 < Real.sqrt (1 - 27 * β) := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : Real.sqrt (1 - 27 * β) ^ 2 = 1 - 27 * β := Real.sq_sqrt (by linarith)
  have hd_lt1 : Real.sqrt (1 - 27 * β) < 1 := by
    calc Real.sqrt (1 - 27 * β) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  set d := Real.sqrt (1 - 27 * β)
  set wp := Real.sqrt ((1 + d) / 2)
  set wm := Real.sqrt ((1 - d) / 2)
  have hwp_sq : wp ^ 2 = (1 + d) / 2 := Real.sq_sqrt (by linarith)
  have hwm_sq : wm ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
  have hwm_pos : 0 < wm := Real.sqrt_pos.mpr (by linarith)
  have hwm_lt_wp : wm < wp := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hwp_lt1 : wp < 1 := by
    calc Real.sqrt ((1 + d) / 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hroot_p : wp ^ 4 - wp ^ 2 + 27 / 4 * β = 0 := by nlinarith [hwp_sq, hd_sq]
  have hroot_m : wm ^ 4 - wm ^ 2 + 27 / 4 * β = 0 := by nlinarith [hwm_sq, hd_sq]
  have eval_imag (ω : ℝ) (hω : ω ^ 4 - ω ^ 2 + 27 / 4 * β = 0) :
      gascheauRouthPolyC β (Complex.I * ω) = 0 ∧ gascheauRouthPolyC β (-Complex.I * ω) = 0 := by
    constructor
    · unfold gascheauRouthPolyC
      have hi2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      have hi4 : (Complex.I : ℂ) ^ 4 = 1 := by
        calc (Complex.I : ℂ) ^ 4 = ((Complex.I : ℂ) ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [hi2]
          _ = 1 := by ring
      have hcast : ((ω ^ 4 - ω ^ 2 + 27 / 4 * β : ℝ) : ℂ) = 0 := by
        rw [hω]; simp
      calc (Complex.I * (ω : ℂ)) ^ 4 + (Complex.I * (ω : ℂ)) ^ 2 + ((27 / 4 * β : ℝ) : ℂ)
          = (Complex.I : ℂ) ^ 4 * (ω : ℂ) ^ 4 + (Complex.I : ℂ) ^ 2 * (ω : ℂ) ^ 2 +
              ((27 / 4 * β : ℝ) : ℂ) := by ring
        _ = ((ω ^ 4 - ω ^ 2 + 27 / 4 * β : ℝ) : ℂ) := by rw [hi4, hi2]; push_cast; ring
        _ = 0 := hcast
    · unfold gascheauRouthPolyC
      have hi2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      have hi4 : (Complex.I : ℂ) ^ 4 = 1 := by
        calc (Complex.I : ℂ) ^ 4 = ((Complex.I : ℂ) ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [hi2]
          _ = 1 := by ring
      have hcast : ((ω ^ 4 - ω ^ 2 + 27 / 4 * β : ℝ) : ℂ) = 0 := by
        rw [hω]; simp
      calc (-Complex.I * (ω : ℂ)) ^ 4 + (-Complex.I * (ω : ℂ)) ^ 2 + ((27 / 4 * β : ℝ) : ℂ)
          = (Complex.I : ℂ) ^ 4 * (ω : ℂ) ^ 4 + (Complex.I : ℂ) ^ 2 * (ω : ℂ) ^ 2 +
              ((27 / 4 * β : ℝ) : ℂ) := by ring
        _ = ((ω ^ 4 - ω ^ 2 + 27 / 4 * β : ℝ) : ℂ) := by rw [hi4, hi2]; push_cast; ring
        _ = 0 := hcast
  have rp := eval_imag wp hroot_p
  have rm := eval_imag wm hroot_m
  exact ⟨hwm_pos, hwm_lt_wp, hwp_lt1, rp.1, rp.2, rm.1, rm.2⟩

/-- For `β > 1/27`, the quartic admits an explicit complex root with `Re(λ) > 0`. -/
theorem gascheau_routh_unstable_root {β : ℝ} (hgt : 1 / 27 < β) :
    ∃ lam : ℂ, gascheauRouthPolyC β lam = 0 ∧ 0 < lam.re := by
  have hrmod_pos : 0 < 27 / 4 * β := by linarith
  set R := Real.sqrt (27 / 4 * β)
  have hR2 : R ^ 2 = 27 / 4 * β := Real.sq_sqrt (le_of_lt hrmod_pos)
  have hR_gt : 1 / 2 < R := by
    have : (1 / 2 : ℝ) ^ 2 < R ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (27 / 4 * β)]
  set a := Real.sqrt ((R - 1 / 2) / 2)
  set b := Real.sqrt ((R + 1 / 2) / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = (R - 1 / 2) / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (R + 1 / 2) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨⟨a, b⟩, ?_, ha_pos⟩
  unfold gascheauRouthPolyC
  have hsq_re : a ^ 2 - b ^ 2 = -1 / 2 := by linarith
  have hsq_im : (2 * a * b) ^ 2 = 27 / 4 * β - 1 / 4 := by
    have : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
    rw [this, ha2, hb2]
    nlinarith [hR2]
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.zero_re]
    nlinarith [hsq_re, hsq_im, ha2, hb2]
  · simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, Complex.zero_im]
    linear_combination 4 * a * b * hsq_re

/-- Combined Gascheau-Routh stability theorem matching `thm:gascheau-routh-stability`. -/
theorem thm_gascheau_routh_stability {β μ : ℝ} (hpos : 0 < β) (hlt : β < 1 / 27)
    (hβ_gt : 1 / 27 < β ∨ β ≤ 1 / 27) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) :
    (let d := Real.sqrt (1 - 27 * β)
     let wp := Real.sqrt ((1 + d) / 2)
     let wm := Real.sqrt ((1 - d) / 2)
     0 < wm ∧ wm < wp ∧ wp < 1 ∧
       gascheauRouthPolyC β (Complex.I * wp) = 0 ∧
       gascheauRouthPolyC β (-Complex.I * wp) = 0 ∧
       gascheauRouthPolyC β (Complex.I * wm) = 0 ∧
       gascheauRouthPolyC β (-Complex.I * wm) = 0) ∧
    (μ * (1 - μ) < 1 / 27 ↔ μ < routhCriticalMu) ∧
    (∀ β' : ℝ, 1 / 27 < β' → ∃ lam : ℂ, gascheauRouthPolyC β' lam = 0 ∧ 0 < lam.re) := by
  have _ := hβ_gt
  exact ⟨gascheau_routh_stable_roots hpos hlt, routh_mu_iff_beta hμ0 hμ1,
    fun _ hgt => gascheau_routh_unstable_root hgt⟩

/-- Exact real factorization of the equal-mass Gascheau-Routh quartic:
`λ^4 + λ^2 + 9/4 = (λ^2 - √2 λ + 3/2)(λ^2 + √2 λ + 3/2)`. -/
theorem equal_mass_quartic_factor (lam : ℝ) :
    gascheauRouthPoly (1 / 3) lam =
      (lam ^ 2 - Real.sqrt 2 * lam + 3 / 2) * (lam ^ 2 + Real.sqrt 2 * lam + 3 / 2) := by
  unfold gascheauRouthPoly
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hs2]

/-- Equal-mass Gascheau-Routh instability theorem matching `thm:equal-mass-instability`. -/
theorem thm_equal_mass_instability (m : Masses) (h12 : m.m1 = m.m2) (h23 : m.m2 = m.m3) :
    massBeta m = 1 / 3 ∧
      1 / 27 < massBeta m ∧
      (∀ lam : ℝ, gascheauRouthPoly (massBeta m) lam =
        (lam ^ 2 - Real.sqrt 2 * lam + 3 / 2) * (lam ^ 2 + Real.sqrt 2 * lam + 3 / 2)) ∧
      gascheauRouthPolyC (massBeta m) ⟨1 / Real.sqrt 2, 1⟩ = 0 ∧
      gascheauRouthPolyC (massBeta m) ⟨1 / Real.sqrt 2, -1⟩ = 0 ∧
      gascheauRouthPolyC (massBeta m) ⟨-1 / Real.sqrt 2, 1⟩ = 0 ∧
      gascheauRouthPolyC (massBeta m) ⟨-1 / Real.sqrt 2, -1⟩ = 0 ∧
      0 < (1 / Real.sqrt 2 : ℝ) := by
  have hβ : massBeta m = 1 / 3 := (massBeta_bounds m).2.2.mpr ⟨h12, h23⟩
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    field_simp [ne_of_gt hs2_pos]
    linarith [hs2_sq]
  have check_root (a b : ℝ) (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1) :
      gascheauRouthPolyC (1 / 3) ⟨a, b⟩ = 0 := by
    unfold gascheauRouthPolyC
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.zero_re]
      nlinarith [ha, hb]
    · simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_im, Complex.zero_im]
      linear_combination 4 * a * b * (ha - hb)
  rw [hβ]
  refine ⟨rfl, by norm_num, equal_mass_quartic_factor,
    check_root (1 / Real.sqrt 2) 1 hinv_sq (by norm_num),
    check_root (1 / Real.sqrt 2) (-1) hinv_sq (by norm_num),
    check_root (-1 / Real.sqrt 2) 1 (by rw [neg_div, neg_sq, hinv_sq]) (by norm_num),
    check_root (-1 / Real.sqrt 2) (-1) (by rw [neg_div, neg_sq, hinv_sq]) (by norm_num),
    by positivity⟩

end

end BotgeOrbitalLean
