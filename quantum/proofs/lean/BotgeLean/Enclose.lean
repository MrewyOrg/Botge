/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Taylor enclosures

Degree-16 sine and cosine bounds on `[-1, 1]`, from `Complex.exp_bound`, and the logarithm
series `Real.abs_log_sub_add_sum_range_le`. The rational folds below are the ones the
evaluation table actually sums.
-/

namespace BotgeLean

@[expose] public section

open Complex Finset

/-- Truncation of `sin`, matching `Complex.sin` with the exponential series through degree 15. -/
noncomputable def sinApprox (x : ℂ) : ℂ :=
  ((∑ m ∈ range 16, (-x * I) ^ m / m.factorial) -
      ∑ m ∈ range 16, (x * I) ^ m / m.factorial) *
    I / 2

/-- `‖sin x - sinApprox x‖ ≤ ‖x‖^16 * 17 / (16! * 16)` for `‖x‖ ≤ 1`. -/
theorem sinApprox_bound {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖sin x - sinApprox x‖ ≤
      ‖x‖ ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := by
  have hneg := exp_bound (x := -x * I) (by simpa using hx) (n := 16) (by decide)
  have hpos := exp_bound (x := x * I) (by simpa using hx) (n := 16) (by decide)
  have hsplit : sin x - sinApprox x =
      ((exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial) -
        (exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial)) * I / 2 := by
    unfold sinApprox sin
    ring
  rw [hsplit]
  have hnorm : ‖((exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial) -
      (exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial)) * I / 2‖ =
      ‖(exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial) -
        (exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial)‖ / 2 := by
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_I, mul_one]
    simp only [neg_mul, norm_inv, norm_ofNat]
    exact (div_eq_mul_inv _ _).symm
  rw [hnorm]
  have hsub : ‖(exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial) -
      (exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial)‖ ≤
      ‖exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial‖ +
        ‖exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial‖ :=
    norm_sub_le _ _
  have hix : ‖-x * I‖ = ‖x‖ := by simp
  have hxi : ‖x * I‖ = ‖x‖ := by simp
  set c : ℝ := (Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹
  have hsum : ‖exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial‖ +
      ‖exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial‖ ≤ ‖x‖ ^ 16 * c * 2 := by
    have hneg' := hneg
    have hpos' := hpos
    simp only [hix, hxi] at hneg' hpos'
    have hadd := add_le_add hneg' hpos'
    have htwice : ‖x‖ ^ 16 * c + ‖x‖ ^ 16 * c = ‖x‖ ^ 16 * c * 2 := by ring
    linarith
  calc
    _ ≤ (‖exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial‖ +
        ‖exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial‖) / 2 := by gcongr
    _ ≤ (‖x‖ ^ 16 * c * 2) / 2 := by gcongr
    _ = ‖x‖ ^ 16 * c := by ring

/-- Truncation of `cos`, matching `Complex.cos` through degree 15. -/
noncomputable def cosApprox (x : ℂ) : ℂ :=
  ((∑ m ∈ range 16, (x * I) ^ m / m.factorial) +
      ∑ m ∈ range 16, (-x * I) ^ m / m.factorial) / 2

/-- Same remainder constant as `sinApprox_bound`. -/
theorem cosApprox_bound {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖cos x - cosApprox x‖ ≤
      ‖x‖ ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := by
  have hpos := exp_bound (x := x * I) (by simpa using hx) (n := 16) (by decide)
  have hneg := exp_bound (x := -x * I) (by simpa using hx) (n := 16) (by decide)
  have hsplit : cos x - cosApprox x =
      ((exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial) +
        (exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial)) / 2 := by
    unfold cosApprox cos
    ring
  rw [hsplit]
  have hnorm : ‖((exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial) +
      (exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial)) / 2‖ =
      ‖(exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial) +
        (exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial)‖ / 2 := by
    rw [div_eq_mul_inv, norm_mul]
    simp only [norm_inv, norm_ofNat]
    exact (div_eq_mul_inv _ _).symm
  rw [hnorm]
  have hadd : ‖(exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial) +
      (exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial)‖ ≤
      ‖exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial‖ +
        ‖exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial‖ :=
    norm_add_le _ _
  have hxi : ‖x * I‖ = ‖x‖ := by simp
  have hix : ‖-x * I‖ = ‖x‖ := by simp
  set c : ℝ := (Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹
  have hsum : ‖exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial‖ +
      ‖exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial‖ ≤ ‖x‖ ^ 16 * c * 2 := by
    have hpos' := hpos
    have hneg' := hneg
    simp only [hxi, hix] at hpos' hneg'
    have htwice : ‖x‖ ^ 16 * c + ‖x‖ ^ 16 * c = ‖x‖ ^ 16 * c * 2 := by ring
    linarith
  calc
    _ ≤ (‖exp (x * I) - ∑ m ∈ range 16, (x * I) ^ m / m.factorial‖ +
        ‖exp (-x * I) - ∑ m ∈ range 16, (-x * I) ^ m / m.factorial‖) / 2 := by gcongr
    _ ≤ (‖x‖ ^ 16 * c * 2) / 2 := by gcongr
    _ = ‖x‖ ^ 16 * c := by ring

/-- Degree-15 Taylor polynomial of `sin`. -/
noncomputable def sinSeries (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
    x ^ 13 / 6227020800 - x ^ 15 / 1307674368000

/-- Degree-14 Taylor polynomial of `cos`. -/
noncomputable def cosSeries (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
    x ^ 12 / 479001600 - x ^ 14 / 87178291200

theorem sinApprox_re {x : ℝ} : (sinApprox (x : ℂ)).re = sinSeries x := by
  have hpow : ∀ n : ℕ, ((x : ℂ) ^ n).re = x ^ n := by
    intro n
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have him : ∀ n : ℕ, ((x : ℂ) ^ n).im = 0 := by
    intro n
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  unfold sinApprox sinSeries
  simp only [sum_range_succ, Nat.factorial]
  ring_nf
  have i2 : (Complex.I ^ 2).re = -1 ∧ (Complex.I ^ 2).im = 0 := by simp [pow_succ]
  have i4 : (Complex.I ^ 4).re = 1 ∧ (Complex.I ^ 4).im = 0 := by simp [pow_succ]
  have i6 : (Complex.I ^ 6).re = -1 ∧ (Complex.I ^ 6).im = 0 := by simp [pow_succ]
  have i8 : (Complex.I ^ 8).re = 1 ∧ (Complex.I ^ 8).im = 0 := by simp [pow_succ]
  have i10 : (Complex.I ^ 10).re = -1 ∧ (Complex.I ^ 10).im = 0 := by simp [pow_succ]
  have i12 : (Complex.I ^ 12).re = 1 ∧ (Complex.I ^ 12).im = 0 := by simp [pow_succ]
  have i14 : (Complex.I ^ 14).re = -1 ∧ (Complex.I ^ 14).im = 0 := by simp [pow_succ]
  have i16 : (Complex.I ^ 16).re = 1 ∧ (Complex.I ^ 16).im = 0 := by simp [pow_succ]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    i2, i4, i6, i8, i10, i12, i14, i16, hpow]
  simp only [Complex.mul_im, i4.1, i4.2, i6.1, i6.2, i8.1, i8.2, i10.1, i10.2, i12.1, i12.2,
    i14.1, i14.2, i16.1, i16.2, him]
  norm_num

/-- The real sine lies within the Taylor remainder of `sinSeries` on `[-1, 1]`. -/
theorem sinSeries_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - sinSeries x| ≤
      |x| ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := by
  have h := sinApprox_bound (x := (x : ℂ)) (by simpa using hx)
  have hre : ((sin (x : ℂ) - sinApprox (x : ℂ))).re = Real.sin x - sinSeries x := by
    rw [Complex.sub_re, sinApprox_re]
    have hsin : (sin (x : ℂ)).re = Real.sin x := by
      rw [← Complex.ofReal_sin, Complex.ofReal_re]
    simp [hsin]
  have hle := Complex.abs_re_le_norm (sin (x : ℂ) - sinApprox (x : ℂ))
  calc
    |Real.sin x - sinSeries x| = |((sin (x : ℂ) - sinApprox (x : ℂ))).re| := by rw [hre]
    _ ≤ ‖sin (x : ℂ) - sinApprox (x : ℂ)‖ := hle
    _ ≤ ‖(x : ℂ)‖ ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := h
    _ = |x| ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := by simp

/-- The same polynomial on the rationals, so a kernel `decide` can evaluate it. -/
def sinPoly (x : Rat) : Rat :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
    x ^ 13 / 6227020800 - x ^ 15 / 1307674368000

theorem sinPoly_coe (x : Rat) : (sinPoly x : ℝ) = sinSeries (x : ℝ) := by
  unfold sinPoly sinSeries
  push_cast
  rfl

/-- A rational input in `[-1, 1]` has its sine inside the Taylor remainder. -/
theorem sinPoly_bound (x : Rat) (hx : |(x : ℝ)| ≤ 1) :
    |Real.sin (x : ℝ) - (sinPoly x : ℝ)| ≤
      |(x : ℝ)| ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := by
  rw [sinPoly_coe]
  exact sinSeries_bound hx





end

end BotgeLean
