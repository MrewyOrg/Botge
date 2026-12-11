/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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

theorem cosApprox_re {x : ℝ} : (cosApprox (x : ℂ)).re = cosSeries x := by
  have hpow : ∀ n : ℕ, ((x : ℂ) ^ n).re = x ^ n := by
    intro n
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have him : ∀ n : ℕ, ((x : ℂ) ^ n).im = 0 := by
    intro n
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  unfold cosApprox cosSeries
  simp only [sum_range_succ, Nat.factorial]
  ring_nf
  have i2 : (Complex.I ^ 2).re = -1 ∧ (Complex.I ^ 2).im = 0 := by simp [pow_succ]
  have i4 : (Complex.I ^ 4).re = 1 ∧ (Complex.I ^ 4).im = 0 := by simp [pow_succ]
  have i6 : (Complex.I ^ 6).re = -1 ∧ (Complex.I ^ 6).im = 0 := by simp [pow_succ]
  have i8 : (Complex.I ^ 8).re = 1 ∧ (Complex.I ^ 8).im = 0 := by simp [pow_succ]
  have i10 : (Complex.I ^ 10).re = -1 ∧ (Complex.I ^ 10).im = 0 := by simp [pow_succ]
  have i12 : (Complex.I ^ 12).re = 1 ∧ (Complex.I ^ 12).im = 0 := by simp [pow_succ]
  have i14 : (Complex.I ^ 14).re = -1 ∧ (Complex.I ^ 14).im = 0 := by simp [pow_succ]
  simp only [Complex.add_re, Complex.mul_re, i2, i4, i6, i8, i10, i12, i14, hpow]
  simp only [Complex.mul_im, i4.1, i4.2, i6.1, i6.2, i8.1, i8.2, i10.1, i10.2, i12.1, i12.2,
    i14.1, i14.2, him]
  norm_num

/-- The real cosine lies within the Taylor remainder of `cosSeries` on `[-1, 1]`. -/
theorem cosSeries_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - cosSeries x| ≤
      |x| ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := by
  have h := cosApprox_bound (x := (x : ℂ)) (by simpa using hx)
  have hre : ((cos (x : ℂ) - cosApprox (x : ℂ))).re = Real.cos x - cosSeries x := by
    rw [Complex.sub_re, cosApprox_re]
    have hcos : (cos (x : ℂ)).re = Real.cos x := by
      rw [← Complex.ofReal_cos, Complex.ofReal_re]
    simp [hcos]
  have hle := Complex.abs_re_le_norm (cos (x : ℂ) - cosApprox (x : ℂ))
  calc
    |Real.cos x - cosSeries x| = |((cos (x : ℂ) - cosApprox (x : ℂ))).re| := by rw [hre]
    _ ≤ ‖cos (x : ℂ) - cosApprox (x : ℂ)‖ := hle
    _ ≤ ‖(x : ℂ)‖ ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := h
    _ = |x| ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := by simp

/-- The same cosine polynomial on the rationals. -/
def cosPoly (x : Rat) : Rat :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
    x ^ 12 / 479001600 - x ^ 14 / 87178291200

theorem cosPoly_coe (x : Rat) : (cosPoly x : ℝ) = cosSeries (x : ℝ) := by
  unfold cosPoly cosSeries
  push_cast
  rfl

/-- A rational input in `[-1, 1]` has its cosine inside the Taylor remainder. -/
theorem cosPoly_bound (x : Rat) (hx : |(x : ℝ)| ≤ 1) :
    |Real.cos (x : ℝ) - (cosPoly x : ℝ)| ≤
      |(x : ℝ)| ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) := by
  rw [cosPoly_coe]
  exact cosSeries_bound hx

/-- `sin x = 2 sin(x/2) cos(x/2)`. This brings an angle in `(1, π/2]` down to `[-1, 1]`. -/
theorem sin_double_angle (x : ℝ) :
    Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
  have h := Real.sin_two_mul (x / 2)
  have htwo : (2 : ℝ) * (x / 2) = x := by ring
  rw [htwo] at h
  simpa [mul_assoc] using h

/-- `|2ab - 2sa ca| ≤ 4e + 2e²` when both factors lie in `[-1, 1]` and within `e`. -/
theorem double_angle_error {a b sa ca e : ℝ} (ha : |a| ≤ 1) (he : 0 ≤ e)
    (hsa : |a - sa| ≤ e) (hca : |b - ca| ≤ e) (hb : |b| ≤ 1) :
    |2 * a * b - 2 * sa * ca| ≤ 4 * e + 2 * e ^ 2 := by
  have hbca : |b - ca| ≤ e := hca
  have hca_abs : |ca| ≤ 1 + e := by
    have hback : b + (ca - b) = ca := by ring
    calc
      |ca| = |b + (ca - b)| := by rw [hback]
      _ ≤ |b| + |ca - b| := abs_add_le _ _
      _ = |b| + |b - ca| := by rw [abs_sub_comm]
      _ ≤ 1 + e := by linarith
  have h1 : |a| * |b - ca| ≤ 1 * e :=
    mul_le_mul ha hbca (abs_nonneg _) (by norm_num)
  have h2 : |ca| * |a - sa| ≤ (1 + e) * e :=
    mul_le_mul hca_abs hsa (abs_nonneg _) (by linarith)
  have hprod : |a * b - sa * ca| ≤ 2 * e + e ^ 2 := by
    have hsplit : |a * (b - ca) + ca * (a - sa)| ≤ |a * (b - ca)| + |ca * (a - sa)| :=
      abs_add_le _ _
    have : |a * b - sa * ca| = |a * (b - ca) + ca * (a - sa)| := by ring_nf
    rw [this]
    have hmul : |a * (b - ca)| + |ca * (a - sa)| = |a| * |b - ca| + |ca| * |a - sa| := by
      rw [abs_mul, abs_mul]
    linarith
  have hscale : |2 * a * b - 2 * sa * ca| = 2 * |a * b - sa * ca| := by
    have : 2 * a * b - 2 * sa * ca = (2 : ℝ) * (a * b - sa * ca) := by ring
    rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- On `[-2, 2]`, one double-angle step lands in the Taylor disk `[-1, 1]`. -/
theorem sin_double_bound {x : ℝ} (hx : |x| ≤ 2) :
    let e := |x / 2| ^ 16 * ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹)
    |Real.sin x - 2 * sinSeries (x / 2) * cosSeries (x / 2)| ≤ 4 * e + 2 * e ^ 2 := by
  intro e
  have hhalf : |x / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin := sinSeries_bound hhalf
  have hcos := cosSeries_bound hhalf
  have he : 0 ≤ e := by
    dsimp [e]
    positivity
  have herr :=
    double_angle_error (a := Real.sin (x / 2)) (b := Real.cos (x / 2))
      (sa := sinSeries (x / 2)) (ca := cosSeries (x / 2)) (e := e)
      (Real.abs_sin_le_one _) he hsin hcos (Real.abs_cos_le_one _)
  rw [← sin_double_angle x] at herr
  exact herr

/-- Partial sum `∑_{i < n} x^(i+1)/(i+1)`, the series for `-log(1 - x)`. -/
def logSum : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => logSum n x + x ^ (n + 1) / (n + 1)

theorem logSum_coe (n : ℕ) (x : ℚ) :
    (logSum n x : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1) := by
  induction n with
  | zero => simp [logSum]
  | succ n ih =>
    simp only [logSum, Finset.sum_range_succ]
    push_cast [ih]
    ring

/-- `log(1 - x)` stays within Mathlib's Taylor remainder on `(-1, 1)`. -/
theorem log_series_bound {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    |(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + Real.log (1 - x)| ≤
      |x| ^ (n + 1) / (1 - |x|) :=
  Real.abs_log_sub_add_sum_range_le hx n

/-- The rational partial sum has the same remainder. -/
theorem logSum_bound (x : ℚ) (n : ℕ) (hx : |(x : ℝ)| < 1) :
    |(logSum n x : ℝ) + Real.log (1 - (x : ℝ))| ≤
      |(x : ℝ)| ^ (n + 1) / (1 - |(x : ℝ)|) := by
  rw [logSum_coe]
  exact log_series_bound hx n

/-- On `|x| ≤ 1/2` the degree-40 remainder is at most `2⁻⁴⁰`. -/
theorem logSum_half_bound (x : ℚ) (hx : |(x : ℝ)| ≤ 1 / 2) :
    |(logSum 40 x : ℝ) + Real.log (1 - (x : ℝ))| ≤ (2 : ℝ)⁻¹ ^ 40 := by
  have habs : |(x : ℝ)| < 1 := lt_of_le_of_lt hx (by norm_num)
  have h := logSum_bound x 40 habs
  have hden : (1 : ℝ) / 2 ≤ 1 - |(x : ℝ)| := by linarith
  have hpow : |(x : ℝ)| ^ 41 ≤ (1 / 2 : ℝ) ^ 41 :=
    pow_le_pow_left₀ (abs_nonneg _) hx 41
  have hdiv : |(x : ℝ)| ^ 41 / (1 - |(x : ℝ)|) ≤ ((1 / 2 : ℝ) ^ 41) / (1 / 2) := by
    refine div_le_div₀ (by positivity) hpow ?_ hden
    linarith
  have hsimp : ((1 / 2 : ℝ) ^ 41) / (1 / 2) = (2 : ℝ)⁻¹ ^ 40 := by norm_num
  have hpow41 : |(x : ℝ)| ^ (40 + 1) = |(x : ℝ)| ^ 41 := rfl
  rw [hpow41] at h
  linarith

/-- Rescale a positive number by a power of two before taking `log`. -/
theorem log_rescale {q : ℝ} {k : ℕ} (hq : 0 < q) :
    Real.log (q * (2 : ℝ) ^ k) = Real.log q + (k : ℝ) * Real.log 2 := by
  rw [Real.log_mul hq.ne' (by positivity), Real.log_pow]

/-- Nine-decimal bounds on `log 2`. -/
theorem log_two_d9 : (6931471803 / 10000000000 : ℝ) < Real.log 2 ∧
    Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
  constructor
  · have h := Real.log_two_gt_d9
    have heq : (0.6931471803 : ℝ) = 6931471803 / 10000000000 := by norm_num
    rwa [heq] at h
  · have h := Real.log_two_lt_d9
    have heq : (0.6931471808 : ℝ) = 6931471808 / 10000000000 := by norm_num
    rwa [heq] at h

/-- Twenty-decimal bounds on `π`. -/
theorem pi_d20 : (314159265358979323846 / 100000000000000000000 : ℝ) < Real.pi ∧
    Real.pi < (314159265358979323847 / 100000000000000000000 : ℝ) := by
  constructor
  · have h := Real.pi_gt_d20
    have heq : (3.14159265358979323846 : ℝ) =
        314159265358979323846 / 100000000000000000000 := by norm_num
    rwa [heq] at h
  · have h := Real.pi_lt_d20
    have heq : (3.14159265358979323847 : ℝ) =
        314159265358979323847 / 100000000000000000000 := by norm_num
    rwa [heq] at h

/-- `sin(π(1 - t)) = sin(π t)`, folding `(1/2, 1]` into `[0, 1/2]`. -/
theorem sin_pi_reflect (t : ℝ) : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
  rw [mul_sub, mul_one, Real.sin_pi_sub]

/-- Sine is odd, so a negative multiple of `π` flips sign. -/
theorem sin_pi_neg (t : ℝ) : Real.sin (Real.pi * -t) = -Real.sin (Real.pi * t) := by
  rw [mul_neg, Real.sin_neg]

/-- Lower and upper nine-decimal bounds of `log 2`, as rationals. -/
def logTwoLo : ℚ := 6931471803 / 10000000000

/-- Upper nine-decimal bound of `log 2`, as a rational. -/
def logTwoHi : ℚ := 6931471808 / 10000000000

theorem log_two_bounds_rat : logTwoLo < Real.log 2 ∧ Real.log 2 < logTwoHi := by
  have h := log_two_d9
  have hlo : (logTwoLo : ℝ) = 6931471803 / 10000000000 := by norm_num [logTwoLo]
  have hhi : (logTwoHi : ℝ) = 6931471808 / 10000000000 := by norm_num [logTwoHi]
  rw [hlo, hhi]
  exact h

/-- `log₂ q` for `q * 2^k ∈ [1/2, 1]`, from the degree-40 series of `log(1 - y)`. -/
theorem log2_rescale (q : ℚ) (k : ℕ) (y : ℚ) (hq : (0 : ℝ) < q)
    (hy : (y : ℝ) = 1 - (q : ℝ) * (2 : ℝ) ^ k) (hyabs : |(y : ℝ)| ≤ 1 / 2) :
    |Real.log (q : ℝ) / Real.log 2 -
        ((-(logSum 40 y) : ℝ) - (k : ℝ) * Real.log 2) / Real.log 2| ≤
      (2 : ℝ)⁻¹ ^ 40 / Real.log 2 := by
  have hseries := logSum_half_bound y hyabs
  have hscale := log_rescale (q := (q : ℝ)) (k := k) hq
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrewrite : Real.log (q : ℝ) = Real.log (1 - (y : ℝ)) - (k : ℝ) * Real.log 2 := by
    have hy' : (q : ℝ) * (2 : ℝ) ^ k = 1 - (y : ℝ) := by
      rw [hy]
      ring
    have hadd : Real.log (q : ℝ) + (k : ℝ) * Real.log 2 = Real.log (1 - (y : ℝ)) := by
      rw [← hscale, hy']
    linarith
  have hdiff : |Real.log (q : ℝ) - ((-(logSum 40 y) : ℝ) - (k : ℝ) * Real.log 2)| ≤
      (2 : ℝ)⁻¹ ^ 40 := by
    rw [hrewrite]
    have hinside : Real.log (1 - (y : ℝ)) - (k : ℝ) * Real.log 2 -
          ((-(logSum 40 y) : ℝ) - (k : ℝ) * Real.log 2) =
        (logSum 40 y : ℝ) + Real.log (1 - (y : ℝ)) := by
      ring
    rw [hinside]
    exact hseries
  rw [← sub_div, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hdiff hpos.le

/-- `|x^2 - a^2| ≤ (2|a| + e) e` when `|x - a| ≤ e`. -/
theorem sq_abs_error {x a e : ℝ} (h : |x - a| ≤ e) (he : 0 ≤ e) :
    |x ^ 2 - a ^ 2| ≤ (2 * |a| + e) * e := by
  have hdiff : x ^ 2 - a ^ 2 = (x - a) * (x + a) := by ring
  have hsum : |x + a| ≤ |x - a| + 2 * |a| := by
    have : x + a = (x - a) + 2 * a := by ring
    rw [this]
    have hadd := abs_add_le (x - a) (2 * a)
    have htwo : |2 * a| = 2 * |a| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [hdiff, abs_mul]
  nlinarith [abs_nonneg (x - a), abs_nonneg a]

/-- Quotient bounds when the numerator and denominator lie in positive intervals. -/
theorem div_interval {u v a b eu ev : ℝ} (hu : |u - a| ≤ eu) (hv : |v - b| ≤ ev)
    (hpos : ev < b) (heu : 0 ≤ eu) (hev : 0 ≤ ev) (ha : eu ≤ a) :
    (a - eu) / (b + ev) ≤ u / v ∧ u / v ≤ (a + eu) / (b - ev) := by
  have hu' : a - eu ≤ u ∧ u ≤ a + eu := by rw [abs_le] at hu; constructor <;> linarith
  have hv' : b - ev ≤ v ∧ v ≤ b + ev := by rw [abs_le] at hv; constructor <;> linarith
  have hb_lo : 0 < b - ev := by linarith
  have hb_hi : 0 < b + ev := by linarith
  have hvpos : 0 < v := by linarith
  have hlo_nonneg : 0 ≤ a - eu := by linarith
  have hhi_nonneg : 0 ≤ a + eu := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hb_hi hvpos]
    have h1 : (a - eu) * v ≤ (a - eu) * (b + ev) :=
      mul_le_mul_of_nonneg_left hv'.2 hlo_nonneg
    have h2 : (a - eu) * (b + ev) ≤ u * (b + ev) :=
      mul_le_mul_of_nonneg_right hu'.1 hb_hi.le
    linarith
  · rw [div_le_div_iff₀ hvpos hb_lo]
    have h1 : u * (b - ev) ≤ (a + eu) * (b - ev) :=
      mul_le_mul_of_nonneg_right hu'.2 hb_lo.le
    have h2 : (a + eu) * (b - ev) ≤ (a + eu) * v :=
      mul_le_mul_of_nonneg_left hv'.1 hhi_nonneg
    linarith

/-- Lower twenty-decimal bound of `π`, as a rational. -/
def piLo : ℚ := 314159265358979323846 / 100000000000000000000

/-- Upper twenty-decimal bound of `π`, as a rational. -/
def piHi : ℚ := 314159265358979323847 / 100000000000000000000

theorem pi_bounds_rat (t : ℚ) (ht : 0 ≤ t) :
    (t : ℝ) * piLo ≤ (t : ℝ) * Real.pi ∧ (t : ℝ) * Real.pi ≤ (t : ℝ) * piHi := by
  have hpi := pi_d20
  have hlo : (piLo : ℝ) = 314159265358979323846 / 100000000000000000000 := by
    norm_num [piLo]
  have hhi : (piHi : ℝ) = 314159265358979323847 / 100000000000000000000 := by
    norm_num [piHi]
  rw [hlo, hhi]
  constructor
  · exact mul_le_mul_of_nonneg_left hpi.1.le (by exact_mod_cast ht)
  · exact mul_le_mul_of_nonneg_left hpi.2.le (by exact_mod_cast ht)

/-- Uniform remainder on `[-1, 1]`: `|x| ^ 16 ≤ 1`, so the error is at most `17 / (16! * 16)`. -/
def unitRem : ℚ := 17 / (Nat.factorial 16 * 16)

/-- Error of one double-angle step whose midpoint is known to `10⁻¹⁴`. -/
def angleErr : ℚ :=
  4 * (1 / 100000000000000 + unitRem) + 2 * (1 / 100000000000000 + unitRem) ^ 2

/-- A polynomial enclosure and the double-angle remainder put `sin(π t)` in an interval. -/
theorem sin_interval {t mid lo hi : ℚ}
    (henc : |Real.sin (Real.pi * (t : ℝ)) -
        2 * (sinPoly mid : ℝ) * (cosPoly mid : ℝ)| ≤ angleErr)
    (hlo : lo ≤ 2 * sinPoly mid * cosPoly mid)
    (hhi : 2 * sinPoly mid * cosPoly mid ≤ hi) :
    lo - angleErr ≤ Real.sin (Real.pi * (t : ℝ)) ∧
      Real.sin (Real.pi * (t : ℝ)) ≤ hi + angleErr := by
  have hlo' : (lo : ℝ) ≤ 2 * (sinPoly mid : ℝ) * (cosPoly mid : ℝ) := by exact_mod_cast hlo
  have hhi' : 2 * (sinPoly mid : ℝ) * (cosPoly mid : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  rw [abs_le] at henc
  constructor <;> linarith

theorem sinPoly_unit (x : ℚ) (hx : |(x : ℝ)| ≤ 1) :
    |Real.sin (x : ℝ) - (sinPoly x : ℝ)| ≤ unitRem := by
  have h := sinPoly_bound x hx
  have hpow : |(x : ℝ)| ^ 16 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have hC : 0 ≤ (Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow hC
  have hconst :
      (Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹ = unitRem := by
    norm_num [unitRem]
  linarith

theorem cosPoly_unit (x : ℚ) (hx : |(x : ℝ)| ≤ 1) :
    |Real.cos (x : ℝ) - (cosPoly x : ℝ)| ≤ unitRem := by
  have h := cosPoly_bound x hx
  have hpow : |(x : ℝ)| ^ 16 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have hC : 0 ≤ (Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow hC
  have hconst :
      (Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹ = unitRem := by
    norm_num [unitRem]
  linarith

/-- `sin(π t)` for `t ≥ 0`, from one double-angle step at a rational midpoint of `π t / 2`.
    Callers keep `t ≤ 1/2`, so that midpoint lies in `[-1, 1]`. -/
theorem sin_pi_double (t mid δ : ℚ) (ht0 : 0 ≤ t) (hm : |(mid : ℝ)| ≤ 1)
    (hδ : 0 ≤ (δ : ℝ)) (hlo : mid - δ ≤ t / 2 * piLo) (hhi : t / 2 * piHi ≤ mid + δ) :
    |Real.sin (Real.pi * (t : ℝ)) - 2 * (sinPoly mid : ℝ) * (cosPoly mid : ℝ)| ≤
      4 * (δ + unitRem) + 2 * (δ + unitRem) ^ 2 := by
  have ht2 : 0 ≤ t / 2 := by positivity
  have hpi := pi_bounds_rat (t / 2) ht2
  have hhalf_lo : (mid : ℝ) - δ ≤ Real.pi * (t / 2 : ℝ) := by
    have hcast : ((mid - δ : ℚ) : ℝ) ≤ (t / 2 * piLo : ℝ) := by exact_mod_cast hlo
    have : (t / 2 : ℝ) * piLo ≤ Real.pi * (t / 2 : ℝ) := by simpa [mul_comm] using hpi.1
    push_cast at hcast
    linarith
  have hhalf_hi : Real.pi * (t / 2 : ℝ) ≤ (mid : ℝ) + δ := by
    have hcast : ((t / 2 * piHi : ℚ) : ℝ) ≤ (mid + δ : ℚ) := by exact_mod_cast hhi
    have : Real.pi * (t / 2 : ℝ) ≤ (t / 2 : ℝ) * piHi := by simpa [mul_comm] using hpi.2
    push_cast at hcast
    linarith
  have hdist : |Real.pi * (t / 2 : ℝ) - mid| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith
  have hsin := sinPoly_unit mid hm
  have hcos := cosPoly_unit mid hm
  have hsin' : |Real.sin (Real.pi * (t / 2 : ℝ)) - (sinPoly mid : ℝ)| ≤ δ + unitRem := by
    have hlip := Real.abs_sin_sub_sin_le (Real.pi * (t / 2 : ℝ)) (mid : ℝ)
    have hsplit : |Real.sin (Real.pi * (t / 2 : ℝ)) - (sinPoly mid : ℝ)| ≤
        |Real.sin (Real.pi * (t / 2 : ℝ)) - Real.sin (mid : ℝ)| +
          |Real.sin (mid : ℝ) - (sinPoly mid : ℝ)| := by
      have : Real.sin (Real.pi * (t / 2 : ℝ)) - (sinPoly mid : ℝ) =
          (Real.sin (Real.pi * (t / 2 : ℝ)) - Real.sin (mid : ℝ)) +
            (Real.sin (mid : ℝ) - (sinPoly mid : ℝ)) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have hcos' : |Real.cos (Real.pi * (t / 2 : ℝ)) - (cosPoly mid : ℝ)| ≤ δ + unitRem := by
    have hlip := Real.abs_cos_sub_cos_le (Real.pi * (t / 2 : ℝ)) (mid : ℝ)
    have hsplit : |Real.cos (Real.pi * (t / 2 : ℝ)) - (cosPoly mid : ℝ)| ≤
        |Real.cos (Real.pi * (t / 2 : ℝ)) - Real.cos (mid : ℝ)| +
          |Real.cos (mid : ℝ) - (cosPoly mid : ℝ)| := by
      have : Real.cos (Real.pi * (t / 2 : ℝ)) - (cosPoly mid : ℝ) =
          (Real.cos (Real.pi * (t / 2 : ℝ)) - Real.cos (mid : ℝ)) +
            (Real.cos (mid : ℝ) - (cosPoly mid : ℝ)) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have htwo : Real.sin (Real.pi * (t : ℝ)) =
      2 * Real.sin (Real.pi * (t / 2 : ℝ)) * Real.cos (Real.pi * (t / 2 : ℝ)) := by
    have h := sin_double_angle (Real.pi * (t : ℝ))
    have harg : Real.pi * (t : ℝ) / 2 = Real.pi * (t / 2 : ℝ) := by
      ring
    simpa [harg] using h
  have herr :=
    double_angle_error (a := Real.sin (Real.pi * (t / 2 : ℝ)))
      (b := Real.cos (Real.pi * (t / 2 : ℝ))) (sa := (sinPoly mid : ℝ))
      (ca := (cosPoly mid : ℝ)) (e := (δ : ℝ) + unitRem) (Real.abs_sin_le_one _)
      (by
        have hrem : (0 : ℝ) ≤ unitRem := by norm_num [unitRem]
        linarith) hsin' hcos' (Real.abs_cos_le_one _)
  rw [htwo]
  exact herr

/-- Squaring a nonnegative sine interval. -/
theorem sin_sq_bounds {t lo hi : ℚ}
    (h : (lo : ℝ) - angleErr ≤ Real.sin (Real.pi * (t : ℝ)) ∧
      Real.sin (Real.pi * (t : ℝ)) ≤ (hi : ℝ) + angleErr)
    (hpos : angleErr ≤ lo) :
    ((lo : ℝ) - angleErr) ^ 2 ≤ Real.sin (Real.pi * (t : ℝ)) ^ 2 ∧
      Real.sin (Real.pi * (t : ℝ)) ^ 2 ≤ ((hi : ℝ) + angleErr) ^ 2 := by
  have h0 : (0 : ℝ) ≤ (lo : ℝ) - angleErr := by
    have : (angleErr : ℝ) ≤ lo := by exact_mod_cast hpos
    linarith
  constructor
  · exact pow_le_pow_left₀ h0 h.1 2
  · exact pow_le_pow_left₀ (le_trans h0 h.1) h.2 2

/-- An integer shift does not change `sin²(π(d - s))`. -/
theorem sin_sq_sub_nat (d : ℕ) (s : ℝ) :
    Real.sin (Real.pi * ((d : ℝ) - s)) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
  have harg : Real.pi * ((d : ℝ) - s) = (d : ℤ) * Real.pi - Real.pi * s := by
    push_cast
    ring
  have hsquare : ((-1 : ℝ) ^ ((2 : ℕ) : ℤ)) = 1 := by
    rw [zpow_natCast, pow_two]
    ring
  have hsign : ((-1 : ℝ) ^ (d : ℤ)) ^ 2 = 1 := by
    rw [(zpow_natCast ((-1 : ℝ) ^ (d : ℤ)) 2).symm, ← zpow_mul]
    rw [show (d : ℤ) * ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (d : ℤ) by ring]
    rw [zpow_mul, hsquare, one_zpow]
  rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow, hsign, one_mul]

/-- Reflection through `1` preserves `sin²(π ·)`. -/
theorem sin_sq_one_sub (x : ℝ) :
    Real.sin (Real.pi * (1 - x)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  have : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
  rw [this, Real.sin_pi_sub]

/-- Reflection through `2` preserves `sin²(π ·)`. -/
theorem sin_sq_two_sub (x : ℝ) :
    Real.sin (Real.pi * (2 - x)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  have harg : Real.pi * (2 - x) = 2 * Real.pi - Real.pi * x := by ring
  rw [harg, Real.sin_two_pi_sub, neg_sq]

/-- A shift by an even integer preserves `sin²(π ·)`. -/
theorem sin_sq_add_two_int (x : ℝ) (k : ℤ) :
    Real.sin (Real.pi * (x + 2 * k)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  have harg : Real.pi * (x + 2 * (k : ℝ)) = Real.pi * x + (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Casting a quotient of squares commutes with the arithmetic. -/
theorem rat_cast_sq_quot (a b c d : ℚ) :
    ((((a - b) ^ 2 / (c * (d + b) ^ 2) : ℚ) : ℝ)) =
      ((a : ℝ) - b) ^ 2 / ((c : ℝ) * (((d : ℝ) + b) ^ 2)) := by
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_add]

/-- The same identity with the error subtracted in the denominator. -/
theorem rat_cast_sq_quot_sub (a b c d : ℚ) :
    ((((a + b) ^ 2 / (c * (d - b) ^ 2) : ℚ) : ℝ)) =
      ((a : ℝ) + b) ^ 2 / ((c : ℝ) * (((d : ℝ) - b) ^ 2)) := by
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub]

/-- Quotient bounds for a positive constant times two positive squares. -/
theorem sq_quot_bounds {num den nlo nhi dlo dhi c : ℝ}
    (hnum : nlo ≤ num ∧ num ≤ nhi) (hden : dlo ≤ den ∧ den ≤ dhi)
    (hc : 0 < c) (hdlo : 0 < dlo) (hnlo : 0 ≤ nlo) :
    nlo / (c * dhi) ≤ num / (c * den) ∧ num / (c * den) ≤ nhi / (c * dlo) := by
  have hdhi : 0 < dhi := lt_of_lt_of_le hdlo (le_trans hden.1 hden.2)
  have hden_pos : 0 < den := lt_of_lt_of_le hdlo hden.1
  have hc_hi : 0 < c * dhi := mul_pos hc hdhi
  have hc_lo : 0 < c * dlo := mul_pos hc hdlo
  have hc_den : 0 < c * den := mul_pos hc hden_pos
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hc_hi hc_den]
    have hleft : nlo * den ≤ num * dhi := by
      have h1 : nlo * den ≤ nlo * dhi := mul_le_mul_of_nonneg_left hden.2 hnlo
      have h2 : nlo * dhi ≤ num * dhi := mul_le_mul_of_nonneg_right hnum.1 hdhi.le
      linarith
    have hscale : nlo * (c * den) = c * (nlo * den) ∧ num * (c * dhi) = c * (num * dhi) := by
      constructor <;> ring
    rw [hscale.1, hscale.2]
    exact mul_le_mul_of_nonneg_left hleft hc.le
  · rw [div_le_div_iff₀ hc_den hc_lo]
    have hnhi : 0 ≤ nhi := le_trans hnlo (le_trans hnum.1 hnum.2)
    have hleft : num * dlo ≤ nhi * den := by
      have h1 : num * dlo ≤ nhi * dlo := mul_le_mul_of_nonneg_right hnum.2 hdlo.le
      have h2 : nhi * dlo ≤ nhi * den := mul_le_mul_of_nonneg_left hden.1 hnhi
      linarith
    have hscale : num * (c * dlo) = c * (num * dlo) ∧ nhi * (c * den) = c * (nhi * den) := by
      constructor <;> ring
    rw [hscale.1, hscale.2]
    exact mul_le_mul_of_nonneg_left hleft hc.le

end

end BotgeLean
