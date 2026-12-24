/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.HarmonicWallPoisson
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two-Dimensional `A₂` Lattice Theta Function, Poisson Summation, and `D_φ` Operator

Develops the analytic core for the `SU(3)` heat-kernel instanton expansion without `SchwartzMap`:
1. `A₂` Cartan invariants `a2NormSq`, `a2RootProd`, `a2Poly`, and master theta series `a2Theta`.
2. Exact 2D `A₂` Poisson summation `a2Theta_poisson` via two applications of Mathlib's 1D
   `Complex.tsum_exp_neg_quadratic` and a unimodular bijection on `ℤ × ℤ`.
3. Iterative 1D directional differential operator `dPhi3 = ∂₂ ∘ ∂₁ ∘ (∂₁ - ∂₂)` and termwise
   differentiation of both sides up to order 6 (`dPhi3_a2Theta_eq_dual` and
   `dPhi3_sq_a2Theta_eq_dual`).
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter Topology

/-! ### Part 1: `A₂` Quadratic Form, Root Product, and Master Theta Function -/

/-- `A₂` Cartan squared norm `‖y‖² = 2(y₁² + y₁ y₂ + y₂²) = y₁² + y₂² + (-y₁ - y₂)²`. -/
def a2NormSq (y₁ y₂ : ℝ) : ℝ :=
  2 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)

/-- `A₂` positive-root product `P(y) = (y₁ - y₂)(2 y₁ + y₂)(y₁ + 2 y₂)`. -/
def a2RootProd (y₁ y₂ : ℝ) : ℝ :=
  (y₁ - y₂) * (2 * y₁ + y₂) * (y₁ + 2 * y₂)

/-- Sixth-order heat-kernel polynomial appearing in the center-twisted `SU(3)` sphere sum. -/
def a2Poly (t y₁ y₂ : ℝ) : ℝ :=
  6 * t ^ 3 - 18 * t ^ 2 * a2NormSq y₁ y₂ + 9 * t * a2NormSq y₁ y₂ ^ 2 -
    4 * a2RootProd y₁ y₂ ^ 2

theorem a2NormSq_nonneg (y₁ y₂ : ℝ) : 0 ≤ a2NormSq y₁ y₂ := by
  unfold a2NormSq; nlinarith [sq_nonneg (y₁ + y₂), sq_nonneg y₁, sq_nonneg y₂]

theorem a2NormSq_ge_sum_sq (y₁ y₂ : ℝ) : y₁ ^ 2 + y₂ ^ 2 ≤ a2NormSq y₁ y₂ := by
  unfold a2NormSq; nlinarith [sq_nonneg (y₁ + y₂)]

theorem a2NormSq_disc_identity (y₁ y₂ : ℝ) :
    2 * a2NormSq y₁ y₂ ^ 3 - 4 * a2RootProd y₁ y₂ ^ 2 =
      108 * (y₁ * y₂ * (-(y₁ + y₂))) ^ 2 := by
  unfold a2NormSq a2RootProd; ring

theorem a2RootProd_sq_le (y₁ y₂ : ℝ) : 4 * a2RootProd y₁ y₂ ^ 2 ≤ 2 * a2NormSq y₁ y₂ ^ 3 := by
  linarith [a2NormSq_disc_identity y₁ y₂, sq_nonneg (y₁ * y₂ * (-(y₁ + y₂)))]

/-- Spectral-side summand of the `A₂` theta series. -/
noncomputable def a2ThetaTerm (t φ₁ φ₂ : ℝ) (ab : ℤ × ℤ) : ℂ :=
  Complex.exp (-((t : ℂ) / 6) * (((ab.1 ^ 2 + ab.1 * ab.2 + ab.2 ^ 2 : ℤ) : ℝ) : ℂ) +
    Complex.I * (((ab.1 : ℝ) * φ₁ + (ab.2 : ℝ) * (φ₁ + φ₂) : ℝ) : ℂ))

/-- Master `A₂` lattice theta series
`Θ(t; φ₁, φ₂) = ∑_{a,b ∈ ℤ} exp(-(t/6)(a²+ab+b²) + i(a φ₁ + b(φ₁+φ₂)))`. -/
noncomputable def a2Theta (t φ₁ φ₂ : ℝ) : ℂ :=
  ∑' ab : ℤ × ℤ, a2ThetaTerm t φ₁ φ₂ ab

/-- Dual-side Gaussian summand `exp(-‖φ + 2π k‖² / t)`. -/
noncomputable def a2DualTerm (t φ₁ φ₂ : ℝ) (k : ℤ × ℤ) : ℂ :=
  Complex.exp (-(a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t : ℝ))

private theorem quad_int_ge_half_sum_sq (a b : ℤ) :
    ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / 2 ≤ (a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2 := by
  nlinarith [sq_nonneg ((a : ℝ) + b)]

private theorem summable_int_poly_exp_neg {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Summable (fun n : ℤ => |(n : ℝ)| ^ d * Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun m : ℕ => (m : ℝ) ^ d * Real.exp (-c * (m : ℝ) ^ 2)) := by
    have hgeom : Summable (fun m : ℕ => Real.exp (-(c / 2) * (m : ℝ))) := by
      have : (fun m : ℕ => Real.exp (-(c / 2) * (m : ℝ))) =
          fun m => (Real.exp (-(c / 2))) ^ m := by
        ext m; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this]
      exact summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))
    have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ d * Real.exp (-(c / 2) * (m : ℝ)))
        atTop (nhds 0) := by
      have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
        (Filter.Tendsto.const_mul_atTop (by linarith : 0 < c / 2) tendsto_natCast_atTop_atTop)
      have ht' := ht.const_mul ((c / 2) ^ d)⁻¹
      rw [mul_zero] at ht'
      refine ht'.congr fun m => ?_
      dsimp only [Function.comp_def]
      rw [mul_pow]; field_simp [show c / 2 ≠ 0 by linarith]
    obtain ⟨M, hM⟩ := hlim.bddAbove_range
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (hgeom.mul_left (max M 1))
    have hsq : -(c * (m : ℝ) ^ 2) ≤ -(c * (m : ℝ)) := by
      have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        rcases m with _ | m'
        · norm_num
        · push_cast; nlinarith
      nlinarith
    calc (m : ℝ) ^ d * Real.exp (-c * (m : ℝ) ^ 2)
        ≤ (m : ℝ) ^ d * Real.exp (-c * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = ((m : ℝ) ^ d * Real.exp (-(c / 2) * (m : ℝ))) * Real.exp (-(c / 2) * (m : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ max M 1 * Real.exp (-(c / 2) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right ((hM ⟨m, rfl⟩).trans (le_max_left _ _)) (Real.exp_pos _).le
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat.congr fun m => by simp, hnat.congr fun m => by simp [abs_neg]⟩

theorem summable_a2Theta_poly {t : ℝ} (ht : 0 < t) (d₁ d₂ : ℕ) :
    Summable (fun ab : ℤ × ℤ =>
      |(ab.1 : ℝ)| ^ d₁ * |(ab.2 : ℝ)| ^ d₂ *
        Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + (ab.1 : ℝ) * ab.2 + (ab.2 : ℝ) ^ 2))) := by
  have h1 := summable_int_poly_exp_neg (by positivity : 0 < t / 12) d₁
  have h2 := summable_int_poly_exp_neg (by positivity : 0 < t / 12) d₂
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ab => ?_)
    (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity))
  have hq := quad_int_ge_half_sum_sq ab.1 ab.2
  have hexp : Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + ab.1 * ab.2 + ab.2 ^ 2)) ≤
      Real.exp (-(t / 12) * (ab.1 : ℝ) ^ 2) * Real.exp (-(t / 12) * (ab.2 : ℝ) ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc _ ≤ (|(ab.1 : ℝ)| ^ d₁ * |(ab.2 : ℝ)| ^ d₂) *
          (Real.exp (-(t / 12) * (ab.1 : ℝ) ^ 2) * Real.exp (-(t / 12) * (ab.2 : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

theorem norm_a2ThetaTerm (t φ₁ φ₂ : ℝ) (ab : ℤ × ℤ) :
    ‖a2ThetaTerm t φ₁ φ₂ ab‖ =
      Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + (ab.1 : ℝ) * ab.2 + (ab.2 : ℝ) ^ 2)) := by
  unfold a2ThetaTerm; rw [Complex.norm_exp]; congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
    mul_zero, sub_zero, add_zero]
  push_cast; ring

theorem summable_a2ThetaTerm {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    Summable (a2ThetaTerm t φ₁ φ₂) :=
  Summable.of_norm_bounded (summable_a2Theta_poly ht 0 0) fun ab => by
    simp [norm_a2ThetaTerm]

private theorem norm_shifted_int_sq_ge {x : ℝ} {M : ℝ} (hx : |x| ≤ M) (n : ℤ) :
    (2 * Real.pi * (n : ℝ)) ^ 2 / 2 - M ^ 2 ≤ (x + 2 * Real.pi * (n : ℝ)) ^ 2 := by
  have h1 : x ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  nlinarith [sq_nonneg (2 * x + 2 * Real.pi * (n : ℝ))]

theorem summable_a2Dual_poly {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (d₁ d₂ : ℕ) :
    Summable (fun k : ℤ × ℤ =>
      (M + 2 * Real.pi * |(k.1 : ℝ)|) ^ d₁ * (M + 2 * Real.pi * |(k.2 : ℝ)|) ^ d₂ *
        Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
          ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / t)) := by
  have h1d : ∀ d : ℕ, Summable (fun n : ℤ =>
      (M + 2 * Real.pi * |(n : ℝ)|) ^ d *
        Real.exp (-(2 * Real.pi ^ 2 / t) * (n : ℝ) ^ 2)) := fun d => by
    have hsum : ∀ j : ℕ, Summable (fun n : ℤ =>
        M ^ (d - j) * (2 * Real.pi) ^ j * (|(n : ℝ)| ^ j *
          Real.exp (-(2 * Real.pi ^ 2 / t) * (n : ℝ) ^ 2))) := fun j =>
      (summable_int_poly_exp_neg (by positivity) j).mul_left _
    have htot := summable_sum (s := Finset.range (d + 1)) fun j _ =>
      (hsum j).mul_left (Nat.choose d j : ℝ)
    refine htot.congr fun n => ?_
    rw [show M + 2 * Real.pi * |(n : ℝ)| = 2 * Real.pi * |(n : ℝ)| + M by ring, add_pow,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  have hmul := (h1d d₁).mul_of_nonneg (h1d d₂) (fun _ => by positivity) (fun _ => by positivity)
  refine (hmul.mul_left (Real.exp (2 * M ^ 2 / t))).congr fun k => ?_
  have hexp : Real.exp (2 * M ^ 2 / t) *
        Real.exp (-(2 * Real.pi ^ 2 / t) * (k.1 : ℝ) ^ 2) *
        Real.exp (-(2 * Real.pi ^ 2 / t) * (k.2 : ℝ) ^ 2) =
      Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
        ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [← hexp]; ring

theorem norm_a2DualTerm_le {t M φ₁ φ₂ : ℝ} (ht : 0 < t) (h1 : |φ₁| ≤ M) (h2 : |φ₂| ≤ M)
    (k : ℤ × ℤ) :
    ‖a2DualTerm t φ₁ φ₂ k‖ ≤
      Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
        ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / t) := by
  unfold a2DualTerm
  rw [← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re]
  refine Real.exp_le_exp.mpr ?_
  have hs := a2NormSq_ge_sum_sq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2)
  have b1 := norm_shifted_int_sq_ge h1 k.1
  have b2 := norm_shifted_int_sq_ge h2 k.2
  rw [show -((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
      ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / t =
    -(((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
      ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / t) by ring]
  exact neg_le_neg (div_le_div_of_nonneg_right (by linarith) ht.le)

theorem summable_a2DualTerm {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    Summable (a2DualTerm t φ₁ φ₂) :=
  Summable.of_norm_bounded (summable_a2Dual_poly ht (by positivity : 0 ≤ max |φ₁| |φ₂|) 0 0)
    fun k => by
      simpa using norm_a2DualTerm_le ht (le_max_left _ _) (le_max_right _ _) k

/-! ### Part 2: 2D `A₂` Poisson Summation via Two 1D Quadratic Calls -/

private def a2DualEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.1, p.1 - p.2)
  invFun q := (-q.1, -q.1 - q.2)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv q := by ext <;> dsimp <;> omega

private theorem csqrt_ofReal_pos {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]; push_cast; rfl

/-- Exact 2D `A₂` Poisson summation identity proved from two 1D applications of
`Complex.tsum_exp_neg_quadratic`. -/
theorem a2Theta_poisson {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    a2Theta t φ₁ φ₂ =
      ((4 * Real.sqrt 3 * Real.pi / t : ℝ) : ℂ) * ∑' k : ℤ × ℤ, a2DualTerm t φ₁ φ₂ k := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hs_ab := summable_a2ThetaTerm ht φ₁ φ₂
  have hs_a : ∀ b : ℤ, Summable (fun a : ℤ => a2ThetaTerm t φ₁ φ₂ (a, b)) :=
    fun b => hs_ab.comp_injective fun _ _ h => congrArg Prod.fst h
  unfold a2Theta
  rw [show (∑' ab : ℤ × ℤ, a2ThetaTerm t φ₁ φ₂ ab) =
      ∑' b : ℤ, ∑' a : ℤ, a2ThetaTerm t φ₁ φ₂ (a, b) from
    (hs_ab.tsum_prod' (fun a => hs_ab.comp_injective fun _ _ h => congrArg Prod.snd h)).symm |>
      fun _ => by
        let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodComm ℤ ℤ
        rw [← e.tsum_eq]
        exact (hs_ab.comp_injective e.injective).tsum_prod' fun b => hs_a b]
  have hstep1 : ∀ b : ℤ,
      ∑' a : ℤ, a2ThetaTerm t φ₁ φ₂ (a, b) =
        ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) *
          ∑' k₁ : ℤ,
            Complex.exp (((-(3 / (2 * t)) * (2 * Real.pi * k₁ - φ₁) ^ 2 : ℝ) : ℂ) -
              ((t / 8 : ℝ) : ℂ) * (b : ℂ) ^ 2 +
              Complex.I * (((Real.pi * k₁ + φ₁ / 2 + φ₂ : ℝ) : ℂ) * (b : ℂ))) := by
    intro b
    let ap : ℂ := ((t / (6 * Real.pi) : ℝ) : ℂ)
    let bp : ℂ := (Complex.I * (φ₁ : ℂ) - ((t : ℂ) / 6) * (b : ℂ)) / (2 * (Real.pi : ℂ))
    have hap : 0 < ap.re := by dsimp [ap]; positivity
    have hps := Complex.tsum_exp_neg_quadratic hap bp
    have hLHS : ∀ a : ℤ, a2ThetaTerm t φ₁ φ₂ (a, b) =
        Complex.exp (-((t : ℂ) / 6) * (b : ℂ) ^ 2 + Complex.I * (b : ℂ) * ((φ₁ : ℂ) + φ₂)) *
          Complex.exp (-Real.pi * ap * (a : ℂ) ^ 2 + 2 * Real.pi * bp * (a : ℂ)) := fun a => by
      unfold a2ThetaTerm; rw [← Complex.exp_add]; congr 1
      dsimp [ap, bp]; push_cast; field_simp [hpiC]; ring
    have hRHS : ∀ k₁ : ℤ,
        Complex.exp (-((t : ℂ) / 6) * (b : ℂ) ^ 2 + Complex.I * (b : ℂ) * ((φ₁ : ℂ) + φ₂)) *
          Complex.exp (-Real.pi / ap * ((k₁ : ℂ) + Complex.I * bp) ^ 2) =
        Complex.exp (((-(3 / (2 * t)) * (2 * Real.pi * k₁ - φ₁) ^ 2 : ℝ) : ℂ) -
          ((t / 8 : ℝ) : ℂ) * (b : ℂ) ^ 2 +
          Complex.I * (((Real.pi * k₁ + φ₁ / 2 + φ₂ : ℝ) : ℂ) * (b : ℂ))) := fun k₁ => by
      rw [← Complex.exp_add]; congr 1
      dsimp [ap, bp]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
      have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI]; norm_num
      push_cast; field_simp [htC, hpiC]; ring_nf
      simp only [hI, hI3, hI4]; ring
    have hinv_ap : (1 / ap ^ (1 / 2 : ℂ)) = ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) := by
      rw [csqrt_ofReal_pos (by positivity : 0 < t / (6 * Real.pi)),
        ← Complex.ofReal_one, ← Complex.ofReal_div]
      congr 1; rw [one_div, ← Real.sqrt_inv, inv_div]
    simp_rw [hLHS, tsum_mul_left, hps, hinv_ap]
    rw [← mul_assoc, mul_comm _ ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ), mul_assoc,
      ← tsum_mul_left]
    congr 1; exact tsum_congr hRHS
  simp_rw [hstep1, tsum_mul_left]
  let G : ℤ × ℤ → ℂ := fun bk =>
    Complex.exp (((-(3 / (2 * t)) * (2 * Real.pi * bk.2 - φ₁) ^ 2 : ℝ) : ℂ) -
      ((t / 8 : ℝ) : ℂ) * (bk.1 : ℂ) ^ 2 +
      Complex.I * (((Real.pi * bk.2 + φ₁ / 2 + φ₂ : ℝ) : ℂ) * (bk.1 : ℂ)))
  have hG_norm : ∀ b k₁ : ℤ, ‖G (b, k₁)‖ =
      Real.exp (-(3 / (2 * t)) * (2 * Real.pi * k₁ - φ₁) ^ 2) *
        Real.exp (-(t / 8) * (b : ℝ) ^ 2) := fun b k₁ => by
    dsimp [G]; rw [Complex.norm_exp, ← Real.exp_add]; congr 1
    rw [show ((t / 8 : ℝ) : ℂ) * (b : ℂ) ^ 2 = (((t / 8) * (b : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show (((Real.pi * k₁ + φ₁ / 2 + φ₂ : ℝ) : ℂ) * (b : ℂ)) =
        (((Real.pi * k₁ + φ₁ / 2 + φ₂) * (b : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero]
    ring
  have hG_sum : Summable G := by
    have h1 := summable_int_poly_exp_neg (by positivity : 0 < t / 8) 0
    have h2 : Summable (fun k₁ : ℤ =>
        Real.exp (-(3 / (2 * t)) * (2 * Real.pi * k₁ - φ₁) ^ 2)) := by
      have hbd := summable_int_poly_exp_neg (by positivity : 0 < 3 * Real.pi ^ 2 / t) 0
      refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k₁ => ?_)
        (hbd.mul_left (Real.exp (3 * φ₁ ^ 2 / (2 * t))))
      simp only [pow_zero, one_mul]
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : (2 * Real.pi * (k₁ : ℝ)) ^ 2 / 2 - φ₁ ^ 2 ≤ (2 * Real.pi * k₁ - φ₁) ^ 2 := by
        nlinarith [sq_nonneg (2 * Real.pi * k₁ - 2 * φ₁)]
      have : -(3 / (2 * t)) * (2 * Real.pi * k₁ - φ₁) ^ 2 ≤
          -(3 / (2 * t)) * ((2 * Real.pi * k₁) ^ 2 / 2 - φ₁ ^ 2) :=
        mul_le_mul_of_nonpos_left hsq
          (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 2 * t)])
      linarith [show -(3 / (2 * t)) * ((2 * Real.pi * k₁) ^ 2 / 2 - φ₁ ^ 2) =
        3 * φ₁ ^ 2 / (2 * t) + -(3 * Real.pi ^ 2 / t) * (k₁ : ℝ) ^ 2 by field_simp; ring]
    refine Summable.of_norm_bounded (h1.mul_of_nonneg h2
      (fun _ => mul_nonneg (by simp) (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)) fun ⟨b, k₁⟩ => ?_
    simp only [hG_norm, pow_zero, one_mul]; rw [mul_comm]
  change ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) * ∑' b : ℤ, ∑' k₁ : ℤ, G (b, k₁) = _
  rw [Summable.tsum_comm' (f := fun k₁ b => G (b, k₁))
    (hG_sum.comp_injective (Equiv.prodComm ℤ ℤ).injective)
    (fun k₁ => hG_sum.comp_injective fun _ _ h => congrArg Prod.fst h)
    (fun b => hG_sum.comp_injective fun _ _ h => congrArg Prod.snd h)]
  have hstep2 : ∀ k₁ : ℤ,
      ∑' b : ℤ, G (b, k₁) =
        ((Real.sqrt (8 * Real.pi / t) : ℝ) : ℂ) *
          ∑' m₂ : ℤ, a2DualTerm t φ₁ φ₂ (a2DualEquiv (k₁, m₂)) := by
    intro k₁
    let aq : ℂ := ((t / (8 * Real.pi) : ℝ) : ℂ)
    let bq : ℂ := Complex.I * ((Real.pi * k₁ + φ₁ / 2 + φ₂ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))
    have haq : 0 < aq.re := by dsimp [aq]; positivity
    have hps := Complex.tsum_exp_neg_quadratic haq bq
    have hLHS : ∀ b : ℤ, G (b, k₁) =
        Complex.exp (((-(3 / (2 * t)) * (2 * Real.pi * k₁ - φ₁) ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-Real.pi * aq * (b : ℂ) ^ 2 + 2 * Real.pi * bq * (b : ℂ)) := fun b => by
      dsimp [G, aq, bq]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hpiC]; ring
    have hRHS : ∀ m₂ : ℤ,
        Complex.exp (((-(3 / (2 * t)) * (2 * Real.pi * k₁ - φ₁) ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-Real.pi / aq * ((m₂ : ℂ) + Complex.I * bq) ^ 2) =
        a2DualTerm t φ₁ φ₂ (a2DualEquiv (k₁, m₂)) := fun m₂ => by
      rw [← Complex.exp_add]; unfold a2DualTerm a2DualEquiv a2NormSq; congr 1
      dsimp [aq, bq]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI]; norm_num
      push_cast; field_simp [htC, hpiC]; ring_nf
      simp only [hI, hI4]; ring
    have hinv_aq : (1 / aq ^ (1 / 2 : ℂ)) = ((Real.sqrt (8 * Real.pi / t) : ℝ) : ℂ) := by
      rw [csqrt_ofReal_pos (by positivity : 0 < t / (8 * Real.pi)),
        ← Complex.ofReal_one, ← Complex.ofReal_div]
      congr 1; rw [one_div, ← Real.sqrt_inv, inv_div]
    simp_rw [hLHS, tsum_mul_left, hps, hinv_aq]
    rw [← mul_assoc, mul_comm _ ((Real.sqrt (8 * Real.pi / t) : ℝ) : ℂ), mul_assoc,
      ← tsum_mul_left]
    congr 1; exact tsum_congr hRHS
  simp_rw [hstep2, tsum_mul_left]
  rw [← mul_assoc]
  have hpref : ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) * ((Real.sqrt (8 * Real.pi / t) : ℝ) : ℂ) =
      ((4 * Real.sqrt 3 * Real.pi / t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 6 * Real.pi / t * (8 * Real.pi / t) = (4 * Real.pi / t) ^ 2 * 3 := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  rw [hpref]; congr 1
  have hsd := summable_a2DualTerm ht φ₁ φ₂
  rw [← a2DualEquiv.tsum_eq (a2DualTerm t φ₁ φ₂)]
  have hcomp := hsd.comp_injective a2DualEquiv.injective
  exact (hcomp.tsum_prod' fun k₁ => hcomp.comp_injective fun _ _ h => congrArg Prod.snd h).symm

/-! ### Part 3: Iterative Directional Operator `D_φ = ∂₂ ∘ ∂₁ ∘ (∂₁ - ∂₂)` -/

/-- First-order directional derivative `(∂₁ - ∂₂) f`. -/
noncomputable def dPhi1 (f : ℝ → ℝ → ℂ) (φ₁ φ₂ : ℝ) : ℂ :=
  deriv (fun u => f u φ₂) φ₁ - deriv (fun v => f φ₁ v) φ₂

/-- Second-order operator `∂₁ (∂₁ - ∂₂) f`. -/
noncomputable def dPhi2 (f : ℝ → ℝ → ℂ) (φ₁ φ₂ : ℝ) : ℂ :=
  deriv (fun u => dPhi1 f u φ₂) φ₁

/-- Third-order Weyl-denominator operator `D_φ f = ∂₂ ∂₁ (∂₁ - ∂₂) f`. -/
noncomputable def dPhi3 (f : ℝ → ℝ → ℂ) (φ₁ φ₂ : ℝ) : ℂ :=
  deriv (fun v => dPhi2 f φ₁ v) φ₂

private theorem hasDerivAt_tsum_ball {α : Type*} {f f' : α → ℝ → ℂ} {u : α → ℝ}
    {x₀ : ℝ} (hu : Summable u)
    (hderiv : ∀ a x, HasDerivAt (f a) (f' a x) x)
    (hbd : ∀ a x, x ∈ Metric.ball x₀ 1 → ‖f' a x‖ ≤ u a)
    (hf0 : Summable fun a => f a x₀) :
    HasDerivAt (fun x => ∑' a, f a x) (∑' a, f' a x₀) x₀ :=
  hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball x₀ 1).isPreconnected
    (fun a x _ => hderiv a x) hbd (Metric.mem_ball_self one_pos) hf0 (Metric.mem_ball_self one_pos)

private theorem summable_a2Theta_w {t : ℝ} (ht : 0 < t) (d : ℕ) :
    Summable (fun ab : ℤ × ℤ =>
      (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ d *
        Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + (ab.1 : ℝ) * ab.2 + (ab.2 : ℝ) ^ 2))) := by
  have h1 := summable_a2Theta_poly ht 0 0
  have hsum : ∀ i j : ℕ, Summable (fun ab : ℤ × ℤ =>
      |(ab.1 : ℝ)| ^ i * |(ab.2 : ℝ)| ^ j *
        Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + (ab.1 : ℝ) * ab.2 + (ab.2 : ℝ) ^ 2))) :=
    summable_a2Theta_poly ht
  let F : ℤ × ℤ → ℝ := fun ab =>
    (3 : ℝ) ^ d * (1 + |(ab.1 : ℝ)| ^ d + |(ab.2 : ℝ)| ^ d) *
      Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + (ab.1 : ℝ) * ab.2 + (ab.2 : ℝ) ^ 2))
  have hF : Summable F :=
    (((h1.add (hsum d 0)).add (hsum 0 d)).mul_left ((3 : ℝ) ^ d)).congr fun ab => by
      dsimp [F]; simp only [pow_zero, one_mul, mul_one]; ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ab => ?_) hF
  have hm : 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)| ≤ 3 * max 1 (max |(ab.1 : ℝ)| |(ab.2 : ℝ)|) := by
    linarith [le_max_left 1 (max |(ab.1 : ℝ)| |(ab.2 : ℝ)|),
      (le_max_left |(ab.1 : ℝ)| |(ab.2 : ℝ)|).trans (le_max_right 1 _),
      (le_max_right |(ab.1 : ℝ)| |(ab.2 : ℝ)|).trans (le_max_right 1 _)]
  have hpow : (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ d ≤
      (3 : ℝ) ^ d * (1 + |(ab.1 : ℝ)| ^ d + |(ab.2 : ℝ)| ^ d) := by
    calc _ ≤ (3 * max 1 (max |(ab.1 : ℝ)| |(ab.2 : ℝ)|)) ^ d :=
          pow_le_pow_left₀ (by positivity) hm d
      _ = (3 : ℝ) ^ d * (max 1 (max |(ab.1 : ℝ)| |(ab.2 : ℝ)|)) ^ d := mul_pow _ _ _
      _ ≤ (3 : ℝ) ^ d * (1 + |(ab.1 : ℝ)| ^ d + |(ab.2 : ℝ)| ^ d) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_choice 1 (max |(ab.1 : ℝ)| |(ab.2 : ℝ)|) with h | h <;> rw [h]
          · simp only [one_pow]; linarith [pow_nonneg (abs_nonneg (ab.1 : ℝ)) d,
              pow_nonneg (abs_nonneg (ab.2 : ℝ)) d]
          · rcases max_choice |(ab.1 : ℝ)| |(ab.2 : ℝ)| with h' | h' <;> rw [h']
            · linarith [pow_nonneg (abs_nonneg (ab.2 : ℝ)) d]
            · linarith [pow_nonneg (abs_nonneg (ab.1 : ℝ)) d]
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

private theorem hasDerivAt_a2ThetaTerm_1 (t φ₁ φ₂ : ℝ) (ab : ℤ × ℤ) :
    HasDerivAt (fun u => a2ThetaTerm t u φ₂ ab)
      (Complex.I * ((ab.1 + ab.2 : ℤ) : ℂ) * a2ThetaTerm t φ₁ φ₂ ab) φ₁ := by
  have h1 : HasDerivAt (fun u : ℝ => (ab.1 : ℝ) * u + (ab.2 : ℝ) * (u + φ₂))
      ((ab.1 : ℝ) + (ab.2 : ℝ)) φ₁ := by
    have ha : HasDerivAt (fun u : ℝ => (ab.1 : ℝ) * u) (ab.1 : ℝ) φ₁ := by
      simpa using (hasDerivAt_id φ₁).const_mul (ab.1 : ℝ)
    have hb : HasDerivAt (fun u : ℝ => (ab.2 : ℝ) * (u + φ₂)) (ab.2 : ℝ) φ₁ := by
      simpa using ((hasDerivAt_id φ₁).add_const φ₂).const_mul (ab.2 : ℝ)
    exact ha.add hb
  have hlin : HasDerivAt (fun u : ℝ =>
      -((t : ℂ) / 6) * (((ab.1 ^ 2 + ab.1 * ab.2 + ab.2 ^ 2 : ℤ) : ℝ) : ℂ) +
        Complex.I * (((ab.1 : ℝ) * u + (ab.2 : ℝ) * (u + φ₂) : ℝ) : ℂ))
      (Complex.I * ((ab.1 + ab.2 : ℤ) : ℂ)) φ₁ := by
    have h2 := h1.ofReal_comp.const_mul Complex.I
    simpa [Int.cast_add] using h2.const_add
      (-((t : ℂ) / 6) * (((ab.1 ^ 2 + ab.1 * ab.2 + ab.2 ^ 2 : ℤ) : ℝ) : ℂ))
  simpa [a2ThetaTerm, mul_comm] using hlin.cexp

private theorem hasDerivAt_a2ThetaTerm_2 (t φ₁ φ₂ : ℝ) (ab : ℤ × ℤ) :
    HasDerivAt (fun v => a2ThetaTerm t φ₁ v ab)
      (Complex.I * (ab.2 : ℂ) * a2ThetaTerm t φ₁ φ₂ ab) φ₂ := by
  have h1 : HasDerivAt (fun v : ℝ => (ab.1 : ℝ) * φ₁ + (ab.2 : ℝ) * (φ₁ + v)) (ab.2 : ℝ) φ₂ := by
    simpa using (((hasDerivAt_id φ₂).const_add φ₁).const_mul (ab.2 : ℝ)).const_add
      ((ab.1 : ℝ) * φ₁)
  have hlin : HasDerivAt (fun v : ℝ =>
      -((t : ℂ) / 6) * (((ab.1 ^ 2 + ab.1 * ab.2 + ab.2 ^ 2 : ℤ) : ℝ) : ℂ) +
        Complex.I * (((ab.1 : ℝ) * φ₁ + (ab.2 : ℝ) * (φ₁ + v) : ℝ) : ℂ))
      (Complex.I * (ab.2 : ℂ)) φ₂ := by
    have h2 := h1.ofReal_comp.const_mul Complex.I
    simpa using h2.const_add
      (-((t : ℂ) / 6) * (((ab.1 ^ 2 + ab.1 * ab.2 + ab.2 ^ 2 : ℤ) : ℝ) : ℂ))
  simpa [a2ThetaTerm, mul_comm] using hlin.cexp

private theorem dPhi3_tsum_a2Theta {t : ℝ} (ht : 0 < t) (c : ℤ × ℤ → ℂ) (C : ℝ) (d : ℕ)
    (hc : ∀ ab, ‖c ab‖ ≤ C * (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ d) (φ₁ φ₂ : ℝ) :
    dPhi3 (fun u v => ∑' ab : ℤ × ℤ, c ab * a2ThetaTerm t u v ab) φ₁ φ₂ =
      ∑' ab : ℤ × ℤ,
        (c ab * (-Complex.I * ((ab.1 * ab.2 * (ab.1 + ab.2) : ℤ) : ℂ))) *
          a2ThetaTerm t φ₁ φ₂ ab := by
  have hstep1 : ∀ (k : ℤ × ℤ → ℂ) (K : ℝ) (m : ℕ),
      (∀ ab, ‖k ab‖ ≤ K * (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ m) →
      ∀ u v : ℝ,
        deriv (fun x => ∑' ab : ℤ × ℤ, k ab * a2ThetaTerm t x v ab) u =
          ∑' ab : ℤ × ℤ, (k ab * (Complex.I * ((ab.1 + ab.2 : ℤ) : ℂ))) *
            a2ThetaTerm t u v ab := by
    intro k K m hk u v
    have hK0 : 0 ≤ K :=
      (norm_nonneg (k (0, 0))).trans
        (by simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] using hk (0, 0))
    have hs0 : Summable (fun ab : ℤ × ℤ => k ab * a2ThetaTerm t u v ab) :=
      Summable.of_norm_bounded ((summable_a2Theta_w ht m).mul_left K) fun ab => by
        rw [norm_mul, norm_a2ThetaTerm]
        exact (mul_le_mul_of_nonneg_right (hk ab) (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)
    refine (hasDerivAt_tsum_ball (f := fun ab x => k ab * a2ThetaTerm t x v ab)
      (f' := fun ab x => (k ab * (Complex.I * ((ab.1 + ab.2 : ℤ) : ℂ))) * a2ThetaTerm t x v ab)
      ((summable_a2Theta_w ht (m + 1)).mul_left K)
      (fun ab x => by
        simpa [mul_assoc, Int.cast_add] using (hasDerivAt_a2ThetaTerm_1 t x v ab).const_mul (k ab))
      (fun ab x _ => by
        set E : ℝ := Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + (ab.1 : ℝ) * ab.2 + (ab.2 : ℝ) ^ 2))
        set W : ℝ := 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_a2ThetaTerm]
        have hab : ‖((ab.1 + ab.2 : ℤ) : ℂ)‖ ≤ W := by
          rw [Complex.norm_intCast]; push_cast
          dsimp [W]; linarith [abs_add_le (ab.1 : ℝ) (ab.2 : ℝ)]
        calc ‖k ab‖ * ‖((ab.1 + ab.2 : ℤ) : ℂ)‖ * E
            ≤ (K * W ^ m) * W * E :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hk ab) hab (norm_nonneg _) (by positivity))
                (by dsimp [E]; positivity)
          _ = K * (W ^ (m + 1) * E) := by rw [pow_succ]; ring)
      hs0).deriv
  have hstep2 : ∀ (k : ℤ × ℤ → ℂ) (K : ℝ) (m : ℕ),
      (∀ ab, ‖k ab‖ ≤ K * (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ m) →
      ∀ u v : ℝ,
        deriv (fun y => ∑' ab : ℤ × ℤ, k ab * a2ThetaTerm t u y ab) v =
          ∑' ab : ℤ × ℤ, (k ab * (Complex.I * (ab.2 : ℂ))) * a2ThetaTerm t u v ab := by
    intro k K m hk u v
    have hK0 : 0 ≤ K :=
      (norm_nonneg (k (0, 0))).trans
        (by simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] using hk (0, 0))
    have hs0 : Summable (fun ab : ℤ × ℤ => k ab * a2ThetaTerm t u v ab) :=
      Summable.of_norm_bounded ((summable_a2Theta_w ht m).mul_left K) fun ab => by
        rw [norm_mul, norm_a2ThetaTerm]
        exact (mul_le_mul_of_nonneg_right (hk ab) (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)
    refine (hasDerivAt_tsum_ball (f := fun ab y => k ab * a2ThetaTerm t u y ab)
      (f' := fun ab y => (k ab * (Complex.I * (ab.2 : ℂ))) * a2ThetaTerm t u y ab)
      ((summable_a2Theta_w ht (m + 1)).mul_left K)
      (fun ab y => by simpa [mul_assoc] using (hasDerivAt_a2ThetaTerm_2 t u y ab).const_mul (k ab))
      (fun ab y _ => by
        set E : ℝ := Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + (ab.1 : ℝ) * ab.2 + (ab.2 : ℝ) ^ 2))
        set W : ℝ := 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
          norm_a2ThetaTerm]
        have hb : |(ab.2 : ℝ)| ≤ W := by dsimp [W]; linarith [abs_nonneg (ab.1 : ℝ)]
        calc ‖k ab‖ * |(ab.2 : ℝ)| * E
            ≤ (K * W ^ m) * W * E :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hk ab) hb (abs_nonneg _) (by positivity))
                (by dsimp [E]; positivity)
          _ = K * (W ^ (m + 1) * E) := by rw [pow_succ]; ring)
      hs0).deriv
  have hd1 : ∀ u v : ℝ,
      dPhi1 (fun x y => ∑' ab : ℤ × ℤ, c ab * a2ThetaTerm t x y ab) u v =
        ∑' ab : ℤ × ℤ, (c ab * (Complex.I * (ab.1 : ℂ))) * a2ThetaTerm t u v ab := by
    intro u v; unfold dPhi1
    rw [hstep1 c C d hc u v, hstep2 c C d hc u v]
    have hs1 : Summable (fun ab : ℤ × ℤ =>
        (c ab * (Complex.I * ((ab.1 + ab.2 : ℤ) : ℂ))) * a2ThetaTerm t u v ab) :=
      Summable.of_norm_bounded ((summable_a2Theta_w ht (d + 1)).mul_left C) fun ab => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_a2ThetaTerm]
        have hab : ‖((ab.1 + ab.2 : ℤ) : ℂ)‖ ≤ 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)| := by
          rw [Complex.norm_intCast]; push_cast; linarith [abs_add_le (ab.1 : ℝ) (ab.2 : ℝ)]
        have hC0 : 0 ≤ C :=
          (norm_nonneg (c (0, 0))).trans
            (by simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] using hc (0, 0))
        calc _ ≤ (C * (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ d) *
              (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) * _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hc ab) hab (norm_nonneg _) (by positivity))
                (Real.exp_pos _).le
          _ = C * ((1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ (d + 1) * _) := by rw [pow_succ]; ring
    have hs2 : Summable (fun ab : ℤ × ℤ =>
        (c ab * (Complex.I * (ab.2 : ℂ))) * a2ThetaTerm t u v ab) :=
      Summable.of_norm_bounded ((summable_a2Theta_w ht (d + 1)).mul_left C) fun ab => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
          norm_a2ThetaTerm]
        have hb : |(ab.2 : ℝ)| ≤ 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)| := by
          linarith [abs_nonneg (ab.1 : ℝ)]
        have hC0 : 0 ≤ C :=
          (norm_nonneg (c (0, 0))).trans
            (by simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] using hc (0, 0))
        calc _ ≤ (C * (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ d) *
              (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) * _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hc ab) hb (abs_nonneg _) (by positivity))
                (Real.exp_pos _).le
          _ = C * ((1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ (d + 1) * _) := by rw [pow_succ]; ring
    rw [← hs1.tsum_sub hs2]
    exact tsum_congr fun ab => by push_cast; ring
  have hc1 : ∀ ab : ℤ × ℤ, ‖c ab * (Complex.I * (ab.1 : ℂ))‖ ≤
      C * (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ (d + 1) := fun ab => by
    have hC0 : 0 ≤ C :=
      (norm_nonneg (c (0, 0))).trans
        (by simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] using hc (0, 0))
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, pow_succ]
    have ha : |(ab.1 : ℝ)| ≤ 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)| := by linarith [abs_nonneg (ab.2 : ℝ)]
    exact (mul_le_mul (hc ab) ha (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd2 : ∀ u v : ℝ,
      dPhi2 (fun x y => ∑' ab : ℤ × ℤ, c ab * a2ThetaTerm t x y ab) u v =
        ∑' ab : ℤ × ℤ,
          (c ab * (Complex.I * (ab.1 : ℂ)) * (Complex.I * ((ab.1 + ab.2 : ℤ) : ℂ))) *
            a2ThetaTerm t u v ab := by
    intro u v; unfold dPhi2; simp_rw [hd1]
    exact hstep1 _ C (d + 1) hc1 u v
  have hc2 : ∀ ab : ℤ × ℤ, ‖c ab * (Complex.I * (ab.1 : ℂ)) *
      (Complex.I * ((ab.1 + ab.2 : ℤ) : ℂ))‖ ≤
      C * (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ (d + 2) := fun ab => by
    have hC0 : 0 ≤ C :=
      (norm_nonneg (c (0, 0))).trans
        (by simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] using hc (0, 0))
    rw [norm_mul, norm_mul Complex.I, Complex.norm_I, one_mul, pow_succ]
    have hab : ‖((ab.1 + ab.2 : ℤ) : ℂ)‖ ≤ 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)| := by
      rw [Complex.norm_intCast]; push_cast; linarith [abs_add_le (ab.1 : ℝ) (ab.2 : ℝ)]
    exact (mul_le_mul (hc1 ab) hab (norm_nonneg _) (by positivity)).trans_eq (by ring)
  unfold dPhi3; simp_rw [hd2]
  rw [hstep2 _ C (d + 2) hc2 φ₁ φ₂]
  refine tsum_congr fun ab => ?_
  have hI3 : Complex.I * Complex.I * Complex.I = -Complex.I := by rw [← sq, Complex.I_sq]; ring
  push_cast
  linear_combination c ab * (ab.1 : ℂ) * (ab.2 : ℂ) * ((ab.1 : ℂ) + (ab.2 : ℂ)) *
    a2ThetaTerm t φ₁ φ₂ ab * hI3

theorem dPhi3_a2Theta {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    dPhi3 (a2Theta t) φ₁ φ₂ =
      ∑' ab : ℤ × ℤ,
        (-Complex.I * ((ab.1 * ab.2 * (ab.1 + ab.2) : ℤ) : ℂ)) * a2ThetaTerm t φ₁ φ₂ ab := by
  have h := dPhi3_tsum_a2Theta ht (fun _ => 1) 1 0 (fun _ => by simp) φ₁ φ₂
  unfold a2Theta; simpa using h

theorem dPhi3_sq_a2Theta {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    dPhi3 (dPhi3 (a2Theta t)) φ₁ φ₂ =
      ∑' ab : ℤ × ℤ,
        -(((ab.1 * ab.2 * (ab.1 + ab.2) : ℤ) : ℂ) ^ 2) * a2ThetaTerm t φ₁ φ₂ ab := by
  have heq : dPhi3 (a2Theta t) = fun u v =>
      ∑' ab : ℤ × ℤ,
        (-Complex.I * ((ab.1 * ab.2 * (ab.1 + ab.2) : ℤ) : ℂ)) * a2ThetaTerm t u v ab := by
    ext u v; exact dPhi3_a2Theta ht u v
  rw [heq]
  have h := dPhi3_tsum_a2Theta ht (fun ab => -Complex.I * ((ab.1 * ab.2 * (ab.1 + ab.2) : ℤ) : ℂ))
    1 3 (fun ab => by
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast, Int.cast_mul,
        Int.cast_add]
      have ha : |(ab.1 : ℝ)| ≤ 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)| := by
        linarith [abs_nonneg (ab.2 : ℝ)]
      have hb : |(ab.2 : ℝ)| ≤ 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)| := by
        linarith [abs_nonneg (ab.1 : ℝ)]
      have hab : ‖(ab.1 : ℂ) + (ab.2 : ℂ)‖ ≤ 1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)| := by
        rw [show (ab.1 : ℂ) + (ab.2 : ℂ) = (((ab.1 : ℝ) + (ab.2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_add_le (ab.1 : ℝ) (ab.2 : ℝ)]
      calc _ ≤ (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) * (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) *
            (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) :=
          mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by positivity)) hab (norm_nonneg _)
            (by positivity)
        _ = (1 + |(ab.1 : ℝ)| + |(ab.2 : ℝ)|) ^ 3 := by ring) φ₁ φ₂
  rw [h]; refine tsum_congr fun ab => ?_
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf; rw [hI]; ring

/-! ### Part 4: Dual-Side `D_φ` and `D_φ²` Identities -/

private theorem hasDerivAt_a2DualTerm_1 (t φ₁ φ₂ : ℝ) (k : ℤ × ℤ) :
    HasDerivAt (fun u => a2DualTerm t u φ₂ k)
      ((-(2 / t : ℝ) * (2 * (φ₁ + 2 * Real.pi * k.1) + (φ₂ + 2 * Real.pi * k.2)) : ℝ) *
        a2DualTerm t φ₁ φ₂ k) φ₁ := by
  have hy1 : HasDerivAt (fun u : ℝ => u + 2 * Real.pi * k.1) 1 φ₁ :=
    (hasDerivAt_id φ₁).add_const _
  set y₂ : ℝ := φ₂ + 2 * Real.pi * k.2
  have hns : HasDerivAt (fun u : ℝ => a2NormSq (u + 2 * Real.pi * k.1) y₂)
      (2 * (2 * (φ₁ + 2 * Real.pi * k.1) + y₂)) φ₁ := by
    unfold a2NormSq
    have hsq := hy1.pow 2
    have hlin := hy1.mul_const y₂
    simpa [mul_add, add_mul] using ((hsq.add hlin).add_const (y₂ ^ 2)).const_mul 2
  have harg := (hns.div_const t).neg
  have hcomp := harg.ofReal_comp.cexp
  have hcomp' : HasDerivAt (fun u => a2DualTerm t u φ₂ k)
      (a2DualTerm t φ₁ φ₂ k * ((-(2 * (2 * (φ₁ + 2 * Real.pi * k.1) + y₂) / t) : ℝ) : ℂ)) φ₁ := by
    simpa [a2DualTerm, y₂, Pi.neg_apply] using hcomp
  exact hcomp'.congr_deriv (by dsimp only [y₂]; push_cast; ring)

private theorem hasDerivAt_a2DualTerm_2 (t φ₁ φ₂ : ℝ) (k : ℤ × ℤ) :
    HasDerivAt (fun v => a2DualTerm t φ₁ v k)
      ((-(2 / t : ℝ) * ((φ₁ + 2 * Real.pi * k.1) + 2 * (φ₂ + 2 * Real.pi * k.2)) : ℝ) *
        a2DualTerm t φ₁ φ₂ k) φ₂ := by
  have hy2 : HasDerivAt (fun v : ℝ => v + 2 * Real.pi * k.2) 1 φ₂ :=
    (hasDerivAt_id φ₂).add_const _
  set y₁ : ℝ := φ₁ + 2 * Real.pi * k.1
  have hns : HasDerivAt (fun v : ℝ => a2NormSq y₁ (v + 2 * Real.pi * k.2))
      (2 * (y₁ + 2 * (φ₂ + 2 * Real.pi * k.2))) φ₂ := by
    have heq : (fun v : ℝ => a2NormSq y₁ (v + 2 * Real.pi * k.2)) =
        fun v => 2 * (y₁ ^ 2 + (y₁ * (v + 2 * Real.pi * k.2) + (v + 2 * Real.pi * k.2) ^ 2)) :=
      funext fun v => by unfold a2NormSq; ring
    rw [heq]
    have hsq := hy2.pow 2
    have hlin := hy2.const_mul y₁
    simpa [mul_add, add_mul] using ((hlin.add hsq).const_add (y₁ ^ 2)).const_mul 2
  have harg := (hns.div_const t).neg
  have hcomp := harg.ofReal_comp.cexp
  have hcomp' : HasDerivAt (fun v => a2DualTerm t φ₁ v k)
      (a2DualTerm t φ₁ φ₂ k * ((-(2 * (y₁ + 2 * (φ₂ + 2 * Real.pi * k.2)) / t) : ℝ) : ℂ)) φ₂ := by
    simpa [a2DualTerm, y₁, Pi.neg_apply] using hcomp
  exact hcomp'.congr_deriv (by dsimp only [y₁]; push_cast; ring)

theorem summable_a2Dual_w {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (d : ℕ) :
    Summable (fun k : ℤ × ℤ =>
      (1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|)) ^ d *
        Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
          ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / t)) := by
  let g := fun (d₁ d₂ : ℕ) => summable_a2Dual_poly ht hM d₁ d₂
  let F : ℤ × ℤ → ℝ := fun k =>
    (3 : ℝ) ^ d * (1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) ^ d + (M + 2 * Real.pi * |(k.2 : ℝ)|) ^ d) *
      Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
        ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / t)
  have hF : Summable F :=
    ((((g 0 0).add (g d 0)).add (g 0 d)).mul_left ((3 : ℝ) ^ d)).congr fun k => by
      dsimp [F]; simp only [pow_zero, one_mul, mul_one]; ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hF
  set a : ℝ := M + 2 * Real.pi * |(k.1 : ℝ)|
  set b : ℝ := M + 2 * Real.pi * |(k.2 : ℝ)|
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hm : 1 + a + b ≤ 3 * max 1 (max a b) := by
    linarith [le_max_left 1 (max a b), (le_max_left a b).trans (le_max_right 1 _),
      (le_max_right a b).trans (le_max_right 1 _)]
  have hpow : (1 + a + b) ^ d ≤ (3 : ℝ) ^ d * (1 + a ^ d + b ^ d) := by
    calc _ ≤ (3 * max 1 (max a b)) ^ d := pow_le_pow_left₀ (by positivity) hm d
      _ = (3 : ℝ) ^ d * (max 1 (max a b)) ^ d := mul_pow _ _ _
      _ ≤ (3 : ℝ) ^ d * (1 + a ^ d + b ^ d) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_choice 1 (max a b) with h | h <;> rw [h]
          · simp only [one_pow]; linarith [pow_nonneg ha0 d, pow_nonneg hb0 d]
          · rcases max_choice a b with h' | h' <;> rw [h']
            · linarith [pow_nonneg hb0 d]
            · linarith [pow_nonneg ha0 d]
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

private theorem summable_dual_poly_at {t : ℝ} (ht : 0 < t) (P : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (d : ℕ) (hP : ∀ y₁ y₂, |P y₁ y₂| ≤ C * (1 + |y₁| + |y₂|) ^ d) (φ₁ φ₂ : ℝ) :
    Summable (fun k : ℤ × ℤ =>
      (P (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℂ) * a2DualTerm t φ₁ φ₂ k) := by
  let M : ℝ := max |φ₁| |φ₂|
  refine Summable.of_norm_bounded ((summable_a2Dual_w ht (by positivity : 0 ≤ M) d).mul_left C)
    fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hw : 1 + |φ₁ + 2 * Real.pi * k.1| + |φ₂ + 2 * Real.pi * k.2| ≤
      1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|) := by
    have b1 : |φ₁ + 2 * Real.pi * k.1| ≤ M + 2 * Real.pi * |(k.1 : ℝ)| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        linarith [le_max_left |φ₁| |φ₂|])
    have b2 : |φ₂ + 2 * Real.pi * k.2| ≤ M + 2 * Real.pi * |(k.2 : ℝ)| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        linarith [le_max_right |φ₁| |φ₂|])
    linarith
  exact (mul_le_mul ((hP _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hw d) hC))
    (norm_a2DualTerm_le ht (le_max_left _ _) (le_max_right _ _) k) (norm_nonneg _)
    (by positivity)).trans_eq (mul_assoc _ _ _)

theorem abs_le_of_w {x y : ℝ} :
    |x| ≤ 1 + |x| + |y| ∧ |y| ≤ 1 + |x| + |y| := by
  exact ⟨by linarith [abs_nonneg y], by linarith [abs_nonneg x]⟩

private theorem deriv_tsum_dual_poly_1 {t : ℝ} (ht : 0 < t)
    (P P1 : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (hd1 : ∀ y₁ y₂ : ℝ, HasDerivAt (fun u => P u y₂) (P1 y₁ y₂) y₁)
    (hP : ∀ y₁ y₂ : ℝ, |P y₁ y₂| ≤ C * (1 + |y₁| + |y₂|) ^ d)
    (hP1 : ∀ y₁ y₂ : ℝ, |P1 y₁ y₂| ≤ C * (1 + |y₁| + |y₂|) ^ d)
    (φ₁ φ₂ : ℝ) :
    deriv (fun u => ∑' k : ℤ × ℤ, (P (u + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℂ) *
        a2DualTerm t u φ₂ k) φ₁ =
      ∑' k : ℤ × ℤ,
        ((P1 (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) -
          (2 / t) * (2 * (φ₁ + 2 * Real.pi * k.1) + (φ₂ + 2 * Real.pi * k.2)) *
            P (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℝ) : ℂ) *
          a2DualTerm t φ₁ φ₂ k := by
  let M : ℝ := max |φ₁| |φ₂| + 1
  have hM : 0 ≤ M := by positivity
  have hw_le : ∀ (u v : ℝ) (k : ℤ × ℤ), |u| ≤ M → |v| ≤ M →
      1 + |u + 2 * Real.pi * k.1| + |v + 2 * Real.pi * k.2| ≤
        1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|) := by
    intro u v k hu hv
    have b1 : |u + 2 * Real.pi * k.1| ≤ M + 2 * Real.pi * |(k.1 : ℝ)| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; linarith)
    have b2 : |v + 2 * Real.pi * k.2| ≤ M + 2 * Real.pi * |(k.2 : ℝ)| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; linarith)
    linarith
  have hs0 := summable_dual_poly_at ht P C hC d hP φ₁ φ₂
  let K : ℝ := C * (1 + 4 / t)
  have hdom := (summable_a2Dual_w ht hM (d + 1)).mul_left K
  refine (hasDerivAt_tsum_ball
    (f := fun k u => (P (u + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℂ) *
      a2DualTerm t u φ₂ k)
    (f' := fun k u =>
      ((P1 (u + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) -
        (2 / t) * (2 * (u + 2 * Real.pi * k.1) + (φ₂ + 2 * Real.pi * k.2)) *
          P (u + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℝ) : ℂ) *
        a2DualTerm t u φ₂ k)
    hdom (fun k u => ?_) (fun k u hu => ?_) hs0).deriv
  · have hr : HasDerivAt (fun x : ℝ => P (x + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2))
        (P1 (u + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2)) u := by
      have hcomp := (hd1 (u + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2)).comp u
        ((hasDerivAt_id' u).add_const (2 * Real.pi * k.1))
      rw [mul_one] at hcomp
      convert hcomp using 1
      ext x
      dsimp only [Function.comp_def]
    exact (hr.ofReal_comp.mul (hasDerivAt_a2DualTerm_1 t u φ₂ k)).congr_deriv (by push_cast; ring)
  · have huM : |u| ≤ M := by
      have hd1 := Metric.mem_ball.mp hu; rw [Real.dist_eq] at hd1
      linarith [abs_sub_abs_le_abs_sub u φ₁, le_max_left |φ₁| |φ₂|]
    have hvM : |φ₂| ≤ M := by linarith [le_max_right |φ₁| |φ₂|]
    have hw := hw_le u φ₂ k huM hvM
    set W : ℝ := 1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|)
    have hW1 : 1 ≤ W := by
      dsimp [W]; linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ), Real.pi_pos, hM,
        mul_nonneg (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi) (abs_nonneg (k.1 : ℝ)),
        mul_nonneg (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi) (abs_nonneg (k.2 : ℝ))]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (hP1 _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hw d) hC)
    have h0 := (hP _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hw d) hC)
    have hlin : |2 * (u + 2 * Real.pi * k.1) + (φ₂ + 2 * Real.pi * k.2)| ≤ 2 * W := by
      have := abs_add_le (2 * (u + 2 * Real.pi * k.1)) (φ₂ + 2 * Real.pi * k.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith [abs_nonneg (φ₂ + 2 * Real.pi * k.2)]
    have hcoeff : |P1 (u + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) -
        (2 / t) * (2 * (u + 2 * Real.pi * k.1) + (φ₂ + 2 * Real.pi * k.2)) *
          P (u + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2)| ≤ K * W ^ (d + 1) := by
      calc _ ≤ |P1 _ _| + (2 / t) * |2 * (u + 2 * Real.pi * k.1) + (φ₂ + 2 * Real.pi * k.2)| *
            |P _ _| := (abs_sub _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / t)])
        _ ≤ C * W ^ d + (2 / t) * (2 * W) * (C * W ^ d) := add_le_add h1
            (mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity)) h0
              (abs_nonneg _) (by positivity))
        _ ≤ C * W ^ (d + 1) + (4 / t) * C * W ^ (d + 1) := by
            refine add_le_add ?_ (le_of_eq (by rw [pow_succ]; ring))
            have hWd : 0 ≤ W ^ d := pow_nonneg (by positivity) d
            exact mul_le_mul_of_nonneg_left (by rw [pow_succ]; nlinarith) hC
        _ = K * W ^ (d + 1) := by dsimp [K]; ring
    exact (mul_le_mul hcoeff (norm_a2DualTerm_le ht huM hvM k) (norm_nonneg _)
      (by positivity)).trans_eq (mul_assoc _ _ _)

private theorem deriv_tsum_dual_poly_2 {t : ℝ} (ht : 0 < t)
    (P P2 : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (hd2 : ∀ y₁ y₂ : ℝ, HasDerivAt (fun v => P y₁ v) (P2 y₁ y₂) y₂)
    (hP : ∀ y₁ y₂ : ℝ, |P y₁ y₂| ≤ C * (1 + |y₁| + |y₂|) ^ d)
    (hP2 : ∀ y₁ y₂ : ℝ, |P2 y₁ y₂| ≤ C * (1 + |y₁| + |y₂|) ^ d)
    (φ₁ φ₂ : ℝ) :
    deriv (fun v => ∑' k : ℤ × ℤ, (P (φ₁ + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℂ) *
        a2DualTerm t φ₁ v k) φ₂ =
      ∑' k : ℤ × ℤ,
        ((P2 (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) -
          (2 / t) * ((φ₁ + 2 * Real.pi * k.1) + 2 * (φ₂ + 2 * Real.pi * k.2)) *
            P (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℝ) : ℂ) *
          a2DualTerm t φ₁ φ₂ k := by
  let M : ℝ := max |φ₁| |φ₂| + 1
  have hM : 0 ≤ M := by positivity
  have hw_le : ∀ (u v : ℝ) (k : ℤ × ℤ), |u| ≤ M → |v| ≤ M →
      1 + |u + 2 * Real.pi * k.1| + |v + 2 * Real.pi * k.2| ≤
        1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|) := by
    intro u v k hu hv
    have b1 : |u + 2 * Real.pi * k.1| ≤ M + 2 * Real.pi * |(k.1 : ℝ)| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; linarith)
    have b2 : |v + 2 * Real.pi * k.2| ≤ M + 2 * Real.pi * |(k.2 : ℝ)| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; linarith)
    linarith
  have hs0 := summable_dual_poly_at ht P C hC d hP φ₁ φ₂
  let K : ℝ := C * (1 + 4 / t)
  have hdom := (summable_a2Dual_w ht hM (d + 1)).mul_left K
  refine (hasDerivAt_tsum_ball
    (f := fun k v => (P (φ₁ + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℂ) *
      a2DualTerm t φ₁ v k)
    (f' := fun k v =>
      ((P2 (φ₁ + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) -
        (2 / t) * ((φ₁ + 2 * Real.pi * k.1) + 2 * (v + 2 * Real.pi * k.2)) *
          P (φ₁ + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℝ) : ℂ) *
        a2DualTerm t φ₁ v k)
    hdom (fun k v => ?_) (fun k v hv => ?_) hs0).deriv
  · have hr : HasDerivAt (fun y : ℝ => P (φ₁ + 2 * Real.pi * k.1) (y + 2 * Real.pi * k.2))
        (P2 (φ₁ + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2)) v := by
      have hcomp := (hd2 (φ₁ + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2)).comp v
        ((hasDerivAt_id' v).add_const (2 * Real.pi * k.2))
      rw [mul_one] at hcomp
      convert hcomp using 1
      ext y
      dsimp only [Function.comp_def]
    exact (hr.ofReal_comp.mul (hasDerivAt_a2DualTerm_2 t φ₁ v k)).congr_deriv (by push_cast; ring)
  · have huM : |φ₁| ≤ M := by linarith [le_max_left |φ₁| |φ₂|]
    have hvM : |v| ≤ M := by
      have hd1 := Metric.mem_ball.mp hv; rw [Real.dist_eq] at hd1
      linarith [abs_sub_abs_le_abs_sub v φ₂, le_max_right |φ₁| |φ₂|]
    have hw := hw_le φ₁ v k huM hvM
    set W : ℝ := 1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|)
    have hW1 : 1 ≤ W := by
      dsimp [W]; linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ), Real.pi_pos, hM,
        mul_nonneg (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi) (abs_nonneg (k.1 : ℝ)),
        mul_nonneg (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi) (abs_nonneg (k.2 : ℝ))]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := (hP2 _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hw d) hC)
    have h0 := (hP _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hw d) hC)
    have hlin : |(φ₁ + 2 * Real.pi * k.1) + 2 * (v + 2 * Real.pi * k.2)| ≤ 2 * W := by
      have := abs_add_le (φ₁ + 2 * Real.pi * k.1) (2 * (v + 2 * Real.pi * k.2))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith [abs_nonneg (φ₁ + 2 * Real.pi * k.1)]
    have hcoeff : |P2 (φ₁ + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) -
        (2 / t) * ((φ₁ + 2 * Real.pi * k.1) + 2 * (v + 2 * Real.pi * k.2)) *
          P (φ₁ + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2)| ≤ K * W ^ (d + 1) := by
      calc _ ≤ |P2 _ _| + (2 / t) * |(φ₁ + 2 * Real.pi * k.1) + 2 * (v + 2 * Real.pi * k.2)| *
            |P _ _| := (abs_sub _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / t)])
        _ ≤ C * W ^ d + (2 / t) * (2 * W) * (C * W ^ d) := add_le_add h2
            (mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity)) h0
              (abs_nonneg _) (by positivity))
        _ ≤ C * W ^ (d + 1) + (4 / t) * C * W ^ (d + 1) := by
            refine add_le_add ?_ (le_of_eq (by rw [pow_succ]; ring))
            have hWd : 0 ≤ W ^ d := pow_nonneg (by positivity) d
            exact mul_le_mul_of_nonneg_left (by rw [pow_succ]; nlinarith) hC
        _ = K * W ^ (d + 1) := by dsimp [K]; ring
    exact (mul_le_mul hcoeff (norm_a2DualTerm_le ht huM hvM k) (norm_nonneg _)
      (by positivity)).trans_eq (mul_assoc _ _ _)

private theorem dPhi3_dual_one {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    dPhi3 (fun u v => ∑' k : ℤ × ℤ, a2DualTerm t u v k) φ₁ φ₂ =
      ∑' k : ℤ × ℤ,
        ((-(8 / t ^ 3) * a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℝ) : ℂ) *
          a2DualTerm t φ₁ φ₂ k := by
  have h1d : ∀ u v : ℝ,
      dPhi1 (fun x y => ∑' k : ℤ × ℤ, a2DualTerm t x y k) u v =
        ∑' k : ℤ × ℤ,
          ((-(2 / t) * ((u + 2 * Real.pi * k.1) - (v + 2 * Real.pi * k.2)) : ℝ) : ℂ) *
            a2DualTerm t u v k := fun u v => by
    have hP0 : ∀ x y : ℝ, |(1 : ℝ)| ≤ 1 * (1 + |x| + |y|) ^ 0 := fun _ _ => by simp
    have hPz : ∀ x y : ℝ, |(0 : ℝ)| ≤ 1 * (1 + |x| + |y|) ^ 0 := fun _ _ => by simp
    have hd1 := deriv_tsum_dual_poly_1 ht (fun _ _ => 1) (fun _ _ => 0) 1 one_pos.le 0
      (fun x _ => hasDerivAt_const x 1) hP0 hPz u v
    have hd2 := deriv_tsum_dual_poly_2 ht (fun _ _ => 1) (fun _ _ => 0) 1 one_pos.le 0
      (fun _ y => hasDerivAt_const y 1) hP0 hPz u v
    unfold dPhi1
    simp only [Complex.ofReal_one, one_mul] at hd1 hd2
    rw [hd1, hd2]
    have hsb : ∀ c : ℝ, 0 ≤ c → ∀ f : ℝ → ℝ → ℝ,
        (∀ x y, |f x y| ≤ c * (1 + |x| + |y|) ^ 1) →
        Summable (fun k : ℤ × ℤ =>
          (f (u + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℂ) * a2DualTerm t u v k) :=
      fun c hc f hf => summable_dual_poly_at ht f c hc 1 hf u v
    have hs1 := hsb (4 / t) (by positivity) (fun x y => 0 - (2 / t) * (2 * x + y) * 1)
      fun x y => by
        rw [zero_sub, abs_neg, mul_one, abs_mul, abs_of_pos (by positivity : 0 < 2 / t), pow_one]
        have := abs_add_le (2 * x) y; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
        calc (2 / t) * |2 * x + y| ≤ (2 / t) * (2 * (1 + |x| + |y|)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (4 / t) * (1 + |x| + |y|) := by ring
    have hs2 := hsb (4 / t) (by positivity) (fun x y => 0 - (2 / t) * (x + 2 * y) * 1)
      fun x y => by
        rw [zero_sub, abs_neg, mul_one, abs_mul, abs_of_pos (by positivity : 0 < 2 / t), pow_one]
        have := abs_add_le x (2 * y); rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
        calc (2 / t) * |x + 2 * y| ≤ (2 / t) * (2 * (1 + |x| + |y|)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (4 / t) * (1 + |x| + |y|) := by ring
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun k => ?_; push_cast; ring
  let Q : ℝ → ℝ → ℝ := fun x y => -(2 / t) * (x - y)
  let Q1 : ℝ → ℝ → ℝ := fun _ _ => -(2 / t)
  have hQ_bd : ∀ x y, |Q x y| ≤ (2 / t) * (1 + |x| + |y|) ^ 1 := fun x y => by
    dsimp [Q]; rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / t), pow_one]
    exact mul_le_mul_of_nonneg_left ((abs_sub x y).trans (by linarith)) (by positivity)
  have hQ1_bd : ∀ x y, |Q1 x y| ≤ (2 / t) * (1 + |x| + |y|) ^ 1 := fun x y => by
    dsimp [Q1]; rw [abs_neg, abs_of_pos (by positivity : 0 < 2 / t), pow_one]
    nlinarith [abs_nonneg x, abs_nonneg y, show 0 < 2 / t by positivity]
  have h2d : ∀ u v : ℝ,
      dPhi2 (fun x y => ∑' k : ℤ × ℤ, a2DualTerm t x y k) u v =
        ∑' k : ℤ × ℤ,
          ((-(2 / t) + (4 / t ^ 2) * ((u + 2 * Real.pi * k.1) - (v + 2 * Real.pi * k.2)) *
            (2 * (u + 2 * Real.pi * k.1) + (v + 2 * Real.pi * k.2)) : ℝ) : ℂ) *
            a2DualTerm t u v k := fun u v => by
    unfold dPhi2; simp_rw [h1d]
    have hd := deriv_tsum_dual_poly_1 ht Q Q1 (2 / t) (by positivity) 1
      (fun x y => by simpa [Q, Q1] using ((hasDerivAt_id x).sub_const y).const_mul (-(2 / t)))
      hQ_bd hQ1_bd u v
    rw [hd]; refine tsum_congr fun k => ?_; dsimp [Q, Q1]; push_cast; ring
  let R : ℝ → ℝ → ℝ := fun x y => -(2 / t) + (4 / t ^ 2) * (x - y) * (2 * x + y)
  let R2 : ℝ → ℝ → ℝ := fun x y => -(4 / t ^ 2) * (x + 2 * y)
  let CR : ℝ := 2 / t + 16 / t ^ 2
  have hR_bd : ∀ x y, |R x y| ≤ CR * (1 + |x| + |y|) ^ 2 := fun x y => by
    set W : ℝ := 1 + |x| + |y|
    have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have hW2 : 1 ≤ W ^ 2 := by nlinarith
    have h1 : |x - y| ≤ W := (abs_sub x y).trans (by dsimp [W]; linarith)
    have h2 : |2 * x + y| ≤ 2 * W := by
      have := abs_add_le (2 * x) y; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have ht1 : 0 < 2 / t := by positivity
    have ht2 : 0 < 4 / t ^ 2 := by positivity
    calc |R x y| ≤ |-(2 / t)| + |(4 / t ^ 2) * (x - y) * (2 * x + y)| := abs_add_le _ _
      _ = 2 / t + (4 / t ^ 2) * |x - y| * |2 * x + y| := by
            rw [abs_neg, abs_of_pos ht1, abs_mul, abs_mul, abs_of_pos ht2]
      _ ≤ (2 / t) * W ^ 2 + (4 / t ^ 2) * W * (2 * W) := add_le_add (by nlinarith)
            (mul_le_mul (mul_le_mul_of_nonneg_left h1 ht2.le) h2 (abs_nonneg _) (by positivity))
      _ ≤ CR * W ^ 2 := by
            dsimp [CR]
            have : (4 / t ^ 2) * W * (2 * W) = (8 / t ^ 2) * W ^ 2 := by ring
            have : 16 / t ^ 2 = 4 * (4 / t ^ 2) := by ring
            nlinarith [sq_nonneg W]
  have hR2_bd : ∀ x y, |R2 x y| ≤ CR * (1 + |x| + |y|) ^ 2 := fun x y => by
    set W : ℝ := 1 + |x| + |y|
    have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have hW12 : W ≤ W ^ 2 := by nlinarith
    have h1 : |x + 2 * y| ≤ 2 * W := by
      have := abs_add_le x (2 * y); rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have ht1 : 0 < 2 / t := by positivity
    have ht2 : 0 < 4 / t ^ 2 := by positivity
    rw [show R2 x y = -(4 / t ^ 2) * (x + 2 * y) from rfl, abs_mul, abs_neg, abs_of_pos ht2]
    calc (4 / t ^ 2) * |x + 2 * y| ≤ (4 / t ^ 2) * (2 * W) :=
          mul_le_mul_of_nonneg_left h1 ht2.le
      _ ≤ CR * W ^ 2 := by
            dsimp [CR]
            have : 16 / t ^ 2 = 4 * (4 / t ^ 2) := by ring
            nlinarith [sq_nonneg W]
  unfold dPhi3; simp_rw [h2d]
  have hd := deriv_tsum_dual_poly_2 ht R R2 CR (by positivity) 2
    (fun x y => by
      have hlin := (((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul (4 / t ^ 2)).mul
        ((hasDerivAt_id y).const_add (2 * x))
      exact ((hasDerivAt_const y (-(2 / t))).add hlin).congr_deriv (by dsimp [R2]; ring))
    hR_bd hR2_bd φ₁ φ₂
  rw [hd]; refine tsum_congr fun k => ?_; dsimp [R, R2]; unfold a2RootProd; push_cast; ring

private theorem pow_le_pow_of_w {x y : ℝ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    (1 + |x| + |y|) ^ d₁ ≤ (1 + |x| + |y|) ^ d₂ :=
  pow_le_pow_right₀ (by linarith [abs_nonneg x, abs_nonneg y]) h

private theorem dPhi3_dual_a2RootProd {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    dPhi3 (fun u v => ∑' k : ℤ × ℤ,
        (a2RootProd (u + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℂ) *
          a2DualTerm t u v k) φ₁ φ₂ =
      ∑' k : ℤ × ℤ,
        (((2 / t ^ 3) * a2Poly t (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℝ) : ℂ) *
          a2DualTerm t φ₁ φ₂ k := by
  let P : ℝ → ℝ → ℝ := a2RootProd
  let P1 : ℝ → ℝ → ℝ := fun x y => 6 * x ^ 2 + 6 * x * y - 3 * y ^ 2
  let P2 : ℝ → ℝ → ℝ := fun x y => 3 * x ^ 2 - 6 * x * y - 6 * y ^ 2
  let P12 : ℝ → ℝ → ℝ := fun x y => 6 * x - 6 * y
  have hP_d1 : ∀ x y, HasDerivAt (fun u => P u y) (P1 x y) x := fun x y => by
    have hPeq : (fun u => P u y) = fun u => 2 * u ^ 3 + 3 * u ^ 2 * y - 3 * u * y ^ 2 - 2 * y ^ 3 :=
      funext fun u => by dsimp [P]; unfold a2RootProd; ring
    rw [hPeq]
    exact (((((hasDerivAt_pow 3 x).const_mul 2).add
      (((hasDerivAt_pow 2 x).const_mul 3).mul_const y)).sub
      (((hasDerivAt_id x).const_mul 3).mul_const (y ^ 2))).sub_const _).congr_deriv
      (by dsimp [P1]; ring)
  have hP_d2 : ∀ x y, HasDerivAt (fun v => P x v) (P2 x y) y := fun x y => by
    have hPeq : (fun v => P x v) = fun v => 2 * x ^ 3 + 3 * x ^ 2 * v - 3 * x * v ^ 2 - 2 * v ^ 3 :=
      funext fun v => by dsimp [P]; unfold a2RootProd; ring
    rw [hPeq]
    exact (((((hasDerivAt_const y (2 * x ^ 3)).add
      ((hasDerivAt_id y).const_mul (3 * x ^ 2))).sub
      ((hasDerivAt_pow 2 y).const_mul (3 * x))).sub
      ((hasDerivAt_pow 3 y).const_mul 2))).congr_deriv (by dsimp [P2]; ring)
  have hP_bd : ∀ x y, |P x y| ≤ 15 * (1 + |x| + |y|) ^ 3 := fun x y => by
    have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
    have h1 : |x - y| ≤ 1 + |x| + |y| := (abs_sub x y).trans (by linarith)
    have h2 : |2 * x + y| ≤ 2 * (1 + |x| + |y|) := by
      have := abs_add_le (2 * x) y; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    have h3 : |x + 2 * y| ≤ 2 * (1 + |x| + |y|) := by
      have := abs_add_le x (2 * y); rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    dsimp [P]; unfold a2RootProd; rw [abs_mul, abs_mul]
    calc _ ≤ (1 + |x| + |y|) * (2 * (1 + |x| + |y|)) * (2 * (1 + |x| + |y|)) :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _)
            (by positivity)
      _ ≤ 15 * (1 + |x| + |y|) ^ 3 := by
            nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + |x| + |y|) 3]
  have hP1_bd : ∀ x y, |P1 x y| ≤ 15 * (1 + |x| + |y|) ^ 3 := fun x y => by
    set W := 1 + |x| + |y|; have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
    have h1 : |x ^ 2| ≤ W ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 : |x * y| ≤ W ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
    have h3 : |y ^ 2| ≤ W ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    calc |P1 x y| ≤ |6 * x ^ 2 + 6 * x * y| + |3 * y ^ 2| := abs_sub _ _
      _ ≤ (6 * |x ^ 2| + 6 * |x * y|) + 3 * |y ^ 2| := add_le_add
            ((abs_add_le _ _).trans_eq (by
              rw [show 6 * x * y = 6 * (x * y) by ring, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 6)]))
            (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
      _ ≤ 15 * W ^ 2 := by linarith
      _ ≤ 15 * W ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_w (by omega)) (by norm_num)
  have hP2_bd : ∀ x y, |P2 x y| ≤ 15 * (1 + |x| + |y|) ^ 3 := fun x y => by
    set W := 1 + |x| + |y|; have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
    have h1 : |x ^ 2| ≤ W ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 : |x * y| ≤ W ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
    have h3 : |y ^ 2| ≤ W ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    calc |P2 x y| ≤ |3 * x ^ 2 - 6 * x * y| + |6 * y ^ 2| := abs_sub _ _
      _ ≤ (3 * |x ^ 2| + 6 * |x * y|) + 6 * |y ^ 2| := add_le_add
            ((abs_sub _ _).trans_eq (by
              rw [show 6 * x * y = 6 * (x * y) by ring, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 6)]))
            (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)])
      _ ≤ 15 * W ^ 2 := by linarith
      _ ≤ 15 * W ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_w (by omega)) (by norm_num)
  let Q : ℝ → ℝ → ℝ := fun x y => 3 * x ^ 2 + 12 * x * y + 3 * y ^ 2 - (2 / t) * (x - y) * P x y
  let Q1 : ℝ → ℝ → ℝ := fun x y => 6 * x + 12 * y - (2 / t) * (P x y + (x - y) * P1 x y)
  let Q2 : ℝ → ℝ → ℝ := fun x y => 12 * x + 6 * y - (2 / t) * (-P x y + (x - y) * P2 x y)
  let CQ : ℝ := 18 + 60 / t
  have h1d : ∀ u v : ℝ,
      dPhi1 (fun x y => ∑' k : ℤ × ℤ,
          (P (x + 2 * Real.pi * k.1) (y + 2 * Real.pi * k.2) : ℂ) * a2DualTerm t x y k) u v =
        ∑' k : ℤ × ℤ,
          (Q (u + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℂ) * a2DualTerm t u v k := by
    intro u v; unfold dPhi1
    rw [deriv_tsum_dual_poly_1 ht P P1 15 (by norm_num) 3 hP_d1 hP_bd hP1_bd u v,
      deriv_tsum_dual_poly_2 ht P P2 15 (by norm_num) 3 hP_d2 hP_bd hP2_bd u v]
    have hs1 := summable_dual_poly_at ht
      (fun x y => P1 x y - (2 / t) * (2 * x + y) * P x y) (15 + 60 / t) (by positivity) 4
      (fun x y => by
        set W := 1 + |x| + |y|
        have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
        have hlin : |2 * x + y| ≤ 2 * W := by
          have := abs_add_le (2 * x) y; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
        calc _ ≤ |P1 x y| + (2 / t) * |2 * x + y| * |P x y| :=
              (abs_sub _ _).trans_eq (by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / t)])
          _ ≤ 15 * W ^ 3 + (2 / t) * (2 * W) * (15 * W ^ 3) := add_le_add (hP1_bd x y)
              (mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity)) (hP_bd x y)
                (abs_nonneg _) (by positivity))
          _ ≤ (15 + 60 / t) * W ^ 4 := by
              have : 15 * W ^ 3 ≤ 15 * W ^ 4 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_w (by omega)) (by norm_num)
              linarith [show (2 / t) * (2 * W) * (15 * W ^ 3) = (60 / t) * W ^ 4 by ring]) u v
    have hs2 := summable_dual_poly_at ht
      (fun x y => P2 x y - (2 / t) * (x + 2 * y) * P x y) (15 + 60 / t) (by positivity) 4
      (fun x y => by
        set W := 1 + |x| + |y|
        have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
        have hlin : |x + 2 * y| ≤ 2 * W := by
          have := abs_add_le x (2 * y); rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
        calc _ ≤ |P2 x y| + (2 / t) * |x + 2 * y| * |P x y| :=
              (abs_sub _ _).trans_eq (by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / t)])
          _ ≤ 15 * W ^ 3 + (2 / t) * (2 * W) * (15 * W ^ 3) := add_le_add (hP2_bd x y)
              (mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity)) (hP_bd x y)
                (abs_nonneg _) (by positivity))
          _ ≤ (15 + 60 / t) * W ^ 4 := by
              have : 15 * W ^ 3 ≤ 15 * W ^ 4 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_w (by omega)) (by norm_num)
              linarith [show (2 / t) * (2 * W) * (15 * W ^ 3) = (60 / t) * W ^ 4 by ring]) u v
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun k => ?_; dsimp [Q, P1, P2]; push_cast; ring
  have hQ_bd : ∀ x y, |Q x y| ≤ CQ * (1 + |x| + |y|) ^ 4 := fun x y => by
    set W := 1 + |x| + |y|; have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
    have hxy : |x - y| ≤ W := (abs_sub x y).trans (by dsimp [W]; linarith)
    have hq0 : |3 * x ^ 2 + 12 * x * y + 3 * y ^ 2| ≤ 18 * W ^ 2 := by
      have h1 : |x ^ 2| ≤ W ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h2 : |x * y| ≤ W ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
      have h3 : |y ^ 2| ≤ W ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      calc _ ≤ (3 * |x ^ 2| + 12 * |x * y|) + 3 * |y ^ 2| := (abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans_eq (by
              rw [show 12 * x * y = 12 * (x * y) by ring, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 12)]))
              (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]))
        _ ≤ 18 * W ^ 2 := by linarith
    calc |Q x y| ≤ |3 * x ^ 2 + 12 * x * y + 3 * y ^ 2| + (2 / t) * |x - y| * |P x y| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / t)])
      _ ≤ 18 * W ^ 2 + (2 / t) * W * (15 * W ^ 3) := add_le_add hq0
          (mul_le_mul (mul_le_mul_of_nonneg_left hxy (by positivity)) (hP_bd x y)
            (abs_nonneg _) (by positivity))
      _ ≤ CQ * W ^ 4 := by
          have h18 : 18 * W ^ 2 ≤ 18 * W ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_w (by omega)) (by norm_num)
          have h30 : (2 / t) * W * (15 * W ^ 3) = (30 / t) * W ^ 4 := by ring
          have hnn : 0 ≤ (30 / t) * W ^ 4 := by positivity
          dsimp [CQ]; linarith [show (60 / t) * W ^ 4 = 2 * ((30 / t) * W ^ 4) by ring]
  have hQ1_bd : ∀ x y, |Q1 x y| ≤ CQ * (1 + |x| + |y|) ^ 4 := fun x y => by
    set W := 1 + |x| + |y|; have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
    have hxy : |x - y| ≤ W := (abs_sub x y).trans (by dsimp [W]; linarith)
    have hl : |6 * x + 12 * y| ≤ 12 * W := by
      have := abs_add_le (6 * x) (12 * y)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos (by norm_num : (0 : ℝ) < 12)] at this; linarith
    have hr : |P x y + (x - y) * P1 x y| ≤ 30 * W ^ 4 := by
      calc _ ≤ |P x y| + |x - y| * |P1 x y| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ 15 * W ^ 3 + W * (15 * W ^ 3) := add_le_add (hP_bd x y)
            (mul_le_mul hxy (hP1_bd x y) (abs_nonneg _) (by positivity))
        _ ≤ 30 * W ^ 4 := by
            have := mul_le_mul_of_nonneg_left (pow_le_pow_of_w (x := x) (y := y) (d₁ := 3) (d₂ := 4)
              (by omega)) (by norm_num : (0 : ℝ) ≤ 15)
            linarith [show W * (15 * W ^ 3) = 15 * W ^ 4 by ring]
    calc |Q1 x y| ≤ |6 * x + 12 * y| + (2 / t) * |P x y + (x - y) * P1 x y| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / t)])
      _ ≤ 12 * W + (2 / t) * (30 * W ^ 4) := add_le_add hl
          (mul_le_mul_of_nonneg_left hr (by positivity))
      _ ≤ CQ * W ^ 4 := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_of_w (x := x) (y := y) (d₁ := 1) (d₂ := 4)
            (by omega)) (by norm_num : (0 : ℝ) ≤ 12)
          simp only [pow_one] at this; dsimp [CQ]
          linarith [show (2 / t) * (30 * W ^ 4) = (60 / t) * W ^ 4 by ring,
            pow_nonneg (by positivity : 0 ≤ W) 4]
  have hQ_d1 : ∀ x y, HasDerivAt (fun u => Q u y) (Q1 x y) x := fun x y => by
    have hlin := ((((hasDerivAt_pow 2 x).const_mul 3).add
      (((hasDerivAt_id x).const_mul 12).mul_const y)).add_const (3 * y ^ 2))
    have hprod := (((hasDerivAt_id x).sub_const y).const_mul (2 / t)).mul (hP_d1 x y)
    exact (hlin.sub hprod).congr_deriv (by dsimp [Q1]; ring)
  let R : ℝ → ℝ → ℝ := fun x y => Q1 x y - (2 / t) * (2 * x + y) * Q x y
  have h2d : ∀ u v : ℝ,
      dPhi2 (fun x y => ∑' k : ℤ × ℤ,
          (P (x + 2 * Real.pi * k.1) (y + 2 * Real.pi * k.2) : ℂ) * a2DualTerm t x y k) u v =
        ∑' k : ℤ × ℤ,
          (R (u + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℂ) * a2DualTerm t u v k := by
    intro u v; unfold dPhi2; simp_rw [h1d]
    exact deriv_tsum_dual_poly_1 ht Q Q1 CQ (by positivity) 4 hQ_d1 hQ_bd hQ1_bd u v
  let R2 : ℝ → ℝ → ℝ := fun x y =>
    12 - (2 / t) * (P2 x y - P1 x y + (x - y) * P12 x y) -
      (2 / t) * (Q x y + (2 * x + y) * Q2 x y)
  have hP1_d2 : ∀ x y, HasDerivAt (fun v => P1 x v) (P12 x y) y := fun x y => by
    have := (((hasDerivAt_const y (6 * x ^ 2)).add ((hasDerivAt_id y).const_mul (6 * x))).sub
      ((hasDerivAt_pow 2 y).const_mul 3))
    exact this.congr_deriv (by dsimp [P12]; ring)
  have hQ_d2 : ∀ x y, HasDerivAt (fun v => Q x v) (Q2 x y) y := fun x y => by
    have hlin := (((hasDerivAt_const y (3 * x ^ 2)).add ((hasDerivAt_id y).const_mul (12 * x))).add
      ((hasDerivAt_pow 2 y).const_mul 3))
    have hprod := (((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul (2 / t)).mul (hP_d2 x y)
    exact (hlin.sub hprod).congr_deriv (by dsimp [Q2]; ring)
  have hR_d2 : ∀ x y, HasDerivAt (fun v => R x v) (R2 x y) y := fun x y => by
    have hq1_d2 : HasDerivAt (fun v => Q1 x v)
        (12 - (2 / t) * (P2 x y - P1 x y + (x - y) * P12 x y)) y := by
      have hl := ((hasDerivAt_const y (6 * x)).add ((hasDerivAt_id y).const_mul 12))
      have hr := ((hP_d2 x y).add (((hasDerivAt_const y x).sub (hasDerivAt_id y)).mul
        (hP1_d2 x y))).const_mul (2 / t)
      exact (hl.sub hr).congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
    have hpr := (((hasDerivAt_id y).const_add (2 * x)).const_mul (2 / t)).mul (hQ_d2 x y)
    exact (hq1_d2.sub hpr).congr_deriv (by dsimp [R2]; ring)
  let CR : ℝ := 30 + 330 / t + 480 / t ^ 2
  have hQ2_bd : ∀ x y, |Q2 x y| ≤ CQ * (1 + |x| + |y|) ^ 4 := fun x y => by
    set W := 1 + |x| + |y|; have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
    have hxy : |x - y| ≤ W := (abs_sub x y).trans (by dsimp [W]; linarith)
    have hl : |12 * x + 6 * y| ≤ 12 * W := by
      have := abs_add_le (12 * x) (6 * y)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_of_pos (by norm_num : (0 : ℝ) < 6)] at this; linarith
    have hr : |-P x y + (x - y) * P2 x y| ≤ 30 * W ^ 4 := by
      calc _ ≤ |-P x y| + |x - y| * |P2 x y| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ = |P x y| + |x - y| * |P2 x y| := by rw [abs_neg]
        _ ≤ 15 * W ^ 3 + W * (15 * W ^ 3) := add_le_add (hP_bd x y)
            (mul_le_mul hxy (hP2_bd x y) (abs_nonneg _) (by positivity))
        _ ≤ 30 * W ^ 4 := by
            have := mul_le_mul_of_nonneg_left (pow_le_pow_of_w (x := x) (y := y) (d₁ := 3) (d₂ := 4)
              (by omega)) (by norm_num : (0 : ℝ) ≤ 15)
            linarith [show W * (15 * W ^ 3) = 15 * W ^ 4 by ring]
    calc |Q2 x y| ≤ |12 * x + 6 * y| + (2 / t) * |-P x y + (x - y) * P2 x y| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / t)])
      _ ≤ 12 * W + (2 / t) * (30 * W ^ 4) := add_le_add hl
          (mul_le_mul_of_nonneg_left hr (by positivity))
      _ ≤ CQ * W ^ 4 := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_of_w (x := x) (y := y) (d₁ := 1) (d₂ := 4)
            (by omega)) (by norm_num : (0 : ℝ) ≤ 12)
          simp only [pow_one] at this; dsimp [CQ]
          linarith [show (2 / t) * (30 * W ^ 4) = (60 / t) * W ^ 4 by ring,
            pow_nonneg (by positivity : 0 ≤ W) 4]
  have hR_bd : ∀ x y, |R x y| ≤ CR * (1 + |x| + |y|) ^ 5 := fun x y => by
    set W := 1 + |x| + |y|; have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have hlin : |2 * x + y| ≤ 2 * W := by
      have := abs_add_le (2 * x) y; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    calc |R x y| ≤ |Q1 x y| + (2 / t) * |2 * x + y| * |Q x y| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / t)])
      _ ≤ CQ * W ^ 4 + (2 / t) * (2 * W) * (CQ * W ^ 4) := add_le_add (hQ1_bd x y)
          (mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity)) (hQ_bd x y)
            (abs_nonneg _) (by positivity))
      _ ≤ CQ * (1 + 4 / t) * W ^ 5 := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_of_w (x := x) (y := y) (d₁ := 4) (d₂ := 5)
            (by omega)) (by positivity : 0 ≤ CQ)
          linarith [show (2 / t) * (2 * W) * (CQ * W ^ 4) = CQ * (4 / t) * W ^ 5 by ring]
      _ ≤ CR * W ^ 5 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [CR, CQ]
          have h1 : 0 < 1 / t := by positivity
          have h2 : 0 < 1 / t ^ 2 := by positivity
          have heq : (18 + 60 / t) * (1 + 4 / t) = 18 + 132 * (1 / t) + 240 * (1 / t ^ 2) := by
            field_simp [ht.ne']; ring
          have hcr : 30 + 330 / t + 480 / t ^ 2 = 30 + 330 * (1 / t) + 480 * (1 / t ^ 2) := by
            field_simp [ht.ne']
          linarith
  have hR2_bd : ∀ x y, |R2 x y| ≤ CR * (1 + |x| + |y|) ^ 5 := fun x y => by
    set W := 1 + |x| + |y|; have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have ⟨hx, hy⟩ := abs_le_of_w (x := x) (y := y)
    have hxy : |x - y| ≤ W := (abs_sub x y).trans (by dsimp [W]; linarith)
    have hlin : |2 * x + y| ≤ 2 * W := by
      have := abs_add_le (2 * x) y; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      dsimp [W]; linarith [abs_nonneg x, abs_nonneg y]
    have h12 : |P12 x y| ≤ 6 * W := by
      have := abs_sub (6 * x) (6 * y)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at this; linarith
    have hm1 : |P2 x y - P1 x y + (x - y) * P12 x y| ≤ 36 * W ^ 3 := by
      have ha : |P2 x y - P1 x y| ≤ 30 * W ^ 3 :=
        (abs_sub _ _).trans (by linarith [hP2_bd x y, hP1_bd x y])
      have hb : |(x - y) * P12 x y| ≤ 6 * W ^ 3 := by
        rw [abs_mul]
        calc _ ≤ W * (6 * W) := mul_le_mul hxy h12 (abs_nonneg _) (by positivity)
          _ = 6 * W ^ 2 := by ring
          _ ≤ 6 * W ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_w (by omega)) (by norm_num)
      linarith [abs_add_le (P2 x y - P1 x y) ((x - y) * P12 x y)]
    have hm2 : |Q x y + (2 * x + y) * Q2 x y| ≤ 3 * CQ * W ^ 5 := by
      have ha : |Q x y| ≤ CQ * W ^ 5 := (hQ_bd x y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_w (by omega)) (by positivity))
      have hb : |(2 * x + y) * Q2 x y| ≤ 2 * CQ * W ^ 5 := by
        rw [abs_mul]
        exact (mul_le_mul hlin (hQ2_bd x y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith [abs_add_le (Q x y) ((2 * x + y) * Q2 x y)]
    calc |R2 x y| ≤ (12 + (2 / t) * |P2 x y - P1 x y + (x - y) * P12 x y|) +
            (2 / t) * |Q x y + (2 * x + y) * Q2 x y| := by
          dsimp [R2]
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans_eq ?_) ?_)
          · rw [abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_mul,
              abs_of_pos (by positivity : 0 < 2 / t)]
          · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / t)]
      _ ≤ (12 + (2 / t) * (36 * W ^ 3)) + (2 / t) * (3 * CQ * W ^ 5) := add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm1 (by positivity)))
          (mul_le_mul_of_nonneg_left hm2 (by positivity))
      _ ≤ (12 + (72 / t) + (108 / t + 360 / t ^ 2)) * W ^ 5 := by
          have hw35 : W ^ 3 ≤ W ^ 5 := pow_le_pow_of_w (by omega)
          have hw05 : 1 ≤ W ^ 5 := by
            simpa using pow_le_pow_of_w (x := x) (y := y) (d₁ := 0) (d₂ := 5) (by omega)
          have h12' : (12 : ℝ) ≤ 12 * W ^ 5 := by linarith
          have h72' : (2 / t) * (36 * W ^ 3) ≤ (72 / t) * W ^ 5 := by
            rw [show (2 / t) * (36 * W ^ 3) = (72 / t) * W ^ 3 by ring]
            exact mul_le_mul_of_nonneg_left hw35 (by positivity)
          have h360' : (2 / t) * (3 * CQ * W ^ 5) = (108 / t + 360 / t ^ 2) * W ^ 5 := by
            dsimp [CQ]; field_simp [ht.ne']; ring
          linarith
      _ ≤ CR * W ^ 5 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [CR]
          have h1 : 0 < 1 / t := by positivity
          have h2 : 0 < 1 / t ^ 2 := by positivity
          have hL : 12 + 72 / t + (108 / t + 360 / t ^ 2) =
              12 + 180 * (1 / t) + 360 * (1 / t ^ 2) := by field_simp [ht.ne']; ring
          have hR : 30 + 330 / t + 480 / t ^ 2 =
              30 + 330 * (1 / t) + 480 * (1 / t ^ 2) := by field_simp [ht.ne']
          linarith
  change dPhi3 (fun u v => ∑' k : ℤ × ℤ,
    (P (u + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℂ) * a2DualTerm t u v k) φ₁ φ₂ = _
  unfold dPhi3; simp_rw [h2d]
  have hd := deriv_tsum_dual_poly_2 ht R R2 CR (by positivity) 5 hR_d2 hR_bd hR2_bd φ₁ φ₂
  rw [hd]; refine tsum_congr fun k => ?_
  dsimp [R, R2, Q, Q1, Q2, P, P1, P2, P12]; unfold a2Poly a2RootProd a2NormSq
  push_cast; field_simp [ht.ne']; ring

/-- Exact `D_φ` Poisson dual of the master `A₂` theta series. -/
theorem dPhi3_a2Theta_eq_dual {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    dPhi3 (a2Theta t) φ₁ φ₂ =
      ((-(32 * Real.sqrt 3 * Real.pi / t ^ 4) : ℝ) : ℂ) *
        ∑' k : ℤ × ℤ,
          (a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℂ) *
            a2DualTerm t φ₁ φ₂ k := by
  have heq : a2Theta t = fun u v =>
      ((4 * Real.sqrt 3 * Real.pi / t : ℝ) : ℂ) * ∑' k : ℤ × ℤ, a2DualTerm t u v k :=
    funext fun u => funext fun v => a2Theta_poisson ht u v
  have hcmul : ∀ (c : ℂ) (f : ℝ → ℝ → ℂ) (u v : ℝ),
      dPhi3 (fun x y => c * f x y) u v = c * dPhi3 f u v := fun c f u v => by
    unfold dPhi3 dPhi2 dPhi1
    simp only [deriv_const_mul_field', ← mul_sub]
  rw [heq, hcmul, dPhi3_dual_one ht φ₁ φ₂, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_; push_cast; ring

/-- Exact `D_φ²` Poisson dual of the master `A₂` theta series (sixth-order polynomial). -/
theorem dPhi3_sq_a2Theta_eq_dual {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    dPhi3 (dPhi3 (a2Theta t)) φ₁ φ₂ =
      ((-(64 * Real.sqrt 3 * Real.pi / t ^ 7) : ℝ) : ℂ) *
        ∑' k : ℤ × ℤ,
          (a2Poly t (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℂ) *
            a2DualTerm t φ₁ φ₂ k := by
  have heq : dPhi3 (a2Theta t) = fun u v =>
      ((-(32 * Real.sqrt 3 * Real.pi / t ^ 4) : ℝ) : ℂ) *
        ∑' k : ℤ × ℤ,
          (a2RootProd (u + 2 * Real.pi * k.1) (v + 2 * Real.pi * k.2) : ℂ) *
            a2DualTerm t u v k :=
    funext fun u => funext fun v => dPhi3_a2Theta_eq_dual ht u v
  have hcmul : ∀ (c : ℂ) (f : ℝ → ℝ → ℂ) (u v : ℝ),
      dPhi3 (fun x y => c * f x y) u v = c * dPhi3 f u v := fun c f u v => by
    unfold dPhi3 dPhi2 dPhi1
    simp only [deriv_const_mul_field', ← mul_sub]
  rw [heq, hcmul, dPhi3_dual_a2RootProd ht φ₁ φ₂, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_; push_cast; ring

end
end BotgeAnalysisLean


