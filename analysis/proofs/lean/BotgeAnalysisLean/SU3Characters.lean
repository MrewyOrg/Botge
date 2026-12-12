/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Gauge
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# SU(3) Weyl Characters, Pieri Fusion, and Plancherel Orthonormality (`thm:su3-weyl-characters`)

Formalizes the irreducible representations `(p, q)` of `SU(3)` via the explicit Gelfand–Tsetlin
monomial sum, proves the Weyl character numerator-denominator identity
`χ_{p,q}(θ₁, θ₂) · A_{(2,1,0)}(θ₁, θ₂) = A_{(p+q+2, q+1, 0)}(θ₁, θ₂)`, character dimension,
strict interior modulus bound `‖χ_{p,q}(π, 0)‖ < d_{p,q}` for `(p, q) ≠ (0, 0)`, charge
conjugation symmetry, `ℤ₃` center triality, Pieri tensor fusion for `3 ⊗ (p, q)` and
`3̄ ⊗ (p, q)`, and exact 2D Weyl orthonormality on `[-π, π]²`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex

/-! ### Combinatorial `SU(3)` Irrep Data -/

/-- Dimension `d_{p,q} = (p + 1)(q + 1)(p + q + 2) / 2` of the `(p, q)` `SU(3)` irrep. -/
def irrepDim (p q : ℕ) : ℕ :=
  (p + 1) * (q + 1) * (p + q + 2) / 2

theorem two_mul_irrepDim (p q : ℕ) :
    2 * irrepDim p q = (p + 1) * (q + 1) * (p + q + 2) := by
  have heven : 2 ∣ (p + 1) * (q + 1) * (p + q + 2) := by
    by_cases hp : Even (p + 1)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_iff_two_dvd.mp hp) _) _
    · by_cases hq : Even (q + 1)
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_iff_two_dvd.mp hq) _) _
      · rw [Nat.not_even_iff_odd] at hp hq
        have hp_mod : (p + 1) % 2 = 1 := Nat.odd_iff.mp hp
        have hq_mod : (q + 1) % 2 = 1 := Nat.odd_iff.mp hq
        have hpq : 2 ∣ p + q + 2 := ⟨(p + 1 + (q + 1)) / 2, by omega⟩
        exact dvd_mul_of_dvd_right hpq _
  exact Nat.mul_div_cancel' heven

theorem irrepDim_pos (p q : ℕ) : 0 < irrepDim p q := by
  have h := two_mul_irrepDim p q
  have h1 : 1 ≤ p + 1 := Nat.succ_pos p
  have h2 : 1 ≤ q + 1 := Nat.succ_pos q
  have h3 : 2 ≤ p + q + 2 := by omega
  have h12 : 1 ≤ (p + 1) * (q + 1) := by nlinarith
  have h123 : 2 ≤ (p + 1) * (q + 1) * (p + q + 2) := by nlinarith
  omega

theorem irrepDim_symm (p q : ℕ) : irrepDim p q = irrepDim q p := by
  have h1 := two_mul_irrepDim p q
  have h2 := two_mul_irrepDim q p
  have hr : (p + 1) * (q + 1) * (p + q + 2) = (q + 1) * (p + 1) * (q + p + 2) := by ring
  omega

@[simp] theorem irrepDim_zero_zero : irrepDim 0 0 = 1 := rfl
@[simp] theorem irrepDim_one_zero : irrepDim 1 0 = 3 := rfl
@[simp] theorem irrepDim_zero_one : irrepDim 0 1 = 3 := rfl
@[simp] theorem irrepDim_one_one : irrepDim 1 1 = 8 := rfl
@[simp] theorem irrepDim_two_zero : irrepDim 2 0 = 6 := rfl
@[simp] theorem irrepDim_zero_two : irrepDim 0 2 = 6 := rfl

theorem irrepDim_eq_one_iff (p q : ℕ) : irrepDim p q = 1 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have hmul := two_mul_irrepDim p q
    rw [h, mul_one] at hmul
    by_contra hpq
    have hp_or_hq : 1 ≤ p ∨ 1 ≤ q := by omega
    rcases hp_or_hq with hp | hq
    · have h1 : 2 ≤ p + 1 := by omega
      have h2 : 1 ≤ q + 1 := Nat.succ_pos q
      have h3 : 3 ≤ p + q + 2 := by omega
      have h12 : 2 ≤ (p + 1) * (q + 1) := by nlinarith
      have h123 : 6 ≤ (p + 1) * (q + 1) * (p + q + 2) := by nlinarith
      omega
    · have h1 : 1 ≤ p + 1 := Nat.succ_pos p
      have h2 : 2 ≤ q + 1 := by omega
      have h3 : 3 ≤ p + q + 2 := by omega
      have h12 : 2 ≤ (p + 1) * (q + 1) := by nlinarith
      have h123 : 6 ≤ (p + 1) * (q + 1) * (p + q + 2) := by nlinarith
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem irrepDim_ge_three {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) : 3 ≤ irrepDim p q := by
  have hmul := two_mul_irrepDim p q
  rcases hpq with hp | hq
  · have h1 : 2 ≤ p + 1 := by omega
    have h2 : 1 ≤ q + 1 := Nat.succ_pos q
    have h3 : 3 ≤ p + q + 2 := by omega
    have h12 : 2 ≤ (p + 1) * (q + 1) := by nlinarith
    have h123 : 6 ≤ (p + 1) * (q + 1) * (p + q + 2) := by nlinarith
    omega
  · have h1 : 1 ≤ p + 1 := Nat.succ_pos p
    have h2 : 2 ≤ q + 1 := by omega
    have h3 : 3 ≤ p + q + 2 := by omega
    have h12 : 2 ≤ (p + 1) * (q + 1) := by nlinarith
    have h123 : 6 ≤ (p + 1) * (q + 1) * (p + q + 2) := by nlinarith
    omega

/-- Quadratic Casimir eigenvalue `C₂(p, q) = (p² + p q + q² + 3 p + 3 q) / 3`. -/
noncomputable def irrepCasimir (p q : ℕ) : ℝ :=
  ((p ^ 2 + p * q + q ^ 2 + 3 * p + 3 * q : ℕ) : ℝ) / 3

theorem irrepCasimir_symm (p q : ℕ) : irrepCasimir p q = irrepCasimir q p := by
  unfold irrepCasimir
  congr 1
  norm_cast
  ring

theorem irrepCasimir_nonneg (p q : ℕ) : 0 ≤ irrepCasimir p q := by
  unfold irrepCasimir
  positivity

theorem irrepCasimir_pos {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) : 0 < irrepCasimir p q := by
  unfold irrepCasimir
  have hnum : 0 < p ^ 2 + p * q + q ^ 2 + 3 * p + 3 * q := by
    rcases hpq with hp | hq
    · have : 0 < 3 * p := by omega
      omega
    · have : 0 < 3 * q := by omega
      omega
  have hcast : (0 : ℝ) < ((p ^ 2 + p * q + q ^ 2 + 3 * p + 3 * q : ℕ) : ℝ) := by
    exact_mod_cast hnum
  linarith

@[simp] theorem irrepCasimir_zero_zero : irrepCasimir 0 0 = 0 := by norm_num [irrepCasimir]
@[simp] theorem irrepCasimir_one_zero : irrepCasimir 1 0 = 4 / 3 := by norm_num [irrepCasimir]
@[simp] theorem irrepCasimir_zero_one : irrepCasimir 0 1 = 4 / 3 := by norm_num [irrepCasimir]
@[simp] theorem irrepCasimir_one_one : irrepCasimir 1 1 = 3 := by norm_num [irrepCasimir]

/-- `ℤ₃` center triality `(p + 2 q) mod 3`. -/
def irrepTriality (p q : ℕ) : ℕ :=
  (p + 2 * q) % 3

theorem irrepTriality_conj (p q : ℕ) :
    (irrepTriality p q + irrepTriality q p) % 3 = 0 := by
  unfold irrepTriality
  omega

/-- Shifted highest-weight triple `ρ + λ(p, q) = (p + q + 2, q + 1, 0)`. -/
def irrepShift (p q : ℕ) : ℤ × ℤ × ℤ :=
  ((p + q + 2 : ℕ), (q + 1 : ℕ), 0)

/-! ### Weyl Monomials, Alternating Sums, and Gelfand–Tsetlin Polynomials -/

/-- Monomial weight `z₁^{k₁} z₂^{k₂} z₃^{k₃}` on the diagonal `SU(3)` maximal torus. -/
noncomputable def weylWeight (k₁ k₂ k₃ : ℤ) (θ₁ θ₂ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((((k₁ - k₃ : ℤ) : ℝ) * θ₁ + ((k₂ - k₃ : ℤ) : ℝ) * θ₂) : ℝ))

theorem weylWeight_shift (k₁ k₂ k₃ c : ℤ) (θ₁ θ₂ : ℝ) :
    weylWeight (k₁ + c) (k₂ + c) (k₃ + c) θ₁ θ₂ = weylWeight k₁ k₂ k₃ θ₁ θ₂ := by
  unfold weylWeight
  have h1 : (k₁ + c) - (k₃ + c) = k₁ - k₃ := by omega
  have h2 : (k₂ + c) - (k₃ + c) = k₂ - k₃ := by omega
  rw [h1, h2]

theorem weylWeight_add (a₁ a₂ a₃ b₁ b₂ b₃ : ℤ) (θ₁ θ₂ : ℝ) :
    weylWeight a₁ a₂ a₃ θ₁ θ₂ * weylWeight b₁ b₂ b₃ θ₁ θ₂ =
      weylWeight (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) θ₁ θ₂ := by
  unfold weylWeight
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem weylWeight_star (k₁ k₂ k₃ : ℤ) (θ₁ θ₂ : ℝ) :
    star (weylWeight k₁ k₂ k₃ θ₁ θ₂) = weylWeight (-k₁) (-k₂) (-k₃) θ₁ θ₂ := by
  unfold weylWeight
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem weylWeight_eq_prod (k₁ k₂ k₃ : ℕ) (θ₁ θ₂ : ℝ) :
    weylWeight k₁ k₂ k₃ θ₁ θ₂ =
      Complex.exp (Complex.I * θ₁) ^ k₁ *
        Complex.exp (Complex.I * θ₂) ^ k₂ *
        Complex.exp (-Complex.I * (θ₁ + θ₂)) ^ k₃ := by
  unfold weylWeight
  simp only [← Complex.exp_nat_mul]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_weylWeight (k₁ k₂ k₃ : ℤ) :
    Continuous (fun p : ℝ × ℝ => weylWeight k₁ k₂ k₃ p.1 p.2) := by
  unfold weylWeight
  refine Complex.continuous_exp.comp ?_
  refine Continuous.mul continuous_const ?_
  refine Complex.continuous_ofReal.comp ?_
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

/-- Algebraic Gelfand–Tsetlin polynomial `gtChar p q z₁ z₂ z₃` in any commutative ring. -/
def gtChar {R : Type*} [CommRing R] (p q : ℕ) (z₁ z₂ z₃ : R) : R :=
  ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a,
    z₁ ^ c * z₂ ^ (a + b - c) * z₃ ^ (p + 2 * q - a - b)

/-- Algebraic 3-variable Weyl antisymmetric sum `A_{(l₁, l₂, l₃)}(z₁, z₂, z₃)`. -/
def altPolyRing {R : Type*} [CommRing R] (l₁ l₂ l₃ : ℕ) (z₁ z₂ z₃ : R) : R :=
  z₁ ^ l₁ * z₂ ^ l₂ * z₃ ^ l₃ - z₁ ^ l₁ * z₃ ^ l₂ * z₂ ^ l₃
    - z₂ ^ l₁ * z₁ ^ l₂ * z₃ ^ l₃ + z₂ ^ l₁ * z₃ ^ l₂ * z₁ ^ l₃
    + z₃ ^ l₁ * z₁ ^ l₂ * z₂ ^ l₃ - z₃ ^ l₁ * z₂ ^ l₂ * z₁ ^ l₃

/-- Weyl alternating sum `A_{(l₁, l₂, l₃)}(θ₁, θ₂)` on `T²`. -/
noncomputable def altPoly (l₁ l₂ l₃ : ℤ) (θ₁ θ₂ : ℝ) : ℂ :=
  weylWeight l₁ l₂ l₃ θ₁ θ₂ - weylWeight l₁ l₃ l₂ θ₁ θ₂
    - weylWeight l₂ l₁ l₃ θ₁ θ₂ + weylWeight l₂ l₃ l₁ θ₁ θ₂
    + weylWeight l₃ l₁ l₂ θ₁ θ₂ - weylWeight l₃ l₂ l₁ θ₁ θ₂

theorem altPoly_shift (l₁ l₂ l₃ c : ℤ) (θ₁ θ₂ : ℝ) :
    altPoly (l₁ + c) (l₂ + c) (l₃ + c) θ₁ θ₂ = altPoly l₁ l₂ l₃ θ₁ θ₂ := by
  unfold altPoly
  simp only [weylWeight_shift]

theorem altPoly_swap₁₂ (l₁ l₂ l₃ : ℤ) (θ₁ θ₂ : ℝ) :
    altPoly l₂ l₁ l₃ θ₁ θ₂ = -altPoly l₁ l₂ l₃ θ₁ θ₂ := by
  unfold altPoly
  ring

theorem altPoly_swap₂₃ (l₁ l₂ l₃ : ℤ) (θ₁ θ₂ : ℝ) :
    altPoly l₁ l₃ l₂ θ₁ θ₂ = -altPoly l₁ l₂ l₃ θ₁ θ₂ := by
  unfold altPoly
  ring

theorem altPoly_swap₁₃ (l₁ l₂ l₃ : ℤ) (θ₁ θ₂ : ℝ) :
    altPoly l₃ l₂ l₁ θ₁ θ₂ = -altPoly l₁ l₂ l₃ θ₁ θ₂ := by
  unfold altPoly
  ring

theorem altPoly_eq_zero_of_eq₁₂ (l₁ l₃ : ℤ) (θ₁ θ₂ : ℝ) :
    altPoly l₁ l₁ l₃ θ₁ θ₂ = 0 := by
  unfold altPoly
  ring

theorem altPoly_eq_zero_of_eq₂₃ (l₁ l₂ : ℤ) (θ₁ θ₂ : ℝ) :
    altPoly l₁ l₂ l₂ θ₁ θ₂ = 0 := by
  unfold altPoly
  ring

theorem altPoly_star (l₁ l₂ l₃ : ℤ) (θ₁ θ₂ : ℝ) :
    star (altPoly l₁ l₂ l₃ θ₁ θ₂) = -altPoly (-l₃) (-l₂) (-l₁) θ₁ θ₂ := by
  unfold altPoly
  simp only [star_sub, star_add, weylWeight_star]
  ring

theorem altPoly_eq_nat_ring (l₁ l₂ l₃ : ℕ) (θ₁ θ₂ : ℝ) :
    altPoly l₁ l₂ l₃ θ₁ θ₂ =
      altPolyRing l₁ l₂ l₃ (Complex.exp (Complex.I * θ₁))
        (Complex.exp (Complex.I * θ₂)) (Complex.exp (-Complex.I * (θ₁ + θ₂))) := by
  unfold altPoly altPolyRing
  simp only [weylWeight_eq_prod]
  ring

theorem continuous_altPoly (l₁ l₂ l₃ : ℤ) :
    Continuous (fun p : ℝ × ℝ => altPoly l₁ l₂ l₃ p.1 p.2) := by
  unfold altPoly
  exact (((((continuous_weylWeight l₁ l₂ l₃).sub (continuous_weylWeight l₁ l₃ l₂)).sub
    (continuous_weylWeight l₂ l₁ l₃)).add (continuous_weylWeight l₂ l₃ l₁)).add
    (continuous_weylWeight l₃ l₁ l₂)).sub (continuous_weylWeight l₃ l₂ l₁)

private theorem gtChar_inner_telescope {R : Type*} [CommRing R] (x y : R) :
    ∀ a b : ℕ, b ≤ a →
      (x - y) * ∑ c ∈ Finset.Icc b a, x ^ c * y ^ (a + b - c) =
        x ^ (a + 1) * y ^ b - x ^ b * y ^ (a + 1) := by
  intro a b hba
  induction a, hba using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hsub : b + b - b = b := by omega
    rw [hsub]
    ring
  | succ a hba ih =>
    have hle : b ≤ a + 1 := Nat.le_succ_of_le hba
    rw [Finset.sum_Icc_succ_top hle]
    have htop : a + 1 + b - (a + 1) = b := by omega
    have hsub_sum : ∑ c ∈ Finset.Icc b a, x ^ c * y ^ (a + 1 + b - c) =
        y * ∑ c ∈ Finset.Icc b a, x ^ c * y ^ (a + b - c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hca : c ≤ a := (Finset.mem_Icc.mp hc).2
      have hexp : a + 1 + b - c = (a + b - c) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [_root_.mul_add, htop, hsub_sum]
    calc
      (x - y) * (y * ∑ c ∈ Finset.Icc b a, x ^ c * y ^ (a + b - c)) +
          (x - y) * (x ^ (a + 1) * y ^ b)
          = y * ((x - y) * ∑ c ∈ Finset.Icc b a, x ^ c * y ^ (a + b - c)) +
              (x - y) * (x ^ (a + 1) * y ^ b) := by ring
      _ = y * (x ^ (a + 1) * y ^ b - x ^ b * y ^ (a + 1)) +
            (x - y) * (x ^ (a + 1) * y ^ b) := by rw [ih]
      _ = x ^ (a + 1 + 1) * y ^ b - x ^ b * y ^ (a + 1 + 1) := by ring

private theorem gtChar_upper_sum {R : Type*} [CommRing R] (x z : R) (p q : ℕ) :
    (x - z) * ∑ a ∈ Finset.Icc q (p + q), x ^ (a + 1) * z ^ (p + q - a) =
      x ^ (p + q + 2) - x ^ (q + 1) * z ^ (p + 1) := by
  induction p with
  | zero =>
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
      mul_one, pow_one]
    ring
  | succ p ih =>
    have heq : p + 1 + q = p + q + 1 := by omega
    have hle : q ≤ p + q + 1 := by omega
    rw [heq, Finset.sum_Icc_succ_top hle]
    have htop : p + q + 1 - (p + q + 1) = 0 := by omega
    have hsub_sum :
        ∑ a ∈ Finset.Icc q (p + q), x ^ (a + 1) * z ^ (p + q + 1 - a) =
          z * ∑ a ∈ Finset.Icc q (p + q), x ^ (a + 1) * z ^ (p + q - a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haq : a ≤ p + q := (Finset.mem_Icc.mp ha).2
      have hexp : p + q + 1 - a = (p + q - a) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [_root_.mul_add, htop, hsub_sum]
    calc
      (x - z) * (z * ∑ a ∈ Finset.Icc q (p + q), x ^ (a + 1) * z ^ (p + q - a)) +
          (x - z) * (x ^ (p + q + 1 + 1) * z ^ 0)
          = z * ((x - z) * ∑ a ∈ Finset.Icc q (p + q), x ^ (a + 1) * z ^ (p + q - a)) +
              (x - z) * x ^ (p + q + 2) := by simp; ring
      _ = z * (x ^ (p + q + 2) - x ^ (q + 1) * z ^ (p + 1)) +
            (x - z) * x ^ (p + q + 2) := by rw [ih]
      _ = x ^ (p + q + 1 + 2) - x ^ (q + 1) * z ^ (p + 1 + 1) := by
          rw [show p + q + 1 + 2 = (p + q + 2) + 1 by omega, pow_succ',
            show p + 1 + 1 = (p + 1) + 1 by omega, pow_succ']
          ring

private theorem gtChar_lower_sum {R : Type*} [CommRing R] (x z : R) (q : ℕ) :
    (x - z) * ∑ b ∈ Finset.Icc 0 q, x ^ b * z ^ (q - b) =
      x ^ (q + 1) - z ^ (q + 1) := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hle : 0 ≤ q + 1 := Nat.zero_le _
    rw [Finset.sum_Icc_succ_top hle]
    have htop : q + 1 - (q + 1) = 0 := by omega
    have hsub_sum :
        ∑ b ∈ Finset.Icc 0 q, x ^ b * z ^ (q + 1 - b) =
          z * ∑ b ∈ Finset.Icc 0 q, x ^ b * z ^ (q - b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbq : b ≤ q := (Finset.mem_Icc.mp hb).2
      have hexp : q + 1 - b = (q - b) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [_root_.mul_add, htop, hsub_sum]
    calc
      (x - z) * (z * ∑ b ∈ Finset.Icc 0 q, x ^ b * z ^ (q - b)) +
          (x - z) * (x ^ (q + 1) * z ^ 0)
          = z * ((x - z) * ∑ b ∈ Finset.Icc 0 q, x ^ b * z ^ (q - b)) +
              (x - z) * x ^ (q + 1) := by simp; ring
      _ = z * (x ^ (q + 1) - z ^ (q + 1)) + (x - z) * x ^ (q + 1) := by rw [ih]
      _ = x ^ (q + 1 + 1) - z ^ (q + 1 + 1) := by
          rw [pow_succ' x (q + 1), pow_succ' z (q + 1)]
          ring

/-- Algebraic Weyl character identity in any commutative ring:
`gtChar p q z₁ z₂ z₃ · A_{(2,1,0)}(z₁, z₂, z₃) = A_{(p+q+2, q+1, 0)}(z₁, z₂, z₃)`. -/
theorem gtChar_mul_altPolyRing {R : Type*} [CommRing R] (p q : ℕ) (z₁ z₂ z₃ : R) :
    gtChar p q z₁ z₂ z₃ * altPolyRing 2 1 0 z₁ z₂ z₃ =
      altPolyRing (p + q + 2) (q + 1) 0 z₁ z₂ z₃ := by
  let U : R → R := fun x => ∑ a ∈ Finset.Icc q (p + q), x ^ (a + 1) * z₃ ^ (p + q - a)
  let V : R → R := fun x => ∑ b ∈ Finset.Icc 0 q, x ^ b * z₃ ^ (q - b)
  have h12 : (z₁ - z₂) * gtChar p q z₁ z₂ z₃ = U z₁ * V z₂ - U z₂ * V z₁ := by
    unfold gtChar
    rw [Finset.mul_sum]
    have hterm :
        (∑ a ∈ Finset.Icc q (p + q), (z₁ - z₂) *
            ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a,
              z₁ ^ c * z₂ ^ (a + b - c) * z₃ ^ (p + 2 * q - a - b)) =
          ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q,
            ((z₁ ^ (a + 1) * z₃ ^ (p + q - a)) * (z₂ ^ b * z₃ ^ (q - b)) -
              (z₂ ^ (a + 1) * z₃ ^ (p + q - a)) * (z₁ ^ b * z₃ ^ (q - b))) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have haq : q ≤ a := (Finset.mem_Icc.mp ha).1
      have hapq : a ≤ p + q := (Finset.mem_Icc.mp ha).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbq : b ≤ q := (Finset.mem_Icc.mp hb).2
      have hba : b ≤ a := le_trans hbq haq
      have hmul_c :
          (z₁ - z₂) * ∑ c ∈ Finset.Icc b a,
              z₁ ^ c * z₂ ^ (a + b - c) * z₃ ^ (p + 2 * q - a - b) =
            ((z₁ - z₂) * ∑ c ∈ Finset.Icc b a, z₁ ^ c * z₂ ^ (a + b - c)) *
              z₃ ^ (p + 2 * q - a - b) := by
        rw [← Finset.sum_mul]
        ring
      rw [hmul_c, gtChar_inner_telescope z₁ z₂ a b hba]
      have hz3 : z₃ ^ (p + 2 * q - a - b) = z₃ ^ (p + q - a) * z₃ ^ (q - b) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hz3]
      ring
    rw [hterm]
    simp only [Finset.sum_sub_distrib, U, V, Finset.sum_mul_sum]
  have hden : altPolyRing 2 1 0 z₁ z₂ z₃ = (z₁ - z₃) * (z₂ - z₃) * (z₁ - z₂) := by
    unfold altPolyRing
    ring
  calc
    gtChar p q z₁ z₂ z₃ * altPolyRing 2 1 0 z₁ z₂ z₃
        = ((z₁ - z₃) * (z₂ - z₃)) * ((z₁ - z₂) * gtChar p q z₁ z₂ z₃) := by
            rw [hden]; ring
    _ = ((z₁ - z₃) * (z₂ - z₃)) * (U z₁ * V z₂ - U z₂ * V z₁) := by rw [h12]
    _ = ((z₁ - z₃) * U z₁) * ((z₂ - z₃) * V z₂) -
          ((z₂ - z₃) * U z₂) * ((z₁ - z₃) * V z₁) := by ring
    _ = (z₁ ^ (p + q + 2) - z₁ ^ (q + 1) * z₃ ^ (p + 1)) * (z₂ ^ (q + 1) - z₃ ^ (q + 1)) -
          (z₂ ^ (p + q + 2) - z₂ ^ (q + 1) * z₃ ^ (p + 1)) *
            (z₁ ^ (q + 1) - z₃ ^ (q + 1)) := by
          rw [gtChar_upper_sum z₁ z₃ p q, gtChar_upper_sum z₂ z₃ p q,
            gtChar_lower_sum z₁ z₃ q, gtChar_lower_sum z₂ z₃ q]
    _ = altPolyRing (p + q + 2) (q + 1) 0 z₁ z₂ z₃ := by
          unfold altPolyRing
          simp only [pow_zero, mul_one]
          have hpow : z₃ ^ (p + 1) * z₃ ^ (q + 1) = z₃ ^ (p + q + 2) := by
            rw [← pow_add]
            congr 1
            omega
          calc
            (z₁ ^ (p + q + 2) - z₁ ^ (q + 1) * z₃ ^ (p + 1)) *
                  (z₂ ^ (q + 1) - z₃ ^ (q + 1)) -
                (z₂ ^ (p + q + 2) - z₂ ^ (q + 1) * z₃ ^ (p + 1)) *
                  (z₁ ^ (q + 1) - z₃ ^ (q + 1))
                = z₁ ^ (p + q + 2) * z₂ ^ (q + 1) - z₁ ^ (p + q + 2) * z₃ ^ (q + 1) -
                    z₂ ^ (p + q + 2) * z₁ ^ (q + 1) + z₂ ^ (p + q + 2) * z₃ ^ (q + 1) +
                    (z₃ ^ (p + 1) * z₃ ^ (q + 1)) * z₁ ^ (q + 1) -
                    (z₃ ^ (p + 1) * z₃ ^ (q + 1)) * z₂ ^ (q + 1) := by ring
            _ = z₁ ^ (p + q + 2) * z₂ ^ (q + 1) - z₁ ^ (p + q + 2) * z₃ ^ (q + 1) -
                  z₂ ^ (p + q + 2) * z₁ ^ (q + 1) + z₂ ^ (p + q + 2) * z₃ ^ (q + 1) +
                  z₃ ^ (p + q + 2) * z₁ ^ (q + 1) -
                  z₃ ^ (p + q + 2) * z₂ ^ (q + 1) := by rw [hpow]

/-! ### `SU(3)` Characters and Weyl Numerator Identity -/

/-- `SU(3)` irreducible character `χ_{p,q}(θ₁, θ₂)` evaluated on the maximal torus. -/
noncomputable def su3Char (p q : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  gtChar p q (Complex.exp (Complex.I * θ₁)) (Complex.exp (Complex.I * θ₂))
    (Complex.exp (-Complex.I * (θ₁ + θ₂)))

theorem su3Char_mul_altPoly (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3Char p q θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂ =
      altPoly (irrepShift p q).1 (irrepShift p q).2.1 (irrepShift p q).2.2 θ₁ θ₂ := by
  unfold su3Char irrepShift
  change gtChar p q (Complex.exp (Complex.I * θ₁)) (Complex.exp (Complex.I * θ₂))
      (Complex.exp (-Complex.I * (θ₁ + θ₂))) *
      altPoly (2 : ℕ) (1 : ℕ) (0 : ℕ) θ₁ θ₂ =
    altPoly (p + q + 2 : ℕ) (q + 1 : ℕ) (0 : ℕ) θ₁ θ₂
  rw [altPoly_eq_nat_ring, altPoly_eq_nat_ring]
  exact gtChar_mul_altPolyRing p q _ _ _

theorem continuous_su3Char (p q : ℕ) :
    Continuous (fun x : ℝ × ℝ => su3Char p q x.1 x.2) := by
  unfold su3Char gtChar
  have hz1 : Continuous (fun x : ℝ × ℝ => Complex.exp (Complex.I * (x.1 : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
  have hz2 : Continuous (fun x : ℝ × ℝ => Complex.exp (Complex.I * (x.2 : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hz3 : Continuous (fun x : ℝ × ℝ =>
      Complex.exp (-Complex.I * ((x.1 : ℂ) + (x.2 : ℂ)))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp continuous_fst).add
        (Complex.continuous_ofReal.comp continuous_snd)))
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun c _ =>
      ((hz1.pow c).mul (hz2.pow (a + b - c))).mul (hz3.pow (p + 2 * q - a - b))

private theorem sum_Icc_card_eq_irrepDim (p q : ℕ) :
    (∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, (Finset.Icc b a).card) =
      irrepDim p q := by
  have hinner : ∀ a : ℕ, q ≤ a →
      2 * ∑ b ∈ Finset.Icc 0 q, (Finset.Icc b a).card = (q + 1) * (2 * a + 2 - q) := by
    intro a ha
    induction q with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.card_Icc, Nat.sub_zero,
        Nat.zero_add, one_mul]
      omega
    | succ q ih =>
      have haq : q ≤ a := Nat.le_of_succ_le ha
      rw [Finset.sum_Icc_succ_top (Nat.zero_le _), mul_add, ih haq, Nat.card_Icc]
      have hcard : a + 1 - (q + 1) = a - q := by omega
      rw [hcard]
      zify [ha, haq]
      have hle1 : q ≤ 2 * a + 2 := by omega
      have hle2 : q + 1 ≤ 2 * a + 2 := by omega
      zify [hle1, hle2]
      ring
  have houter :
      2 * ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, (Finset.Icc b a).card =
        (p + 1) * (q + 1) * (p + q + 2) := by
    induction p with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, hinner q le_rfl]
      zify [show q ≤ 2 * q + 2 by omega]
      ring
    | succ p ih =>
      have heq : p + 1 + q = p + q + 1 := by omega
      rw [heq, Finset.sum_Icc_succ_top (by omega : q ≤ p + q + 1), mul_add, ih,
        hinner (p + q + 1) (by omega)]
      zify [show q ≤ 2 * (p + q + 1) + 2 by omega]
      ring
  have hdim := two_mul_irrepDim p q
  omega

theorem su3Char_zero (p q : ℕ) : su3Char p q 0 0 = (irrepDim p q : ℂ) := by
  unfold su3Char gtChar
  simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.exp_zero, one_pow, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  norm_cast
  exact sum_Icc_card_eq_irrepDim p q

theorem norm_su3Char_le (p q : ℕ) (θ₁ θ₂ : ℝ) :
    ‖su3Char p q θ₁ θ₂‖ ≤ (irrepDim p q : ℝ) := by
  unfold su3Char gtChar
  set z₁ : ℂ := Complex.exp (Complex.I * θ₁)
  set z₂ : ℂ := Complex.exp (Complex.I * θ₂)
  set z₃ : ℂ := Complex.exp (-Complex.I * (θ₁ + θ₂))
  have hz1 : ‖z₁‖ = 1 := by
    dsimp [z₁]; rw [mul_comm Complex.I (θ₁ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I θ₁
  have hz2 : ‖z₂‖ = 1 := by
    dsimp [z₂]; rw [mul_comm Complex.I (θ₂ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I θ₂
  have hz3 : ‖z₃‖ = 1 := by
    dsimp [z₃]
    have harg : -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I (-(θ₁ + θ₂))
  have hterm : ∀ a b c : ℕ, ‖z₁ ^ c * z₂ ^ (a + b - c) * z₃ ^ (p + 2 * q - a - b)‖ = 1 := by
    intro a b c
    simp only [norm_mul, norm_pow, hz1, hz2, hz3, one_pow, mul_one]
  calc
    ‖∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a,
        z₁ ^ c * z₂ ^ (a + b - c) * z₃ ^ (p + 2 * q - a - b)‖
        ≤ ∑ a ∈ Finset.Icc q (p + q),
            ‖∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a,
              z₁ ^ c * z₂ ^ (a + b - c) * z₃ ^ (p + 2 * q - a - b)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q,
          ‖∑ c ∈ Finset.Icc b a, z₁ ^ c * z₂ ^ (a + b - c) * z₃ ^ (p + 2 * q - a - b)‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a,
          ‖z₁ ^ c * z₂ ^ (a + b - c) * z₃ ^ (p + 2 * q - a - b)‖ :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => norm_sum_le _ _
    _ = ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ _c ∈ Finset.Icc b a, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => hterm a b c
    _ = ((∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q,
          (Finset.Icc b a).card : ℕ) : ℝ) := by
          push_cast
          simp
    _ = (irrepDim p q : ℝ) := by rw [sum_Icc_card_eq_irrepDim]

private theorem icc_eq_ico_succ (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

theorem norm_su3Char_pi_zero_lt {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    ‖su3Char p q Real.pi 0‖ < (irrepDim p q : ℝ) := by
  have hpq_pos : 1 ≤ p + q := by
    rcases hpq with hp | hq <;> omega
  unfold su3Char gtChar
  have hz1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hz2 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  have hz3 : Complex.exp (-Complex.I * ((Real.pi : ℂ) + ((0 : ℝ) : ℂ))) = -1 := by
    rw [Complex.ofReal_zero, add_zero, neg_mul, Complex.exp_neg, hz1, inv_neg, inv_one]
  rw [hz1, hz2, hz3]
  let w : ℕ → ℕ → ℕ → ℂ := fun a b c =>
    (-1 : ℂ) ^ c * (1 : ℂ) ^ (a + b - c) * (-1 : ℂ) ^ (p + 2 * q - a - b)
  have hnorm_w : ∀ a b c : ℕ, ‖w a b c‖ = 1 := by
    intro a b c
    simp only [w, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have hcancel : w (p + q) 0 0 + w (p + q) 0 1 = 0 := by
    dsimp [w]
    have hq0 : p + 2 * q - (p + q) = q := by omega
    rw [hq0]
    ring
  have hsplit_a :
      ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a, w a b c =
        (∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a, w a b c) +
          ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b (p + q), w (p + q) b c := by
    have hle : q ≤ p + q := by omega
    rw [← Finset.insert_right_Ico hle, Finset.sum_insert (Finset.right_notMem_Ico)]
    ring
  have hsplit_b :
      ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b (p + q), w (p + q) b c =
        (∑ c ∈ Finset.Icc 0 (p + q), w (p + q) 0 c) +
          ∑ b ∈ Finset.Icc 1 q, ∑ c ∈ Finset.Icc b (p + q), w (p + q) b c := by
    rw [icc_eq_ico_succ 0 q, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < q + 1),
      ← icc_eq_ico_succ 1 q]
  have hsplit_c :
      ∑ c ∈ Finset.Icc 0 (p + q), w (p + q) 0 c =
        ∑ c ∈ Finset.Icc 2 (p + q), w (p + q) 0 c := by
    rw [icc_eq_ico_succ 0 (p + q), Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + q + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p + q + 1), ← icc_eq_ico_succ 2 (p + q),
      ← add_assoc, hcancel, zero_add]
  have hnorm_c :
      ‖∑ c ∈ Finset.Icc 0 (p + q), w (p + q) 0 c‖ ≤ ((Finset.Icc 0 (p + q)).card : ℝ) - 2 := by
    rw [hsplit_c]
    calc
      ‖∑ c ∈ Finset.Icc 2 (p + q), w (p + q) 0 c‖
          ≤ ∑ c ∈ Finset.Icc 2 (p + q), ‖w (p + q) 0 c‖ := norm_sum_le _ _
      _ = ((Finset.Icc 2 (p + q)).card : ℝ) := by simp [hnorm_w]
      _ = ((Finset.Icc 0 (p + q)).card : ℝ) - 2 := by
          simp only [Nat.card_Icc]
          rw [show p + q + 1 - 0 = p + q + 1 by omega]
          have hge : 2 ≤ p + q + 1 := by omega
          rw [Nat.cast_sub hge]
          push_cast
          ring
  have hnorm_sum_le : ∀ (s : Finset ℕ) (f : ℕ → ℂ),
      (∀ x ∈ s, ‖f x‖ = 1) → ‖∑ x ∈ s, f x‖ ≤ (s.card : ℝ) := by
    intro s f hf
    calc
      ‖∑ x ∈ s, f x‖ ≤ ∑ x ∈ s, ‖f x‖ := norm_sum_le _ _
      _ = ∑ _x ∈ s, (1 : ℝ) := Finset.sum_congr rfl hf
      _ = (s.card : ℝ) := by simp
  have htop_b :
      ‖∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b (p + q), w (p + q) b c‖ ≤
        ((∑ b ∈ Finset.Icc 0 q, (Finset.Icc b (p + q)).card : ℕ) : ℝ) - 2 := by
    rw [hsplit_b]
    have hrest :
        ‖∑ b ∈ Finset.Icc 1 q, ∑ c ∈ Finset.Icc b (p + q), w (p + q) b c‖ ≤
          ((∑ b ∈ Finset.Icc 1 q, (Finset.Icc b (p + q)).card : ℕ) : ℝ) := by
      calc
        ‖∑ b ∈ Finset.Icc 1 q, ∑ c ∈ Finset.Icc b (p + q), w (p + q) b c‖
            ≤ ∑ b ∈ Finset.Icc 1 q, ‖∑ c ∈ Finset.Icc b (p + q), w (p + q) b c‖ :=
              norm_sum_le _ _
        _ ≤ ∑ b ∈ Finset.Icc 1 q, ((Finset.Icc b (p + q)).card : ℝ) :=
              Finset.sum_le_sum fun b _ => hnorm_sum_le _ _ fun c _ => hnorm_w _ _ _
        _ = ((∑ b ∈ Finset.Icc 1 q, (Finset.Icc b (p + q)).card : ℕ) : ℝ) := by push_cast; rfl
    have hcard_b :
        ((∑ b ∈ Finset.Icc 0 q, (Finset.Icc b (p + q)).card : ℕ) : ℝ) =
          ((Finset.Icc 0 (p + q)).card : ℝ) +
            ((∑ b ∈ Finset.Icc 1 q, (Finset.Icc b (p + q)).card : ℕ) : ℝ) := by
      have hn :
          ∑ b ∈ Finset.Icc 0 q, (Finset.Icc b (p + q)).card =
            (Finset.Icc 0 (p + q)).card +
              ∑ b ∈ Finset.Icc 1 q, (Finset.Icc b (p + q)).card := by
        rw [icc_eq_ico_succ 0 q, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < q + 1),
          ← icc_eq_ico_succ 1 q]
      exact_mod_cast hn
    have h1 := (norm_add_le _ _).trans (add_le_add hnorm_c hrest)
    linarith [hcard_b]
  have hlower_a :
      ‖∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a, w a b c‖ ≤
        ((∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q, (Finset.Icc b a).card : ℕ) : ℝ) := by
    calc
      ‖∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a, w a b c‖
          ≤ ∑ a ∈ Finset.Ico q (p + q),
              ‖∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a, w a b c‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q,
            ‖∑ c ∈ Finset.Icc b a, w a b c‖ :=
            Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q, ((Finset.Icc b a).card : ℝ) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              hnorm_sum_le _ _ fun c _ => hnorm_w _ _ _
      _ = ((∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q,
            (Finset.Icc b a).card : ℕ) : ℝ) := by push_cast; rfl
  have hcard_a :
      (irrepDim p q : ℝ) =
        ((∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q, (Finset.Icc b a).card : ℕ) : ℝ) +
          ((∑ b ∈ Finset.Icc 0 q, (Finset.Icc b (p + q)).card : ℕ) : ℝ) := by
    have hn :
        irrepDim p q =
          (∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q, (Finset.Icc b a).card) +
            ∑ b ∈ Finset.Icc 0 q, (Finset.Icc b (p + q)).card := by
      rw [← sum_Icc_card_eq_irrepDim p q, ← Finset.insert_right_Ico (by omega : q ≤ p + q),
        Finset.sum_insert (Finset.right_notMem_Ico)]
      ring
    exact_mod_cast hn
  change ‖∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a, w a b c‖ <
    (irrepDim p q : ℝ)
  rw [hsplit_a]
  have hle2 :
      ‖(∑ a ∈ Finset.Ico q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a, w a b c) +
          ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b (p + q), w (p + q) b c‖ ≤
        (irrepDim p q : ℝ) - 2 := by
    have htri := (norm_add_le _ _).trans (add_le_add hlower_a htop_b)
    linarith [hcard_a]
  linarith

/-! ### Density Cancellation and Character Symmetries -/

private theorem altPoly_den_eq_zero_iff (θ₁ θ₂ : ℝ) :
    altPoly 2 1 0 θ₁ θ₂ = 0 ↔
      Complex.exp (Complex.I * θ₁) = Complex.exp (Complex.I * θ₂) ∨
        Complex.exp (Complex.I * θ₂) = Complex.exp (-Complex.I * (θ₁ + θ₂)) ∨
        Complex.exp (-Complex.I * (θ₁ + θ₂)) = Complex.exp (Complex.I * θ₁) := by
  have hD : altPoly 2 1 0 θ₁ θ₂ =
      -((Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)) *
        (Complex.exp (Complex.I * θ₂) - Complex.exp (-Complex.I * (θ₁ + θ₂))) *
        (Complex.exp (-Complex.I * (θ₁ + θ₂)) - Complex.exp (Complex.I * θ₁))) := by
    change altPoly (2 : ℕ) (1 : ℕ) (0 : ℕ) θ₁ θ₂ = _
    rw [altPoly_eq_nat_ring]
    unfold altPolyRing
    ring
  rw [hD, neg_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

private theorem exp_inj_small_step {a b : ℕ} (ha : a ≠ b) :
    Complex.exp (Complex.I * ((1 / ((a : ℝ) + 10) : ℝ) : ℂ)) ≠
      Complex.exp (Complex.I * ((1 / ((b : ℝ) + 10) : ℝ) : ℂ)) := by
  intro h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, one_mul,
    mul_zero, zero_add] at him
  have him' : 1 / ((a : ℝ) + 10) = 1 / ((b : ℝ) + 10) + (k : ℝ) * (2 * Real.pi) := by
    simpa using him
  have hpi : (2 : ℝ) * Real.pi > 6 := by linarith [Real.pi_gt_three]
  have hsmall_a : (0 : ℝ) < 1 / ((a : ℝ) + 10) := by positivity
  have hsmall_a_le : 1 / ((a : ℝ) + 10) ≤ 1 / 10 := by
    have : (10 : ℝ) ≤ (a : ℝ) + 10 := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hsmall_b : (0 : ℝ) < 1 / ((b : ℝ) + 10) := by positivity
  have hsmall_b_le : 1 / ((b : ℝ) + 10) ≤ 1 / 10 := by
    have : (10 : ℝ) ≤ (b : ℝ) + 10 := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hk_zero : k = 0 := by
    by_contra hk0
    have hkab : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have hk_pi : 2 * Real.pi ≤ |(k : ℝ)| * (2 * Real.pi) := by
      simpa using mul_le_mul_of_nonneg_right hkab (by positivity : 0 ≤ 2 * Real.pi)
    have hdiff_lt : |1 / ((a : ℝ) + 10) - 1 / ((b : ℝ) + 10)| ≤ 1 / 10 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have heq_abs : |1 / ((a : ℝ) + 10) - 1 / ((b : ℝ) + 10)| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [show 1 / ((a : ℝ) + 10) - 1 / ((b : ℝ) + 10) = (k : ℝ) * (2 * Real.pi) by linarith,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith
  subst hk_zero
  simp only [Int.cast_zero, zero_mul, add_zero] at him'
  have hcast_eq : (a : ℝ) = (b : ℝ) := by
    have hinv : ((a : ℝ) + 10)⁻¹ = ((b : ℝ) + 10)⁻¹ := by simpa [one_div] using him'
    linarith [inv_injective hinv]
  exact ha (Nat.cast_injective hcast_eq)

private theorem exp_two_inj_small_step {a b : ℕ} (ha : a ≠ b) :
    Complex.exp (2 * Complex.I * ((1 / ((a : ℝ) + 10) : ℝ) : ℂ)) ≠
      Complex.exp (2 * Complex.I * ((1 / ((b : ℝ) + 10) : ℝ) : ℂ)) := by
  intro h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, mul_zero, zero_add] at him
  have him' : 2 * (1 / ((a : ℝ) + 10)) = 2 * (1 / ((b : ℝ) + 10)) + (k : ℝ) * (2 * Real.pi) := by
    simpa using him
  have hpi : (2 : ℝ) * Real.pi > 6 := by linarith [Real.pi_gt_three]
  have hsmall_a : (0 : ℝ) < 1 / ((a : ℝ) + 10) := by positivity
  have hsmall_a_le : 1 / ((a : ℝ) + 10) ≤ 1 / 10 := by
    have : (10 : ℝ) ≤ (a : ℝ) + 10 := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hsmall_b : (0 : ℝ) < 1 / ((b : ℝ) + 10) := by positivity
  have hsmall_b_le : 1 / ((b : ℝ) + 10) ≤ 1 / 10 := by
    have : (10 : ℝ) ≤ (b : ℝ) + 10 := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hk_zero : k = 0 := by
    by_contra hk0
    have hkab : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have hk_pi : 2 * Real.pi ≤ |(k : ℝ)| * (2 * Real.pi) := by
      simpa using mul_le_mul_of_nonneg_right hkab (by positivity : 0 ≤ 2 * Real.pi)
    have hdiff_lt : |2 * (1 / ((a : ℝ) + 10)) - 2 * (1 / ((b : ℝ) + 10))| ≤ 2 / 10 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have heq_abs :
        |2 * (1 / ((a : ℝ) + 10)) - 2 * (1 / ((b : ℝ) + 10))| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [show 2 * (1 / ((a : ℝ) + 10)) - 2 * (1 / ((b : ℝ) + 10)) =
            (k : ℝ) * (2 * Real.pi) by linarith,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith
  subst hk_zero
  simp only [Int.cast_zero, zero_mul, add_zero] at him'
  have hcast_eq : (a : ℝ) = (b : ℝ) := by
    have hinv : ((a : ℝ) + 10)⁻¹ = ((b : ℝ) + 10)⁻¹ := by
      have h1 : 1 / ((a : ℝ) + 10) = 1 / ((b : ℝ) + 10) := by linarith
      simpa [one_div] using h1
    linarith [inv_injective hinv]
  exact ha (Nat.cast_injective hcast_eq)

private theorem exists_nonzero_altPoly_near (θ₁ θ₂ : ℝ) (N : ℕ) :
    ∃ n ∈ ({N, N + 1, N + 2, N + 3} : Finset ℕ),
      altPoly 2 1 0 (θ₁ + 1 / ((n : ℝ) + 10)) θ₂ ≠ 0 := by
  let S : Finset ℕ := {N, N + 1, N + 2, N + 3}
  let c1 : ℕ → Prop := fun n =>
    Complex.exp (Complex.I * ((θ₁ + 1 / ((n : ℝ) + 10) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ₂ : ℂ))
  let c2 : ℕ → Prop := fun n =>
    Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (-Complex.I * (((θ₁ + 1 / ((n : ℝ) + 10) : ℝ) : ℂ) + (θ₂ : ℂ)))
  let c3 : ℕ → Prop := fun n =>
    Complex.exp (-Complex.I * (((θ₁ + 1 / ((n : ℝ) + 10) : ℝ) : ℂ) + (θ₂ : ℂ))) =
      Complex.exp (Complex.I * ((θ₁ + 1 / ((n : ℝ) + 10) : ℝ) : ℂ))
  have hc1_uniq : ∀ a b : ℕ, c1 a → c1 b → a = b := by
    intro a b ha hb
    by_contra hne
    have heq := ha.trans hb.symm
    have hcancel : Complex.exp (Complex.I * ((1 / ((a : ℝ) + 10) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((1 / ((b : ℝ) + 10) : ℝ) : ℂ)) := by
      have hm1 : ∀ k : ℕ,
          Complex.exp (Complex.I * ((θ₁ + 1 / ((k : ℝ) + 10) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (θ₁ : ℂ)) *
              Complex.exp (Complex.I * ((1 / ((k : ℝ) + 10) : ℝ) : ℂ)) := by
        intro k
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hm1 a, hm1 b] at heq
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) heq
    exact exp_inj_small_step hne hcancel
  have hc2_uniq : ∀ a b : ℕ, c2 a → c2 b → a = b := by
    intro a b ha hb
    by_contra hne
    have heq := ha.symm.trans hb
    have hcancel : Complex.exp (Complex.I * ((1 / ((a : ℝ) + 10) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((1 / ((b : ℝ) + 10) : ℝ) : ℂ)) := by
      have hm2 : ∀ k : ℕ,
          Complex.exp (-Complex.I * (((θ₁ + 1 / ((k : ℝ) + 10) : ℝ) : ℂ) + (θ₂ : ℂ))) =
            Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) *
              (Complex.exp (Complex.I * ((1 / ((k : ℝ) + 10) : ℝ) : ℂ)))⁻¹ := by
        intro k
        rw [← Complex.exp_neg, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hm2 a, hm2 b] at heq
      have hinv := mul_left_cancel₀ (Complex.exp_ne_zero _) heq
      exact inv_injective hinv
    exact exp_inj_small_step hne hcancel
  have hc3_uniq : ∀ a b : ℕ, c3 a → c3 b → a = b := by
    intro a b ha hb
    by_contra hne
    have hmul : ∀ k : ℕ, c3 k →
        Complex.exp (2 * Complex.I * ((θ₁ : ℂ) + (1 / ((k : ℝ) + 10) : ℝ))) =
          Complex.exp (-Complex.I * (θ₂ : ℂ)) := by
      intro k hk
      dsimp [c3] at hk
      have hdiv : Complex.exp (Complex.I * ((θ₁ + 1 / ((k : ℝ) + 10) : ℝ) : ℂ)) /
          Complex.exp (-Complex.I * (((θ₁ + 1 / ((k : ℝ) + 10) : ℝ) : ℂ) + (θ₂ : ℂ))) = 1 := by
        rw [← hk, div_self (Complex.exp_ne_zero _)]
      rw [← Complex.exp_sub] at hdiv
      have hexp :
          Complex.I * ((θ₁ + 1 / ((k : ℝ) + 10) : ℝ) : ℂ) -
              -Complex.I * (((θ₁ + 1 / ((k : ℝ) + 10) : ℝ) : ℂ) + (θ₂ : ℂ)) =
            2 * Complex.I * ((θ₁ : ℂ) + (1 / ((k : ℝ) + 10) : ℝ)) - (-Complex.I * (θ₂ : ℂ)) := by
        push_cast
        ring
      rw [hexp, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at hdiv
      exact hdiv
    have heq := (hmul a ha).trans (hmul b hb).symm
    have hsplit : ∀ k : ℕ,
        Complex.exp (2 * Complex.I * ((θ₁ : ℂ) + (1 / ((k : ℝ) + 10) : ℝ))) =
          Complex.exp (2 * Complex.I * (θ₁ : ℂ)) *
            Complex.exp (2 * Complex.I * ((1 / ((k : ℝ) + 10) : ℝ) : ℂ)) := by
      intro k
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hsplit a, hsplit b] at heq
    exact exp_two_inj_small_step hne (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)
  by_contra hnone
  push Not at hnone
  have hmem : ∀ n ∈ S, c1 n ∨ c2 n ∨ c3 n := fun n hn =>
    (altPoly_den_eq_zero_iff (θ₁ + 1 / ((n : ℝ) + 10)) θ₂).mp (hnone n hn)
  have hcardS : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  classical
  have hc1_le : (S.filter c1).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hc1_uniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hc2_le : (S.filter c2).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hc2_uniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hc3_le : (S.filter c3).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hc3_uniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hsub : S ⊆ S.filter c1 ∪ (S.filter c2 ∪ S.filter c3) := by
    intro n hn
    rcases hmem n hn with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h⟩))
  have hcard_le : S.card ≤ 3 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hc1_le ((Finset.card_union_le _ _).trans (Nat.add_le_add hc2_le hc3_le))))
  omega

/-- Continuous-function cancellation across the zero locus of the Weyl denominator. -/
theorem eq_of_mul_altPoly_eq {f g : ℝ → ℝ → ℂ} (hf : Continuous fun x : ℝ × ℝ => f x.1 x.2)
    (hg : Continuous fun x : ℝ × ℝ => g x.1 x.2)
    (hmul : ∀ θ₁ θ₂ : ℝ, f θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂ = g θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂)
    (θ₁ θ₂ : ℝ) : f θ₁ θ₂ = g θ₁ θ₂ := by
  have hdiff_cont : Continuous (fun θ : ℝ => f θ θ₂ - g θ θ₂) :=
    (hf.comp (continuous_id.prodMk continuous_const)).sub
      (hg.comp (continuous_id.prodMk continuous_const))
  suffices hzero : ‖f θ₁ θ₂ - g θ₁ θ₂‖ = 0 by
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  rcases Metric.continuousAt_iff.mp hdiff_cont.continuousAt ε hε with ⟨δ, hδ, hdist⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, hnS, hn_ne⟩ := exists_nonzero_altPoly_near θ₁ θ₂ N
  have hn_lt : (1 : ℝ) / ((n : ℝ) + 10) < δ := by
    have hge : N ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnS
      omega
    have hle1 : (1 : ℝ) / ((n : ℝ) + 10) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    exact lt_of_le_of_lt hle1 hN
  have hθ_dist : dist (θ₁ + 1 / ((n : ℝ) + 10)) θ₁ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact hn_lt
  have heq_n : f (θ₁ + 1 / ((n : ℝ) + 10)) θ₂ - g (θ₁ + 1 / ((n : ℝ) + 10)) θ₂ = 0 := by
    have hm := hmul (θ₁ + 1 / ((n : ℝ) + 10)) θ₂
    have hfac : (f (θ₁ + 1 / ((n : ℝ) + 10)) θ₂ - g (θ₁ + 1 / ((n : ℝ) + 10)) θ₂) *
        altPoly 2 1 0 (θ₁ + 1 / ((n : ℝ) + 10)) θ₂ = 0 := by
      linear_combination hm
    exact (mul_eq_zero.mp hfac).resolve_right hn_ne
  have hd := hdist hθ_dist
  rw [heq_n, dist_zero_left] at hd
  exact le_of_lt hd

theorem su3Char_conj_symm (p q : ℕ) (θ₁ θ₂ : ℝ) :
    star (su3Char p q θ₁ θ₂) = su3Char q p θ₁ θ₂ := by
  refine eq_of_mul_altPoly_eq
    (f := fun a b => star (su3Char p q a b)) (g := su3Char q p)
    ?_ (continuous_su3Char q p) ?_ θ₁ θ₂
  · exact Complex.continuous_conj.comp (continuous_su3Char p q)
  · intro a b
    have hm := su3Char_mul_altPoly p q a b
    have hstar := congrArg star hm
    rw [star_mul, altPoly_star, altPoly_star] at hstar
    have hshift_den : altPoly (-0) (-1) (-2) a b = altPoly 2 1 0 a b := by
      simpa using (altPoly_shift (-0) (-1) (-2) 2 a b).symm
    have hshift_num :
        altPoly (-(irrepShift p q).2.2) (-(irrepShift p q).2.1) (-(irrepShift p q).1) a b =
          altPoly (irrepShift q p).1 (irrepShift q p).2.1 (irrepShift q p).2.2 a b := by
      dsimp only [irrepShift]
      have hsh := (altPoly_shift 0 (-((q + 1 : ℕ) : ℤ)) (-((p + q + 2 : ℕ) : ℤ))
        ((p + q + 2 : ℕ) : ℤ) a b).symm
      rw [show (0 : ℤ) + ((p + q + 2 : ℕ) : ℤ) = ((q + p + 2 : ℕ) : ℤ) by push_cast; omega,
        show -((q + 1 : ℕ) : ℤ) + ((p + q + 2 : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) by
          push_cast; omega,
        show -((p + q + 2 : ℕ) : ℤ) + ((p + q + 2 : ℕ) : ℤ) = 0 by omega] at hsh
      simpa using hsh
    rw [hshift_den, hshift_num, neg_mul, neg_inj, mul_comm] at hstar
    rw [hstar, su3Char_mul_altPoly q p a b]

theorem su3Char_neg_arg (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3Char p q (-θ₁) (-θ₂) = star (su3Char p q θ₁ θ₂) := by
  unfold su3Char gtChar
  have hz1 : Complex.exp (Complex.I * ((-θ₁ : ℝ) : ℂ)) =
      star (Complex.exp (Complex.I * (θ₁ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf
  have hz2 : Complex.exp (Complex.I * ((-θ₂ : ℝ) : ℂ)) =
      star (Complex.exp (Complex.I * (θ₂ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf
  have hz3 : Complex.exp (-Complex.I * (((-θ₁ : ℝ) : ℂ) + ((-θ₂ : ℝ) : ℂ))) =
      star (Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_neg, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf
  rw [hz1, hz2, hz3]
  simp only [Complex.star_def, map_sum, map_mul, map_pow]

theorem su3Char_z3_rot (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3Char p q (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) =
      Complex.exp (2 * Real.pi / 3 * Complex.I * ((p + 2 * q : ℕ) : ℂ)) * su3Char p q θ₁ θ₂ := by
  let ω : ℂ := Complex.exp (2 * Real.pi / 3 * Complex.I)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hexp : (3 : ℕ) * (2 * (Real.pi : ℂ) / 3 * Complex.I) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_two_pi_mul_I]
  have hz1 : Complex.exp (Complex.I * ((θ₁ + 2 * Real.pi / 3 : ℝ) : ℂ)) =
      ω * Complex.exp (Complex.I * (θ₁ : ℂ)) := by
    dsimp [ω]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz2 : Complex.exp (Complex.I * ((θ₂ + 2 * Real.pi / 3 : ℝ) : ℂ)) =
      ω * Complex.exp (Complex.I * (θ₂ : ℂ)) := by
    dsimp [ω]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz3 : Complex.exp (-Complex.I * (((θ₁ + 2 * Real.pi / 3 : ℝ) : ℂ) +
      ((θ₂ + 2 * Real.pi / 3 : ℝ) : ℂ))) =
      ω * Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) := by
    have hneg2 : Complex.exp (-(4 * Real.pi / 3 : ℂ) * Complex.I) = ω := by
      have hdiv : Complex.exp (-(4 * Real.pi / 3 : ℂ) * Complex.I) / ω = 1 := by
        dsimp [ω]
        rw [← Complex.exp_sub]
        have hexp : -(4 * (Real.pi : ℂ) / 3) * Complex.I -
            2 * (Real.pi : ℂ) / 3 * Complex.I = - (2 * Real.pi * Complex.I) := by ring
        rw [hexp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hdiv
    rw [← hneg2, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpow : Complex.exp (2 * Real.pi / 3 * Complex.I * ((p + 2 * q : ℕ) : ℂ)) =
      ω ^ (p + 2 * q) := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  unfold su3Char gtChar
  rw [hz1, hz2, hz3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haq : q ≤ a := (Finset.mem_Icc.mp ha).1
  have hapq : a ≤ p + q := (Finset.mem_Icc.mp ha).2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbq : b ≤ q := (Finset.mem_Icc.mp hb).2
  have hba : b ≤ a := le_trans hbq haq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hbc : b ≤ c := (Finset.mem_Icc.mp hc).1
  have hca : c ≤ a := (Finset.mem_Icc.mp hc).2
  simp only [mul_pow]
  have hexp : c + (a + b - c) + (p + 2 * q - a - b) = p + 2 * q := by omega
  calc
    (ω ^ c * Complex.exp (Complex.I * (θ₁ : ℂ)) ^ c) *
        (ω ^ (a + b - c) * Complex.exp (Complex.I * (θ₂ : ℂ)) ^ (a + b - c)) *
        (ω ^ (p + 2 * q - a - b) * Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) ^
          (p + 2 * q - a - b))
        = (ω ^ c * ω ^ (a + b - c) * ω ^ (p + 2 * q - a - b)) *
            (Complex.exp (Complex.I * (θ₁ : ℂ)) ^ c *
              Complex.exp (Complex.I * (θ₂ : ℂ)) ^ (a + b - c) *
              Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) ^ (p + 2 * q - a - b)) := by ring
    _ = ω ^ (p + 2 * q) *
          (Complex.exp (Complex.I * (θ₁ : ℂ)) ^ c *
            Complex.exp (Complex.I * (θ₂ : ℂ)) ^ (a + b - c) *
            Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) ^ (p + 2 * q - a - b)) := by
          rw [← pow_add, ← pow_add, hexp]

@[simp]
theorem su3Char_zero_zero (θ₁ θ₂ : ℝ) : su3Char 0 0 θ₁ θ₂ = 1 := by
  simp [su3Char, gtChar]

theorem su3Char_one_zero (θ₁ θ₂ : ℝ) :
    su3Char 1 0 θ₁ θ₂ = 3 * su3CharTrace θ₁ θ₂ := by
  unfold su3Char gtChar su3CharTrace
  rw [show Finset.Icc 0 (1 + 0) = ({0, 1} : Finset ℕ) from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.Icc_self, Finset.sum_singleton, zero_add, add_zero, Nat.sub_zero,
    Nat.sub_self, pow_zero, mul_one, pow_one, one_mul, Nat.mul_zero]
  rw [show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp
  ring

theorem su3Char_zero_one (θ₁ θ₂ : ℝ) :
    su3Char 0 1 θ₁ θ₂ = 3 * star (su3CharTrace θ₁ θ₂) := by
  have h := (su3Char_conj_symm 1 0 θ₁ θ₂).symm
  rw [su3Char_one_zero] at h
  have hc3 : star (3 : ℂ) = 3 := by simp
  calc
    su3Char 0 1 θ₁ θ₂ = star (3 * su3CharTrace θ₁ θ₂) := h
    _ = star (su3CharTrace θ₁ θ₂) * star (3 : ℂ) := star_mul (3 : ℂ) (su3CharTrace θ₁ θ₂)
    _ = 3 * star (su3CharTrace θ₁ θ₂) := by rw [hc3, mul_comm]

private theorem su3Char_one_zero_eq_weyl (θ₁ θ₂ : ℝ) :
    su3Char 1 0 θ₁ θ₂ =
      weylWeight 1 0 0 θ₁ θ₂ + weylWeight 0 1 0 θ₁ θ₂ + weylWeight 0 0 1 θ₁ θ₂ := by
  rw [su3Char_one_zero]
  unfold su3CharTrace
  change 3 * ((1 / 3 : ℂ) * _) =
    weylWeight (1 : ℕ) (0 : ℕ) (0 : ℕ) θ₁ θ₂ +
      weylWeight (0 : ℕ) (1 : ℕ) (0 : ℕ) θ₁ θ₂ +
      weylWeight (0 : ℕ) (0 : ℕ) (1 : ℕ) θ₁ θ₂
  simp only [weylWeight_eq_prod, pow_zero, pow_one, mul_one, one_mul]
  ring

private theorem su3Char_zero_one_eq_weyl (θ₁ θ₂ : ℝ) :
    su3Char 0 1 θ₁ θ₂ =
      weylWeight (-1) 0 0 θ₁ θ₂ + weylWeight 0 (-1) 0 θ₁ θ₂ + weylWeight 0 0 (-1) θ₁ θ₂ := by
  have h10 := su3Char_one_zero_eq_weyl θ₁ θ₂
  calc
    su3Char 0 1 θ₁ θ₂ = star (su3Char 1 0 θ₁ θ₂) := (su3Char_conj_symm 1 0 θ₁ θ₂).symm
    _ = star (weylWeight 1 0 0 θ₁ θ₂ + weylWeight 0 1 0 θ₁ θ₂ + weylWeight 0 0 1 θ₁ θ₂) := by
        rw [h10]
    _ = weylWeight (-1) 0 0 θ₁ θ₂ + weylWeight 0 (-1) 0 θ₁ θ₂ + weylWeight 0 0 (-1) θ₁ θ₂ := by
        simp only [star_add, weylWeight_star, neg_zero]

private theorem su3Char_one_zero_mul_altPoly (l₁ l₂ l₃ : ℤ) (θ₁ θ₂ : ℝ) :
    su3Char 1 0 θ₁ θ₂ * altPoly l₁ l₂ l₃ θ₁ θ₂ =
      altPoly (l₁ + 1) l₂ l₃ θ₁ θ₂ + altPoly l₁ (l₂ + 1) l₃ θ₁ θ₂ +
        altPoly l₁ l₂ (l₃ + 1) θ₁ θ₂ := by
  rw [su3Char_one_zero_eq_weyl]
  unfold altPoly
  simp only [add_mul, mul_sub, mul_add]
  simp only [weylWeight_add, zero_add]
  simp only [add_comm (1 : ℤ)]
  ring

private theorem su3Char_zero_one_mul_altPoly (l₁ l₂ l₃ : ℤ) (θ₁ θ₂ : ℝ) :
    su3Char 0 1 θ₁ θ₂ * altPoly l₁ l₂ l₃ θ₁ θ₂ =
      altPoly (l₁ - 1) l₂ l₃ θ₁ θ₂ + altPoly l₁ (l₂ - 1) l₃ θ₁ θ₂ +
        altPoly l₁ l₂ (l₃ - 1) θ₁ θ₂ := by
  rw [su3Char_zero_one_eq_weyl]
  unfold altPoly
  simp only [add_mul, mul_sub, mul_add]
  simp only [weylWeight_add, zero_add, sub_eq_add_neg, add_comm (-1)]
  ring

theorem su3Char_pieri_fund (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3Char 1 0 θ₁ θ₂ * su3Char p q θ₁ θ₂ =
      su3Char (p + 1) q θ₁ θ₂ +
        (if 0 < p then su3Char (p - 1) (q + 1) θ₁ θ₂ else 0) +
        (if 0 < q then su3Char p (q - 1) θ₁ θ₂ else 0) := by
  refine eq_of_mul_altPoly_eq
    (f := fun a b => su3Char 1 0 a b * su3Char p q a b)
    (g := fun a b => su3Char (p + 1) q a b +
      (if 0 < p then su3Char (p - 1) (q + 1) a b else 0) +
      (if 0 < q then su3Char p (q - 1) a b else 0))
    ((continuous_su3Char 1 0).mul (continuous_su3Char p q)) ?_ ?_ θ₁ θ₂
  · refine ((continuous_su3Char (p + 1) q).add ?_).add ?_
    · by_cases hp : 0 < p <;> simp [hp, continuous_su3Char, continuous_const]
    · by_cases hq : 0 < q <;> simp [hq, continuous_su3Char, continuous_const]
  · intro a b
    rw [mul_assoc, su3Char_mul_altPoly p q a b, su3Char_one_zero_mul_altPoly, add_mul, add_mul,
      su3Char_mul_altPoly (p + 1) q a b]
    have ht1 :
        altPoly ((irrepShift p q).1 + 1) (irrepShift p q).2.1 (irrepShift p q).2.2 a b =
          altPoly (irrepShift (p + 1) q).1 (irrepShift (p + 1) q).2.1
            (irrepShift (p + 1) q).2.2 a b := by
      unfold irrepShift
      congr 1; omega
    have ht2 :
        altPoly (irrepShift p q).1 ((irrepShift p q).2.1 + 1) (irrepShift p q).2.2 a b =
          (if 0 < p then su3Char (p - 1) (q + 1) a b else 0) * altPoly 2 1 0 a b := by
      by_cases hp : 0 < p
      · simp only [hp, ↓reduceIte, su3Char_mul_altPoly]
        unfold irrepShift
        congr 1; omega
      · have hp0 : p = 0 := by omega
        subst hp0
        simp only [lt_self_iff_false, ↓reduceIte, zero_mul]
        dsimp only [irrepShift]
        rw [Nat.zero_add, show ((q + 1 : ℕ) : ℤ) + 1 = ((q + 2 : ℕ) : ℤ) by push_cast; omega]
        exact altPoly_eq_zero_of_eq₁₂ _ 0 a b
    have ht3 :
        altPoly (irrepShift p q).1 (irrepShift p q).2.1 ((irrepShift p q).2.2 + 1) a b =
          (if 0 < q then su3Char p (q - 1) a b else 0) * altPoly 2 1 0 a b := by
      by_cases hq : 0 < q
      · simp only [hq, ↓reduceIte, su3Char_mul_altPoly]
        dsimp only [irrepShift]
        have hsh := (altPoly_shift (p + q + 2 : ℕ) (q + 1 : ℕ) 1 (-1) a b).symm
        rw [show ((p + q + 2 : ℕ) : ℤ) + (-1) = ((p + (q - 1) + 2 : ℕ) : ℤ) by
            push_cast; omega,
          show ((q + 1 : ℕ) : ℤ) + (-1) = ((q - 1 + 1 : ℕ) : ℤ) by push_cast; omega,
          show (1 : ℤ) + (-1) = 0 by omega] at hsh
        simpa using hsh
      · have hq0 : q = 0 := by omega
        subst hq0
        simp only [lt_self_iff_false, ↓reduceIte, zero_mul]
        dsimp only [irrepShift]
        rw [Nat.add_zero, Nat.zero_add, zero_add]
        exact altPoly_eq_zero_of_eq₂₃ ((p + 2 : ℕ) : ℤ) 1 a b
    rw [ht1, ht2, ht3]

theorem su3Char_pieri_anti (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3Char 0 1 θ₁ θ₂ * su3Char p q θ₁ θ₂ =
      su3Char p (q + 1) θ₁ θ₂ +
        (if 0 < q then su3Char (p + 1) (q - 1) θ₁ θ₂ else 0) +
        (if 0 < p then su3Char (p - 1) q θ₁ θ₂ else 0) := by
  refine eq_of_mul_altPoly_eq
    (f := fun a b => su3Char 0 1 a b * su3Char p q a b)
    (g := fun a b => su3Char p (q + 1) a b +
      (if 0 < q then su3Char (p + 1) (q - 1) a b else 0) +
      (if 0 < p then su3Char (p - 1) q a b else 0))
    ((continuous_su3Char 0 1).mul (continuous_su3Char p q)) ?_ ?_ θ₁ θ₂
  · refine ((continuous_su3Char p (q + 1)).add ?_).add ?_
    · by_cases hq : 0 < q <;> simp [hq, continuous_su3Char, continuous_const]
    · by_cases hp : 0 < p <;> simp [hp, continuous_su3Char, continuous_const]
  · intro a b
    rw [mul_assoc, su3Char_mul_altPoly p q a b, su3Char_zero_one_mul_altPoly, add_mul, add_mul,
      su3Char_mul_altPoly p (q + 1) a b]
    have ht1 :
        altPoly ((irrepShift p q).1 - 1) (irrepShift p q).2.1 (irrepShift p q).2.2 a b =
          (if 0 < p then su3Char (p - 1) q a b else 0) * altPoly 2 1 0 a b := by
      by_cases hp : 0 < p
      · simp only [hp, ↓reduceIte, su3Char_mul_altPoly]
        unfold irrepShift
        congr 1; omega
      · have hp0 : p = 0 := by omega
        subst hp0
        simp only [lt_self_iff_false, ↓reduceIte, zero_mul]
        dsimp only [irrepShift]
        rw [Nat.zero_add, show ((q + 2 : ℕ) : ℤ) - 1 = ((q + 1 : ℕ) : ℤ) by push_cast; omega]
        exact altPoly_eq_zero_of_eq₁₂ _ 0 a b
    have ht2 :
        altPoly (irrepShift p q).1 ((irrepShift p q).2.1 - 1) (irrepShift p q).2.2 a b =
          (if 0 < q then su3Char (p + 1) (q - 1) a b else 0) * altPoly 2 1 0 a b := by
      by_cases hq : 0 < q
      · simp only [hq, ↓reduceIte, su3Char_mul_altPoly]
        dsimp only [irrepShift]
        congr 1
        · push_cast; omega
        · push_cast; omega
      · have hq0 : q = 0 := by omega
        subst hq0
        simp only [lt_self_iff_false, ↓reduceIte, zero_mul]
        dsimp only [irrepShift]
        simpa using altPoly_eq_zero_of_eq₂₃ (p + 2 : ℕ) 0 a b
    have ht3 :
        altPoly (irrepShift p q).1 (irrepShift p q).2.1 ((irrepShift p q).2.2 - 1) a b =
          altPoly (irrepShift p (q + 1)).1 (irrepShift p (q + 1)).2.1
            (irrepShift p (q + 1)).2.2 a b := by
      dsimp only [irrepShift]
      have hsh := (altPoly_shift (p + q + 2 : ℕ) (q + 1 : ℕ) (-1) 1 a b).symm
      rw [show ((p + q + 2 : ℕ) : ℤ) + 1 = ((p + (q + 1) + 2 : ℕ) : ℤ) by push_cast; omega,
        show ((q + 1 : ℕ) : ℤ) + 1 = ((q + 1 + 1 : ℕ) : ℤ) by push_cast; omega,
        show (-1 : ℤ) + 1 = 0 by omega] at hsh
      simpa using hsh
    rw [ht1, ht2, ht3]
    ring

theorem su3Char_one_one (θ₁ θ₂ : ℝ) :
    su3Char 1 1 θ₁ θ₂ = 9 * (Complex.normSq (su3CharTrace θ₁ θ₂) : ℂ) - 1 := by
  have hp := su3Char_pieri_fund 0 1 θ₁ θ₂
  simp only [Nat.zero_add, lt_self_iff_false, ↓reduceIte, add_zero, zero_lt_one,
    Nat.sub_self, su3Char_zero_zero] at hp
  have hns : (Complex.normSq (su3CharTrace θ₁ θ₂) : ℂ) =
      su3CharTrace θ₁ θ₂ * star (su3CharTrace θ₁ θ₂) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [su3Char_one_zero, su3Char_zero_one] at hp
  rw [hns]
  linear_combination -hp

end

end BotgeAnalysisLean
