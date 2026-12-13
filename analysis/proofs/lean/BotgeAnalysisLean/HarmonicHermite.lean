/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.HarmonicOSReflection
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Exact Lattice Hermite Eigenbasis and Multi-Step Propagation for `T_{a,ω}`

Diagonalizes `harmonicTransferOp` on the orthonormal lattice Hermite eigenbasis
`harmonicEigenstateLp`, proves `T_{a,ω}^k ψₙ = exp(-(n + 1/2) κ(a, ω) a)^k ψₙ`, and proves
`k`-step spectral mass-gap invariance `-(1 / (k a)) ln(λ₁^k / λ₀^k) = κ(a, ω)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### Exact Lattice Hermite Eigenbasis and Spectral Mass Gap -/

/-- Physicists' Hermite polynomials `Hₙ(x)` via the standard three-term recurrence. -/
def physHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * physHermite (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * physHermite n x

theorem physHermite_zero (x : ℝ) : physHermite 0 x = 1 := rfl
theorem physHermite_one (x : ℝ) : physHermite 1 x = 2 * x := rfl
theorem physHermite_succ_succ (n : ℕ) (x : ℝ) :
    physHermite (n + 2) x =
      2 * x * physHermite (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * physHermite n x := rfl

theorem physHermite_neg (n : ℕ) (x : ℝ) :
    physHermite n (-x) = (-1 : ℝ) ^ n * physHermite n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [physHermite]
    | 1 => simp [physHermite]
    | n + 2 =>
      rw [physHermite_succ_succ, physHermite_succ_succ, ih (n + 1) (by omega), ih n (by omega)]
      simp only [pow_succ]
      ring

theorem continuous_physHermite (n : ℕ) : Continuous (physHermite n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_const.mul continuous_id
    | n + 2 =>
      exact ((continuous_const.mul continuous_id).mul (ih (n + 1) (by omega))).sub
        (continuous_const.mul (ih n (by omega)))

theorem hasDerivAt_physHermite (n : ℕ) (x : ℝ) :
    HasDerivAt (physHermite n)
      (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) x) x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa [physHermite] using hasDerivAt_const x (1 : ℝ)
    | 1 =>
      have h : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      simpa [physHermite] using h
    | n + 2 =>
      have hd1 := ih (n + 1) (by omega)
      have hd0 := ih n (by omega)
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hprod := hlin.mul hd1
      have hsub := hprod.sub (hd0.const_mul (2 * ((n + 1 : ℕ) : ℝ)))
      have hfn : ((fun t : ℝ => 2 * t) * physHermite (n + 1) -
          fun y : ℝ => 2 * ((n + 1 : ℕ) : ℝ) * physHermite n y) = physHermite (n + 2) := by
        ext t; exact (physHermite_succ_succ n t).symm
      rw [hfn] at hsub
      refine hsub.congr_deriv ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      by_cases hn : n = 0
      · subst hn; simp [physHermite]; ring
      · simp only [hn, ↓reduceIte]
        have hrec := physHermite_succ_succ (n - 1) x
        rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrec
        have hrec' : 2 * x * physHermite n x =
            physHermite (n + 1) x + 2 * (n : ℝ) * physHermite (n - 1) x := by linarith [hrec]
        rw [mul_left_comm (2 * x), hrec']
        push_cast
        ring

theorem physHermite_poly_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |physHermite n x| ≤ C * (1 + |x|) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨1, one_pos, fun x => by simp [physHermite]⟩
    | 1 =>
      refine ⟨2, by norm_num, fun x => ?_⟩
      rw [physHermite_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_one]
      nlinarith [abs_nonneg x]
    | n + 2 =>
      obtain ⟨C1, hC1, hb1⟩ := ih (n + 1) (by omega)
      obtain ⟨C0, hC0, hb0⟩ := ih n (by omega)
      refine ⟨2 * C1 + 2 * ((n + 1 : ℕ) : ℝ) * C0, by positivity, fun x => ?_⟩
      rw [physHermite_succ_succ]
      have htri := abs_sub (2 * x * physHermite (n + 1) x)
        (2 * ((n + 1 : ℕ) : ℝ) * physHermite n x)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_mul, abs_of_pos (by positivity : 0 < 2 * ((n + 1 : ℕ) : ℝ))] at htri
      have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
      have hx_le : |x| ≤ 1 + |x| := by linarith
      have hp1 : |x| * |physHermite (n + 1) x| ≤ C1 * (1 + |x|) ^ (n + 2) := by
        calc
          |x| * |physHermite (n + 1) x| ≤ (1 + |x|) * (C1 * (1 + |x|) ^ (n + 1)) :=
              mul_le_mul hx_le (hb1 x) (abs_nonneg _) (by positivity)
          _ = C1 * (1 + |x|) ^ (n + 2) := by ring
      have hp0 : (1 + |x|) ^ n ≤ (1 + |x|) ^ (n + 2) :=
        pow_le_pow_right₀ h1x (by omega)
      have hp0' : |physHermite n x| ≤ C0 * (1 + |x|) ^ (n + 2) :=
        (hb0 x).trans (mul_le_mul_of_nonneg_left hp0 hC0.le)
      calc
        |2 * x * physHermite (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * physHermite n x|
            ≤ 2 * (|x| * |physHermite (n + 1) x|) +
                2 * ((n + 1 : ℕ) : ℝ) * |physHermite n x| := by
              nlinarith
        _ ≤ 2 * (C1 * (1 + |x|) ^ (n + 2)) +
              2 * ((n + 1 : ℕ) : ℝ) * (C0 * (1 + |x|) ^ (n + 2)) := by
            gcongr
        _ = (2 * C1 + 2 * ((n + 1 : ℕ) : ℝ) * C0) * (1 + |x|) ^ (n + 2) := by ring

theorem integrable_physHermite_mul_poly_exp {c : ℝ} (hc : 0 < c) (m n k : ℕ) (s : ℝ) :
    Integrable (fun x : ℝ =>
      |x| ^ k * |physHermite m (s * x)| * |physHermite n (s * x)| * Real.exp (-c * x ^ 2)) := by
  obtain ⟨Cm, hCm, hbm⟩ := physHermite_poly_bound m
  obtain ⟨Cn, hCn, hbn⟩ := physHermite_poly_bound n
  let A : ℝ := Cm * Cn * (2 * max 1 |s|) ^ (m + n)
  have hint : Integrable (fun x : ℝ =>
      A * (|x| ^ k * Real.exp (-c * x ^ 2) + |x| ^ (k + m + n) * Real.exp (-c * x ^ 2))) :=
    ((integrable_abs_pow_mul_exp_neg_sq hc k).add
      (integrable_abs_pow_mul_exp_neg_sq hc (k + m + n))).const_mul A
  have hcont : Continuous (fun x : ℝ =>
      |x| ^ k * |physHermite m (s * x)| * |physHermite n (s * x)| * Real.exp (-c * x ^ 2)) :=
    (((continuous_abs.pow k).mul
      ((continuous_physHermite m).comp (continuous_const.mul continuous_id)).abs).mul
      ((continuous_physHermite n).comp (continuous_const.mul continuous_id)).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hnn : 0 ≤ |x| ^ k * |physHermite m (s * x)| * |physHermite n (s * x)| *
      Real.exp (-c * x ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hsx : 1 + |s * x| ≤ max 1 |s| * (1 + |x|) := by
    rw [abs_mul]
    have h1 : 1 ≤ max 1 |s| := le_max_left _ _
    have h2 : |s| ≤ max 1 |s| := le_max_right _ _
    nlinarith [abs_nonneg x]
  have h1x_pow : ∀ d : ℕ, (1 + |x|) ^ d ≤ 2 ^ d * (1 + |x| ^ d) := fun d => by
    by_cases hx1 : |x| ≤ 1
    · have h1 : 1 + |x| ≤ 2 := by linarith
      calc
        (1 + |x|) ^ d ≤ 2 ^ d := pow_le_pow_left₀ (by positivity) h1 d
        _ ≤ 2 ^ d * (1 + |x| ^ d) := by
            have : 1 ≤ 1 + |x| ^ d := by linarith [pow_nonneg (abs_nonneg x) d]
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
    · have hx1' : 1 ≤ |x| := le_of_not_ge hx1
      have h1 : 1 + |x| ≤ 2 * |x| := by linarith
      calc
        (1 + |x|) ^ d ≤ (2 * |x|) ^ d := pow_le_pow_left₀ (by positivity) h1 d
        _ = 2 ^ d * |x| ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * (1 + |x| ^ d) := by
            gcongr; linarith
  have hbm' : |physHermite m (s * x)| ≤ Cm * (max 1 |s|) ^ m * (1 + |x|) ^ m :=
    (hbm (s * x)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsx m)
      hCm.le |>.trans_eq (by rw [mul_pow]; ring))
  have hbn' : |physHermite n (s * x)| ≤ Cn * (max 1 |s|) ^ n * (1 + |x|) ^ n :=
    (hbn (s * x)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsx n)
      hCn.le |>.trans_eq (by rw [mul_pow]; ring))
  calc
    |x| ^ k * |physHermite m (s * x)| * |physHermite n (s * x)| * Real.exp (-c * x ^ 2)
        ≤ |x| ^ k * (Cm * (max 1 |s|) ^ m * (1 + |x|) ^ m) *
            (Cn * (max 1 |s|) ^ n * (1 + |x|) ^ n) * Real.exp (-c * x ^ 2) := by gcongr
    _ = Cm * Cn * (max 1 |s|) ^ (m + n) * (1 + |x|) ^ (m + n) *
          (|x| ^ k * Real.exp (-c * x ^ 2)) := by rw [pow_add, pow_add]; ring
    _ ≤ Cm * Cn * (max 1 |s|) ^ (m + n) * (2 ^ (m + n) * (1 + |x| ^ (m + n))) *
          (|x| ^ k * Real.exp (-c * x ^ 2)) := by gcongr; exact h1x_pow (m + n)
    _ = A * (|x| ^ k * Real.exp (-c * x ^ 2) + |x| ^ (k + m + n) * Real.exp (-c * x ^ 2)) := by
          dsimp [A]; rw [mul_pow, pow_add, pow_add]; ring

private theorem hasDerivAt_physHermite_mul_exp (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => physHermite n t * Real.exp (-t ^ 2))
      (-(physHermite (n + 1) x * Real.exp (-x ^ 2))) x := by
  have hH := hasDerivAt_physHermite n x
  have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x :=
    (hasDerivAt_pow 2 x).neg.congr_deriv (by ring)
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * (-2 * x)) x :=
    hsq.exp.congr_deriv (by ring)
  refine (hH.mul hE).congr_deriv ?_
  match n with
  | 0 => simp [physHermite]; ring
  | n + 1 =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [physHermite_succ_succ]
    push_cast
    ring

private theorem integrable_physHermite_prod_exp (m n : ℕ) :
    Integrable (fun x : ℝ => physHermite m x * physHermite n x * Real.exp (-x ^ 2)) := by
  have hint := integrable_physHermite_mul_poly_exp (by norm_num : (0 : ℝ) < 1) m n 0 1
  have hcont : Continuous (fun x : ℝ =>
      physHermite m x * physHermite n x * Real.exp (-x ^ 2)) :=
    ((continuous_physHermite m).mul (continuous_physHermite n)).mul
      (Real.continuous_exp.comp (continuous_pow 2).neg)
  refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  simp only [pow_zero, one_mul, neg_mul]
  exact le_rfl

private theorem integral_physHermite_step (m n : ℕ) :
    ∫ x : ℝ, physHermite m x * physHermite (n + 1) x * Real.exp (-x ^ 2) =
      if m = 0 then 0 else
        2 * (m : ℝ) * ∫ x : ℝ, physHermite (m - 1) x * physHermite n x * Real.exp (-x ^ 2) := by
  let u : ℝ → ℝ := physHermite m
  let u' : ℝ → ℝ := fun x => if m = 0 then 0 else 2 * (m : ℝ) * physHermite (m - 1) x
  let v : ℝ → ℝ := fun x => physHermite n x * Real.exp (-x ^ 2)
  let v' : ℝ → ℝ := fun x => -(physHermite (n + 1) x * Real.exp (-x ^ 2))
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => hasDerivAt_physHermite m x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ =>
    hasDerivAt_physHermite_mul_exp n x
  have huv' : Integrable (u * v') := by
    have heq : u * v' =
        fun x => -(physHermite m x * physHermite (n + 1) x * Real.exp (-x ^ 2)) := by
      ext x; simp only [Pi.mul_apply, u, v']; ring
    rw [heq]
    exact (integrable_physHermite_prod_exp m (n + 1)).neg
  have hu'v : Integrable (u' * v) := by
    by_cases hm : m = 0
    · have heq : u' * v = 0 := by ext x; simp [u', hm]
      rw [heq]; exact integrable_zero ℝ ℝ volume
    · have heq : u' * v = fun x =>
          (2 * (m : ℝ)) * (physHermite (m - 1) x * physHermite n x * Real.exp (-x ^ 2)) := by
        ext x; simp only [Pi.mul_apply, u', v, hm, ↓reduceIte]; ring
      rw [heq]
      exact (integrable_physHermite_prod_exp (m - 1) n).const_mul _
  have huv : Integrable (u * v) := by
    have heq : u * v = fun x => physHermite m x * physHermite n x * Real.exp (-x ^ 2) := by
      ext x; simp only [Pi.mul_apply, u, v]; ring
    rw [heq]
    exact integrable_physHermite_prod_exp m n
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : ∫ x : ℝ, u x * v' x =
      -∫ x : ℝ, physHermite m x * physHermite (n + 1) x * Real.exp (-x ^ 2) := by
    have hfn : (fun x : ℝ => u x * v' x) =
        fun x => -(physHermite m x * physHermite (n + 1) x * Real.exp (-x ^ 2)) := by
      ext x; simp only [u, v']; ring
    rw [hfn, integral_neg]
  rw [hlhs] at hibp
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
    have hrhs : ∫ x : ℝ, u' x * v x = 0 := by simp [u']
    rw [hrhs, neg_zero] at hibp
    linarith
  · simp only [hm, ↓reduceIte]
    have hrhs : ∫ x : ℝ, u' x * v x =
        (2 * (m : ℝ)) * ∫ x : ℝ, physHermite (m - 1) x * physHermite n x * Real.exp (-x ^ 2) := by
      have hfn : (fun x : ℝ => u' x * v x) = fun x =>
          (2 * (m : ℝ)) * (physHermite (m - 1) x * physHermite n x * Real.exp (-x ^ 2)) := by
        ext x; simp only [u', v, hm, ↓reduceIte]; ring
      rw [hfn, integral_const_mul]
    rw [hrhs] at hibp
    linarith

theorem integral_physHermite_mul_exp_neg_sq (m n : ℕ) :
    ∫ x : ℝ, physHermite m x * physHermite n x * Real.exp (-x ^ 2) =
      if m = n then Real.sqrt Real.pi * 2 ^ n * (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    match m with
    | 0 =>
      simp only [↓reduceIte, physHermite_zero, mul_one, one_mul, pow_zero, Nat.factorial_zero,
        Nat.cast_one]
      simpa using (integral_gaussian (1 : ℝ))
    | m + 1 =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hsym : (fun x : ℝ => physHermite (m + 1) x * physHermite 0 x * Real.exp (-x ^ 2)) =
          fun x => physHermite 0 x * physHermite (m + 1) x * Real.exp (-x ^ 2) := by
        ext x; ring
      rw [hsym, integral_physHermite_step 0 m]
      simp
  | succ n ih =>
    rw [integral_physHermite_step m n]
    by_cases hm : m = 0
    · subst hm
      simp
    · simp only [hm, ↓reduceIte]
      rw [ih (m - 1)]
      by_cases hmn : m = n + 1
      · subst hmn
        simp only [Nat.add_sub_cancel, ↓reduceIte, Nat.factorial_succ, pow_succ]
        push_cast
        ring
      · have hne : m - 1 ≠ n := by omega
        simp [hne, hmn]

/-- Effective lattice Hermite width `α(a, ω) = sinh(κ(a, ω) a) / a`. -/
noncomputable def harmonicWidth (a ω : ℝ) : ℝ :=
  Real.sinh (latticeDispersion a ω * a) / a

theorem harmonicWidth_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : 0 < harmonicWidth a ω :=
  div_pos (sinh_pos_of_pos (mul_pos (latticeDispersion_pos ha hω) ha)) ha

/-- Exact transfer-operator eigenvalue `λₙ(a, ω) = exp(-(n + 1/2) κ(a, ω) a)`. -/
noncomputable def harmonicEigenval (a ω : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) + 1 / 2) * latticeDispersion a ω * a)

theorem harmonicEigenval_pos (a ω : ℝ) (n : ℕ) : 0 < harmonicEigenval a ω n :=
  Real.exp_pos _

theorem harmonicEigenval_lt_one {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ) :
    harmonicEigenval a ω n < 1 := by
  unfold harmonicEigenval
  rw [Real.exp_lt_one_iff]
  have hκ := latticeDispersion_pos ha hω
  nlinarith [mul_pos hκ ha, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem harmonicEigenval_strictAnti {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) {m n : ℕ} (hmn : m < n) :
    harmonicEigenval a ω n < harmonicEigenval a ω m := by
  unfold harmonicEigenval
  rw [Real.exp_lt_exp]
  have hκa : 0 < latticeDispersion a ω * a := mul_pos (latticeDispersion_pos ha hω) ha
  have hmnR : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  nlinarith

theorem harmonicMassGap_eq_dispersion {a ω : ℝ} (ha : 0 < a) (_hω : 0 < ω) :
    -(1 / a) * Real.log (harmonicEigenval a ω 1 / harmonicEigenval a ω 0) =
      latticeDispersion a ω := by
  unfold harmonicEigenval
  rw [← Real.exp_sub, Real.log_exp]
  have hid : -(((1 : ℕ) : ℝ) + 1 / 2) * latticeDispersion a ω * a -
      (-(((0 : ℕ) : ℝ) + 1 / 2) * latticeDispersion a ω * a) = -(latticeDispersion a ω * a) := by
    push_cast; ring
  rw [hid]
  field_simp [ha.ne']

/-- Unnormalized lattice Hermite mode `Hₙ(√α x) exp(-α x² / 2)`. -/
noncomputable def harmonicUnnormMode (a ω : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  physHermite n (Real.sqrt (harmonicWidth a ω) * x) *
    Real.exp (-(harmonicWidth a ω / 2) * x ^ 2)

private theorem harmonicTransfer_unnormMode_zero {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (x : ℝ) :
    ∫ y : ℝ, transferKernel a ω x y * harmonicUnnormMode a ω 0 y =
      harmonicEigenval a ω 0 * harmonicUnnormMode a ω 0 x := by
  set κ := latticeDispersion a ω
  set θ := κ * a
  set α := harmonicWidth a ω
  have hα : 0 < α := harmonicWidth_pos ha hω
  have hcosh : Real.cosh θ = 1 + (a * ω) ^ 2 / 2 := cosh_latticeDispersion ha.ne' ω
  have hsinh : Real.sinh θ = α * a := by
    dsimp [α, harmonicWidth, θ, κ]
    field_simp [ha.ne']
  set c : ℝ := Real.exp θ / (2 * a)
  have hc : 0 < c := by positivity
  have hc_eq : 1 / (2 * a) + a * ω ^ 2 / 4 + α / 2 = c := by
    have h1 : 1 / (2 * a) + a * ω ^ 2 / 4 = Real.cosh θ / (2 * a) := by
      rw [hcosh]; field_simp [ha.ne']; ring
    have h2 : α / 2 = Real.sinh θ / (2 * a) := by
      rw [hsinh]; field_simp [ha.ne']
    rw [h1, h2, ← add_div, Real.cosh_add_sinh]
  have hcoeff_y : 1 / a = 2 * c * Real.exp (-θ) := by
    dsimp [c]
    field_simp [ha.ne']
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcoeff_x : 1 / (2 * a) + a * ω ^ 2 / 4 - c * Real.exp (-θ) ^ 2 = α / 2 := by
    have h1 : 1 / (2 * a) + a * ω ^ 2 / 4 = Real.cosh θ / (2 * a) := by
      rw [hcosh]; field_simp [ha.ne']; ring
    have h2 : c * Real.exp (-θ) ^ 2 = Real.exp (-θ) / (2 * a) := by
      dsimp [c]
      rw [sq, div_mul_eq_mul_div, ← mul_assoc (Real.exp θ), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    have h3 : Real.cosh θ - Real.exp (-θ) = Real.sinh θ := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [h1, h2, ← sub_div, h3, hsinh]
    field_simp [ha.ne']
  have hfn : (fun y : ℝ => transferKernel a ω x y * harmonicUnnormMode a ω 0 y) = fun y =>
      ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.exp (-(α / 2) * x ^ 2)) *
        Real.exp (-c * (y - Real.exp (-θ) * x) ^ 2) := by
    ext y
    unfold transferKernel harmonicUnnormMode
    rw [physHermite_zero, one_mul, mul_assoc ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ))),
      ← Real.exp_add, mul_assoc ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ))), ← Real.exp_add]
    congr 2
    have hquad : -(α / 2) * x ^ 2 + -c * (y - Real.exp (-θ) * x) ^ 2 =
        -(c * Real.exp (-θ) ^ 2 + α / 2) * x ^ 2 +
          (2 * c * Real.exp (-θ)) * x * y - c * y ^ 2 := by ring
    have hquad2 : -((x - y) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + y ^ 2)) +
        -(α / 2) * y ^ 2 =
        -(1 / (2 * a) + a * ω ^ 2 / 4) * x ^ 2 + (1 / a) * x * y -
          (1 / (2 * a) + a * ω ^ 2 / 4 + α / 2) * y ^ 2 := by
      field_simp [ha.ne']; ring
    rw [hquad, hquad2, hc_eq, hcoeff_y, ← hcoeff_x]
    ring
  rw [hfn, integral_const_mul, integral_sub_right_eq_self (fun u => Real.exp (-c * u ^ 2)),
    integral_gaussian]
  unfold harmonicEigenval harmonicUnnormMode
  rw [physHermite_zero, one_mul]
  have hpre : (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.pi / c) =
      Real.exp (-(1 / 2 : ℝ) * θ) := by
    have hsqrt_a : (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * Real.pi * a))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    have hdiv : Real.pi / c = (2 * Real.pi * a) * Real.exp (-θ) := by
      dsimp [c]; rw [Real.exp_neg]; field_simp [Real.pi_pos.ne', ha.ne']
    have hsq_exp : Real.sqrt (Real.exp (-θ)) = Real.exp (-(1 / 2 : ℝ) * θ) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1; ring
    rw [hsqrt_a, hdiv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * a), ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi * a)).ne',
      one_mul, hsq_exp]
  have hθ_eq : -((0 : ℕ) + 1 / 2 : ℝ) * κ * a = -(1 / 2 : ℝ) * θ := by
    dsimp [θ, κ]; push_cast; ring
  rw [hθ_eq, ← hpre]
  ring

private theorem hasDerivAt_harmonicUnnormMode {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ)
    (x : ℝ) :
    HasDerivAt (harmonicUnnormMode a ω n)
      (Real.sqrt (harmonicWidth a ω) * harmonicUnnormMode a ω n x * x *
          Real.sqrt (harmonicWidth a ω) -
        Real.sqrt (harmonicWidth a ω) * harmonicUnnormMode a ω (n + 1) x) x := by
  set α := harmonicWidth a ω
  set s := Real.sqrt α
  have hα : 0 < α := harmonicWidth_pos ha hω
  have hs2 : s ^ 2 = α := Real.sq_sqrt hα.le
  have hsx : HasDerivAt (fun t : ℝ => s * t) s x := by
    simpa using (hasDerivAt_id x).const_mul s
  have hH : HasDerivAt (fun t => physHermite n (s * t))
      ((if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * x)) * s) x :=
    (hasDerivAt_physHermite n (s * x)).comp x hsx
  have hsq : HasDerivAt (fun t : ℝ => -(α / 2) * t ^ 2) (-α * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (-(α / 2))).congr_deriv (by ring)
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2))
      (Real.exp (-(α / 2) * x ^ 2) * (-α * x)) x :=
    hsq.exp.congr_deriv (by ring)
  refine (hH.mul hE).congr_deriv ?_
  unfold harmonicUnnormMode
  match n with
  | 0 =>
    simp only [↓reduceIte, zero_mul, zero_add, one_mul, physHermite_zero, physHermite_one]
    rw [show s * Real.exp (-(α / 2) * x ^ 2) * x * s -
        s * (2 * (s * x) * Real.exp (-(α / 2) * x ^ 2)) =
        -(s ^ 2 * x * Real.exp (-(α / 2) * x ^ 2)) by ring, hs2]
    ring
  | n + 1 =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [physHermite_succ_succ n (s * x)]
    have hsub : s * (physHermite (n + 1) (s * x) * Real.exp (-(α / 2) * x ^ 2)) * x * s -
        s * ((2 * (s * x) * physHermite (n + 1) (s * x) -
          2 * ((n + 1 : ℕ) : ℝ) * physHermite n (s * x)) * Real.exp (-(α / 2) * x ^ 2)) =
        (2 * ((n + 1 : ℕ) : ℝ) * physHermite n (s * x) * s -
          α * x * physHermite (n + 1) (s * x)) * Real.exp (-(α / 2) * x ^ 2) := by
      rw [← hs2]; ring
    rw [hsub]
    ring

private theorem hasDerivAt_transferKernel_right (a ω x y : ℝ) :
    HasDerivAt (fun t => transferKernel a ω x t)
      (((x - y) / a - (a * ω ^ 2 / 2) * y) * transferKernel a ω x y) y := by
  have h1 : HasDerivAt (fun t : ℝ => (x - t) ^ 2 / (2 * a)) (-((x - y) / a)) y := by
    have hsub : HasDerivAt (fun t : ℝ => x - t) (-1) y :=
      ((hasDerivAt_const y x).fun_sub (hasDerivAt_id y)).congr_deriv (by ring)
    exact ((hsub.pow 2).div_const (2 * a)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => a * ω ^ 2 / 4 * (x ^ 2 + t ^ 2)) (a * ω ^ 2 / 2 * y) y := by
    have hadd : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y :=
      ((hasDerivAt_const y (x ^ 2)).fun_add (hasDerivAt_pow 2 y)).congr_deriv (by ring)
    exact (hadd.const_mul (a * ω ^ 2 / 4)).congr_deriv (by ring)
  have harg : HasDerivAt (fun t : ℝ => -((x - t) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + t ^ 2)))
      ((x - y) / a - (a * ω ^ 2 / 2) * y) y :=
    (h1.fun_add h2).fun_neg.congr_deriv (by ring)
  exact ((harg.exp).const_mul ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)))).congr_deriv (by
    unfold transferKernel; ring)

private theorem hasDerivAt_transferKernel_left (a ω x y : ℝ) :
    HasDerivAt (fun t => transferKernel a ω t y)
      (((y - x) / a - (a * ω ^ 2 / 2) * x) * transferKernel a ω x y) x := by
  have hsym : (fun t : ℝ => transferKernel a ω t y) = fun t => transferKernel a ω y t := by
    ext t; exact transferKernel_symm a ω t y
  rw [hsym, transferKernel_symm a ω x y]
  exact hasDerivAt_transferKernel_right a ω y x

private theorem harmonicTransfer_unnormMode_step {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ)
    (ih : ∀ x : ℝ, ∫ y : ℝ, transferKernel a ω x y * harmonicUnnormMode a ω n y =
      harmonicEigenval a ω n * harmonicUnnormMode a ω n x) (x : ℝ) :
    ∫ y : ℝ, transferKernel a ω x y * harmonicUnnormMode a ω (n + 1) y =
      harmonicEigenval a ω (n + 1) * harmonicUnnormMode a ω (n + 1) x := by
  set κ := latticeDispersion a ω
  set θ := κ * a
  set α := harmonicWidth a ω
  set s := Real.sqrt α
  have hα : 0 < α := harmonicWidth_pos ha hω
  have hs : 0 < s := Real.sqrt_pos.mpr hα
  have hs2 : s ^ 2 = α := Real.sq_sqrt hα.le
  have hcosh : 1 / a + a * ω ^ 2 / 2 = Real.cosh θ / a := by
    rw [cosh_latticeDispersion ha.ne' ω]
    field_simp [ha.ne']
  have hsinh : α = Real.sinh θ / a := rfl
  have hmode_id : ∀ y : ℝ,
      harmonicUnnormMode a ω (n + 1) y =
        s * y * harmonicUnnormMode a ω n y -
          (1 / s) * (s * harmonicUnnormMode a ω n y * y * s -
            s * harmonicUnnormMode a ω (n + 1) y) := fun y => by
    have hsq : s * harmonicUnnormMode a ω n y * y * s =
        α * y * harmonicUnnormMode a ω n y := by
      calc
        s * harmonicUnnormMode a ω n y * y * s = s ^ 2 * y * harmonicUnnormMode a ω n y := by ring
        _ = α * y * harmonicUnnormMode a ω n y := by rw [hs2]
    rw [hsq, ← hs2]
    field_simp [hs.ne']
    ring
  let u : ℝ → ℝ := fun y => transferKernel a ω x y
  let u' : ℝ → ℝ := fun y => ((x - y) / a - (a * ω ^ 2 / 2) * y) * transferKernel a ω x y
  let v : ℝ → ℝ := harmonicUnnormMode a ω n
  let v' : ℝ → ℝ := fun y =>
    s * harmonicUnnormMode a ω n y * y * s - s * harmonicUnnormMode a ω (n + 1) y
  have hc_int : 0 < a * ω ^ 2 / 4 + α / 2 := by positivity
  have hint_fn : ∀ (k : ℕ) (m : ℕ),
      Integrable (fun y : ℝ => y ^ k * transferKernel a ω x y * harmonicUnnormMode a ω m y) := by
    intro k m
    have hint0 := integrable_physHermite_mul_poly_exp hc_int m 0 k s
    simp_rw [physHermite_zero, abs_one, mul_one] at hint0
    have hcont : Continuous (fun y : ℝ =>
        y ^ k * transferKernel a ω x y * harmonicUnnormMode a ω m y) :=
      ((continuous_pow k).mul
        (continuous_const.mul (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).pow 2).div_const (2 * a) |>.add
            (continuous_const.mul (continuous_const.add (continuous_pow 2)))).neg))).mul
        (((continuous_physHermite m).comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))
    refine (hint0.const_mul ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(a * ω ^ 2 / 4) * x ^ 2))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (transferKernel_pos ha ω x y)]
    unfold transferKernel harmonicUnnormMode
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le :
        Real.exp (-((x - y) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + y ^ 2))) ≤
          Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (x - y) ^ 2 / (2 * a) := by positivity
      linarith
    have hprod_exp :
        Real.exp (-(a * ω ^ 2 / 4) * y ^ 2) * Real.exp (-(α / 2) * y ^ 2) =
          Real.exp (-(a * ω ^ 2 / 4 + α / 2) * y ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpre_nn : 0 ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) := by positivity
    calc
      |y| ^ k * ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((x - y) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + y ^ 2)))) *
          (|physHermite m (s * y)| * Real.exp (-(α / 2) * y ^ 2))
          ≤ |y| ^ k * ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
              (Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2))) *
              (|physHermite m (s * y)| * Real.exp (-(α / 2) * y ^ 2)) := by gcongr
      _ = ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * x ^ 2)) *
            (|y| ^ k * |physHermite m (s * y)| * Real.exp (-(a * ω ^ 2 / 4 + α / 2) * y ^ 2)) := by
            rw [← hprod_exp]; ring
  have hu_d : ∀ y ∈ tsupport v, HasDerivAt u (u' y) y := fun y _ =>
    hasDerivAt_transferKernel_right a ω x y
  have hv_d : ∀ y ∈ tsupport u, HasDerivAt v (v' y) y := fun y _ =>
    hasDerivAt_harmonicUnnormMode ha hω n y
  have huv : Integrable (u * v) := by
    have heq : u * v = fun y => y ^ 0 * transferKernel a ω x y * harmonicUnnormMode a ω n y := by
      ext y; simp [u, v]
    rw [heq]; exact hint_fn 0 n
  have huv' : Integrable (u * v') := by
    have heq : u * v' = fun y =>
        s ^ 2 * (y ^ 1 * transferKernel a ω x y * harmonicUnnormMode a ω n y) -
          s * (y ^ 0 * transferKernel a ω x y * harmonicUnnormMode a ω (n + 1) y) := by
      ext y; simp only [Pi.mul_apply, u, v']; ring
    rw [heq]
    exact ((hint_fn 1 n).const_mul _).sub ((hint_fn 0 (n + 1)).const_mul _)
  have hu'v : Integrable (u' * v) := by
    have heq : u' * v = fun y =>
        (x / a) * (y ^ 0 * transferKernel a ω x y * harmonicUnnormMode a ω n y) -
          (1 / a + a * ω ^ 2 / 2) *
            (y ^ 1 * transferKernel a ω x y * harmonicUnnormMode a ω n y) := by
      ext y; simp only [Pi.mul_apply, u', v]; ring
    rw [heq]
    exact ((hint_fn 0 n).const_mul _).sub ((hint_fn 1 n).const_mul _)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu_d hv_d huv' hu'v huv
  have hlhs_split :
      (∫ y : ℝ, transferKernel a ω x y * harmonicUnnormMode a ω (n + 1) y) =
        ∫ y : ℝ, ((s * y + (1 / s) * ((x - y) / a - (a * ω ^ 2 / 2) * y)) *
          transferKernel a ω x y) * harmonicUnnormMode a ω n y := by
    have heq1 : (fun y : ℝ => transferKernel a ω x y * harmonicUnnormMode a ω (n + 1) y) =
        fun y => (s * (y ^ 1 * transferKernel a ω x y * harmonicUnnormMode a ω n y)) -
          (1 / s) * (u * v') y := by
      ext y
      rw [hmode_id y]
      dsimp [u, v']
      ring
    have heq2 : (fun y : ℝ => ((s * y + (1 / s) * ((x - y) / a - (a * ω ^ 2 / 2) * y)) *
          transferKernel a ω x y) * harmonicUnnormMode a ω n y) =
        fun y => (s * (y ^ 1 * transferKernel a ω x y * harmonicUnnormMode a ω n y)) +
          (1 / s) * (u' * v) y := by
      ext y; dsimp [u', v]; ring
    have hibp' : ∫ y : ℝ, (u * v') y = -∫ y : ℝ, (u' * v) y := hibp
    rw [heq1, heq2,
      integral_sub ((hint_fn 1 n).const_mul s) (huv'.const_mul (1 / s)),
      integral_add ((hint_fn 1 n).const_mul s) (hu'v.const_mul (1 / s)),
      integral_const_mul, integral_const_mul, integral_const_mul, hibp']
    ring
  have hderiv_param : HasDerivAt
      (fun t : ℝ => ∫ y : ℝ, transferKernel a ω t y * harmonicUnnormMode a ω n y)
      (∫ y : ℝ, (((y - x) / a - (a * ω ^ 2 / 2) * x) * transferKernel a ω x y) *
        harmonicUnnormMode a ω n y) x := by
    let F : ℝ → ℝ → ℝ := fun t y => transferKernel a ω t y * harmonicUnnormMode a ω n y
    let F' : ℝ → ℝ → ℝ := fun t y =>
      (((y - t) / a - (a * ω ^ 2 / 2) * t) * transferKernel a ω t y) *
        harmonicUnnormMode a ω n y
    let B : ℝ → ℝ := fun y =>
      (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
        ((|y| / a + (|x| + 1) * (1 / a + a * ω ^ 2 / 2)) *
          (|physHermite n (s * y)| * Real.exp (-(a * ω ^ 2 / 4 + α / 2) * y ^ 2)))
    have hB_int : Integrable B := by
      have h0 := integrable_physHermite_mul_poly_exp hc_int n 0 0 s
      have h1 := integrable_physHermite_mul_poly_exp hc_int n 0 1 s
      have hsum : Integrable (fun y : ℝ =>
          (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
            ((1 / a) * (|y| ^ 1 * |physHermite n (s * y)| * |physHermite 0 (s * y)| *
                Real.exp (-(a * ω ^ 2 / 4 + α / 2) * y ^ 2)) +
              ((|x| + 1) * (1 / a + a * ω ^ 2 / 2)) *
                (|y| ^ 0 * |physHermite n (s * y)| * |physHermite 0 (s * y)| *
                  Real.exp (-(a * ω ^ 2 / 4 + α / 2) * y ^ 2)))) :=
        ((h1.const_mul (1 / a)).add
          (h0.const_mul ((|x| + 1) * (1 / a + a * ω ^ 2 / 2)))).const_mul
          ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)))
      refine hsum.congr (ae_of_all _ fun y => ?_)
      dsimp [B]
      rw [physHermite_zero, abs_one, pow_zero, pow_one, one_mul, mul_one]
      ring
    have hF_meas : ∀ᶠ t in nhds x, AEStronglyMeasurable (F t) volume :=
      Filter.Eventually.of_forall fun t =>
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).pow 2).div_const (2 * a) |>.add
            (continuous_const.mul (continuous_const.add (continuous_pow 2)))).neg)).mul
          (((continuous_physHermite n).comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable
    have hF_int : Integrable (F x) volume := by
      have heq : F x = fun y => y ^ 0 * transferKernel a ω x y * harmonicUnnormMode a ω n y := by
        ext y; simp [F]
      rw [heq]; exact hint_fn 0 n
    have hF'_meas : AEStronglyMeasurable (F' x) volume := by
      have hcont : Continuous (F' x) :=
        (((continuous_id.sub continuous_const).div_const a |>.sub continuous_const).mul
          (continuous_const.mul (Real.continuous_exp.comp
            (((continuous_const.sub continuous_id).pow 2).div_const (2 * a) |>.add
              (continuous_const.mul (continuous_const.add (continuous_pow 2)))).neg))).mul
          (((continuous_physHermite n).comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))
      exact hcont.aestronglyMeasurable
    have hF'_bd : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball x 1, ‖F' t y‖ ≤ B y :=
      ae_of_all _ fun y t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_bd : |t| ≤ |x| + 1 := by
          have := abs_sub_abs_le_abs_sub t x
          linarith
        dsimp [F', B]
        simp only [abs_mul]
        have hlin_bd : |(y - t) / a - a * ω ^ 2 / 2 * t| ≤
            |y| / a + (|x| + 1) * (1 / a + a * ω ^ 2 / 2) := by
          have heq : (y - t) / a - a * ω ^ 2 / 2 * t =
              y / a - (1 / a + a * ω ^ 2 / 2) * t := by
            field_simp [ha.ne']; ring
          rw [heq]
          have htri := abs_sub (y / a) ((1 / a + a * ω ^ 2 / 2) * t)
          rw [abs_div, abs_of_pos ha, abs_mul,
            abs_of_pos (by positivity : 0 < 1 / a + a * ω ^ 2 / 2)] at htri
          have hmul := mul_le_mul_of_nonneg_left ht_bd (by positivity : 0 ≤ 1 / a + a * ω ^ 2 / 2)
          linarith
        have hk_bd : |transferKernel a ω t y| ≤
            (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2) := by
          rw [abs_of_pos (transferKernel_pos ha ω t y)]
          unfold transferKernel
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have h1 : 0 ≤ (t - y) ^ 2 / (2 * a) := by positivity
          have h2 : 0 ≤ a * ω ^ 2 / 4 * t ^ 2 := by positivity
          linarith
        have hm_bd : |harmonicUnnormMode a ω n y| =
            |physHermite n (s * y)| * Real.exp (-(α / 2) * y ^ 2) := by
          unfold harmonicUnnormMode
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [hm_bd]
        have hprod_exp :
            Real.exp (-(a * ω ^ 2 / 4) * y ^ 2) * Real.exp (-(α / 2) * y ^ 2) =
              Real.exp (-(a * ω ^ 2 / 4 + α / 2) * y ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          |(y - t) / a - a * ω ^ 2 / 2 * t| * |transferKernel a ω t y| *
              (|physHermite n (s * y)| * Real.exp (-(α / 2) * y ^ 2))
              ≤ (|y| / a + (|x| + 1) * (1 / a + a * ω ^ 2 / 2)) *
                  ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2)) *
                  (|physHermite n (s * y)| * Real.exp (-(α / 2) * y ^ 2)) := by
                gcongr
          _ = (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
                ((|y| / a + (|x| + 1) * (1 / a + a * ω ^ 2 / 2)) *
                  (|physHermite n (s * y)| * Real.exp (-(a * ω ^ 2 / 4 + α / 2) * y ^ 2))) := by
                rw [← hprod_exp]; ring
    have hF_diff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball x 1, HasDerivAt (fun z => F z y) (F' t y) t :=
      ae_of_all _ fun y t _ =>
        (hasDerivAt_transferKernel_left a ω t y).mul_const (harmonicUnnormMode a ω n y)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      hF_meas hF_int hF'_meas hF'_bd hB_int hF_diff).2
  have hderiv_rhs : HasDerivAt
      (fun t : ℝ => harmonicEigenval a ω n * harmonicUnnormMode a ω n t)
      (harmonicEigenval a ω n * (s * harmonicUnnormMode a ω n x * x * s -
        s * harmonicUnnormMode a ω (n + 1) x)) x :=
    (hasDerivAt_harmonicUnnormMode ha hω n x).const_mul (harmonicEigenval a ω n)
  have hfun_eq : (fun t : ℝ => ∫ y : ℝ, transferKernel a ω t y * harmonicUnnormMode a ω n y) =
      fun t => harmonicEigenval a ω n * harmonicUnnormMode a ω n t := funext ih
  rw [hfun_eq] at hderiv_param
  have hderiv_val := hderiv_param.unique hderiv_rhs
  have hintertwine : ∀ y : ℝ,
      s * y + (1 / s) * ((x - y) / a - (a * ω ^ 2 / 2) * y) =
        Real.exp (-θ) * (s * x - (1 / s) * ((y - x) / a - (a * ω ^ 2 / 2) * x)) := fun y => by
    have heq1 : (x - y) / a - (a * ω ^ 2 / 2) * y = x / a - (1 / a + a * ω ^ 2 / 2) * y := by
      field_simp [ha.ne']; ring
    have heq2 : (y - x) / a - (a * ω ^ 2 / 2) * x = y / a - (1 / a + a * ω ^ 2 / 2) * x := by
      field_simp [ha.ne']; ring
    have hsub : Real.cosh θ - Real.sinh θ = Real.exp (-θ) := by
      rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; ring
    have hadd : Real.cosh θ + Real.sinh θ = Real.exp θ := Real.cosh_add_sinh θ
    have hmul_exp : Real.exp (-θ) * Real.exp θ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hs_eq : s = α / s := by rw [← hs2]; field_simp [hs.ne']
    rw [heq1, heq2, hcosh]
    have hexp_c : Real.exp (-θ) * (1 / (s * a) * (Real.exp θ * x - y)) =
        1 / (s * a) * (x - Real.exp (-θ) * y) := by
      rw [show Real.exp (-θ) * (1 / (s * a) * (Real.exp θ * x - y)) =
        1 / (s * a) * ((Real.exp (-θ) * Real.exp θ) * x - Real.exp (-θ) * y) by ring,
        hmul_exp, one_mul]
    calc
      s * y + 1 / s * (x / a - Real.cosh θ / a * y)
          = (α / s) * y + 1 / s * (x / a - Real.cosh θ / a * y) := by rw [← hs_eq]
      _ = 1 / (s * a) * (x - (Real.cosh θ - Real.sinh θ) * y) := by
            rw [hsinh]; field_simp [hs.ne', ha.ne']; ring
      _ = 1 / (s * a) * (x - Real.exp (-θ) * y) := by rw [hsub]
      _ = Real.exp (-θ) * (1 / (s * a) * (Real.exp θ * x - y)) := hexp_c.symm
      _ = Real.exp (-θ) * (s * x - 1 / s * (y / a - Real.cosh θ / a * x)) := by
            rw [← hadd]
            have hrhs : s * x - 1 / s * (y / a - Real.cosh θ / a * x) =
                (α * x - (y / a - Real.cosh θ / a * x)) / s := by
              rw [← hs2]; field_simp [hs.ne']
            rw [hrhs, hsinh]
            field_simp [hs.ne', ha.ne']
            ring
  have heigen_step : harmonicEigenval a ω (n + 1) = Real.exp (-θ) * harmonicEigenval a ω n := by
    unfold harmonicEigenval; rw [← Real.exp_add]; congr 1; dsimp [θ, κ]; push_cast; ring
  rw [hlhs_split]
  have hcongr :
      (∫ y : ℝ, ((s * y + (1 / s) * ((x - y) / a - (a * ω ^ 2 / 2) * y)) *
          transferKernel a ω x y) * harmonicUnnormMode a ω n y) =
        Real.exp (-θ) * (s * x * (∫ y : ℝ, transferKernel a ω x y * harmonicUnnormMode a ω n y) -
          (1 / s) * ∫ y : ℝ, (((y - x) / a - (a * ω ^ 2 / 2) * x) * transferKernel a ω x y) *
            harmonicUnnormMode a ω n y) := by
    have hfn : (fun y : ℝ => ((s * y + (1 / s) * ((x - y) / a - (a * ω ^ 2 / 2) * y)) *
          transferKernel a ω x y) * harmonicUnnormMode a ω n y) =
        fun y => Real.exp (-θ) *
          (s * x * (transferKernel a ω x y * harmonicUnnormMode a ω n y) -
            (1 / s) * ((((y - x) / a - (a * ω ^ 2 / 2) * x) * transferKernel a ω x y) *
              harmonicUnnormMode a ω n y)) := by
      ext y; rw [hintertwine y]; ring
    have hderiv_int : Integrable (fun y : ℝ =>
        (((y - x) / a - (a * ω ^ 2 / 2) * x) * transferKernel a ω x y) *
          harmonicUnnormMode a ω n y) := by
      have heq : (fun y : ℝ => (((y - x) / a - (a * ω ^ 2 / 2) * x) * transferKernel a ω x y) *
            harmonicUnnormMode a ω n y) =
          fun y => (1 / a) * (y ^ 1 * transferKernel a ω x y * harmonicUnnormMode a ω n y) -
            (1 / a + a * ω ^ 2 / 2) * x *
              (y ^ 0 * transferKernel a ω x y * harmonicUnnormMode a ω n y) := by
        ext y; field_simp [ha.ne']; ring
      rw [heq]
      exact ((hint_fn 1 n).const_mul _).sub ((hint_fn 0 n).const_mul _)
    have h0_int :
        Integrable (fun y : ℝ => transferKernel a ω x y * harmonicUnnormMode a ω n y) := by
      have heq : (fun y : ℝ => transferKernel a ω x y * harmonicUnnormMode a ω n y) =
          fun y => y ^ 0 * transferKernel a ω x y * harmonicUnnormMode a ω n y := by
        ext y; simp
      rw [heq]; exact hint_fn 0 n
    rw [hfn, integral_const_mul, integral_sub (h0_int.const_mul (s * x))
      (hderiv_int.const_mul (1 / s)), integral_const_mul, integral_const_mul]
  rw [hcongr, ih x, hderiv_val, heigen_step]
  have hid_x : s * x * (harmonicEigenval a ω n * harmonicUnnormMode a ω n x) -
      1 / s * (harmonicEigenval a ω n * (s * harmonicUnnormMode a ω n x * x * s -
        s * harmonicUnnormMode a ω (n + 1) x)) =
      harmonicEigenval a ω n * harmonicUnnormMode a ω (n + 1) x := by
    have : s ^ 2 = α := hs2
    field_simp [hs.ne']
    ring
  rw [hid_x]
  ring

theorem harmonicTransfer_unnormMode {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    ∫ y : ℝ, transferKernel a ω x y * harmonicUnnormMode a ω n y =
      harmonicEigenval a ω n * harmonicUnnormMode a ω n x := by
  induction n generalizing x with
  | zero => exact harmonicTransfer_unnormMode_zero ha hω x
  | succ n ih => exact harmonicTransfer_unnormMode_step ha hω n ih x

/-- Normalization factor `(√α / (√π 2ⁿ n!))^(1/2)` for the `n`-th lattice Hermite eigenstate. -/
noncomputable def harmonicNormConst (a ω : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (harmonicWidth a ω) / (Real.sqrt Real.pi * 2 ^ n * (n.factorial : ℝ)))

theorem harmonicNormConst_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ) :
    0 < harmonicNormConst a ω n := by
  unfold harmonicNormConst; have hα := harmonicWidth_pos ha hω; positivity

/-- Normalized lattice Hermite eigenstate function `ψₙ(x)` on `ℝ`. -/
noncomputable def harmonicEigenstate (a ω : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((harmonicNormConst a ω n * harmonicUnnormMode a ω n x : ℝ) : ℂ)

theorem harmonicEigenstate_memLp {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ) :
    MemLp (harmonicEigenstate a ω n) 2 (volume : Measure ℝ) := by
  have hα := harmonicWidth_pos ha hω
  have hcont : Continuous (harmonicEigenstate a ω n) := by
    refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
    exact ((continuous_physHermite n).comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine (memLp_two_iff_integrable_sq_norm (μ := volume) hcont.aestronglyMeasurable).mpr ?_
  have hint := integrable_physHermite_mul_poly_exp hα n n 0 (Real.sqrt (harmonicWidth a ω))
  refine (hint.const_mul (harmonicNormConst a ω n ^ 2)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  dsimp [harmonicEigenstate, harmonicUnnormMode]
  rw [abs_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos (harmonicNormConst_pos ha hω n), abs_of_pos (Real.exp_pos _),
    mul_pow, mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-(harmonicWidth a ω / 2) * x ^ 2) = -harmonicWidth a ω * x ^ 2 by
      push_cast; ring]
  simp only [pow_zero, one_mul, neg_mul]
  ring_nf
  exact le_rfl

/-- Normalized lattice Hermite eigenstate `ψₙ ∈ L²(ℝ)`. -/
noncomputable def harmonicEigenstateLp {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (harmonicEigenstate_memLp ha hω n).toLp (harmonicEigenstate a ω n)

theorem harmonicEigenstateLp_coe {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ) :
    harmonicEigenstateLp ha hω n =ᵐ[volume] harmonicEigenstate a ω n :=
  MemLp.coeFn_toLp (harmonicEigenstate_memLp ha hω n)

theorem harmonicEigenstateLp_orthonormal {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (m n : ℕ) :
    inner ℂ (harmonicEigenstateLp ha hω m) (harmonicEigenstateLp ha hω n) =
      if m = n then (1 : ℂ) else 0 := by
  set α := harmonicWidth a ω
  set s := Real.sqrt α
  have hα : 0 < α := harmonicWidth_pos ha hω
  have hs : 0 < s := Real.sqrt_pos.mpr hα
  rw [L2.inner_def]
  have hae :
      (fun x : ℝ => ⟪harmonicEigenstateLp ha hω m x, harmonicEigenstateLp ha hω n x⟫_ℂ) =ᵐ[volume]
      fun x => ((harmonicNormConst a ω m * harmonicNormConst a ω n *
        (physHermite m (s * x) * physHermite n (s * x) * Real.exp (-α * x ^ 2)) : ℝ) : ℂ) := by
    filter_upwards [harmonicEigenstateLp_coe ha hω m,
      harmonicEigenstateLp_coe ha hω n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, harmonicEigenstate, harmonicEigenstate,
      Complex.conj_ofReal]
    dsimp [harmonicUnnormMode, α, s]
    push_cast
    have hsum_exp :
        Complex.exp (-(↑(harmonicWidth a ω) / 2 : ℂ) * (x : ℂ) ^ 2) *
          Complex.exp (-(↑(harmonicWidth a ω) / 2 : ℂ) * (x : ℂ) ^ 2) =
          Complex.exp (-(harmonicWidth a ω : ℂ) * (x : ℂ) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      (harmonicNormConst a ω n : ℂ) *
            ((physHermite n (Real.sqrt (harmonicWidth a ω) * x) : ℂ) *
              Complex.exp (-(↑(harmonicWidth a ω) / 2 : ℂ) * (x : ℂ) ^ 2)) *
          ((harmonicNormConst a ω m : ℂ) *
            ((physHermite m (Real.sqrt (harmonicWidth a ω) * x) : ℂ) *
              Complex.exp (-(↑(harmonicWidth a ω) / 2 : ℂ) * (x : ℂ) ^ 2)))
          = (harmonicNormConst a ω m : ℂ) * (harmonicNormConst a ω n : ℂ) *
              ((physHermite m (Real.sqrt (harmonicWidth a ω) * x) : ℂ) *
                (physHermite n (Real.sqrt (harmonicWidth a ω) * x) : ℂ) *
                (Complex.exp (-(↑(harmonicWidth a ω) / 2 : ℂ) * (x : ℂ) ^ 2) *
                  Complex.exp (-(↑(harmonicWidth a ω) / 2 : ℂ) * (x : ℂ) ^ 2))) := by ring
      _ = _ := by rw [hsum_exp]
  have hof : (∫ x : ℝ, ((harmonicNormConst a ω m * harmonicNormConst a ω n *
      (physHermite m (s * x) * physHermite n (s * x) * Real.exp (-α * x ^ 2)) : ℝ) : ℂ)) =
      ((∫ x : ℝ, harmonicNormConst a ω m * harmonicNormConst a ω n *
        (physHermite m (s * x) * physHermite n (s * x) * Real.exp (-α * x ^ 2)) : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_congr_ae hae, hof, integral_const_mul]
  have hscale : (∫ x : ℝ, physHermite m (s * x) * physHermite n (s * x) * Real.exp (-α * x ^ 2)) =
      s⁻¹ * ∫ u : ℝ, physHermite m u * physHermite n u * Real.exp (-u ^ 2) := by
    have hfn : (fun x : ℝ =>
        physHermite m (s * x) * physHermite n (s * x) * Real.exp (-α * x ^ 2)) =
        fun x => physHermite m (s * x) * physHermite n (s * x) * Real.exp (-(s * x) ^ 2) := by
      ext x
      have hs2 : s ^ 2 = α := Real.sq_sqrt hα.le
      have : -(s * x) ^ 2 = -α * x ^ 2 := by rw [mul_pow, hs2]; ring
      rw [this]
    rw [hfn, Measure.integral_comp_mul_left
      (fun u => physHermite m u * physHermite n u * Real.exp (-u ^ 2)) s]
    simp [abs_of_pos hs]
  rw [hscale, integral_physHermite_mul_exp_neg_sq m n]
  split_ifs with hmn
  · subst hmn
    unfold harmonicNormConst
    have harg_pos : 0 < s / (Real.sqrt Real.pi * 2 ^ m * (m.factorial : ℝ)) := by positivity
    rw [← mul_assoc, Real.mul_self_sqrt harg_pos.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hval : s / (Real.sqrt Real.pi * 2 ^ m * (m.factorial : ℝ)) *
        s⁻¹ * (Real.sqrt Real.pi * 2 ^ m * (m.factorial : ℝ)) = 1 := by
      field_simp [hs.ne', hpi, h2, hfac]
    rw [hval, Complex.ofReal_one]
  · simp

theorem harmonicEigenstateLp_parity {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ) :
    Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume)
        (harmonicEigenstateLp ha hω n) =
      ((-1 : ℂ) ^ n) • harmonicEigenstateLp ha hω n := by
  ext
  have h1 := Lp.coeFn_compMeasurePreserving (harmonicEigenstateLp ha hω n)
    (Measure.measurePreserving_neg volume)
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
    (harmonicEigenstateLp_coe ha hω n)
  have h3 := Lp.coeFn_smul ((-1 : ℂ) ^ n) (harmonicEigenstateLp ha hω n)
  have h4 := harmonicEigenstateLp_coe ha hω n
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, Function.comp_apply, hx2, hx3, Pi.smul_apply, smul_eq_mul, hx4]
  dsimp [harmonicEigenstate, harmonicUnnormMode]
  rw [mul_neg, physHermite_neg, neg_sq]
  push_cast
  ring

theorem harmonicTransferOp_eigenstate {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ) :
    harmonicTransferOp ha hω (harmonicEigenstateLp ha hω n) =
      (harmonicEigenval a ω n : ℂ) • harmonicEigenstateLp ha hω n := by
  ext
  have h1 := harmonicTransferOp_apply_ae ha hω (harmonicEigenstateLp ha hω n)
  have h2 := Lp.coeFn_smul (harmonicEigenval a ω n : ℂ) (harmonicEigenstateLp ha hω n)
  have h3 := harmonicEigenstateLp_coe ha hω n
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
  have hae_y :
      (fun y : ℝ => (transferKernel a ω x y : ℂ) * harmonicEigenstateLp ha hω n y) =ᵐ[volume]
      fun y => ((harmonicNormConst a ω n *
        (transferKernel a ω x y * harmonicUnnormMode a ω n y) : ℝ) : ℂ) := by
    filter_upwards [harmonicEigenstateLp_coe ha hω n] with y hy
    rw [hy]
    dsimp [harmonicEigenstate]
    push_cast
    ring
  have hof : (∫ y : ℝ, ((harmonicNormConst a ω n *
      (transferKernel a ω x y * harmonicUnnormMode a ω n y) : ℝ) : ℂ)) =
      ((∫ y : ℝ, harmonicNormConst a ω n *
        (transferKernel a ω x y * harmonicUnnormMode a ω n y) : ℝ) : ℂ) := integral_ofReal
  rw [integral_congr_ae hae_y, hof, integral_const_mul,
    harmonicTransfer_unnormMode ha hω n x]
  dsimp [harmonicEigenstate]
  push_cast
  ring

/-- Multi-step transfer-operator propagation `T_{a,ω}^k ψₙ = λₙ^k ψₙ`. -/
theorem harmonicTransferOp_pow_eigenstate {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (k n : ℕ) :
    (harmonicTransferOp ha hω ^ k) (harmonicEigenstateLp ha hω n) =
      ((harmonicEigenval a ω n ^ k : ℝ) : ℂ) • harmonicEigenstateLp ha hω n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
      harmonicTransferOp_eigenstate ha hω n, smul_smul, ← Complex.ofReal_mul, ← pow_succ]

/-- `k`-step spectral gap invariance `-(1 / (k a)) ln(λ₁^k / λ₀^k) = κ(a, ω)`. -/
theorem harmonicMassGap_pow_eq_dispersion {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) {k : ℕ}
    (hk : 0 < k) :
    -(1 / ((k : ℝ) * a)) *
        Real.log (harmonicEigenval a ω 1 ^ k / harmonicEigenval a ω 0 ^ k) =
      latticeDispersion a ω := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [← div_pow, Real.log_pow]
  calc
    -(1 / ((k : ℝ) * a)) *
        ((k : ℝ) * Real.log (harmonicEigenval a ω 1 / harmonicEigenval a ω 0))
        = -(1 / a) * Real.log (harmonicEigenval a ω 1 / harmonicEigenval a ω 0) := by
          field_simp [hkR, ha.ne']
    _ = latticeDispersion a ω := harmonicMassGap_eq_dispersion ha hω

end

end BotgeAnalysisLean
