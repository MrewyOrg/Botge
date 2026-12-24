/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Discrete.DiscreteTorus
public import BotgeAnalysis2Lean.Flat.FlatHodge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rescaled-DFT bridge from `ℤ_N^n` to `𝕋ⁿ` (Theorem 2.4)

Connects the discrete cubical torus Hodge complex `Discrete.torusComplex n N` (Part I,
Theorem 1.3) to the continuum flat torus Hodge complex `flatSegment n k` (Part II, Theorem 2.3):

* `maskEquivFormIdx`: bijection `Discrete.Mask n k ≃ FormIdx n k`.
* `rescaledTorusEig`: rescaled discrete Laplacian eigenvalue
  `λ_N(m) := N² * torusEig N (m mod N) = 4 N² ∑_j sin²(π m_j / N)`.
* `sin_sq_zmod_val`, `sin_sq_approx` (`0 ≤ x² - sin² x ≤ x⁴ / 3`), and `rescaledTorusEig_approx`.
* `inModeBox` (`∀ j, 2 |m_j| < N`) and Jordan lower bound `16 |m|² ≤ λ_N(m)`.
* `discreteGreenLift` and `flatGreenEndo` on `SobolevForm n k s` with uniform `O(N⁻²)`
  operator-norm convergence `‖G_N - G‖_{H^s → H^s} ≤ 1 / N²` for all `N ≥ 2` and `s : ℝ`.
* `discreteHarmonicEquivFlatHarmonic`: exact isometric coincidence of discrete and continuum
  harmonic spaces (with `N^{n/2}` normalization).
* `thm_rescaled_dft_bridge`: capstone bundle for Theorem 2.4.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators ENNReal
open Finset

namespace BotgeAnalysis2Lean.Flat

open BotgeAnalysis2Lean.Discrete

/-! ### Combinatorial cell bijection and rescaled eigenvalues -/

/-- Canonical bijection between discrete cubical masks and continuum exterior-form indices. -/
def maskEquivFormIdx (n k : ℕ) : Discrete.Mask n k ≃ FormIdx n k where
  toFun I := ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
  invFun I := ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Rescaled discrete torus Laplacian eigenvalue `N² * torusEig N (m mod N)`. -/
def rescaledTorusEig (n N : ℕ) (m : Freq n) : ℝ :=
  (N : ℝ) ^ 2 * Discrete.torusEig N (fun j => (m j : ZMod N))

theorem rescaledTorusEig_nonneg (n N : ℕ) (m : Freq n) : 0 ≤ rescaledTorusEig n N m := by
  unfold rescaledTorusEig Discrete.torusEig
  exact mul_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Periodicity identity: `sin²(π (a mod N).val / N) = sin²(π a / N)` for all `a : ℤ`, `N ≥ 1`. -/
theorem sin_sq_zmod_val {N : ℕ} [NeZero N] (a : ℤ) :
    (Real.sin (Real.pi * ((a : ZMod N).val : ℝ) / N)) ^ 2 =
      (Real.sin (Real.pi * (a : ℝ) / N)) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcast : (((a : ZMod N).val : ℤ) : ZMod N) = (a : ZMod N) := by simp
  have hdvd : (N : ℤ) ∣ (((a : ZMod N).val : ℤ) - a) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by
      rw [Int.cast_sub, hcast, sub_self])
  rcases hdvd with ⟨q, hq⟩
  have hreal : ((a : ZMod N).val : ℝ) = (a : ℝ) + (q : ℝ) * (N : ℝ) := by
    have hr : (((a : ZMod N).val : ℤ) : ℝ) - (a : ℝ) = (N : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    simp only [Int.cast_natCast] at hr; linarith
  have hang : Real.pi * ((a : ZMod N).val : ℝ) / N =
      Real.pi * (a : ℝ) / N + (q : ℝ) * Real.pi := by
    rw [hreal]; field_simp [hNpos.ne']
  rw [hang, Real.sin_add_int_mul_pi]
  have hsq : ((-1 : ℝ) ^ q) ^ 2 = 1 := by
    rw [← zpow_natCast ((-1 : ℝ) ^ q) 2, ← zpow_mul, Nat.cast_ofNat, mul_comm q (2 : ℤ), zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  rw [mul_pow, hsq, one_mul]

theorem rescaledTorusEig_eq_sum (n N : ℕ) [NeZero N] (m : Freq n) :
    rescaledTorusEig n N m =
      4 * (N : ℝ) ^ 2 * ∑ j : Fin n, (Real.sin (Real.pi * (m j : ℝ) / N)) ^ 2 := by
  unfold rescaledTorusEig Discrete.torusEig
  have hsum : ∑ j : Fin n, (Real.sin (Real.pi * (((m j : ZMod N).val : ℝ)) / N)) ^ 2 =
      ∑ j : Fin n, (Real.sin (Real.pi * (m j : ℝ) / N)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => sin_sq_zmod_val (m j)
  rw [hsum]; ring

theorem rescaledTorusEig_neg (n N : ℕ) [NeZero N] (m : Freq n) :
    rescaledTorusEig n N (-m) = rescaledTorusEig n N m := by
  rw [rescaledTorusEig_eq_sum, rescaledTorusEig_eq_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_div, Real.sin_neg, neg_sq]

/-! ### Elementary trigonometric bounds and eigenvalue approximation -/

private theorem cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let f : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hderiv : ∀ u : ℝ, HasDerivAt f (u - Real.sin u) u := fun u => by
      have h1 := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-u) u := by
        have hp := ((hasDerivAt_pow 2 u).div_const 2).const_sub 1
        convert hp using 1; ring
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u).deriv]
          exact sub_nonneg.mpr (Real.sin_le (le_of_lt (by simpa using hu))))
    have h0 : f 0 = 0 := by simp [f]
    have hle := hmono (le_refl (0 : ℝ)) ht ht
    simp only [f] at h0 hle; linarith
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  · simpa [Real.cos_neg, neg_sq] using hnonneg (-x) (by linarith)

private theorem sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hderiv : ∀ u : ℝ, HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u := fun u => by
    have h1 := Real.hasDerivAt_sin u
    have h2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6) (1 - u ^ 2 / 2) u := by
      have hp := (hasDerivAt_pow 3 u).div_const 6
      have hs := (hasDerivAt_id u).sub hp
      convert hs using 1
      · funext v; simp [sub_eq_add_neg]
      · norm_num; ring
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
      (fun u _ => by rw [(hderiv u).deriv]; linarith [cos_ge_one_sub_sq_div_two u])
  have h0 : f 0 = 0 := by simp [f]
  have hle := hmono (le_refl (0 : ℝ)) hx hx
  simp only [f] at h0 hle; linarith

/-- Sharp quadratic-quartic sine-squared bound: `0 ≤ x² - sin² x ≤ x⁴ / 3` for all `x : ℝ`. -/
theorem sin_sq_approx (x : ℝ) :
    0 ≤ x ^ 2 - (Real.sin x) ^ 2 ∧ x ^ 2 - (Real.sin x) ^ 2 ≤ x ^ 4 / 3 := by
  have hlo : 0 ≤ x ^ 2 - (Real.sin x) ^ 2 := by
    have h := Real.abs_sin_le_abs (x := x)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at hsq; linarith
  have hhi_nonneg : ∀ t : ℝ, 0 ≤ t → t ^ 2 - (Real.sin t) ^ 2 ≤ t ^ 4 / 3 := by
    intro t ht
    by_cases h2 : t ≤ 2
    · have hs := sin_ge_sub_cube_div_six ht
      have hpos : 0 ≤ t - t ^ 3 / 6 := by
        have ht2 : t ^ 2 ≤ 4 := by nlinarith
        nlinarith
      have hsq := pow_le_pow_left₀ hpos hs 2
      have hpoly : t ^ 2 - t ^ 4 / 3 ≤ (t - t ^ 3 / 6) ^ 2 := by
        nlinarith [sq_nonneg (t ^ 3)]
      linarith
    · push Not at h2
      have : t ^ 2 ≤ t ^ 4 / 3 := by
        have ht2 : 4 ≤ t ^ 2 := by nlinarith
        nlinarith
      linarith [sq_nonneg (Real.sin t)]
  refine ⟨hlo, ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · exact hhi_nonneg x hx
  · have h := hhi_nonneg (-x) (by linarith)
    simpa [Real.sin_neg, neg_sq, show (-x) ^ 4 = x ^ 4 by ring] using h

/-- Uniform eigenvalue approximation on `𝕋ⁿ`:
`0 ≤ (2π)² |m|² - λ_N(m) ≤ (4π⁴ / (3 N²)) |m|⁴` for all `N ≥ 1` and `m : Freq n`. -/
theorem rescaledTorusEig_approx {n N : ℕ} [NeZero N] (m : Freq n) :
    0 ≤ (2 * Real.pi) ^ 2 * freqNormSq m - rescaledTorusEig n N m ∧
    (2 * Real.pi) ^ 2 * freqNormSq m - rescaledTorusEig n N m ≤
      (4 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2)) * (freqNormSq m) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hdiff : (2 * Real.pi) ^ 2 * freqNormSq m - rescaledTorusEig n N m =
      4 * (N : ℝ) ^ 2 * ∑ j : Fin n,
        ((Real.pi * (m j : ℝ) / N) ^ 2 - (Real.sin (Real.pi * (m j : ℝ) / N)) ^ 2) := by
    rw [rescaledTorusEig_eq_sum, freqNormSq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hNpos.ne']; ring
  rw [hdiff]
  constructor
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => (sin_sq_approx _).1)
  · have hsum_le : ∑ j : Fin n,
        ((Real.pi * (m j : ℝ) / N) ^ 2 - (Real.sin (Real.pi * (m j : ℝ) / N)) ^ 2) ≤
        ∑ j : Fin n, (Real.pi * (m j : ℝ) / N) ^ 4 / 3 :=
      Finset.sum_le_sum fun j _ => (sin_sq_approx _).2
    have h4_le_sq : ∑ j : Fin n, ((m j : ℝ) ^ 2) ^ 2 ≤ (∑ j : Fin n, (m j : ℝ) ^ 2) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => sq_nonneg (m j : ℝ))
    calc 4 * (N : ℝ) ^ 2 * ∑ j : Fin n,
          ((Real.pi * (m j : ℝ) / N) ^ 2 - (Real.sin (Real.pi * (m j : ℝ) / N)) ^ 2)
        ≤ 4 * (N : ℝ) ^ 2 * ∑ j : Fin n, (Real.pi * (m j : ℝ) / N) ^ 4 / 3 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (4 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2)) * ∑ j : Fin n, ((m j : ℝ) ^ 2) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hNpos.ne']
      _ ≤ (4 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2)) * (freqNormSq m) ^ 2 :=
          mul_le_mul_of_nonneg_left h4_le_sq (by positivity)

/-! ### Mode box, Jordan lower bound, and `O(N⁻²)` Green's-operator convergence -/

/-- Nyquist mode box `2 |m_j| < N` for every coordinate `j : Fin n`. -/
def inModeBox (n N : ℕ) (m : Freq n) : Prop :=
  ∀ j : Fin n, 2 * |m j| < (N : ℤ)

instance instDecidableInModeBox (n N : ℕ) (m : Freq n) : Decidable (inModeBox n N m) :=
  Fintype.decidableForallFintype

theorem inModeBox_neg {n N : ℕ} {m : Freq n} : inModeBox n N (-m) ↔ inModeBox n N m := by
  simp [inModeBox]

/-- Jordan lower bound on the mode box: `16 |m|² ≤ λ_N(m)` for every `m ∈ inModeBox n N`. -/
theorem jordan_lower_bound {n N : ℕ} [NeZero N] {m : Freq n} (hm : inModeBox n N m) :
    16 * freqNormSq m ≤ rescaledTorusEig n N m := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [rescaledTorusEig_eq_sum, freqNormSq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : 2 * |(m j : ℝ)| < (N : ℝ) := by exact_mod_cast hm j
  have hθ_nn : 0 ≤ Real.pi * |(m j : ℝ)| / N := by positivity
  have hθ_le : Real.pi * |(m j : ℝ)| / N ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsin_lb := Real.mul_le_sin hθ_nn hθ_le
  have hsin_eq : 2 / Real.pi * (Real.pi * |(m j : ℝ)| / N) = 2 * |(m j : ℝ)| / N := by
    field_simp [Real.pi_pos.ne']
  rw [hsin_eq] at hsin_lb
  have hsq_eq : (Real.sin (Real.pi * |(m j : ℝ)| / N)) ^ 2 =
      (Real.sin (Real.pi * (m j : ℝ) / N)) ^ 2 := by
    rcases le_or_gt 0 (m j : ℝ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, neg_div, Real.sin_neg, neg_sq]
  have hsq := pow_le_pow_left₀ (by positivity) hsin_lb 2
  rw [hsq_eq] at hsq
  calc 16 * (m j : ℝ) ^ 2
      = 4 * (N : ℝ) ^ 2 * (2 * |(m j : ℝ)| / N) ^ 2 := by
        rw [div_pow, mul_pow, sq_abs]; field_simp [hNpos.ne']; ring
    _ ≤ 4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * (m j : ℝ) / N)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Scalar discrete Green multiplier on `H^s(𝕋ⁿ)`: `1 / λ_N(m)` on `inModeBox \ {0}`, else `0`. -/
def discreteGreenScalar (n N : ℕ) (s : ℝ) : SobolevScalar n s →L[ℝ] SobolevScalar n s :=
  let mult : Freq n → ℝ := fun m =>
    if inModeBox n N m ∧ m ≠ 0 then 1 / rescaledTorusEig n N m else 0
  let B : ℝ := if hN : 0 < N then 1 / 16 else 0
  have hB : 0 ≤ B := by dsimp only [B]; split_ifs <;> positivity
  have hbound : ∀ m : Freq n, |mult m| ≤ B := fun m => by
    by_cases hN : 0 < N
    · have : NeZero N := ⟨hN.ne'⟩
      dsimp only [mult, B]; rw [dite_eq_left hN]
      by_cases hm : inModeBox n N m ∧ m ≠ 0
      · rw [ite_eq_left hm]
        have hfge : 1 ≤ freqNormSq m := by
          have hex : ∃ j : Fin n, m j ≠ 0 := by
            by_contra hall; push Not at hall; exact hm.2 (funext hall)
          rcases hex with ⟨j, hj⟩
          have hj1 : (1 : ℝ) ≤ |(m j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
          have hsq : (1 : ℝ) ≤ (m j : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith
          exact hsq.trans (Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        have hlam : 16 ≤ rescaledTorusEig n N m := by
          linarith [jordan_lower_bound hm.1]
        rw [abs_of_pos (div_pos one_pos (by linarith))]
        exact one_div_le_one_div_of_le (by norm_num) hlam
      · rw [ite_eq_right hm, abs_zero]; norm_num
    · dsimp only [mult, B]; rw [dite_eq_right hN]
      have : ¬(inModeBox n N m ∧ m ≠ 0) := fun hm => by
        have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
        subst hN0
        have hex : ∃ j : Fin n, m j ≠ 0 := by
          by_contra hall; push Not at hall; exact hm.2 (funext hall)
        rcases hex with ⟨j, _⟩
        have := hm.1 j; simp at this; linarith [abs_nonneg (m j)]
      rw [ite_eq_right this, abs_zero]
  have hmem : ∀ u : SobolevScalar n s,
      Memℓp (fun m => (sobolevWeight s m : ℂ) * ((mult m : ℂ) * u.coeff m)) 2 := fun u => by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      ((SobolevScalar.summable_weighted_norm_sq u).mul_left (B ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos s m).le, Real.norm_eq_abs, mul_pow]
    have hm := pow_le_pow_left₀ (abs_nonneg _) (hbound m) 2
    calc sobolevWeight s m ^ 2 * (|mult m| ^ 2 * ‖u.coeff m‖ ^ 2)
        = |mult m| ^ 2 * (sobolevWeight s m ^ 2 * ‖u.coeff m‖ ^ 2) := by ring
      _ ≤ B ^ 2 * (sobolevWeight s m ^ 2 * ‖u.coeff m‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
  have hmult_neg : ∀ m : Freq n, mult (-m) = mult m := fun m => by
    by_cases hN : 0 < N
    · have : NeZero N := ⟨hN.ne'⟩
      dsimp only [mult]; simp [inModeBox_neg, rescaledTorusEig_neg]
    · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
      subst hN0
      have h0 : ∀ r : Freq n, ¬(inModeBox n 0 r ∧ r ≠ 0) := fun r hr => by
        have hex : ∃ j : Fin n, r j ≠ 0 := by
          by_contra hall; push Not at hall; exact hr.2 (funext hall)
        rcases hex with ⟨j, _⟩
        have := hr.1 j; simp at this; linarith [abs_nonneg (r j)]
      simp [mult, h0]
  let f : SobolevScalar n s →ₗ[ℝ] SobolevScalar n s :=
    { toFun := fun u =>
        { coeff := fun m => (mult m : ℂ) * u.coeff m
          herm := fun m => by
            simp only [map_mul, Complex.conj_ofReal, hmult_neg m]
            congr 1; exact u.herm m
          memℓp := hmem u }
      map_add' := fun u v => by ext m; simp [mul_add]
      map_smul' := fun r u => by ext m; simp [mul_left_comm] }
  LinearMap.mkContinuous f B (fun u => by
    have hsq : ‖f u‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
      rw [SobolevScalar.norm_sq_eq_tsum, mul_pow, SobolevScalar.norm_sq_eq_tsum,
        ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun m => ?_)
        (SobolevScalar.summable_weighted_norm_sq (f u))
        ((SobolevScalar.summable_weighted_norm_sq u).mul_left (B ^ 2))
      change sobolevWeight s m ^ 2 * ‖(mult m : ℂ) * u.coeff m‖ ^ 2 ≤ _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hm := pow_le_pow_left₀ (abs_nonneg _) (hbound m) 2
      calc sobolevWeight s m ^ 2 * (|mult m| ^ 2 * ‖u.coeff m‖ ^ 2)
          = |mult m| ^ 2 * (sobolevWeight s m ^ 2 * ‖u.coeff m‖ ^ 2) := by ring
        _ ≤ B ^ 2 * (sobolevWeight s m ^ 2 * ‖u.coeff m‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hm (by positivity)
    exact le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg u)))

@[simp]
theorem discreteGreenScalar_coeff (n N : ℕ) (s : ℝ) (u : SobolevScalar n s) (m : Freq n) :
    (discreteGreenScalar n N s u).coeff m =
      ((if inModeBox n N m ∧ m ≠ 0 then 1 / rescaledTorusEig n N m else 0 : ℝ) : ℂ) *
        u.coeff m := rfl

/-- Lifted discrete Green's operator `G_N : H^s(𝕋ⁿ; Λ^k) →L[ℝ] H^s(𝕋ⁿ; Λ^k)`. -/
def discreteGreenLift (n k N : ℕ) (s : ℝ) : SobolevForm n k s →L[ℝ] SobolevForm n k s :=
  sobolevFormMap (discreteGreenScalar n N s)

/-- Continuum flat Green's operator viewed as an endomorphism `H^s(𝕋ⁿ; Λ^k) →L[ℝ] H^s(𝕋ⁿ; Λ^k)`. -/
def flatGreenEndo (n k : ℕ) (s : ℝ) : SobolevForm n k s →L[ℝ] SobolevForm n k s :=
  (flatFormEmbed n k (by linarith : s ≤ s + 2)).comp (flatGreenForm n k s)

/-- **Uniform `O(N⁻²)` Green's-operator convergence** across every Sobolev order `s : ℝ`
and every `N ≥ 2`: `‖G_N - G‖_{H^s → H^s} ≤ 1 / N²`. -/
theorem opNorm_discreteGreenLift_sub_flatGreenEndo_le {n k N : ℕ} (hN : 2 ≤ N) (s : ℝ) :
    ‖discreteGreenLift n k N s - flatGreenEndo n k s‖ ≤ 1 / (N : ℝ) ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNpos_ne : 0 < N := by omega
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hmode : ∀ m : Freq n,
      |(if inModeBox n N m ∧ m ≠ 0 then 1 / rescaledTorusEig n N m else 0) -
        (if m = 0 then 0 else 1 / ((2 * Real.pi) ^ 2 * freqNormSq m))| ≤ 1 / (N : ℝ) ^ 2 := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hfpos : 0 < freqNormSq m := by
        have hex : ∃ j : Fin n, m j ≠ 0 := by
          by_contra hall; push Not at hall; exact hm0 (funext hall)
        rcases hex with ⟨j, hj⟩
        exact lt_of_lt_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj))
          (Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      have hlam_pos : 0 < (2 * Real.pi) ^ 2 * freqNormSq m := by positivity
      by_cases hbox : inModeBox n N m
      · rw [ite_eq_left ⟨hbox, hm0⟩, ite_eq_right hm0]
        have hjl : 16 * freqNormSq m ≤ rescaledTorusEig n N m := jordan_lower_bound hbox
        have hlamN_pos : 0 < rescaledTorusEig n N m := by linarith
        have ⟨hdiff_nn, hdiff_le⟩ := rescaledTorusEig_approx (N := N) m
        rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hlamN_pos (by linarith)))]
        have hsub : 1 / rescaledTorusEig n N m - 1 / ((2 * Real.pi) ^ 2 * freqNormSq m) =
            ((2 * Real.pi) ^ 2 * freqNormSq m - rescaledTorusEig n N m) /
              (rescaledTorusEig n N m * ((2 * Real.pi) ^ 2 * freqNormSq m)) := by
          field_simp [hlamN_pos.ne', hlam_pos.ne']
        rw [hsub]
        have hden : 16 * freqNormSq m * ((2 * Real.pi) ^ 2 * freqNormSq m) ≤
            rescaledTorusEig n N m * ((2 * Real.pi) ^ 2 * freqNormSq m) :=
          mul_le_mul_of_nonneg_right hjl hlam_pos.le
        calc ((2 * Real.pi) ^ 2 * freqNormSq m - rescaledTorusEig n N m) /
              (rescaledTorusEig n N m * ((2 * Real.pi) ^ 2 * freqNormSq m))
            ≤ ((4 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2)) * (freqNormSq m) ^ 2) /
              (16 * freqNormSq m * ((2 * Real.pi) ^ 2 * freqNormSq m)) :=
              div_le_div₀ (by positivity) hdiff_le (by positivity) hden
          _ = Real.pi ^ 2 / (48 * (N : ℝ) ^ 2) := by
              field_simp [hNpos.ne', hfpos.ne', Real.pi_pos.ne']; ring
          _ ≤ 1 / (N : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hpi2 : Real.pi ^ 2 ≤ 48 := by nlinarith
              nlinarith [sq_nonneg (N : ℝ)]
      · rw [ite_eq_right (fun hc => hbox hc.1), ite_eq_right hm0, zero_sub, abs_neg,
          abs_of_pos (div_pos one_pos hlam_pos)]
        have hex : ∃ j : Fin n, (N : ℤ) ≤ 2 * |m j| := by
          unfold inModeBox at hbox; push Not at hbox; exact hbox
        rcases hex with ⟨j, hj⟩
        have hjr : (N : ℝ) ≤ 2 * |(m j : ℝ)| := by exact_mod_cast hj
        have hsq : (N : ℝ) ^ 2 ≤ 4 * (m j : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ hNpos.le hjr 2
          rw [mul_pow, sq_abs] at this; linarith
        have hfge : (N : ℝ) ^ 2 ≤ 4 * freqNormSq m :=
          hsq.trans (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) (by norm_num))
        have hlam_ge : (N : ℝ) ^ 2 ≤ (2 * Real.pi) ^ 2 * freqNormSq m := by
          have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
          nlinarith [hfpos]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hNpos) hlam_ge
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ω => ?_
  have hsq : ‖(discreteGreenLift n k N s - flatGreenEndo n k s) ω‖ ^ 2 ≤
      ((1 / (N : ℝ) ^ 2) * ‖ω‖) ^ 2 := by
    rw [sobolevForm_norm_sq_eq_sum, mul_pow, sobolevForm_norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun m => ?_)
      (SobolevScalar.summable_weighted_norm_sq _)
      ((SobolevScalar.summable_weighted_norm_sq _).mul_left ((1 / (N : ℝ) ^ 2) ^ 2))
    have hc : (((discreteGreenLift n k N s - flatGreenEndo n k s) ω).ofLp I).coeff m =
        (((if inModeBox n N m ∧ m ≠ 0 then 1 / rescaledTorusEig n N m else 0) -
          (if m = 0 then 0 else 1 / ((2 * Real.pi) ^ 2 * freqNormSq m)) : ℝ) : ℂ) *
          (ω.ofLp I).coeff m := by
      change (discreteGreenScalar n N s (ω.ofLp I)).coeff m -
          (sobolevEmbed (by linarith : s ≤ s + 2) (scalarGreenFlat n s (ω.ofLp I))).coeff m = _
      rw [sobolevEmbed_coeff, scalarGreenFlat_coeff, discreteGreenScalar_coeff]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp [hm0, sub_mul]
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hm := pow_le_pow_left₀ (abs_nonneg _) (hmode m) 2
    calc sobolevWeight s m ^ 2 *
          (|(if inModeBox n N m ∧ m ≠ 0 then 1 / rescaledTorusEig n N m else 0) -
            (if m = 0 then 0 else 1 / ((2 * Real.pi) ^ 2 * freqNormSq m))| ^ 2 *
            ‖(ω.ofLp I).coeff m‖ ^ 2)
        = |(if inModeBox n N m ∧ m ≠ 0 then 1 / rescaledTorusEig n N m else 0) -
            (if m = 0 then 0 else 1 / ((2 * Real.pi) ^ 2 * freqNormSq m))| ^ 2 *
            (sobolevWeight s m ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2) := by ring
      _ ≤ (1 / (N : ℝ) ^ 2) ^ 2 * (sobolevWeight s m ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (norm_nonneg ω))

/-! ### Exact isometric coincidence of harmonic spaces -/

/-- Exact isometric equivalence between harmonic `k`-cochains on `ℤ_N^n` (with `N^{n/2}`
normalization) and continuum harmonic `k`-forms on `𝕋ⁿ`. -/
def discreteHarmonicEquivFlatHarmonic (n N : ℕ) [NeZero N] (k : Fin (n + 1)) :
    ((Discrete.torusComplex n N).segment k).harmonic ≃ₗᵢ[ℝ] (flatSegment n k).harmonic :=
  have hNpos : (0 : ℝ) < (N : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) n
  have hscale_pos : 0 < Real.sqrt ((N : ℝ) ^ n) := Real.sqrt_pos.mpr hNpos
  let eDisc := Discrete.torusHarmonicEquivMask n N k
  let eFlat := flatHarmonicEquivExtForm n k
  let toExt : ((Discrete.torusComplex n N).segment k).harmonic →ₗ[ℝ] ExtForm n k.1 :=
    { toFun := fun ω => (extBasis n k.1).repr.symm (WithLp.toLp 2 fun I =>
        Real.sqrt ((N : ℝ) ^ n) * eDisc ω ((maskEquivFormIdx n k.1).symm I))
      map_add' := fun ω η => by
        rw [← map_add]; congr 1; apply WithLp.ofLp_injective 2; funext I
        simp [map_add, mul_add]
      map_smul' := fun r ω => by
        rw [← map_smul]; congr 1; apply WithLp.ofLp_injective 2; funext I
        simp [map_smul, mul_left_comm] }
  let invExt : ExtForm n k.1 →ₗ[ℝ] ((Discrete.torusComplex n N).segment k).harmonic :=
    { toFun := fun α => eDisc.symm fun I =>
        (Real.sqrt ((N : ℝ) ^ n))⁻¹ * (extBasis n k.1).repr α (maskEquivFormIdx n k.1 I)
      map_add' := fun α β => by
        rw [← map_add]; congr 1; funext I; simp [map_add, mul_add]
      map_smul' := fun r α => by
        rw [← map_smul]; congr 1; funext I; simp [map_smul, mul_left_comm] }
  let eExt : ((Discrete.torusComplex n N).segment k).harmonic ≃ₗᵢ[ℝ] ExtForm n k.1 :=
    { toFun := toExt
      invFun := invExt
      map_add' := toExt.map_add
      map_smul' := toExt.map_smul
      left_inv := fun ω => by
        apply eDisc.injective; funext I
        simp [toExt, invExt, hscale_pos.ne']
      right_inv := fun α => by
        apply (extBasis n k.1).repr.injective; ext I
        simp [toExt, invExt, hscale_pos.ne']
      norm_map' := fun ω => by
        have hconst : ∀ (x : Discrete.TorusGrid n N) (I : Discrete.Mask n k.1),
            ω.1.ofLp (x, I) = eDisc ω I := fun x I => by
          have h := congrArg (fun η => η.1.ofLp (x, I)) (eDisc.symm_apply_apply ω)
          exact h.symm
        have hsq : ‖toExt ω‖ ^ 2 = ‖ω.1‖ ^ 2 := by
          change ‖(extBasis n k.1).repr.symm (WithLp.toLp 2 fun I =>
            Real.sqrt ((N : ℝ) ^ n) * eDisc ω ((maskEquivFormIdx n k.1).symm I))‖ ^ 2 = ‖ω.1‖ ^ 2
          have hωsq : ‖ω.1‖ ^ 2 =
              ∑ p : Discrete.TorusGrid n N × Discrete.Mask n k.1, ‖ω.1.ofLp p‖ ^ 2 :=
            EuclideanSpace.norm_sq_eq (ω.1 : Discrete.TorusCochain n N k.1)
          rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, hωsq]
          rw [Fintype.sum_prod_type]
          simp_rw [hconst, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hNpos.le]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
          simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Nat.cast_pow]
          rw [Finset.mul_sum]
          exact Fintype.sum_equiv (maskEquivFormIdx n k.1).symm _ _ fun I => rfl
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _)) }
  eExt.trans eFlat.symm

/-- **Theorem 2.4 (Rescaled-DFT Bridge from `ℤ_N^n` to `𝕋ⁿ`)**: for all `n`, `k`, and `N ≥ 2`,
the rescaled discrete eigenvalues approximate `(2π)² |m|²` to order `O(N⁻²)` with Jordan lower
bound on `inModeBox`, the lifted discrete Green's operator converges to the continuum Green's
operator in `H^s → H^s` operator norm at exact rate `≤ 1 / N²`, and discrete and continuum
harmonic spaces coincide isometrically. -/
theorem thm_rescaled_dft_bridge (n : ℕ) (k : Fin (n + 1)) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩
    (∀ m : Freq n,
      0 ≤ (2 * Real.pi) ^ 2 * freqNormSq m - rescaledTorusEig n N m ∧
      (2 * Real.pi) ^ 2 * freqNormSq m - rescaledTorusEig n N m ≤
        (4 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2)) * (freqNormSq m) ^ 2) ∧
    (∀ m : Freq n, inModeBox n N m → 16 * freqNormSq m ≤ rescaledTorusEig n N m) ∧
    (∀ s : ℝ, ‖discreteGreenLift n k.1 N s - flatGreenEndo n k.1 s‖ ≤ 1 / (N : ℝ) ^ 2) ∧
    Nonempty (((Discrete.torusComplex n N).segment k).harmonic ≃ₗᵢ[ℝ]
      (flatSegment n k).harmonic) := by
  have : NeZero N := ⟨by omega⟩
  exact ⟨fun m => rescaledTorusEig_approx m,
    fun _ hm => jordan_lower_bound hm,
    fun s => opNorm_discreteGreenLift_sub_flatGreenEndo_le hN s,
    ⟨discreteHarmonicEquivFlatHarmonic n N k⟩⟩

end BotgeAnalysis2Lean.Flat
