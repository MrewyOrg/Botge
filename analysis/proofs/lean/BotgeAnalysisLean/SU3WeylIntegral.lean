/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.ModifiedBessel
public import BotgeAnalysisLean.SU3Characters
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# SU(3) Weyl Integration and Character Orthonormality

Defines `su3WeylIntegral`, proves `integral_weylWeight` over `[-π, π]²`, proves the exact
Plancherel orthonormality relation `⟨χ_{p,q}, χ_{p',q'}⟩ = δ_{p,p'} δ_{q,q'}`, and packages
the complete `thm_su3_weyl_characters` (`thm:su3-weyl-characters`) theorem.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-- Two-dimensional Fourier orthogonality for `weylWeight k₁ k₂ k₃` on `[-π, π]²`. -/
theorem integral_weylWeight (k₁ k₂ k₃ : ℤ) :
    ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, weylWeight k₁ k₂ k₃ θ₁ θ₂ =
      if k₁ = k₃ ∧ k₂ = k₃ then ((2 * Real.pi) ^ 2 : ℝ) else 0 := by
  have hinner : ∀ θ₁ : ℝ,
      ∫ θ₂ in (-Real.pi)..Real.pi, weylWeight k₁ k₂ k₃ θ₁ θ₂ =
        Complex.exp (Complex.I * (((k₁ - k₃ : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ)) *
          (if k₂ - k₃ = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro θ₁
    have hsplit : (fun θ₂ : ℝ => weylWeight k₁ k₂ k₃ θ₁ θ₂) =
        fun θ₂ : ℝ =>
          Complex.exp (Complex.I * (((k₁ - k₃ : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ)) *
            Complex.exp (Complex.I * ((k₂ - k₃ : ℤ) : ℂ) * (θ₂ : ℂ)) := by
      ext θ₂
      unfold weylWeight
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit, intervalIntegral.integral_const_mul, integral_exp_I_int_mul (k₂ - k₃)]
  simp_rw [hinner]
  by_cases h2 : k₂ = k₃
  · simp only [h2, ↓reduceIte, and_true, sub_self]
    rw [intervalIntegral.integral_mul_const]
    have heq : (fun θ₁ : ℝ =>
        Complex.exp (Complex.I * (((k₁ - k₃ : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ))) =
        fun θ₁ : ℝ => Complex.exp (Complex.I * ((k₁ - k₃ : ℤ) : ℂ) * (θ₁ : ℂ)) := by
      ext θ₁; simp
    rw [heq, integral_exp_I_int_mul (k₁ - k₃)]
    by_cases h1 : k₁ = k₃
    · simp only [h1, ↓reduceIte, sub_self]
      push_cast
      ring
    · have h1nz : k₁ - k₃ ≠ 0 := sub_ne_zero.mpr h1
      simp [h1, h1nz]
  · have h2nz : k₂ - k₃ ≠ 0 := sub_ne_zero.mpr h2
    simp [h2, h2nz]

/-- Explicit `S₃` permutation action on shifted weight triples. -/
def s3Perm : Fin 6 → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, (a, b, c) => (a, b, c)
  | 1, (a, b, c) => (a, c, b)
  | 2, (a, b, c) => (b, a, c)
  | 3, (a, b, c) => (b, c, a)
  | 4, (a, b, c) => (c, a, b)
  | 5, (a, b, c) => (c, b, a)

/-- Parity sign `±1` of each `S₃` permutation `i : Fin 6`. -/
def s3Sign : Fin 6 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => -1

theorem altPoly_eq_sum_s3 (l : ℤ × ℤ × ℤ) (θ₁ θ₂ : ℝ) :
    altPoly l.1 l.2.1 l.2.2 θ₁ θ₂ =
      ∑ i : Fin 6, (s3Sign i : ℂ) *
        weylWeight (s3Perm i l).1 (s3Perm i l).2.1 (s3Perm i l).2.2 θ₁ θ₂ := by
  rw [Fin.sum_univ_six]
  unfold altPoly s3Sign s3Perm
  simp
  ring

private theorem min3_add_const (a b c d : ℤ) :
    min (a + d) (min (b + d) (c + d)) = min a (min b c) + d := by omega

private theorem max3_add_const (a b c d : ℤ) :
    max (a + d) (max (b + d) (c + d)) = max a (max b c) + d := by omega

private theorem s3Perm_min_max_sum (i : Fin 6) (t : ℤ × ℤ × ℤ) (h1 : t.2.1 > t.2.2)
    (h2 : t.1 > t.2.1) :
    min (s3Perm i t).1 (min (s3Perm i t).2.1 (s3Perm i t).2.2) = t.2.2 ∧
      max (s3Perm i t).1 (max (s3Perm i t).2.1 (s3Perm i t).2.2) = t.1 ∧
      (s3Perm i t).1 + (s3Perm i t).2.1 + (s3Perm i t).2.2 = t.1 + t.2.1 + t.2.2 := by
  rcases t with ⟨a, b, c⟩
  dsimp only at h1 h2
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [s3Perm] <;> omega

private theorem s3Perm_irrepShift_eq_iff (p q p' q' : ℕ) (i j : Fin 6) :
    ((s3Perm j (irrepShift p' q')).1 - (s3Perm i (irrepShift p q)).1 =
        (s3Perm j (irrepShift p' q')).2.2 - (s3Perm i (irrepShift p q)).2.2 ∧
      (s3Perm j (irrepShift p' q')).2.1 - (s3Perm i (irrepShift p q)).2.1 =
        (s3Perm j (irrepShift p' q')).2.2 - (s3Perm i (irrepShift p q)).2.2) ↔
      (p = p' ∧ q = q' ∧ i = j) := by
  constructor
  · rintro ⟨h1, h2⟩
    set c : ℤ := (s3Perm j (irrepShift p' q')).2.2 - (s3Perm i (irrepShift p q)).2.2
    have hcomp1 : (s3Perm j (irrepShift p' q')).1 = (s3Perm i (irrepShift p q)).1 + c := by omega
    have hcomp2 : (s3Perm j (irrepShift p' q')).2.1 =
        (s3Perm i (irrepShift p q)).2.1 + c := by omega
    have hcomp3 : (s3Perm j (irrepShift p' q')).2.2 =
        (s3Perm i (irrepShift p q)).2.2 + c := by omega
    have hgt1 : (irrepShift p q).2.1 > (irrepShift p q).2.2 := by dsimp [irrepShift]; omega
    have hgt2 : (irrepShift p q).1 > (irrepShift p q).2.1 := by dsimp [irrepShift]; omega
    have hgt1' : (irrepShift p' q').2.1 > (irrepShift p' q').2.2 := by dsimp [irrepShift]; omega
    have hgt2' : (irrepShift p' q').1 > (irrepShift p' q').2.1 := by dsimp [irrepShift]; omega
    rcases s3Perm_min_max_sum i (irrepShift p q) hgt1 hgt2 with ⟨hmin_u, hmax_u, hsum_u⟩
    rcases s3Perm_min_max_sum j (irrepShift p' q') hgt1' hgt2' with ⟨hmin_v, hmax_v, hsum_v⟩
    have hc : c = 0 := by
      have hmin_eq : min (s3Perm j (irrepShift p' q')).1
          (min (s3Perm j (irrepShift p' q')).2.1 (s3Perm j (irrepShift p' q')).2.2) =
          min (s3Perm i (irrepShift p q)).1
            (min (s3Perm i (irrepShift p q)).2.1 (s3Perm i (irrepShift p q)).2.2) + c := by
        rw [hcomp1, hcomp2, hcomp3, min3_add_const]
      rw [hmin_v, hmin_u] at hmin_eq
      dsimp only [irrepShift] at hmin_eq
      omega
    have hpq : p = p' ∧ q = q' := by
      have hmax_eq : (irrepShift p' q').1 = (irrepShift p q).1 := by
        have h : max (s3Perm j (irrepShift p' q')).1
            (max (s3Perm j (irrepShift p' q')).2.1 (s3Perm j (irrepShift p' q')).2.2) =
            max (s3Perm i (irrepShift p q)).1
              (max (s3Perm i (irrepShift p q)).2.1 (s3Perm i (irrepShift p q)).2.2) := by
          rw [hcomp1, hcomp2, hcomp3, hc, max3_add_const, add_zero]
        rw [hmax_v, hmax_u] at h
        exact h
      have hsum_eq : (irrepShift p' q').1 + (irrepShift p' q').2.1 + (irrepShift p' q').2.2 =
          (irrepShift p q).1 + (irrepShift p q).2.1 + (irrepShift p q).2.2 := by
        have h : (s3Perm j (irrepShift p' q')).1 + (s3Perm j (irrepShift p' q')).2.1 +
            (s3Perm j (irrepShift p' q')).2.2 =
            (s3Perm i (irrepShift p q)).1 + (s3Perm i (irrepShift p q)).2.1 +
              (s3Perm i (irrepShift p q)).2.2 := by
          rw [hcomp1, hcomp2, hcomp3, hc]; ring
        rw [hsum_v, hsum_u] at h
        exact h
      dsimp only [irrepShift] at hmax_eq hsum_eq
      omega
    rcases hpq with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    rw [hc, add_zero] at hcomp1 hcomp2 hcomp3
    have hij : s3Perm j (irrepShift p q) = s3Perm i (irrepShift p q) := by
      ext <;> simp [hcomp1, hcomp2, hcomp3]
    fin_cases i <;> fin_cases j <;> simp only [s3Perm, irrepShift, Prod.mk.injEq] at hij <;>
      first | rfl | omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨(sub_self _).trans (sub_self _).symm, (sub_self _).trans (sub_self _).symm⟩

/-- Normalized `SU(3)` Weyl measure integral
`(1 / (6 (2π)²)) ∫_{-π}^{π} ∫_{-π}^{π} |Δ(θ₁, θ₂)|² f(θ₁, θ₂) dθ₂ dθ₁`. -/
noncomputable def su3WeylIntegral (f : ℝ → ℝ → ℂ) : ℂ :=
  ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
    ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      (su3VandermondeSq θ₁ θ₂ : ℂ) * f θ₁ θ₂

theorem su3VandermondeSq_eq_altPoly (θ₁ θ₂ : ℝ) :
    (su3VandermondeSq θ₁ θ₂ : ℂ) = star (altPoly 2 1 0 θ₁ θ₂) * altPoly 2 1 0 θ₁ θ₂ := by
  have hD : altPoly 2 1 0 θ₁ θ₂ =
      -((Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)) *
        (Complex.exp (Complex.I * θ₂) - Complex.exp (-Complex.I * (θ₁ + θ₂))) *
        (Complex.exp (-Complex.I * (θ₁ + θ₂)) - Complex.exp (Complex.I * θ₁))) := by
    change altPoly (2 : ℕ) (1 : ℕ) (0 : ℕ) θ₁ θ₂ = _
    rw [altPoly_eq_nat_ring]
    unfold altPolyRing
    ring
  rw [hD, star_neg, neg_mul_neg, su3VandermondeSq_eq_normSq, Complex.star_def,
    mul_comm (starRingEnd ℂ _), Complex.mul_conj]

theorem su3Weyl_orthonormal (p q p' q' : ℕ) :
    su3WeylIntegral (fun θ₁ θ₂ => star (su3Char p q θ₁ θ₂) * su3Char p' q' θ₁ θ₂) =
      if p = p' ∧ q = q' then 1 else 0 := by
  let term : Fin 6 → Fin 6 → ℝ → ℝ → ℂ := fun i j θ₁ θ₂ =>
    ((s3Sign i * s3Sign j : ℤ) : ℂ) *
      weylWeight
        ((s3Perm j (irrepShift p' q')).1 - (s3Perm i (irrepShift p q)).1)
        ((s3Perm j (irrepShift p' q')).2.1 - (s3Perm i (irrepShift p q)).2.1)
        ((s3Perm j (irrepShift p' q')).2.2 - (s3Perm i (irrepShift p q)).2.2) θ₁ θ₂
  have hintegrand : ∀ θ₁ θ₂ : ℝ,
      (su3VandermondeSq θ₁ θ₂ : ℂ) * (star (su3Char p q θ₁ θ₂) * su3Char p' q' θ₁ θ₂) =
        ∑ i : Fin 6, ∑ j : Fin 6, term i j θ₁ θ₂ := by
    intro θ₁ θ₂
    have hmul :
        (su3VandermondeSq θ₁ θ₂ : ℂ) * (star (su3Char p q θ₁ θ₂) * su3Char p' q' θ₁ θ₂) =
          star (su3Char p q θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂) *
            (su3Char p' q' θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂) := by
      rw [su3VandermondeSq_eq_altPoly, star_mul]
      ring
    rw [hmul, su3Char_mul_altPoly, su3Char_mul_altPoly, altPoly_eq_sum_s3, altPoly_eq_sum_s3]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsgn : star (s3Sign i : ℂ) = (s3Sign i : ℂ) := by simp
    rw [star_mul, hsgn, weylWeight_star]
    have hadd := weylWeight_add
      (-(s3Perm i (irrepShift p q)).1) (-(s3Perm i (irrepShift p q)).2.1)
      (-(s3Perm i (irrepShift p q)).2.2)
      (s3Perm j (irrepShift p' q')).1 (s3Perm j (irrepShift p' q')).2.1
      (s3Perm j (irrepShift p' q')).2.2 θ₁ θ₂
    dsimp [term]
    simp only [sub_eq_add_neg]
    calc
      weylWeight (-(s3Perm i (irrepShift p q)).1) (-(s3Perm i (irrepShift p q)).2.1)
            (-(s3Perm i (irrepShift p q)).2.2) θ₁ θ₂ *
          (s3Sign i : ℂ) *
          ((s3Sign j : ℂ) *
            weylWeight (s3Perm j (irrepShift p' q')).1 (s3Perm j (irrepShift p' q')).2.1
              (s3Perm j (irrepShift p' q')).2.2 θ₁ θ₂)
          = ((s3Sign i : ℂ) * (s3Sign j : ℂ)) *
              (weylWeight (-(s3Perm i (irrepShift p q)).1) (-(s3Perm i (irrepShift p q)).2.1)
                  (-(s3Perm i (irrepShift p q)).2.2) θ₁ θ₂ *
                weylWeight (s3Perm j (irrepShift p' q')).1 (s3Perm j (irrepShift p' q')).2.1
                  (s3Perm j (irrepShift p' q')).2.2 θ₁ θ₂) := by ring
      _ = ((s3Sign i * s3Sign j : ℤ) : ℂ) *
            weylWeight
              ((s3Perm j (irrepShift p' q')).1 + -(s3Perm i (irrepShift p q)).1)
              ((s3Perm j (irrepShift p' q')).2.1 + -(s3Perm i (irrepShift p q)).2.1)
              ((s3Perm j (irrepShift p' q')).2.2 + -(s3Perm i (irrepShift p q)).2.2) θ₁ θ₂ := by
            rw [hadd, Int.cast_mul]; congr 1; congr 1 <;> omega
  have hinner_int : ∀ θ₁ : ℝ,
      (∫ θ₂ in (-Real.pi)..Real.pi, ∑ i : Fin 6, ∑ j : Fin 6, term i j θ₁ θ₂) =
        ∑ i : Fin 6, ∑ j : Fin 6, ∫ θ₂ in (-Real.pi)..Real.pi, term i j θ₁ θ₂ := by
    intro θ₁
    have hcont_j : ∀ i j : Fin 6, Continuous (fun θ₂ : ℝ => term i j θ₁ θ₂) := fun i j =>
      continuous_const.mul ((continuous_weylWeight _ _ _).comp
        (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_finsetSum fun i _ =>
        (continuous_finsetSum _ fun j _ => hcont_j i j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact intervalIntegral.integral_finsetSum fun j _ => (hcont_j i j).intervalIntegrable _ _
  have hcont_ij : ∀ i j : Fin 6,
      Continuous (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi, term i j θ₁ θ₂) := by
    intro i j
    have heq : (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi, term i j θ₁ θ₂) =
        fun θ₁ : ℝ =>
          ((s3Sign i * s3Sign j : ℤ) : ℂ) *
            Complex.exp (Complex.I * (((s3Perm j (irrepShift p' q')).1 -
              (s3Perm i (irrepShift p q)).1 -
              ((s3Perm j (irrepShift p' q')).2.2 - (s3Perm i (irrepShift p q)).2.2) : ℤ) : ℂ) *
              (θ₁ : ℂ)) *
            ∫ θ₂ in (-Real.pi)..Real.pi,
              Complex.exp (Complex.I * (((s3Perm j (irrepShift p' q')).2.1 -
                (s3Perm i (irrepShift p q)).2.1 -
                ((s3Perm j (irrepShift p' q')).2.2 - (s3Perm i (irrepShift p q)).2.2) : ℤ) : ℂ) *
                (θ₂ : ℂ)) := by
      ext θ₁
      dsimp [term]
      rw [intervalIntegral.integral_const_mul]
      have hsplit :
          (fun θ₂ : ℝ =>
            weylWeight
              ((s3Perm j (irrepShift p' q')).1 - (s3Perm i (irrepShift p q)).1)
              ((s3Perm j (irrepShift p' q')).2.1 - (s3Perm i (irrepShift p q)).2.1)
              ((s3Perm j (irrepShift p' q')).2.2 - (s3Perm i (irrepShift p q)).2.2) θ₁ θ₂) =
            fun θ₂ : ℝ =>
              Complex.exp (Complex.I * (((s3Perm j (irrepShift p' q')).1 -
                (s3Perm i (irrepShift p q)).1 -
                ((s3Perm j (irrepShift p' q')).2.2 -
                  (s3Perm i (irrepShift p q)).2.2) : ℤ) : ℂ) * (θ₁ : ℂ)) *
                Complex.exp (Complex.I * (((s3Perm j (irrepShift p' q')).2.1 -
                  (s3Perm i (irrepShift p q)).2.1 -
                  ((s3Perm j (irrepShift p' q')).2.2 -
                    (s3Perm i (irrepShift p q)).2.2) : ℤ) : ℂ) * (θ₂ : ℂ)) := by
        ext θ₂
        unfold weylWeight
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsplit, intervalIntegral.integral_const_mul]
      ring
    rw [heq]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const
  have houter_int :
      (∫ θ₁ in (-Real.pi)..Real.pi,
          ∑ i : Fin 6, ∑ j : Fin 6, ∫ θ₂ in (-Real.pi)..Real.pi, term i j θ₁ θ₂) =
        ∑ i : Fin 6, ∑ j : Fin 6,
          ((s3Sign i * s3Sign j : ℤ) : ℂ) *
            (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
              weylWeight
                ((s3Perm j (irrepShift p' q')).1 - (s3Perm i (irrepShift p q)).1)
                ((s3Perm j (irrepShift p' q')).2.1 - (s3Perm i (irrepShift p q)).2.1)
                ((s3Perm j (irrepShift p' q')).2.2 - (s3Perm i (irrepShift p q)).2.2) θ₁ θ₂) := by
    rw [intervalIntegral.integral_finsetSum fun i _ =>
        (continuous_finsetSum _ fun j _ => hcont_ij i j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcont_ij i j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [term, intervalIntegral.integral_const_mul]
  unfold su3WeylIntegral
  have hint_eq :
      (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi,
          (su3VandermondeSq θ₁ θ₂ : ℂ) * (star (su3Char p q θ₁ θ₂) * su3Char p' q' θ₁ θ₂)) =
        fun θ₁ : ℝ => ∑ i : Fin 6, ∑ j : Fin 6, ∫ θ₂ in (-Real.pi)..Real.pi, term i j θ₁ θ₂ := by
    ext θ₁
    simp_rw [hintegrand, hinner_int]
  dsimp only
  rw [hint_eq, houter_int]
  simp_rw [integral_weylWeight, s3Perm_irrepShift_eq_iff]
  by_cases hpq : p = p' ∧ q = q'
  · rcases hpq with ⟨rfl, rfl⟩
    simp only [true_and, ↓reduceIte, apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite,
      mul_zero]
    have hdiag : (∑ i : Fin 6, ∑ j : Fin 6,
        if i = j then ((s3Sign i * s3Sign j : ℤ) : ℂ) * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0) =
        ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      have hsq : ∀ i : Fin 6, ((s3Sign i * s3Sign i : ℤ) : ℂ) = 1 := fun i => by
        have hz : s3Sign i * s3Sign i = 1 := by fin_cases i <;> decide
        exact_mod_cast hz
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsq, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hdiag, inv_mul_cancel₀]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact_mod_cast (by positivity : (0 : ℝ) < 6 * (2 * Real.pi) ^ 2).ne'
  · have hzero : ∀ i j : Fin 6, ¬(p = p' ∧ q = q' ∧ i = j) := fun _ _ h =>
      hpq ⟨h.1, h.2.1⟩
    simp [hpq, hzero]

theorem su3Weyl_one : su3WeylIntegral (fun _ _ => 1) = 1 := by
  have h := su3Weyl_orthonormal 0 0 0 0
  simpa only [su3Char_zero_zero, star_one, mul_one, true_and, ↓reduceIte] using h

/-- Bundled `thm:su3-weyl-characters` theorem. -/
theorem thm_su3_weyl_characters (p q p' q' : ℕ) (θ₁ θ₂ : ℝ) :
    0 < irrepDim p q ∧
      (irrepDim p q = 1 ↔ p = 0 ∧ q = 0) ∧
      irrepDim p q = irrepDim q p ∧
      irrepCasimir p q = irrepCasimir q p ∧
      ((p ≠ 0 ∨ q ≠ 0) → 0 < irrepCasimir p q) ∧
      su3Char p q θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂ =
        altPoly (irrepShift p q).1 (irrepShift p q).2.1 (irrepShift p q).2.2 θ₁ θ₂ ∧
      su3Char p q 0 0 = (irrepDim p q : ℂ) ∧
      ‖su3Char p q θ₁ θ₂‖ ≤ (irrepDim p q : ℝ) ∧
      ((p ≠ 0 ∨ q ≠ 0) → ‖su3Char p q Real.pi 0‖ < (irrepDim p q : ℝ)) ∧
      su3Char p q (-θ₁) (-θ₂) = star (su3Char p q θ₁ θ₂) ∧
      star (su3Char p q θ₁ θ₂) = su3Char q p θ₁ θ₂ ∧
      su3Char p q (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) =
        Complex.exp (2 * Real.pi / 3 * Complex.I * ((p + 2 * q : ℕ) : ℂ)) * su3Char p q θ₁ θ₂ ∧
      su3Char 1 0 θ₁ θ₂ * su3Char p q θ₁ θ₂ =
        su3Char (p + 1) q θ₁ θ₂ +
          (if 0 < p then su3Char (p - 1) (q + 1) θ₁ θ₂ else 0) +
          (if 0 < q then su3Char p (q - 1) θ₁ θ₂ else 0) ∧
      su3WeylIntegral (fun a b => star (su3Char p q a b) * su3Char p' q' a b) =
        if p = p' ∧ q = q' then 1 else 0 :=
  ⟨irrepDim_pos p q, irrepDim_eq_one_iff p q, irrepDim_symm p q, irrepCasimir_symm p q,
    fun h => irrepCasimir_pos h, su3Char_mul_altPoly p q θ₁ θ₂, su3Char_zero p q,
    norm_su3Char_le p q θ₁ θ₂, fun h => norm_su3Char_pi_zero_lt h, su3Char_neg_arg p q θ₁ θ₂,
    su3Char_conj_symm p q θ₁ θ₂, su3Char_z3_rot p q θ₁ θ₂, su3Char_pieri_fund p q θ₁ θ₂,
    su3Weyl_orthonormal p q p' q'⟩

end

end BotgeAnalysisLean
