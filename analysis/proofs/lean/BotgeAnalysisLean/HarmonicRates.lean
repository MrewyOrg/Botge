/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.ContinuumLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit Hyperbolic Saddle, Universal `O(a^2)` Convergence Rates, and Mirror Symmetry

Establishes:
1. the closed-form hyperbolic classical saddle `φ_{cl,j}` and minimal action `S_N(φ_{cl})`;
2. strict directional biases (`D_N > D_∞`, `G_{2m+1}(m, m) < G_∞(T/2, T/2)`, and
   `φ_{cl,m}^2 ≥ φ_{cl,∞}(T/2)^2`) together with global, hypothesis-free `O(a^2)` error bounds
   across all `a, ω, T > 0`;
3. exact mirror symmetry `G_N(j, j) = G_N(N - 1 - j, N - 1 - j)` showing that the midpoint
   index `⌊(N - 1)/2⌋` and its partner `⌊N/2⌋` coincide on the diagonal.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Filter Matrix Topology

/-! ### Explicit Hyperbolic Classical Saddle and Action Closed Form -/

/-- Explicit hyperbolic solution `φ_{cl,j}` to `A_N φ_{cl} = b_N`. -/
noncomputable def classicalSaddle (n : ℕ) (a ω xa xb : ℝ) (j : Fin n) : ℝ :=
  (xa * Real.sinh (latticeDispersion a ω * ((n : ℝ) - (j.1 : ℝ)) * a) +
      xb * Real.sinh (latticeDispersion a ω * ((j.1 : ℝ) + 1) * a)) /
    Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a)

theorem classicalSaddle_eq_discreteGreen_mulVec (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) :
    discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb = classicalSaddle n a ω xa xb := by
  ext j
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    let n := m + 1
    set κ := latticeDispersion a ω
    have hκ : 0 < κ := latticeDispersion_pos ha hω
    have hsha_ne : Real.sinh (κ * a) ≠ 0 := (sinh_pos_of_pos (mul_pos hκ ha)).ne'
    have hshN_ne : Real.sinh (κ * ((n : ℝ) + 1) * a) ≠ 0 :=
      (sinh_pos_of_pos (by positivity)).ne'
    rw [mulVec, dotProduct]
    have hsplit : (∑ k : Fin (m + 1), discreteGreenMat (m + 1) a ω j k *
          boundaryRhs (m + 1) a xa xb k) =
        (∑ k : Fin (m + 1), if k.1 = 0 then discreteGreen (m + 1) a ω j k * (xa / a) else 0) +
          ∑ k : Fin (m + 1),
            if k.1 + 1 = m + 1 then discreteGreen (m + 1) a ω j k * (xb / a) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change discreteGreen (m + 1) a ω j k * boundaryRhs (m + 1) a xa xb k = _
      unfold boundaryRhs
      split_ifs <;> ring
    have hs1 : (∑ k : Fin (m + 1),
          if k.1 = 0 then discreteGreen (m + 1) a ω j k * (xa / a) else 0) =
        discreteGreen (m + 1) a ω j ⟨0, Nat.succ_pos m⟩ * (xa / a) := by
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
      · simp
      · intro k _ hk
        have hne : k.1 ≠ 0 := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hs2 : (∑ k : Fin (m + 1),
          if k.1 + 1 = m + 1 then discreteGreen (m + 1) a ω j k * (xb / a) else 0) =
        discreteGreen (m + 1) a ω j ⟨m, Nat.lt_succ_self m⟩ * (xb / a) := by
      rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
      · simp
      · intro k _ hk
        have hne : k.1 ≠ m := fun h => hk (Fin.ext h)
        have hne' : ¬ (k.1 + 1 = m + 1) := by omega
        exact ite_eq_right_iff.mpr fun h => absurd h hne'
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsplit, hs1, hs2]
    have hG0 : discreteGreen (m + 1) a ω j ⟨0, Nat.succ_pos m⟩ * (xa / a) =
        xa * Real.sinh (κ * ((n : ℝ) - (j.1 : ℝ)) * a) /
          Real.sinh (κ * ((n : ℝ) + 1) * a) := by
      unfold discreteGreen
      dsimp only
      have h0 : ((⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).1 : ℝ) = 0 := by simp
      rw [h0, min_eq_right (Nat.cast_nonneg j.1), max_eq_left (Nat.cast_nonneg j.1),
        show latticeDispersion a ω = κ from rfl, zero_add, mul_one]
      have hn_eq : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := rfl
      rw [hn_eq]
      field_simp [ha.ne', hsha_ne, hshN_ne]
    have hGm : discreteGreen (m + 1) a ω j ⟨m, Nat.lt_succ_self m⟩ * (xb / a) =
        xb * Real.sinh (κ * ((j.1 : ℝ) + 1) * a) /
          Real.sinh (κ * ((n : ℝ) + 1) * a) := by
      unfold discreteGreen
      dsimp only
      have hle : (j.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
      rw [min_eq_left hle, max_eq_right hle, show latticeDispersion a ω = κ from rfl]
      have hn_eq : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := rfl
      have hsub : (n : ℝ) - (m : ℝ) = 1 := by simp only [n]; push_cast; ring
      rw [hn_eq, hsub, mul_one]
      field_simp [ha.ne', hsha_ne, hshN_ne]
    rw [hG0, hGm, ← add_div]
    rfl

theorem precisionMat_mulVec_classicalSaddle (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) :
    precisionMat n a ω *ᵥ classicalSaddle n a ω xa xb = boundaryRhs n a xa xb := by
  rw [← classicalSaddle_eq_discreteGreen_mulVec n ha hω xa xb, Matrix.mulVec_mulVec,
    precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]

theorem classicalSaddle_midpoint (m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) (xa xb : ℝ) :
    classicalSaddle (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω xa xb ⟨m, by omega⟩ =
      (xa + xb) /
        (2 * Real.cosh (latticeDispersion (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω * T / 2)) := by
  set n := 2 * m + 1
  set a := T / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  have hm1 : ((m : ℝ) + 1) * a = T / 2 := by
    simp only [a, n]
    push_cast
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hN1 : ((n : ℝ) + 1) * a = T := by
    simp only [a]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hsub : ((n : ℝ) - (m : ℝ)) = (m : ℝ) + 1 := by
    simp only [n]; push_cast; ring
  unfold classicalSaddle
  change (xa * Real.sinh (κ * ((n : ℝ) - (m : ℝ)) * a) +
      xb * Real.sinh (κ * ((m : ℝ) + 1) * a)) /
      Real.sinh (κ * ((n : ℝ) + 1) * a) =
    (xa + xb) / (2 * Real.cosh (κ * T / 2))
  rw [hsub, mul_assoc κ ((m : ℝ) + 1) a, hm1, mul_assoc κ ((n : ℝ) + 1) a, hN1]
  have hsh2 : Real.sinh (κ * T) = 2 * Real.sinh (κ * T / 2) * Real.cosh (κ * T / 2) := by
    have h := Real.sinh_two_mul (κ * T / 2)
    rwa [show 2 * (κ * T / 2) = κ * T by ring] at h
  have hshT2_ne : Real.sinh (κ * T / 2) ≠ 0 := (sinh_pos_of_pos (by positivity)).ne'
  have hcT2_ne : Real.cosh (κ * T / 2) ≠ 0 := by linarith [Real.one_le_cosh (κ * T / 2)]
  rw [show κ * (T / 2) = κ * T / 2 by ring]
  rw [hsh2]
  field_simp [hshT2_ne, hcT2_ne]

/-- Closed-form minimal classical action `S_N(φ_{cl}; x_a, x_b)`. -/
theorem harmonicAction_classicalSaddle_eq (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) :
    harmonicAction n a ω xa xb (classicalSaddle n a ω xa xb) =
      Real.sinh (latticeDispersion a ω * a) / a *
        (((xa ^ 2 + xb ^ 2) *
            Real.cosh (latticeDispersion a ω * ((n : ℝ) + 1) * a) - 2 * xa * xb) /
          (2 * Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a))) := by
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  have hcosh_a : Real.cosh (κ * a) = 1 + (a * ω) ^ 2 / 2 := cosh_latticeDispersion ha.ne' ω
  have hsh_a_ne : Real.sinh (κ * a) ≠ 0 := (sinh_pos_of_pos (mul_pos hκ ha)).ne'
  cases n with
  | zero =>
    unfold harmonicAction
    have h1 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
    rw [h1, mul_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, extField_zero, extField_last, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, add_zero]
    rw [hcosh_a]
    field_simp [ha.ne', hsh_a_ne]
    ring
  | succ m =>
    set n := m + 1
    have hcl := precisionMat_mulVec_classicalSaddle n ha hω xa xb
    have hsplit := thm_saddle_split n ha.ne' ω xa xb (classicalSaddle n a ω xa xb)
      (-classicalSaddle n a ω xa xb) hcl
    have hzero_vec : classicalSaddle n a ω xa xb + -classicalSaddle n a ω xa xb = 0 :=
      add_neg_cancel _
    rw [hzero_vec, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg, hcl] at hsplit
    have hS0 : harmonicAction n a ω xa xb 0 = (xa ^ 2 + xb ^ 2) * Real.cosh (κ * a) / (2 * a) := by
      unfold harmonicAction
      have hsum_k : (∑ k : Fin (n + 1),
          (extField n xa xb 0 (k.1 + 1) - extField n xa xb 0 k.1) ^ 2 / (2 * a)) =
          (xa ^ 2 + xb ^ 2) / (2 * a) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hmid : (∑ k : Fin m, (extField n xa xb 0 (k.castSucc.1 + 1 + 1) -
            extField n xa xb 0 (k.castSucc.1 + 1)) ^ 2 / (2 * a)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have h1 : extField n xa xb 0 (⟨k.1 + 1, by omega⟩ : Fin n).1.succ = 0 := by
            simpa using extField_succ n xa xb 0 ⟨k.1 + 1, by omega⟩
          have h2 : extField n xa xb 0 ((⟨k.1, by omega⟩ : Fin n).1 + 1) = 0 := by
            simpa using extField_succ n xa xb 0 ⟨k.1, by omega⟩
          change (extField n xa xb 0 (k.1 + 1 + 1) - extField n xa xb 0 (k.1 + 1)) ^ 2 /
            (2 * a) = 0
          rw [show k.1 + 1 + 1 = (⟨k.1 + 1, by omega⟩ : Fin n).1 + 1 from rfl,
            extField_succ, h2]
          simp
        have h0 : (extField n xa xb 0 (0 + 1) - extField n xa xb 0 0) ^ 2 / (2 * a) =
            xa ^ 2 / (2 * a) := by
          rw [show (0 + 1 : ℕ) = (⟨0, Nat.succ_pos m⟩ : Fin n).1 + 1 from rfl,
            extField_succ, extField_zero]
          simp [zero_sub]
        have hlast : (extField n xa xb 0 (m + 1 + 1) - extField n xa xb 0 (m + 1)) ^ 2 / (2 * a) =
            xb ^ 2 / (2 * a) := by
          rw [show m + 1 + 1 = n + 1 from rfl, extField_last,
            show (m + 1 : ℕ) = (⟨m, Nat.lt_succ_self m⟩ : Fin n).1 + 1 from rfl,
            extField_succ]
          simp
        have hcast_eq : (∑ k : Fin m, (extField n xa xb 0 ((Fin.succ k.castSucc).1 + 1) -
            extField n xa xb 0 (Fin.succ k.castSucc).1) ^ 2 / (2 * a)) =
            ∑ k : Fin m, (extField n xa xb 0 (k.castSucc.1 + 1 + 1) -
              extField n xa xb 0 (k.castSucc.1 + 1)) ^ 2 / (2 * a) := by
          refine Finset.sum_congr rfl fun k _ => rfl
        rw [hcast_eq, hmid, zero_add]
        simp only [Fin.val_zero, Fin.val_last, Fin.val_succ]
        rw [h0, hlast]
        ring
      have hpot : (∑ k : Fin n, (0 : Fin n → ℝ) k ^ 2) = 0 := by simp
      rw [hsum_k, hpot, mul_zero, add_zero, hcosh_a]
      field_simp [ha.ne']
      ring
    have hdot : dotProduct (classicalSaddle n a ω xa xb) (boundaryRhs n a xa xb) =
        classicalSaddle n a ω xa xb ⟨0, Nat.succ_pos m⟩ * (xa / a) +
          classicalSaddle n a ω xa xb ⟨m, Nat.lt_succ_self m⟩ * (xb / a) := by
      rw [dotProduct]
      have hsp : (∑ k : Fin n, classicalSaddle n a ω xa xb k * boundaryRhs n a xa xb k) =
          (∑ k : Fin n, if k.1 = 0 then classicalSaddle n a ω xa xb k * (xa / a) else 0) +
            ∑ k : Fin n, if k.1 + 1 = n then classicalSaddle n a ω xa xb k * (xb / a) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold boundaryRhs
        split_ifs <;> ring
      rw [hsp]
      have s1 : (∑ k : Fin n, if k.1 = 0 then classicalSaddle n a ω xa xb k * (xa / a) else 0) =
          classicalSaddle n a ω xa xb ⟨0, Nat.succ_pos m⟩ * (xa / a) := by
        rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
        · simp
        · intro k _ hk; have hne : k.1 ≠ 0 := fun h => hk (Fin.ext h); simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have s2 : (∑ k : Fin n, if k.1 + 1 = n then classicalSaddle n a ω xa xb k * (xb / a) else 0) =
          classicalSaddle n a ω xa xb ⟨m, Nat.lt_succ_self m⟩ * (xb / a) := by
        rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
        · have hl : (⟨m, Nat.lt_succ_self m⟩ : Fin n).1 + 1 = n := rfl
          exact ite_eq_left_iff.mpr fun h => absurd hl h
        · intro k _ hk
          have hne : k.1 ≠ m := fun h => hk (Fin.ext h)
          have hne' : ¬ (k.1 + 1 = n) := by omega
          exact ite_eq_right_iff.mpr fun h => absurd h hne'
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [s1, s2]
    have hcl0 : classicalSaddle n a ω xa xb ⟨0, Nat.succ_pos m⟩ =
        (xa * Real.sinh (κ * (n : ℝ) * a) + xb * Real.sinh (κ * a)) /
          Real.sinh (κ * ((n : ℝ) + 1) * a) := by
      unfold classicalSaddle
      change (xa * Real.sinh (κ * ((n : ℝ) - (0 : ℕ)) * a) +
          xb * Real.sinh (κ * ((0 : ℕ) + 1) * a)) /
          Real.sinh (κ * ((n : ℝ) + 1) * a) = _
      simp [sub_zero, zero_add, mul_one]
    have hclm : classicalSaddle n a ω xa xb ⟨m, Nat.lt_succ_self m⟩ =
        (xa * Real.sinh (κ * a) + xb * Real.sinh (κ * (n : ℝ) * a)) /
          Real.sinh (κ * ((n : ℝ) + 1) * a) := by
      unfold classicalSaddle
      change (xa * Real.sinh (κ * ((n : ℝ) - (m : ℝ)) * a) +
          xb * Real.sinh (κ * ((m : ℝ) + 1) * a)) /
          Real.sinh (κ * ((n : ℝ) + 1) * a) = _
      have h1 : (n : ℝ) - (m : ℝ) = 1 := by simp only [n]; push_cast; ring
      have h2 : (m : ℝ) + 1 = (n : ℝ) := by simp only [n]; push_cast; ring
      rw [h1, h2, mul_one]
    have htrig : Real.sinh (κ * ((n : ℝ) + 1) * a) * Real.cosh (κ * a) -
        Real.sinh (κ * (n : ℝ) * a) =
        Real.cosh (κ * ((n : ℝ) + 1) * a) * Real.sinh (κ * a) := by
      have hs := Real.sinh_sub (κ * ((n : ℝ) + 1) * a) (κ * a)
      rw [show κ * ((n : ℝ) + 1) * a - κ * a = κ * (n : ℝ) * a by ring] at hs
      linarith
    have hshN_ne : Real.sinh (κ * ((n : ℝ) + 1) * a) ≠ 0 :=
      (sinh_pos_of_pos (by positivity)).ne'
    have heq : harmonicAction n a ω xa xb (classicalSaddle n a ω xa xb) =
        (xa ^ 2 + xb ^ 2) * Real.cosh (κ * a) / (2 * a) -
          (1 / 2) * (classicalSaddle n a ω xa xb ⟨0, Nat.succ_pos m⟩ * (xa / a) +
            classicalSaddle n a ω xa xb ⟨m, Nat.lt_succ_self m⟩ * (xb / a)) := by
      linarith [hsplit, hS0, hdot]
    rw [heq, hcl0, hclm]
    have hcomb :
        (xa ^ 2 + xb ^ 2) * Real.cosh (κ * a) / (2 * a) -
          1 / 2 * ((xa * Real.sinh (κ * (n : ℝ) * a) + xb * Real.sinh (κ * a)) /
            Real.sinh (κ * ((n : ℝ) + 1) * a) * (xa / a) +
            (xa * Real.sinh (κ * a) + xb * Real.sinh (κ * (n : ℝ) * a)) /
            Real.sinh (κ * ((n : ℝ) + 1) * a) * (xb / a)) =
        ((xa ^ 2 + xb ^ 2) * (Real.sinh (κ * ((n : ℝ) + 1) * a) * Real.cosh (κ * a) -
            Real.sinh (κ * (n : ℝ) * a)) - 2 * xa * xb * Real.sinh (κ * a)) /
          (2 * a * Real.sinh (κ * ((n : ℝ) + 1) * a)) := by
      field_simp [ha.ne', hshN_ne]
      ring
    rw [hcomb, htrig]
    change _ = Real.sinh (κ * a) / a *
      (((xa ^ 2 + xb ^ 2) * Real.cosh (κ * ((n : ℝ) + 1) * a) - 2 * xa * xb) /
        (2 * Real.sinh (κ * ((n : ℝ) + 1) * a)))
    field_simp [ha.ne', hshN_ne]

/-! ### Prefactor Directional Bias and Global `O(a^2)` Error Bound -/

private theorem one_lt_cosh_pos {u : ℝ} (hu : 0 < u) : 1 < Real.cosh u := by
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have h2 : 0 < Real.exp u := Real.exp_pos u
  have hsq : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_pos (by linarith [Real.one_lt_exp_iff.mpr hu])
  rw [Real.cosh_eq, Real.exp_neg]
  have hid : (Real.exp u + (Real.exp u)⁻¹) / 2 - 1 =
      (Real.exp u - 1) ^ 2 / (2 * Real.exp u) := by
    field_simp [h2.ne']; ring
  linarith [div_pos hsq (mul_pos (by norm_num : (0 : ℝ) < 2) h2)]

/-- Continuum Mehler prefactor `D_∞ = √(ω / (2π sinh(ω T)))`. -/
noncomputable def continuumPrefactor (T ω : ℝ) : ℝ :=
  Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * T)))

theorem discretePrefactor_gt_continuum (N : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    continuumPrefactor T ω < discretePrefactor N (T / ((N : ℝ) + 1)) ω := by
  set a := T / ((N : ℝ) + 1)
  have ha : 0 < a := by positivity
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  set u := κ * a / 2
  have hu : 0 < u := by positivity
  have hsinh_u : Real.sinh u = a * ω / 2 := sinh_half_latticeDispersion ha.ne' ω
  have hcosh_gt : 1 < Real.cosh u := one_lt_cosh_pos hu
  have hκ_lt_ω : κ < ω := by linarith [(thm_dispersion_bound ha hω).1]
  have hsh_lt : Real.sinh (κ * T) < Real.sinh (ω * T) :=
    Real.sinh_strictMono (mul_lt_mul_of_pos_right hκ_lt_ω hT)
  have hshκT_pos : 0 < Real.sinh (κ * T) := sinh_pos_of_pos (mul_pos hκ hT)
  have hN1 : ((N : ℝ) + 1) * a = T := by
    simp only [a]; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
  have hka : Real.sinh (κ * a) / (ω * a) = Real.cosh u := by
    rw [show κ * a = 2 * u by simp only [u]; ring, Real.sinh_two_mul, hsinh_u]
    field_simp [ha.ne', hω.ne']
  have hD_lt : ω / (2 * Real.pi * Real.sinh (ω * T)) <
      Real.sinh (κ * a) / (2 * Real.pi * a * Real.sinh (κ * ((N : ℝ) + 1) * a)) := by
    rw [mul_assoc κ ((N : ℝ) + 1) a, hN1]
    have hfac : Real.sinh (κ * a) / (2 * Real.pi * a * Real.sinh (κ * T)) =
        (Real.sinh (κ * a) / (ω * a)) * (Real.sinh (ω * T) / Real.sinh (κ * T)) *
          (ω / (2 * Real.pi * Real.sinh (ω * T))) := by
      have hshωT_ne : Real.sinh (ω * T) ≠ 0 := (sinh_pos_of_pos (mul_pos hω hT)).ne'
      field_simp [ha.ne', hω.ne', hshκT_pos.ne', hshωT_ne]
    rw [hfac, hka]
    have hprod_gt : 1 < Real.cosh u * (Real.sinh (ω * T) / Real.sinh (κ * T)) :=
      one_lt_mul_of_lt_of_le hcosh_gt (one_le_div hshκT_pos |>.mpr hsh_lt.le)
    have hbase_pos : 0 < ω / (2 * Real.pi * Real.sinh (ω * T)) := by
      have := sinh_pos_of_pos (mul_pos hω hT); positivity
    nlinarith
  exact Real.sqrt_lt_sqrt (by have := sinh_pos_of_pos (mul_pos hω hT); positivity) hD_lt

private theorem tendsto_sinh_div_self_zero :
    Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
  have hd := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  have hfn : (fun t : ℝ => t⁻¹ • (Real.sinh (0 + t) - Real.sinh 0)) =
      fun t => Real.sinh t / t := by
    ext t; simp [Real.sinh_zero, smul_eq_mul, div_eq_inv_mul]
  rw [hfn, Real.cosh_zero] at hd
  exact hd.mono_left (nhdsWithin_mono 0 fun _ ht => ne_of_gt ht)

private theorem log_sinh_ratio_increment_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.log (Real.sinh y / y) - Real.log (Real.sinh x / x) <
      (Real.cosh y / Real.sinh y - 1 / y) * (y - x) := by
  let f : ℝ → ℝ := fun t => Real.log (Real.sinh t / t)
  let f' : ℝ → ℝ := fun t => Real.cosh t / Real.sinh t - 1 / t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht' : 0 < t := ht
    have ht0 : t ≠ 0 := ne_of_gt ht'
    have hsh : Real.sinh t ≠ 0 := (sinh_pos_of_pos ht').ne'
    have hq : HasDerivAt (fun s => Real.sinh s / s)
        ((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) t :=
      (Real.hasDerivAt_sinh t).div (hasDerivAt_id t) ht0
    have hl := hq.log (div_pos (sinh_pos_of_pos ht') ht').ne'
    refine hl.congr_deriv ?_
    simp only [f']
    field_simp [ht0, hsh]
  have hf'_mono : StrictMonoOn f' (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun t ht => ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
          fun t ht => (sinh_pos_of_pos ht).ne'
      · exact continuousOn_const.div continuousOn_id fun t ht => ne_of_gt ht
    · rw [interior_Ioi] at ht
      have ht' : 0 < t := ht
      have ht0 : t ≠ 0 := ne_of_gt ht'
      have hsh : Real.sinh t ≠ 0 := (sinh_pos_of_pos ht').ne'
      have hd1 : HasDerivAt (fun s => Real.cosh s / Real.sinh s)
          ((Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t) / Real.sinh t ^ 2) t :=
        (Real.hasDerivAt_cosh t).div (Real.hasDerivAt_sinh t) hsh
      have hd2 : HasDerivAt (fun s => (1 : ℝ) / s) (-1 / t ^ 2) t := by
        have hd : HasDerivAt (fun s : ℝ => (1 : ℝ) / id s)
            ((0 * id t - 1 * 1) / id t ^ 2) t :=
          (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0
        exact hd.congr_deriv (by simp)
      have hd : HasDerivAt f'
          ((Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t) / Real.sinh t ^ 2 -
            -1 / t ^ 2) t := hd1.sub hd2
      rw [hd.deriv]
      have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      have hnum : 0 < Real.sinh t ^ 2 - t ^ 2 := by
        have hlt := lt_sinh_of_pos ht'
        nlinarith
      have heq : (Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t) / Real.sinh t ^ 2 -
          (-1 / t ^ 2) = (Real.sinh t ^ 2 - t ^ 2) / (t ^ 2 * Real.sinh t ^ 2) := by
        have hsq : Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t = -1 := by linarith [hid]
        rw [hsq]
        field_simp [ht0, hsh]
        ring
      rw [heq]
      positivity
  have hcont_f : ContinuousOn f (Set.Icc x y) := fun t ht =>
    (hderiv t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
  have hdiff_f : ∀ t ∈ Set.Ioo x y, HasDerivAt f (f' t) t := fun t ht =>
    hderiv t (lt_trans hx ht.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy hcont_f hdiff_f
  have hf'_lt : f' ξ < f' y := hf'_mono (lt_trans hx hξ.1) (lt_trans hx hxy) hξ.2
  have hdiff_pos : 0 < y - x := sub_pos.mpr hxy
  have h1 : (f y - f x) / (y - x) < f' y := by linarith [hslope]
  exact (div_lt_iff₀ hdiff_pos).mp h1

private theorem aux_sinh_log_bound {u : ℝ} (hu : 0 < u) :
    (1 / 2) * (Real.log (Real.sinh (2 * u) / (2 * u)) - (1 - u / Real.sinh u)) <
      Real.sinh u ^ 2 / 4 := by
  let h : ℝ → ℝ := fun t =>
    Real.sinh t ^ 2 / 4 - (1 / 2) * Real.log (Real.sinh (2 * t) / (2 * t)) +
      (1 / 2) * (1 - t / Real.sinh t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h
        (((Real.sinh t - t) * (Real.sinh t * Real.cosh t - t) +
            t * Real.sinh t ^ 2 * (Real.sinh t ^ 3 - (Real.sinh t - t))) /
          (2 * t * Real.sinh t ^ 2 * Real.cosh t)) t := by
    intro t ht
    have ht' : 0 < t := ht
    have ht0 : t ≠ 0 := ne_of_gt ht'
    have h2t : 2 * t ≠ 0 := by positivity
    have hs : Real.sinh t ≠ 0 := (sinh_pos_of_pos ht').ne'
    have hc : Real.cosh t ≠ 0 := by linarith [Real.one_le_cosh t]
    have h2s : 0 < Real.sinh (2 * t) := sinh_pos_of_pos (by positivity)
    have hd1 : HasDerivAt (fun x => Real.sinh x ^ 2 / 4) (2 * Real.sinh t * Real.cosh t / 4) t :=
      ((Real.hasDerivAt_sinh t).pow 2).div_const 4 |>.congr_deriv (by ring)
    have hd_q1 : HasDerivAt (fun x => Real.sinh (2 * x) / (2 * x))
        ((Real.cosh (2 * t) * 2 * (2 * t) - Real.sinh (2 * t) * 2) / (2 * t) ^ 2) t := by
      have hmul : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hs2 : HasDerivAt (fun x => Real.sinh (2 * x)) (Real.cosh (2 * t) * 2) t :=
        (Real.hasDerivAt_sinh (2 * t)).comp t hmul
      exact (hs2.div hmul h2t).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x => (1 / 2) * Real.log (Real.sinh (2 * x) / (2 * x)))
        ((1 / 2) * ((Real.cosh (2 * t) * 2 * (2 * t) - Real.sinh (2 * t) * 2) / (2 * t) ^ 2 /
          (Real.sinh (2 * t) / (2 * t)))) t :=
      (hd_q1.log (div_pos h2s (by positivity)).ne').const_mul (1 / 2)
    have hd_q2 : HasDerivAt (fun x => x / Real.sinh x)
        ((1 * Real.sinh t - t * Real.cosh t) / Real.sinh t ^ 2) t :=
      (hasDerivAt_id t).div (Real.hasDerivAt_sinh t) hs
    have hd3 : HasDerivAt (fun x => (1 / 2) * (1 - x / Real.sinh x))
        ((1 / 2) * -((1 * Real.sinh t - t * Real.cosh t) / Real.sinh t ^ 2)) t := by
      have hsub : HasDerivAt (fun x => (1 : ℝ) - x / Real.sinh x)
          (0 - (1 * Real.sinh t - t * Real.cosh t) / Real.sinh t ^ 2) t :=
        (hasDerivAt_const t (1 : ℝ)).sub hd_q2
      exact (hsub.const_mul (1 / 2)).congr_deriv (by ring)
    have hcomb := (hd1.sub hd2).add hd3
    refine hcomb.congr_deriv ?_
    have h2sh : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := Real.sinh_two_mul t
    have h2ch : Real.cosh (2 * t) = Real.cosh t ^ 2 + Real.sinh t ^ 2 := Real.cosh_two_mul t
    have hcs : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    rw [h2sh, h2ch]
    have h_calc :
        2 * Real.sinh t * Real.cosh t / 4 -
            1 / 2 * (((Real.cosh t ^ 2 + Real.sinh t ^ 2) * 2 * (2 * t) -
              2 * Real.sinh t * Real.cosh t * 2) / (2 * t) ^ 2 /
              (2 * Real.sinh t * Real.cosh t / (2 * t))) +
            1 / 2 * -((1 * Real.sinh t - t * Real.cosh t) / Real.sinh t ^ 2) =
          (Real.sinh t ^ 5 * t - Real.sinh t ^ 3 * t +
            Real.sinh t ^ 2 * t ^ 2 + Real.sinh t ^ 2 * Real.cosh t -
            Real.sinh t * t * Real.cosh t - Real.sinh t * t + t ^ 2) /
            (2 * t * Real.sinh t ^ 2 * Real.cosh t) := by
      field_simp [ht0, hs, hc]
      ring_nf
      simp only [hcs]
      ring
    rw [h_calc]
    ring
  have hmono : StrictMonoOn h (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun t ht => ?_
    · refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
      · exact ((Real.continuous_sinh.pow 2).div_const 4).continuousOn
      · refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun t ht => ?_)
        · exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn.div
            ((continuous_const.mul continuous_id).continuousOn) fun t ht => by
              have ht' : 0 < t := ht; positivity
        · have ht' : 0 < t := ht
          have h2s : 0 < Real.sinh (2 * t) := sinh_pos_of_pos (by positivity)
          exact (div_pos h2s (by positivity)).ne'
      · exact ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const
          (continuousOn_id.div Real.continuous_sinh.continuousOn fun t ht =>
            (sinh_pos_of_pos ht).ne'))
    · rw [interior_Ioi] at ht
      have ht' : 0 < t := ht
      rw [(hderiv t ht').deriv]
      have hs_gt : t < Real.sinh t := lt_sinh_of_pos ht'
      have hc_gt : 1 < Real.cosh t := one_lt_cosh_pos ht'
      have hsc_gt : t < Real.sinh t * Real.cosh t := by nlinarith
      have hcube := sinh_sub_le_sinh_cube_div_six ht'.le
      have h3_gt : 0 < Real.sinh t ^ 3 - (Real.sinh t - t) := by
        have hs_pos : 0 < Real.sinh t := sinh_pos_of_pos ht'
        nlinarith [pow_pos hs_pos 3]
      have hnum : 0 < (Real.sinh t - t) * (Real.sinh t * Real.cosh t - t) +
          t * Real.sinh t ^ 2 * (Real.sinh t ^ 3 - (Real.sinh t - t)) := by positivity
      have hden : 0 < 2 * t * Real.sinh t ^ 2 * Real.cosh t := by
        have := sinh_pos_of_pos ht'; have := Real.cosh_pos t; positivity
      exact div_pos hnum hden
  have htend0 : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ => Real.sinh t ^ 2 / 4) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun t : ℝ => Real.sinh t ^ 2 / 4) 0 :=
        (Continuous.div_const (Real.continuous_sinh.pow 2) 4).continuousAt
      have ht0 := h0.tendsto
      simp only [Real.sinh_zero, zero_pow two_ne_zero, zero_div] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ => (1 / 2) * Real.log (Real.sinh (2 * t) / (2 * t)))
        (𝓝[>] 0) (𝓝 0) := by
      have h2t : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : ContinuousAt (fun t : ℝ => 2 * t) (0 : ℝ) :=
            (continuous_const_mul (2 : ℝ)).continuousAt
          have ht0 := h0.tendsto
          rw [mul_zero] at ht0
          exact ht0.mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun t ht => mul_pos two_pos ht
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (tendsto_sinh_div_self_zero.comp h2t)
      rw [Real.log_one] at hlog
      have h2 := hlog.const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h2
      exact h2
    have ht3 : Tendsto (fun t : ℝ => (1 / 2) * (1 - t / Real.sinh t)) (𝓝[>] 0) (𝓝 0) := by
      have hinv' : Tendsto (fun t : ℝ => t / Real.sinh t) (𝓝[>] 0) (𝓝 1) := by
        have h := (tendsto_inv₀ one_ne_zero).comp tendsto_sinh_div_self_zero
        simp only [Function.comp_def, inv_div, inv_one] at h
        exact h
      have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv').const_mul (1 / 2 : ℝ)
      rw [sub_self, mul_zero] at h3
      exact h3
    have htot := (ht1.sub ht2).add ht3
    rw [sub_zero, zero_add] at htot
    exact htot
  have h_le_half : 0 ≤ h (u / 2) := by
    have hseq : Tendsto (fun k : ℕ => u / ((k : ℝ) + 2)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k =>
        div_pos hu (by positivity)⟩
      have hinv : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hinv
    refine le_of_tendsto (htend0.comp hseq) (Eventually.of_forall fun k => ?_)
    have hk_le : u / ((k : ℝ) + 2) ≤ u / 2 :=
      div_le_div_of_nonneg_left hu.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hmono.monotoneOn (div_pos hu (by positivity)) (div_pos hu (by norm_num)) hk_le
  have hlt : h (u / 2) < h u := hmono (div_pos hu (by norm_num)) hu (by linarith)
  have hpos : 0 < h u := lt_of_le_of_lt h_le_half hlt
  change 0 < Real.sinh u ^ 2 / 4 - (1 / 2) * Real.log (Real.sinh (2 * u) / (2 * u)) +
    (1 / 2) * (1 - u / Real.sinh u) at hpos
  linarith

/-- Universal `O(a^2)` logarithmic error bound for `D_N / D_∞` across all `T, ω > 0`. -/
theorem log_discretePrefactor_div_continuum_bound (N : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    0 < Real.log (discretePrefactor N (T / ((N : ℝ) + 1)) ω / continuumPrefactor T ω) ∧
      Real.log (discretePrefactor N (T / ((N : ℝ) + 1)) ω / continuumPrefactor T ω) <
        (ω ^ 2 / 16 + ω ^ 3 * T * (Real.cosh (ω * T) / Real.sinh (ω * T)) / 48) *
          (T / ((N : ℝ) + 1)) ^ 2 := by
  set a := T / ((N : ℝ) + 1)
  have ha : 0 < a := by positivity
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  have hDinf_pos : 0 < continuumPrefactor T ω := by
    unfold continuumPrefactor; have := sinh_pos_of_pos (mul_pos hω hT); positivity
  have hD_gt : continuumPrefactor T ω < discretePrefactor N a ω :=
    discretePrefactor_gt_continuum N hT hω
  refine ⟨Real.log_pos ((one_lt_div hDinf_pos).mpr hD_gt), ?_⟩
  set u := κ * a / 2
  have hu : 0 < u := by positivity
  have hsinh_u : Real.sinh u = a * ω / 2 := sinh_half_latticeDispersion ha.ne' ω
  have hN1 : ((N : ℝ) + 1) * a = T := by
    simp only [a]; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
  have hsq_eq : (discretePrefactor N a ω / continuumPrefactor T ω) ^ 2 =
      (Real.sinh (2 * u) / (2 * u)) *
        ((Real.sinh (ω * T) / (ω * T)) / (Real.sinh (κ * T) / (κ * T))) := by
    have hD_sq : discretePrefactor N a ω ^ 2 =
        Real.sinh (κ * a) / (2 * Real.pi * a * Real.sinh (κ * T)) := by
      unfold discretePrefactor
      rw [show latticeDispersion a ω = κ from rfl, mul_assoc κ ((N : ℝ) + 1) a, hN1]
      have hshκa_pos : 0 < Real.sinh (κ * a) := sinh_pos_of_pos (mul_pos hκ ha)
      have hshκT_pos : 0 < Real.sinh (κ * T) := sinh_pos_of_pos (mul_pos hκ hT)
      exact Real.sq_sqrt (by positivity)
    have hDi_sq : continuumPrefactor T ω ^ 2 = ω / (2 * Real.pi * Real.sinh (ω * T)) := by
      unfold continuumPrefactor
      have hshωT_pos : 0 < Real.sinh (ω * T) := sinh_pos_of_pos (mul_pos hω hT)
      exact Real.sq_sqrt (by positivity)
    rw [div_pow, hD_sq, hDi_sq, show 2 * u = κ * a by simp only [u]; ring]
    have hshωT : Real.sinh (ω * T) ≠ 0 := (sinh_pos_of_pos (mul_pos hω hT)).ne'
    have hshκT : Real.sinh (κ * T) ≠ 0 := (sinh_pos_of_pos (mul_pos hκ hT)).ne'
    have h2u_ne : κ * a ≠ 0 := (mul_pos hκ ha).ne'
    have hpi_ne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    field_simp [ha.ne', hω.ne', hκ.ne', hT.ne', hshωT, hshκT, h2u_ne, hpi_ne]
  have hlog_eq :
      Real.log (discretePrefactor N a ω / continuumPrefactor T ω) =
        (1 / 2) * Real.log (Real.sinh (2 * u) / (2 * u)) +
          (1 / 2) * (Real.log (Real.sinh (ω * T) / (ω * T)) -
            Real.log (Real.sinh (κ * T) / (κ * T))) := by
    have hdiv_pos : 0 < discretePrefactor N a ω / continuumPrefactor T ω :=
      div_pos (lt_trans hDinf_pos hD_gt) hDinf_pos
    have h1 := Real.log_pow (discretePrefactor N a ω / continuumPrefactor T ω) 2
    rw [hsq_eq, Real.log_mul (div_pos (sinh_pos_of_pos (by positivity)) (by positivity)).ne'
      (div_pos (div_pos (sinh_pos_of_pos (mul_pos hω hT)) (mul_pos hω hT))
        (div_pos (sinh_pos_of_pos (mul_pos hκ hT)) (mul_pos hκ hT))).ne',
      Real.log_div (div_pos (sinh_pos_of_pos (mul_pos hω hT)) (mul_pos hω hT)).ne'
        (div_pos (sinh_pos_of_pos (mul_pos hκ hT)) (mul_pos hκ hT)).ne'] at h1
    push_cast at h1
    linarith
  have hκT_lt : κ * T < ω * T :=
    mul_lt_mul_of_pos_right (by linarith [(thm_dispersion_bound ha hω).1]) hT
  have hinc := log_sinh_ratio_increment_lt (mul_pos hκ hT) hκT_lt
  have hω_κ_ratio : (ω * T - κ * T) / (ω * T) = 1 - u / Real.sinh u := by
    rw [hsinh_u]
    simp only [u]
    field_simp [ha.ne', hω.ne', hT.ne']
  have hdisp := (thm_dispersion_bound ha hω).2
  have hcoth_pos : 0 < Real.cosh (ω * T) / Real.sinh (ω * T) :=
    div_pos (Real.cosh_pos _) (sinh_pos_of_pos (mul_pos hω hT))
  have hcoth_bd : (1 / 2) * (Real.cosh (ω * T) / Real.sinh (ω * T)) * (ω * T - κ * T) ≤
      (ω ^ 3 * T * (Real.cosh (ω * T) / Real.sinh (ω * T)) / 48) * a ^ 2 := by
    have hmul : (ω - κ) * T ≤ (ω ^ 3 * a ^ 2 / 24) * T :=
      mul_le_mul_of_nonneg_right hdisp hT.le
    calc
      (1 / 2) * (Real.cosh (ω * T) / Real.sinh (ω * T)) * (ω * T - κ * T)
          = (1 / 2) * (Real.cosh (ω * T) / Real.sinh (ω * T)) * ((ω - κ) * T) := by ring
      _ ≤ (1 / 2) * (Real.cosh (ω * T) / Real.sinh (ω * T)) * ((ω ^ 3 * a ^ 2 / 24) * T) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (ω ^ 3 * T * (Real.cosh (ω * T) / Real.sinh (ω * T)) / 48) * a ^ 2 := by ring
  have hsinh_sq : Real.sinh u ^ 2 / 4 = (ω ^ 2 / 16) * a ^ 2 := by
    rw [hsinh_u]; ring
  have haux := aux_sinh_log_bound hu
  have hinc_split : (Real.cosh (ω * T) / Real.sinh (ω * T) - 1 / (ω * T)) * (ω * T - κ * T) =
      (Real.cosh (ω * T) / Real.sinh (ω * T)) * (ω * T - κ * T) - (1 - u / Real.sinh u) := by
    rw [← hω_κ_ratio]; ring
  calc
    Real.log (discretePrefactor N a ω / continuumPrefactor T ω)
        = (1 / 2) * Real.log (Real.sinh (2 * u) / (2 * u)) +
            (1 / 2) * (Real.log (Real.sinh (ω * T) / (ω * T)) -
              Real.log (Real.sinh (κ * T) / (κ * T))) := hlog_eq
    _ < (1 / 2) * Real.log (Real.sinh (2 * u) / (2 * u)) +
          (1 / 2) * ((Real.cosh (ω * T) / Real.sinh (ω * T)) * (ω * T - κ * T) -
            (1 - u / Real.sinh u)) := by linarith [hinc, hinc_split]
    _ = (1 / 2) * (Real.log (Real.sinh (2 * u) / (2 * u)) - (1 - u / Real.sinh u)) +
          (1 / 2) * (Real.cosh (ω * T) / Real.sinh (ω * T)) * (ω * T - κ * T) := by ring
    _ < Real.sinh u ^ 2 / 4 +
          (ω ^ 3 * T * (Real.cosh (ω * T) / Real.sinh (ω * T)) / 48) * a ^ 2 := by
        linarith [haux, hcoth_bd]
    _ = (ω ^ 2 / 16 + ω ^ 3 * T * (Real.cosh (ω * T) / Real.sinh (ω * T)) / 48) * a ^ 2 := by
        rw [hsinh_sq]; ring

/-! ### Midpoint Green Bias, Classical Bias, Observable `O(a^2)` Rate, and Even-`N` Symmetry -/

/-- Continuum midpoint Green variance `G_∞(T/2, T/2) = tanh(ω T / 2) / (2 ω)`. -/
noncomputable def continuumGreenMid (T ω : ℝ) : ℝ :=
  Real.tanh (ω * T / 2) / (2 * ω)

theorem continuumGreenMid_eq_sinh_sq {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    continuumGreenMid T ω = Real.sinh (ω * T / 2) ^ 2 / (ω * Real.sinh (ω * T)) := by
  unfold continuumGreenMid
  rw [Real.tanh_eq_sinh_div_cosh,
    show ω * T = 2 * (ω * T / 2) by ring, Real.sinh_two_mul]
  have hsh : Real.sinh (ω * T / 2) ≠ 0 := (sinh_pos_of_pos (by positivity)).ne'
  have hc : Real.cosh (ω * T / 2) ≠ 0 := by linarith [Real.one_le_cosh (ω * T / 2)]
  field_simp [hω.ne', hsh, hc]

theorem midpoint_discreteGreen_eq_tanh (m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
        ⟨m, by omega⟩ ⟨m, by omega⟩ =
      Real.tanh (latticeDispersion (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω * T / 2) /
        (2 * ω * Real.sqrt (1 + ω ^ 2 * (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2 / 4)) := by
  set n := 2 * m + 1
  set a := T / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  have hm1 : ((m : ℝ) + 1) * a = T / 2 := by
    simp only [a, n]; push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
  have hN1 : ((n : ℝ) + 1) * a = T := by
    simp only [a]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hsh_a : Real.sinh (κ * a) = a * ω * Real.cosh (κ * a / 2) := by
    have h := Real.sinh_two_mul (κ * a / 2)
    rw [show 2 * (κ * a / 2) = κ * a by ring,
      sinh_half_latticeDispersion ha.ne' ω] at h
    linarith
  have hch_a2 : Real.cosh (κ * a / 2) = Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4) := by
    have hsq : Real.cosh (κ * a / 2) ^ 2 = 1 + ω ^ 2 * a ^ 2 / 4 := by
      have hid := Real.cosh_sq_sub_sinh_sq (κ * a / 2)
      rw [sinh_half_latticeDispersion ha.ne' ω] at hid
      linarith
    rw [← hsq, Real.sqrt_sq (Real.cosh_pos _).le]
  have hsub : ((n : ℝ) - (m : ℝ)) = (m : ℝ) + 1 := by
    simp only [n]; push_cast; ring
  unfold discreteGreen
  dsimp only
  rw [min_self, max_self]
  change Real.sinh (κ * a * ((m : ℝ) + 1)) * Real.sinh (κ * a * ((n : ℝ) - (m : ℝ))) /
      (Real.sinh (κ * a) / a * Real.sinh (κ * a * ((n : ℝ) + 1))) =
    Real.tanh (κ * T / 2) / (2 * ω * Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4))
  have hshT2_mul : Real.sinh (κ * T) = 2 * Real.sinh (κ * T / 2) * Real.cosh (κ * T / 2) := by
    have h := Real.sinh_two_mul (κ * T / 2)
    rwa [show 2 * (κ * T / 2) = κ * T by ring] at h
  rw [hsub, mul_assoc κ a ((m : ℝ) + 1), mul_comm a ((m : ℝ) + 1), hm1,
    mul_assoc κ a ((n : ℝ) + 1), mul_comm a ((n : ℝ) + 1), hN1, hsh_a, hch_a2,
    hshT2_mul, Real.tanh_eq_sinh_div_cosh]
  have hshT2 : Real.sinh (κ * T / 2) ≠ 0 := (sinh_pos_of_pos (by positivity)).ne'
  have hcT2 : Real.cosh (κ * T / 2) ≠ 0 := by linarith [Real.one_le_cosh (κ * T / 2)]
  have hrt : Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4) ≠ 0 := by positivity
  rw [show κ * (T / 2) = κ * T / 2 by ring]
  field_simp [ha.ne', hω.ne', hshT2, hcT2, hrt]

private theorem tanh_sub_le_sub {x y : ℝ} (hxy : y ≤ x) :
    Real.tanh x - Real.tanh y ≤ x - y := by
  let g : ℝ → ℝ := fun t => t - Real.tanh t
  have hth_eq : Real.tanh = fun t => Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - Real.cosh t ^ (-2 : ℤ)) t := by
    intro t
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hth : HasDerivAt Real.tanh (Real.cosh t ^ (-2 : ℤ)) t := by
      rw [hth_eq]
      have hd := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
      refine hd.congr_deriv ?_
      have hid := Real.cosh_sq_sub_sinh_sq t
      rw [_root_.zpow_neg, zpow_two]
      field_simp [hc]
      linarith
    exact (hasDerivAt_id t).sub hth
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t => (hderiv t).differentiableAt) fun t => ?_
    rw [(hderiv t).deriv]
    have hc1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hsq : 1 ≤ Real.cosh t ^ 2 := by nlinarith
    have hinv : (Real.cosh t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
    rw [_root_.zpow_neg, zpow_two, ← sq]
    linarith
  have hle : g y ≤ g x := hmono hxy
  simp only [g] at hle
  linarith

private theorem tanh_strictMono : StrictMono Real.tanh := by
  have hth_eq : Real.tanh = fun t => Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  refine strictMono_of_deriv_pos (fun t => ?_)
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hth : HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
    rw [hth_eq]
    have hd := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
    refine hd.congr_deriv ?_
    have hid := Real.cosh_sq_sub_sinh_sq t
    field_simp [hc]
    linarith
  rw [hth.deriv]
  positivity

private theorem one_sub_inv_sqrt_le {v : ℝ} (hv : 0 ≤ v) :
    1 - 1 / Real.sqrt (1 + v) ≤ v / 2 := by
  have hr : 1 ≤ Real.sqrt (1 + v) := Real.one_le_sqrt.mpr (by linarith)
  have hr_pos : 0 < Real.sqrt (1 + v) := by linarith
  have hsq : (Real.sqrt (1 + v) - 1) * (Real.sqrt (1 + v) + 1) = v := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith)]
    ring
  have hge2 : 2 ≤ Real.sqrt (1 + v) * (Real.sqrt (1 + v) + 1) := by nlinarith
  have hle : 1 - 1 / Real.sqrt (1 + v) =
      v / (Real.sqrt (1 + v) * (Real.sqrt (1 + v) + 1)) := by
    field_simp [hr_pos.ne', show Real.sqrt (1 + v) + 1 ≠ 0 by positivity]
    linarith
  rw [hle]
  exact div_le_div_of_nonneg_left hv two_pos hge2

/-- Universal downward bias and `O(a^2)` rate for the midpoint Green variance. -/
theorem midpoint_discreteGreen_error_bound (m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    0 < continuumGreenMid T ω -
        discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
          ⟨m, by omega⟩ ⟨m, by omega⟩ ∧
      continuumGreenMid T ω -
          discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
            ⟨m, by omega⟩ ⟨m, by omega⟩ ≤
        (ω ^ 2 * T / 96 + ω * Real.tanh (ω * T / 2) / 16) *
          (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
  set n := 2 * m + 1
  set a := T / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  rw [midpoint_discreteGreen_eq_tanh m hT hω]
  unfold continuumGreenMid
  have hκ_lt : κ < ω := by linarith [(thm_dispersion_bound ha hω).1]
  have hth_lt : Real.tanh (κ * T / 2) < Real.tanh (ω * T / 2) :=
    tanh_strictMono (by nlinarith)
  have hth_pos : 0 < Real.tanh (κ * T / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_of_pos (by positivity)) (Real.cosh_pos _)
  have hrt_gt : 1 < Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [show 0 < ω ^ 2 * a ^ 2 / 4 by positivity])
  have hrt_pos : 0 < Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4) := by linarith
  have hpos_diff : 0 < Real.tanh (ω * T / 2) / (2 * ω) -
      Real.tanh (κ * T / 2) / (2 * ω * Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4)) := by
    have h1 : Real.tanh (κ * T / 2) / (2 * ω * Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4)) <
        Real.tanh (κ * T / 2) / (2 * ω) := by
      refine div_lt_div_of_pos_left hth_pos (by positivity) ?_
      nlinarith
    have h2 : Real.tanh (κ * T / 2) / (2 * ω) < Real.tanh (ω * T / 2) / (2 * ω) :=
      div_lt_div_of_pos_right hth_lt (by positivity)
    linarith
  refine ⟨hpos_diff, ?_⟩
  have hsplit : Real.tanh (ω * T / 2) / (2 * ω) -
      Real.tanh (κ * T / 2) / (2 * ω * Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4)) =
      (Real.tanh (ω * T / 2) - Real.tanh (κ * T / 2)) / (2 * ω) +
        (Real.tanh (κ * T / 2) / (2 * ω)) * (1 - 1 / Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4)) := by
    field_simp [hω.ne', hrt_pos.ne']
    ring
  rw [hsplit]
  have h1 : (Real.tanh (ω * T / 2) - Real.tanh (κ * T / 2)) / (2 * ω) ≤
      (ω ^ 2 * T / 96) * a ^ 2 := by
    have hsub := tanh_sub_le_sub (show κ * T / 2 ≤ ω * T / 2 by nlinarith)
    have hdisp := (thm_dispersion_bound ha hω).2
    have hsub2 : ω * T / 2 - κ * T / 2 ≤ (ω ^ 3 * a ^ 2 / 24) * T / 2 := by nlinarith
    have hdiv : (Real.tanh (ω * T / 2) - Real.tanh (κ * T / 2)) / (2 * ω) ≤
        ((ω ^ 3 * a ^ 2 / 24) * T / 2) / (2 * ω) :=
      div_le_div_of_nonneg_right (hsub.trans hsub2) (by positivity)
    have hsimp : ((ω ^ 3 * a ^ 2 / 24) * T / 2) / (2 * ω) = (ω ^ 2 * T / 96) * a ^ 2 := by
      field_simp [hω.ne']
      ring
    linarith
  have h2 : (Real.tanh (κ * T / 2) / (2 * ω)) * (1 - 1 / Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4)) ≤
      (ω * Real.tanh (ω * T / 2) / 16) * a ^ 2 := by
    have hle_th : Real.tanh (κ * T / 2) / (2 * ω) ≤ Real.tanh (ω * T / 2) / (2 * ω) :=
      div_le_div_of_nonneg_right hth_lt.le (by positivity)
    have hle_rt := one_sub_inv_sqrt_le (show 0 ≤ ω ^ 2 * a ^ 2 / 4 by positivity)
    have hle_rt' : 0 ≤ 1 - 1 / Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4) := by
      have : 1 / Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4) ≤ 1 := by
        rw [div_le_one hrt_pos]; exact hrt_gt.le
      linarith
    have hth_ω : 0 < Real.tanh (ω * T / 2) := by linarith [hth_pos, hth_lt]
    have hmul : (Real.tanh (κ * T / 2) / (2 * ω)) * (1 - 1 / Real.sqrt (1 + ω ^ 2 * a ^ 2 / 4)) ≤
        (Real.tanh (ω * T / 2) / (2 * ω)) * ((ω ^ 2 * a ^ 2 / 4) / 2) :=
      mul_le_mul hle_th hle_rt hle_rt' (div_nonneg hth_ω.le (by positivity))
    have hsimp : (Real.tanh (ω * T / 2) / (2 * ω)) * ((ω ^ 2 * a ^ 2 / 4) / 2) =
        (ω * Real.tanh (ω * T / 2) / 16) * a ^ 2 := by
      field_simp [hω.ne']
      ring
    linarith [hmul, hsimp]
  linarith

/-- Continuum classical midpoint value `(x_a + x_b) / (2 cosh(ω T / 2))`. -/
noncomputable def continuumSaddleMid (T ω xa xb : ℝ) : ℝ :=
  (xa + xb) / (2 * Real.cosh (ω * T / 2))

theorem continuumSaddleMid_eq_sinh {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) (xa xb : ℝ) :
    continuumSaddleMid T ω xa xb =
      (xa + xb) * Real.sinh (ω * T / 2) / Real.sinh (ω * T) := by
  unfold continuumSaddleMid
  rw [show ω * T = 2 * (ω * T / 2) by ring, Real.sinh_two_mul]
  have hsh : Real.sinh (ω * T / 2) ≠ 0 := (sinh_pos_of_pos (by positivity)).ne'
  have hc : Real.cosh (ω * T / 2) ≠ 0 := by linarith [Real.one_le_cosh (ω * T / 2)]
  field_simp [hsh, hc]

/-- Universal upward bias and `O(a^2)` rate for the squared classical midpoint. -/
theorem classicalSaddle_midpoint_sq_bound (m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω)
    (xa xb : ℝ) :
    0 ≤ classicalSaddle (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω xa xb ⟨m, by omega⟩ ^ 2 -
        continuumSaddleMid T ω xa xb ^ 2 ∧
      classicalSaddle (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω xa xb ⟨m, by omega⟩ ^ 2 -
          continuumSaddleMid T ω xa xb ^ 2 ≤
        ((xa + xb) ^ 2 * ω ^ 3 * T * Real.tanh (ω * T / 2) / 96) *
          (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
  set n := 2 * m + 1
  set a := T / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  rw [classicalSaddle_midpoint m hT hω xa xb]
  unfold continuumSaddleMid
  have hκ_lt : κ < ω := by linarith [(thm_dispersion_bound ha hω).1]
  have h1 : (1 / Real.cosh (κ * T / 2)) ^ 2 - (1 / Real.cosh (ω * T / 2)) ^ 2 =
      Real.tanh (ω * T / 2) ^ 2 - Real.tanh (κ * T / 2) ^ 2 := by
    have hch1 := Real.cosh_sq_sub_sinh_sq (ω * T / 2)
    have hch2 := Real.cosh_sq_sub_sinh_sq (κ * T / 2)
    have hc1 : Real.cosh (ω * T / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hc2 : Real.cosh (κ * T / 2) ≠ 0 := (Real.cosh_pos _).ne'
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp [hc1, hc2]
    have hsw : Real.sinh (ω * T / 2) ^ 2 = Real.cosh (ω * T / 2) ^ 2 - 1 := by linarith [hch1]
    have hsk : Real.sinh (κ * T / 2) ^ 2 = Real.cosh (κ * T / 2) ^ 2 - 1 := by linarith [hch2]
    ring_nf at hsw hsk ⊢
    rw [hsw, hsk]
    ring
  have hdiff_eq : ((xa + xb) / (2 * Real.cosh (κ * T / 2))) ^ 2 -
      ((xa + xb) / (2 * Real.cosh (ω * T / 2))) ^ 2 =
      ((xa + xb) ^ 2 / 4) *
        (Real.tanh (ω * T / 2) ^ 2 - Real.tanh (κ * T / 2) ^ 2) := by
    rw [← h1]; ring
  rw [hdiff_eq]
  have hth_κ : 0 < Real.tanh (κ * T / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_of_pos (by positivity)) (Real.cosh_pos _)
  have hth_lt : Real.tanh (κ * T / 2) < Real.tanh (ω * T / 2) :=
    tanh_strictMono (by nlinarith)
  have hsq_nonneg : 0 ≤ Real.tanh (ω * T / 2) ^ 2 - Real.tanh (κ * T / 2) ^ 2 := by nlinarith
  refine ⟨mul_nonneg (by positivity) hsq_nonneg, ?_⟩
  have hfac : Real.tanh (ω * T / 2) ^ 2 - Real.tanh (κ * T / 2) ^ 2 =
      (Real.tanh (ω * T / 2) + Real.tanh (κ * T / 2)) *
        (Real.tanh (ω * T / 2) - Real.tanh (κ * T / 2)) := by ring
  have hsum_le : Real.tanh (ω * T / 2) + Real.tanh (κ * T / 2) ≤ 2 * Real.tanh (ω * T / 2) := by
    linarith
  have hsub := tanh_sub_le_sub (show κ * T / 2 ≤ ω * T / 2 by nlinarith)
  have hdisp := (thm_dispersion_bound ha hω).2
  have hsub2 : Real.tanh (ω * T / 2) - Real.tanh (κ * T / 2) ≤ ω ^ 3 * a ^ 2 * T / 48 := by
    linarith [hsub, show ω * T / 2 - κ * T / 2 ≤ ω ^ 3 * a ^ 2 * T / 48 by nlinarith]
  have hprod : Real.tanh (ω * T / 2) ^ 2 - Real.tanh (κ * T / 2) ^ 2 ≤
      (2 * Real.tanh (ω * T / 2)) * (ω ^ 3 * a ^ 2 * T / 48) := by
    have hth_ω : 0 < Real.tanh (ω * T / 2) := by linarith [hth_κ, hth_lt]
    rw [hfac]
    exact mul_le_mul hsum_le hsub2 (by linarith) (mul_nonneg two_pos.le hth_ω.le)
  have hmul : ((xa + xb) ^ 2 / 4) * (Real.tanh (ω * T / 2) ^ 2 - Real.tanh (κ * T / 2) ^ 2) ≤
      ((xa + xb) ^ 2 / 4) * ((2 * Real.tanh (ω * T / 2)) * (ω ^ 3 * a ^ 2 * T / 48)) :=
    mul_le_mul_of_nonneg_left hprod (by positivity)
  have h1' : ((xa + xb) ^ 2 / 4) * ((2 * Real.tanh (ω * T / 2)) * (ω ^ 3 * a ^ 2 * T / 48)) =
      ((xa + xb) ^ 2 * ω ^ 3 * T * Real.tanh (ω * T / 2) / 96) * a ^ 2 := by ring
  linarith [hmul, h1']

/-- Continuum midpoint observable `⟨φ(T/2)^2⟩_∞ = φ_{cl,∞}(T/2)^2 + G_∞(T/2, T/2)`. -/
noncomputable def canonicalMidpointContinuum (T ω xa xb : ℝ) : ℝ :=
  continuumSaddleMid T ω xa xb ^ 2 + continuumGreenMid T ω

/-- Global `O(a^2)` convergence rate for the canonical midpoint observable `⟨φ(T/2)^2⟩_{2m+1}`. -/
theorem canonicalMidpointExpectation_error_bound (m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω)
    (xa xb : ℝ) :
    |canonicalMidpointExpectation m T ω xa xb - canonicalMidpointContinuum T ω xa xb| ≤
      ((xa + xb) ^ 2 * ω ^ 3 * T * Real.tanh (ω * T / 2) / 96 +
        (ω ^ 2 * T / 96 + ω * Real.tanh (ω * T / 2) / 16)) *
        (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
  set n := 2 * m + 1
  set a := T / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  rw [canonicalMidpointExpectation_eq m hT hω xa xb,
    classicalSaddle_eq_discreteGreen_mulVec n ha hω xa xb]
  unfold canonicalMidpointContinuum
  have hcl := classicalSaddle_midpoint_sq_bound m hT hω xa xb
  have hth_ω_pos : 0 < Real.tanh (ω * T / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_of_pos (by positivity)) (Real.cosh_pos _)
  have hgr := midpoint_discreteGreen_error_bound m hT hω
  set dcl := classicalSaddle n a ω xa xb ⟨m, by omega⟩ ^ 2 - continuumSaddleMid T ω xa xb ^ 2
  set dgr := continuumGreenMid T ω - discreteGreen n a ω ⟨m, by omega⟩ ⟨m, by omega⟩
  have heq : classicalSaddle n a ω xa xb ⟨m, by omega⟩ ^ 2 +
        discreteGreen n a ω ⟨m, by omega⟩ ⟨m, by omega⟩ -
      (continuumSaddleMid T ω xa xb ^ 2 + continuumGreenMid T ω) = dcl - dgr := by
    simp only [dcl, dgr]; ring
  rw [heq, abs_le]
  have hc1 : 0 ≤ (xa + xb) ^ 2 * ω ^ 3 * T * Real.tanh (ω * T / 2) / 96 * a ^ 2 := by
    have := hth_ω_pos.le; positivity
  have hc2 : 0 ≤ (ω ^ 2 * T / 96 + ω * Real.tanh (ω * T / 2) / 16) * a ^ 2 := by
    have := hth_ω_pos.le; positivity
  constructor <;> linarith [hcl.1, hcl.2, hgr.1, hgr.2, hc1, hc2]

theorem canonicalMidpointExpectation_lt_continuum_of_sum_zero (m : ℕ) {T ω : ℝ}
    (hT : 0 < T) (hω : 0 < ω) {xa xb : ℝ} (hsum : xa + xb = 0) :
    canonicalMidpointExpectation m T ω xa xb < canonicalMidpointContinuum T ω xa xb := by
  set n := 2 * m + 1
  set a := T / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  rw [canonicalMidpointExpectation_eq m hT hω xa xb,
    classicalSaddle_eq_discreteGreen_mulVec n ha hω xa xb,
    classicalSaddle_midpoint m hT hω xa xb]
  unfold canonicalMidpointContinuum continuumSaddleMid
  rw [hsum, zero_div, zero_div, zero_pow two_ne_zero, zero_add, zero_add]
  linarith [(midpoint_discreteGreen_error_bound m hT hω).1]

/-- Exact diagonal reflection symmetry of `G_N`: `(G_N)_{j,j} = (G_N)_{N - 1 - j, N - 1 - j}`. -/
theorem discreteGreen_diag_symm (n : ℕ) (a ω : ℝ) (j : Fin n) :
    discreteGreen n a ω j j =
      discreteGreen n a ω ⟨n - 1 - j.1, by omega⟩ ⟨n - 1 - j.1, by omega⟩ := by
  unfold discreteGreen
  simp only [min_self, max_self]
  have h1 : (n : ℝ) - ((n - 1 - j.1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
    have hle1 : j.1 ≤ n - 1 := by omega
    have hle2 : 1 ≤ n := by omega
    zify [hle1, hle2]
    ring
  have h2 : ((n - 1 - j.1 : ℕ) : ℝ) + 1 = (n : ℝ) - (j.1 : ℝ) := by
    have hle1 : j.1 ≤ n - 1 := by omega
    have hle2 : 1 ≤ n := by omega
    zify [hle1, hle2]
    ring
  rw [h1, h2]
  ring

theorem discreteGreen_mid_floor_eq {n : ℕ} (hn : 1 ≤ n) (a ω : ℝ) :
    discreteGreen n a ω ⟨(n - 1) / 2, by omega⟩ ⟨(n - 1) / 2, by omega⟩ =
      discreteGreen n a ω ⟨n / 2, by omega⟩ ⟨n / 2, by omega⟩ := by
  have hsym := discreteGreen_diag_symm n a ω ⟨(n - 1) / 2, by omega⟩
  have hidx : n - 1 - (n - 1) / 2 = n / 2 := by omega
  simpa only [hidx] using hsym

/-- Combined universal `O(a^2)` convergence rates and midpoint symmetry (`thm:continuum-limit`). -/
theorem thm_harmonic_rates (N m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) (xa xb : ℝ) :
    (continuumPrefactor T ω < discretePrefactor N (T / ((N : ℝ) + 1)) ω ∧
      Real.log (discretePrefactor N (T / ((N : ℝ) + 1)) ω / continuumPrefactor T ω) <
        (ω ^ 2 / 16 + ω ^ 3 * T * (Real.cosh (ω * T) / Real.sinh (ω * T)) / 48) *
          (T / ((N : ℝ) + 1)) ^ 2) ∧
      (0 < continuumGreenMid T ω -
          discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
            ⟨m, by omega⟩ ⟨m, by omega⟩ ∧
        continuumGreenMid T ω -
            discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
              ⟨m, by omega⟩ ⟨m, by omega⟩ ≤
          (ω ^ 2 * T / 96 + ω * Real.tanh (ω * T / 2) / 16) *
            (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2) ∧
      (0 ≤ classicalSaddle (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω xa xb
            ⟨m, by omega⟩ ^ 2 - continuumSaddleMid T ω xa xb ^ 2 ∧
        classicalSaddle (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω xa xb
              ⟨m, by omega⟩ ^ 2 - continuumSaddleMid T ω xa xb ^ 2 ≤
          ((xa + xb) ^ 2 * ω ^ 3 * T * Real.tanh (ω * T / 2) / 96) *
            (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2) ∧
      |canonicalMidpointExpectation m T ω xa xb - canonicalMidpointContinuum T ω xa xb| ≤
        ((xa + xb) ^ 2 * ω ^ 3 * T * Real.tanh (ω * T / 2) / 96 +
          (ω ^ 2 * T / 96 + ω * Real.tanh (ω * T / 2) / 16)) *
          (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2 ∧
      (∀ (n : ℕ) (hn : 1 ≤ n) (a : ℝ),
        discreteGreen n a ω ⟨(n - 1) / 2, by omega⟩ ⟨(n - 1) / 2, by omega⟩ =
          discreteGreen n a ω ⟨n / 2, by omega⟩ ⟨n / 2, by omega⟩) :=
  ⟨⟨discretePrefactor_gt_continuum N hT hω,
      (log_discretePrefactor_div_continuum_bound N hT hω).2⟩,
    midpoint_discreteGreen_error_bound m hT hω,
    classicalSaddle_midpoint_sq_bound m hT hω xa xb,
    canonicalMidpointExpectation_error_bound m hT hω xa xb,
    fun _ hn a => discreteGreen_mid_floor_eq hn a ω⟩

end

end BotgeAnalysisLean
