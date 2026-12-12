/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3LieCharts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Open Weyl Alcove, Flag Manifold Parametrization, and Conjugation Chart on `SU(3)`

Constructs the explicit conjugation chart `su3ConjChart : (Fin 8 → ℝ) → SU3` combining:
1. The open Weyl alcove `su3WeylAlcove = {(θ₁, θ₂) | θ₁ < θ₂ ∧ θ₁ + 2 θ₂ < 0 ∧ -2π < 2 θ₁ + θ₂}`
   and its closed triangle `su3WeylAlcoveClosed`, proving strict spectral injectivity and
   surjectivity of conjugation onto `su3WeylAlcoveClosed`.
2. The 6-parameter flag chart `su3FlagQ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → SU3` with positive real
   first-row entries on columns 0–1 and column-2 phase determined by `det Q = 1`.
3. Global injectivity `injOn_su3ConjChart` on the open domain `su3ChartOpen`, and full
   surjectivity `surjOn_su3ConjChart_compact` of the compact polytope `su3ChartCompact` onto `SU3`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix Topology

/-! ### Open and Closed Weyl Alcove on `SU(3)` -/

/-- Open fundamental Weyl alcove `{(θ₁, θ₂) | θ₁ < θ₂ < -(θ₁ + θ₂) < θ₁ + 2π}`. -/
def su3WeylAlcove : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧ p.1 + 2 * p.2 < 0 ∧ -2 * Real.pi < 2 * p.1 + p.2}

/-- Closed fundamental Weyl alcove `{(θ₁, θ₂) | θ₁ ≤ θ₂ ≤ -(θ₁ + θ₂) ≤ θ₁ + 2π}`. -/
def su3WeylAlcoveClosed : Set (ℝ × ℝ) :=
  {p | p.1 ≤ p.2 ∧ p.1 + 2 * p.2 ≤ 0 ∧ -2 * Real.pi ≤ 2 * p.1 + p.2}

theorem isOpen_su3WeylAlcove : IsOpen su3WeylAlcove := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
  have h2 : IsOpen {p : ℝ × ℝ | p.1 + 2 * p.2 < 0} :=
    isOpen_lt (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | -2 * Real.pi < 2 * p.1 + p.2} :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_fst).add continuous_snd)
  have heq : su3WeylAlcove =
      ({p : ℝ × ℝ | p.1 < p.2} ∩ {p : ℝ × ℝ | p.1 + 2 * p.2 < 0}) ∩
        {p : ℝ × ℝ | -2 * Real.pi < 2 * p.1 + p.2} := by
    ext p; simp only [su3WeylAlcove, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact (h1.inter h2).inter h3

theorem su3WeylAlcove_subset_closed : su3WeylAlcove ⊆ su3WeylAlcoveClosed :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1.le, h2.le, h3.le⟩

theorem su3VandermondeSq_pos_of_mem_alcove {p : ℝ × ℝ} (hp : p ∈ su3WeylAlcove) :
    0 < su3VandermondeSq p.1 p.2 := by
  rcases hp with ⟨h1, h2, h3⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < (p.2 - p.1) / 2 ∧ (p.2 - p.1) / 2 < Real.pi := ⟨by linarith, by linarith⟩
  have hb : -Real.pi < (2 * p.2 + p.1) / 2 ∧ (2 * p.2 + p.1) / 2 < 0 := ⟨by linarith, by linarith⟩
  have hc : -Real.pi < (2 * p.1 + p.2) / 2 ∧ (2 * p.1 + p.2) / 2 < 0 := ⟨by linarith, by linarith⟩
  have hsa : Real.sin ((p.1 - p.2) / 2) ≠ 0 := by
    have hs : 0 < Real.sin ((p.2 - p.1) / 2) := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
    have hneg : (p.1 - p.2) / 2 = -((p.2 - p.1) / 2) := by ring
    rw [hneg, Real.sin_neg]
    linarith
  have hsb : Real.sin ((2 * p.2 + p.1) / 2) ≠ 0 :=
    (Real.sin_neg_of_neg_of_neg_pi_lt hb.2 hb.1).ne
  have hsc : Real.sin ((2 * p.1 + p.2) / 2) ≠ 0 :=
    (Real.sin_neg_of_neg_of_neg_pi_lt hc.2 hc.1).ne
  unfold su3VandermondeSq
  have h1sq : 0 < Real.sin ((p.1 - p.2) / 2) ^ 2 := sq_pos_of_ne_zero hsa
  have h2sq : 0 < Real.sin ((2 * p.2 + p.1) / 2) ^ 2 := sq_pos_of_ne_zero hsb
  have h3sq : 0 < Real.sin ((2 * p.1 + p.2) / 2) ^ 2 := sq_pos_of_ne_zero hsc
  positivity

private theorem exp_I_eq_iff (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ)) ↔
      ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, one_mul,
      mul_zero, zero_add] at him
    simpa [mul_comm, mul_left_comm, mul_assoc] using him
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private theorem su3Diag_diag_entries (θ₁ θ₂ : ℝ) :
    (su3Diag θ₁ θ₂).mat 0 0 = Complex.exp (Complex.I * θ₁) ∧
      (su3Diag θ₁ θ₂).mat 1 1 = Complex.exp (Complex.I * θ₂) ∧
      (su3Diag θ₁ θ₂).mat 2 2 = Complex.exp (Complex.I * (-(θ₁ + θ₂) : ℝ)) := by
  refine ⟨by simp [su3Diag, SU3.mat], by simp [su3Diag, SU3.mat], ?_⟩
  simp only [su3Diag, SU3.mat, Matrix.diagonal_apply_eq, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  congr 1; push_cast; ring

theorem su3Diag_entries_pairwise_ne {p : ℝ × ℝ} (hp : p ∈ su3WeylAlcove) :
    ∀ i j : Fin 3, i ≠ j → (su3Diag p.1 p.2).mat i i ≠ (su3Diag p.1 p.2).mat j j := by
  have hv := su3VandermondeSq_pos_of_mem_alcove hp
  rw [su3VandermondeSq_eq_normSq] at hv
  have hne : (Complex.exp (Complex.I * p.1) - Complex.exp (Complex.I * p.2)) *
      (Complex.exp (Complex.I * p.2) - Complex.exp (-Complex.I * (p.1 + p.2))) *
      (Complex.exp (-Complex.I * (p.1 + p.2)) - Complex.exp (Complex.I * p.1)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
  have h12 : Complex.exp (Complex.I * p.1) ≠ Complex.exp (Complex.I * p.2) :=
    sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have h23 : Complex.exp (Complex.I * p.2) ≠ Complex.exp (-Complex.I * (p.1 + p.2)) :=
    sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have h31 : Complex.exp (-Complex.I * (p.1 + p.2)) ≠ Complex.exp (Complex.I * p.1) :=
    sub_ne_zero.mp (right_ne_zero_of_mul hne)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa [su3Diag, SU3.mat] using h12
  · simpa [su3Diag, SU3.mat, neg_mul] using h31.symm
  · simpa [su3Diag, SU3.mat] using h12.symm
  · exact absurd rfl hij
  · simpa [su3Diag, SU3.mat, neg_mul] using h23
  · simpa [su3Diag, SU3.mat, neg_mul] using h31
  · simpa [su3Diag, SU3.mat, neg_mul] using h23.symm
  · exact absurd rfl hij

/-- Spectral uniqueness on `su3WeylAlcove`: two elements of `su3WeylAlcove` whose diagonal
`SU(3)` matrices are conjugate in `SU(3)` must be equal. -/
theorem su3WeylAlcove_eq_of_conj {p q : ℝ × ℝ} (hp : p ∈ su3WeylAlcove) (hq : q ∈ su3WeylAlcove)
    {R : SU3} (hR : R * su3Diag p.1 p.2 * R⁻¹ = su3Diag q.1 q.2) : p = q := by
  set a : Fin 3 → ℝ := ![p.1, p.2, -(p.1 + p.2)]
  set b : Fin 3 → ℝ := ![q.1, q.2, -(q.1 + q.2)]
  have ha_ord : a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 0 + 2 * Real.pi := by
    rcases hp with ⟨h1, h2, h3⟩; dsimp [a]; exact ⟨h1, by linarith, by linarith⟩
  have hb_ord : b 0 < b 1 ∧ b 1 < b 2 ∧ b 2 < b 0 + 2 * Real.pi := by
    rcases hq with ⟨h1, h2, h3⟩; dsimp [b]; exact ⟨h1, by linarith, by linarith⟩
  have hchar : ∀ z : ℂ,
      (z - Complex.exp (Complex.I * a 0)) * (z - Complex.exp (Complex.I * a 1)) *
        (z - Complex.exp (Complex.I * a 2)) =
      (z - Complex.exp (Complex.I * b 0)) * (z - Complex.exp (Complex.I * b 1)) *
        (z - Complex.exp (Complex.I * b 2)) := by
    intro z
    have hdet_eq : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (su3Diag p.1 p.2).mat).det =
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (su3Diag q.1 q.2).mat).det := by
      have hconj : z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (su3Diag q.1 q.2).mat =
          R.mat * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (su3Diag p.1 p.2).mat) * R.matᴴ := by
        rw [← hR, SU3.mat_mul, SU3.mat_mul, SU3.mat_inv, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, R.mul_conjTranspose_self]
      rw [hconj, Matrix.det_mul, Matrix.det_mul, ← SU3.mat_inv, R.det_eq_one, R⁻¹.det_eq_one,
        one_mul, mul_one]
    have hdiag_det : ∀ x y : ℝ,
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (su3Diag x y).mat).det =
          (z - Complex.exp (Complex.I * x)) * (z - Complex.exp (Complex.I * y)) *
            (z - Complex.exp (Complex.I * (-(x + y) : ℝ))) := by
      intro x y
      have hmat : z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (su3Diag x y).mat =
          Matrix.diagonal ![z - Complex.exp (Complex.I * x), z - Complex.exp (Complex.I * y),
            z - Complex.exp (Complex.I * (-(x + y) : ℝ))] := by
        ext i j
        have hd := su3Diag_diag_entries x y
        fin_cases i <;> fin_cases j <;> simp [su3Diag, SU3.mat]
        congr 2; ring
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
      simp [mul_assoc]
    have hEq := (hdiag_det p.1 p.2).symm.trans (hdet_eq.trans (hdiag_det q.1 q.2))
    simpa [a, b] using hEq
  have hmem : ∀ j : Fin 3, ∃ i : Fin 3,
      Complex.exp (Complex.I * b j) = Complex.exp (Complex.I * a i) := by
    intro j
    have hz := hchar (Complex.exp (Complex.I * b j))
    have h0 : (Complex.exp (Complex.I * b j) - Complex.exp (Complex.I * b 0)) *
        (Complex.exp (Complex.I * b j) - Complex.exp (Complex.I * b 1)) *
        (Complex.exp (Complex.I * b j) - Complex.exp (Complex.I * b 2)) = 0 := by
      fin_cases j <;> simp
    rw [h0] at hz
    rcases mul_eq_zero.mp hz with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨0, sub_eq_zero.mp h1⟩
      · exact ⟨1, sub_eq_zero.mp h2⟩
    · exact ⟨2, sub_eq_zero.mp h3⟩
  have hstep : ∀ (x y : ℝ) (k : ℤ), x < y → y < x + 2 * Real.pi →
      (∃ m : ℤ, y = a 0 + m * (2 * Real.pi)) ∨
      (∃ m : ℤ, y = a 1 + m * (2 * Real.pi)) ∨
      (∃ m : ℤ, y = a 2 + m * (2 * Real.pi)) →
      (x = a 0 + k * (2 * Real.pi) →
        y = a 1 + k * (2 * Real.pi) ∨ y = a 2 + k * (2 * Real.pi)) ∧
      (x = a 1 + k * (2 * Real.pi) →
        y = a 2 + k * (2 * Real.pi) ∨ y = a 0 + (k + 1 : ℤ) * (2 * Real.pi)) ∧
      (x = a 2 + k * (2 * Real.pi) →
        y = a 0 + (k + 1 : ℤ) * (2 * Real.pi) ∨ y = a 1 + (k + 1 : ℤ) * (2 * Real.pi)) := by
    intro x y k hxy hyx hy_mem
    have hpi : 0 < Real.pi := Real.pi_pos
    have hint_eq : ∀ (u v : ℝ) (m n : ℤ), u < v → v < u + 2 * Real.pi →
        u + (n : ℝ) * (2 * Real.pi) < v + (m : ℝ) * (2 * Real.pi) →
        v + (m : ℝ) * (2 * Real.pi) < u + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi → m = n := by
      intro u v m n huv hvu hlt1 hlt2
      have h1 : ((n : ℝ) - 1) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
      have h2 : (m : ℝ) * (2 * Real.pi) < ((n : ℝ) + 1) * (2 * Real.pi) := by linarith
      have h1' : (n : ℝ) - 1 < (m : ℝ) := lt_of_mul_lt_mul_right h1 (by positivity)
      have h2' : (m : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_right h2 (by positivity)
      have h1z : n - 1 < m := by exact_mod_cast h1'
      have h2z : m < n + 1 := by exact_mod_cast h2'
      omega
    have hself_ne : ∀ (u : ℝ) (m n : ℤ),
        u + (n : ℝ) * (2 * Real.pi) < u + (m : ℝ) * (2 * Real.pi) →
        u + (m : ℝ) * (2 * Real.pi) < u + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi → False := by
      intro u m n h1 h2
      have h1' : (n : ℝ) < (m : ℝ) :=
        lt_of_mul_lt_mul_right (by linarith : (n : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi))
          (by positivity)
      have h2' : (m : ℝ) < (n : ℝ) + 1 :=
        lt_of_mul_lt_mul_right
          (by linarith : (m : ℝ) * (2 * Real.pi) < ((n : ℝ) + 1) * (2 * Real.pi)) (by positivity)
      have h1z : n < m := by exact_mod_cast h1'
      have h2z : m < n + 1 := by exact_mod_cast h2'
      omega
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
    · subst hx
      rcases hy_mem with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact False.elim (hself_ne (a 0) m k hxy hyx)
      · left; rw [hint_eq (a 0) (a 1) m k ha_ord.1 (by linarith) hxy hyx]
      · right; rw [hint_eq (a 0) (a 2) m k (by linarith) ha_ord.2.2 hxy hyx]
    · subst hx
      rcases hy_mem with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · right
        have h1 : a 1 + (k : ℝ) * (2 * Real.pi) <
            (a 0 + 2 * Real.pi) + ((m - 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
        have h2 : (a 0 + 2 * Real.pi) + ((m - 1 : ℤ) : ℝ) * (2 * Real.pi) <
            a 1 + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; linarith
        have hm := hint_eq (a 1) (a 0 + 2 * Real.pi) (m - 1) k (by linarith) (by linarith) h1 h2
        have hmeq : m = k + 1 := by omega
        rw [hmeq]
      · exact False.elim (hself_ne (a 1) m k hxy hyx)
      · left; rw [hint_eq (a 1) (a 2) m k ha_ord.2.1 (by linarith) hxy hyx]
    · subst hx
      rcases hy_mem with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have h1 : a 2 + (k : ℝ) * (2 * Real.pi) <
            (a 0 + 2 * Real.pi) + ((m - 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
        have h2 : (a 0 + 2 * Real.pi) + ((m - 1 : ℤ) : ℝ) * (2 * Real.pi) <
            a 2 + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; linarith
        have hm := hint_eq (a 2) (a 0 + 2 * Real.pi) (m - 1) k ha_ord.2.2 (by linarith) h1 h2
        have hmeq : m = k + 1 := by omega
        rw [hmeq]
      · right
        have h1 : a 2 + (k : ℝ) * (2 * Real.pi) <
            (a 1 + 2 * Real.pi) + ((m - 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
        have h2 : (a 1 + 2 * Real.pi) + ((m - 1 : ℤ) : ℝ) * (2 * Real.pi) <
            a 2 + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; linarith
        have hm := hint_eq (a 2) (a 1 + 2 * Real.pi) (m - 1) k (by linarith) (by linarith) h1 h2
        have hmeq : m = k + 1 := by omega
        rw [hmeq]
      · exact False.elim (hself_ne (a 2) m k hxy hyx)
  have hmem_or : ∀ j : Fin 3,
      (∃ m : ℤ, b j = a 0 + m * (2 * Real.pi)) ∨
      (∃ m : ℤ, b j = a 1 + m * (2 * Real.pi)) ∨
      (∃ m : ℤ, b j = a 2 + m * (2 * Real.pi)) := fun j => by
    rcases hmem j with ⟨i, hi⟩
    rw [exp_I_eq_iff] at hi
    fin_cases i
    · left; exact hi
    · right; left; exact hi
    · right; right; exact hi
  have hsum_a : a 0 + a 1 + a 2 = 0 := by simp [a]
  have hsum_b : b 0 + b 1 + b 2 = 0 := by simp [b]
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  rcases hmem_or 0 with ⟨k, hb0⟩ | ⟨k, hb0⟩ | ⟨k, hb0⟩
  · have h1 := (hstep (b 0) (b 1) k hb_ord.1 (by linarith) (hmem_or 1)).1 hb0
    have h2 := (hstep (b 0) (b 2) k (by linarith) hb_ord.2.2 (hmem_or 2)).1 hb0
    rcases h1 with hb1 | hb1 <;> rcases h2 with hb2 | hb2
    · linarith
    · have hk : (3 * k : ℤ) = 0 := by
        have hr : ((3 * k : ℤ) : ℝ) * (2 * Real.pi) = 0 := by push_cast; linarith
        exact_mod_cast (mul_eq_zero.mp hr).resolve_right hpi_ne
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Int.cast_zero, zero_mul, add_zero] at hb0 hb1
      exact Prod.ext (by simpa [a, b] using hb0.symm) (by simpa [a, b] using hb1.symm)
    · linarith
    · linarith
  · have h1 := (hstep (b 0) (b 1) k hb_ord.1 (by linarith) (hmem_or 1)).2.1 hb0
    have h2 := (hstep (b 0) (b 2) k (by linarith) hb_ord.2.2 (hmem_or 2)).2.1 hb0
    rcases h1 with hb1 | hb1 <;> rcases h2 with hb2 | hb2
    · linarith
    · have hk : (3 * k + 1 : ℤ) = 0 := by
        have hr : ((3 * k + 1 : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
          push_cast at hb0 hb1 hb2 ⊢; linarith
        exact_mod_cast (mul_eq_zero.mp hr).resolve_right hpi_ne
      omega
    · push_cast at hb0 hb1 hb2; linarith
    · linarith
  · have h1 := (hstep (b 0) (b 1) k hb_ord.1 (by linarith) (hmem_or 1)).2.2 hb0
    have h2 := (hstep (b 0) (b 2) k (by linarith) hb_ord.2.2 (hmem_or 2)).2.2 hb0
    rcases h1 with hb1 | hb1 <;> rcases h2 with hb2 | hb2
    · linarith
    · have hk : (3 * k + 2 : ℤ) = 0 := by
        have hr : ((3 * k + 2 : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
          push_cast at hb0 hb1 hb2 ⊢; linarith
        exact_mod_cast (mul_eq_zero.mp hr).resolve_right hpi_ne
      omega
    · linarith
    · linarith

/-- Signed permutation matrices in `SU(3)` realizing all 6 permutations of diagonal entries. -/
private noncomputable def su3Swap01 : SU3 :=
  ⟨⟨!![0, 1, 0; -1, 0, 0; 0, 0, 1], by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]⟩, by
    change (!![(0 : ℂ), 1, 0; -1, 0, 0; 0, 0, 1]).det = 1
    rw [Matrix.det_fin_three]; simp⟩

private noncomputable def su3Swap12 : SU3 :=
  ⟨⟨!![1, 0, 0; 0, 0, 1; 0, -1, 0], by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]⟩, by
    change (!![(1 : ℂ), 0, 0; 0, 0, 1; 0, -1, 0]).det = 1
    rw [Matrix.det_fin_three]; simp⟩

private noncomputable def su3CycleLeft : SU3 :=
  ⟨⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]⟩, by
    change (!![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0]).det = 1
    rw [Matrix.det_fin_three]; simp⟩

private theorem su3Diag_conj_swap01 (a b : ℝ) :
    su3Swap01 * su3Diag a b * su3Swap01⁻¹ = su3Diag b a := by
  apply SU3.ext; simp only [SU3.mat_mul, SU3.mat_inv]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su3Swap01, su3Diag, SU3.mat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, add_comm]

private theorem su3Diag_conj_swap12 (a b : ℝ) :
    su3Swap12 * su3Diag a b * su3Swap12⁻¹ = su3Diag a (-(a + b)) := by
  apply SU3.ext; simp only [SU3.mat_mul, SU3.mat_inv]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su3Swap12, su3Diag, SU3.mat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three]
  congr 1; ring

private theorem su3Diag_conj_cycleLeft (a b : ℝ) :
    su3CycleLeft * su3Diag a b * su3CycleLeft⁻¹ = su3Diag b (-(a + b)) := by
  apply SU3.ext; simp only [SU3.mat_mul, SU3.mat_inv]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su3CycleLeft, su3Diag, SU3.mat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three]
  congr 1; ring

private theorem su3Diag_add_two_pi_int (a b : ℝ) (k₁ k₂ : ℤ) :
    su3Diag (a + k₁ * (2 * Real.pi)) (b + k₂ * (2 * Real.pi)) = su3Diag a b := by
  apply SU3.ext; ext i j
  have hexp : ∀ (x : ℝ) (k : ℤ),
      Complex.exp (Complex.I * ((x + k * (2 * Real.pi) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) := fun x k => by
    rw [exp_I_eq_iff]; exact ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · simpa [su3Diag, SU3.mat] using hexp a k₁
  · simp [su3Diag, SU3.mat]
  · simp [su3Diag, SU3.mat]
  · simp [su3Diag, SU3.mat]
  · simpa [su3Diag, SU3.mat] using hexp b k₂
  · simp [su3Diag, SU3.mat]
  · simp [su3Diag, SU3.mat]
  · simp [su3Diag, SU3.mat]
  · simp only [su3Diag, SU3.mat, Matrix.diagonal_apply_eq]
    change Complex.exp (-Complex.I * (((a + (k₁ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) +
        ((b + (k₂ : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ)))
    have h3 : -Complex.I * (((a + (k₁ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) +
        ((b + (k₂ : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
        Complex.I * (((-(a + b) + (-(k₁ + k₂) : ℤ) * (2 * Real.pi) : ℝ)) : ℂ) := by
      push_cast; ring
    have h4 : -Complex.I * ((a : ℂ) + (b : ℂ)) = Complex.I * ((-(a + b) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h3, h4]; exact hexp (-(a + b)) (-(k₁ + k₂))

/-- Every `U : SU3` is conjugate in `SU(3)` to `su3Diag p.1 p.2` for some
`p ∈ su3WeylAlcoveClosed`. -/
theorem SU3.exists_conj_su3Diag_alcove (U : SU3) :
    ∃ (Q : SU3) (p : ℝ × ℝ), p ∈ su3WeylAlcoveClosed ∧ Q * su3Diag p.1 p.2 * Q⁻¹ = U := by
  obtain ⟨Q₀, α, β, hQ₀⟩ := U.exists_conj_su3Diag
  have hU0 : Q₀⁻¹ * su3Diag α β * (Q₀⁻¹)⁻¹ = U := by
    calc
      Q₀⁻¹ * su3Diag α β * (Q₀⁻¹)⁻¹ = Q₀⁻¹ * (Q₀ * U * Q₀⁻¹) * Q₀ := by rw [hQ₀, inv_inv]
      _ = U := by group
  have hpi : 0 < 2 * Real.pi := by positivity
  let wrap : ℝ → ℝ := fun t => t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have hwrap_mem : ∀ t : ℝ, 0 ≤ wrap t ∧ wrap t < 2 * Real.pi := fun t => by
    have h1 := Int.floor_le (t / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
    dsimp [wrap]
    constructor
    · have : (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ t / (2 * Real.pi) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 hpi.le
      rw [div_mul_cancel₀ _ hpi.ne'] at this; linarith
    · have : t / (2 * Real.pi) * (2 * Real.pi) < ((⌊t / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right h2 hpi
      rw [div_mul_cancel₀ _ hpi.ne'] at this; linarith
  let u₁ : ℝ := wrap α
  let u₂ : ℝ := wrap β
  let u₃ : ℝ := wrap (-(α + β))
  have hu1 := hwrap_mem α
  have hu2 := hwrap_mem β
  have hu3 := hwrap_mem (-(α + β))
  have hsum_int : ∃ m : ℤ, u₁ + u₂ + u₃ = (m : ℝ) * (2 * Real.pi) := by
    refine ⟨-(⌊α / (2 * Real.pi)⌋ + ⌊β / (2 * Real.pi)⌋ + ⌊-(α + β) / (2 * Real.pi)⌋), ?_⟩
    dsimp [u₁, u₂, u₃, wrap]; push_cast; ring
  have hperm_sort : ∀ (x y z : ℝ),
      (∃ R : SU3, R * su3Diag x y * R⁻¹ = su3Diag α β) →
      x + y + z = u₁ + u₂ + u₃ →
      0 ≤ x ∧ x < 2 * Real.pi → 0 ≤ y ∧ y < 2 * Real.pi → 0 ≤ z ∧ z < 2 * Real.pi →
      ∃ (R' : SU3) (v₁ v₂ v₃ : ℝ),
        R' * su3Diag v₁ v₂ * R'⁻¹ = su3Diag α β ∧
        v₁ + v₂ + v₃ = u₁ + u₂ + u₃ ∧
        0 ≤ v₁ ∧ v₁ ≤ v₂ ∧ v₂ ≤ v₃ ∧ v₃ < 2 * Real.pi := by
    intro x y z ⟨R, hR⟩ hsum hx hy hz
    have hdiag_eq : ∀ a b c : ℝ, a + b + c = u₁ + u₂ + u₃ →
        su3Diag a b = su3Diag a b := fun _ _ _ _ => rfl
    have hswap12_real : ∀ a b c : ℝ, a + b + c = u₁ + u₂ + u₃ →
        su3Swap12 * su3Diag a b * su3Swap12⁻¹ = su3Diag a c := by
      intro a b c habc
      rw [su3Diag_conj_swap12]
      rcases hsum_int with ⟨m, hm⟩
      have hc : -(a + b) = c + (-m : ℤ) * (2 * Real.pi) := by push_cast; linarith
      rw [hc]
      simpa using su3Diag_add_two_pi_int a c 0 (-m)
    -- Sort (x, y) first, then bubble z into place
    have h1 : ∃ R1 x1 y1, R1 * su3Diag x1 y1 * R1⁻¹ = su3Diag α β ∧
        x1 + y1 + z = u₁ + u₂ + u₃ ∧ 0 ≤ x1 ∧ x1 ≤ y1 ∧ y1 < 2 * Real.pi := by
      by_cases hxy : x ≤ y
      · exact ⟨R, x, y, hR, hsum, hx.1, hxy, hy.2⟩
      · refine ⟨R * su3Swap01, y, x, ?_, by linarith, hy.1, le_of_not_ge hxy, hx.2⟩
        calc
          (R * su3Swap01) * su3Diag y x * (R * su3Swap01)⁻¹
              = R * (su3Swap01 * su3Diag y x * su3Swap01⁻¹) * R⁻¹ := by group
          _ = R * su3Diag x y * R⁻¹ := by rw [su3Diag_conj_swap01]
          _ = su3Diag α β := hR
    rcases h1 with ⟨R1, x1, y1, hR1, hsum1, hx1_0, hx1y1, hy1_2⟩
    by_cases hyz : y1 ≤ z
    · exact ⟨R1, x1, y1, z, hR1, hsum1, hx1_0, hx1y1, hyz, hz.2⟩
    · have hzy : z ≤ y1 := le_of_not_ge hyz
      by_cases hxz : x1 ≤ z
      · refine ⟨R1 * su3Swap12, x1, z, y1, ?_, by linarith, hx1_0, hxz, hzy, hy1_2⟩
        calc
          (R1 * su3Swap12) * su3Diag x1 z * (R1 * su3Swap12)⁻¹
              = R1 * (su3Swap12 * su3Diag x1 z * su3Swap12⁻¹) * R1⁻¹ := by group
          _ = R1 * su3Diag x1 y1 * R1⁻¹ := by rw [hswap12_real x1 z y1 (by linarith)]
          _ = su3Diag α β := hR1
      · have hzx : z ≤ x1 := le_of_not_ge hxz
        refine ⟨R1 * su3Swap12 * su3Swap01, z, x1, y1, ?_, by linarith, hz.1, hzx, hx1y1, hy1_2⟩
        calc
          (R1 * su3Swap12 * su3Swap01) * su3Diag z x1 * (R1 * su3Swap12 * su3Swap01)⁻¹
              = R1 * (su3Swap12 * (su3Swap01 * su3Diag z x1 * su3Swap01⁻¹) * su3Swap12⁻¹) * R1⁻¹ :=
                by group
          _ = R1 * (su3Swap12 * su3Diag x1 z * su3Swap12⁻¹) * R1⁻¹ := by rw [su3Diag_conj_swap01]
          _ = R1 * su3Diag x1 y1 * R1⁻¹ := by rw [hswap12_real x1 z y1 (by linarith)]
          _ = su3Diag α β := hR1
  have hu_diag : su3Diag u₁ u₂ = su3Diag α β := by
    have h1 : u₁ = α + (-⌊α / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      dsimp [u₁, wrap]; push_cast; ring
    have h2 : u₂ = β + (-⌊β / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      dsimp [u₂, wrap]; push_cast; ring
    rw [h1, h2]
    exact su3Diag_add_two_pi_int α β (-⌊α / (2 * Real.pi)⌋) (-⌊β / (2 * Real.pi)⌋)
  obtain ⟨R', v₁, v₂, v₃, hR', hvsum, hv1_0, hv12, hv23, hv3_2⟩ :=
    hperm_sort u₁ u₂ u₃ ⟨1, by simpa using hu_diag⟩ rfl hu1 hu2 hu3
  rcases hsum_int with ⟨m, hm⟩
  rw [hm] at hvsum
  have hm_ge : (0 : ℤ) ≤ m := by
    have : (0 : ℝ) ≤ (m : ℝ) * (2 * Real.pi) := by linarith
    have : (0 : ℝ) ≤ (m : ℝ) := nonneg_of_mul_nonneg_left this hpi
    exact_mod_cast this
  have hm_lt : m < 3 := by
    have : (m : ℝ) * (2 * Real.pi) < 3 * (2 * Real.pi) := by linarith
    have : (m : ℝ) < 3 := lt_of_mul_lt_mul_right this hpi.le
    exact_mod_cast this
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · refine ⟨Q₀⁻¹ * R', (v₁, v₂), ?_, ?_⟩
    · simp only [Int.cast_zero, zero_mul] at hvsum
      refine ⟨hv12, by linarith, by linarith [Real.pi_pos]⟩
    · calc
        (Q₀⁻¹ * R') * su3Diag v₁ v₂ * (Q₀⁻¹ * R')⁻¹
            = Q₀⁻¹ * (R' * su3Diag v₁ v₂ * R'⁻¹) * (Q₀⁻¹)⁻¹ := by group
        _ = Q₀⁻¹ * su3Diag α β * (Q₀⁻¹)⁻¹ := by rw [hR']
        _ = U := hU0
  · refine ⟨Q₀⁻¹ * R' * su3CycleLeft, (v₃ - 2 * Real.pi, v₁), ?_, ?_⟩
    · simp only [Int.cast_one, one_mul] at hvsum
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [Int.cast_one, one_mul] at hvsum
      have hcyc : su3CycleLeft * su3Diag (v₃ - 2 * Real.pi) v₁ * su3CycleLeft⁻¹ =
          su3Diag v₁ v₂ := by
        rw [su3Diag_conj_cycleLeft]
        have harg : -((v₃ - 2 * Real.pi) + v₁) = v₂ := by linarith
        rw [harg]
      calc
        (Q₀⁻¹ * R' * su3CycleLeft) * su3Diag (v₃ - 2 * Real.pi) v₁ * (Q₀⁻¹ * R' * su3CycleLeft)⁻¹
            = Q₀⁻¹ * (R' * (su3CycleLeft * su3Diag (v₃ - 2 * Real.pi) v₁ * su3CycleLeft⁻¹) * R'⁻¹) *
                (Q₀⁻¹)⁻¹ := by group
        _ = Q₀⁻¹ * (R' * su3Diag v₁ v₂ * R'⁻¹) * (Q₀⁻¹)⁻¹ := by rw [hcyc]
        _ = Q₀⁻¹ * su3Diag α β * (Q₀⁻¹)⁻¹ := by rw [hR']
        _ = U := hU0
  · refine ⟨Q₀⁻¹ * R' * su3CycleLeft⁻¹, (v₂ - 2 * Real.pi, v₃ - 2 * Real.pi), ?_, ?_⟩
    · simp only [Int.cast_ofNat] at hvsum
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [Int.cast_ofNat] at hvsum
      have hcyc : su3CycleLeft⁻¹ * su3Diag (v₂ - 2 * Real.pi) (v₃ - 2 * Real.pi) *
          (su3CycleLeft⁻¹)⁻¹ = su3Diag v₁ v₂ := by
        have hf := su3Diag_conj_cycleLeft v₁ v₂
        have hshift : su3Diag (v₂ - 2 * Real.pi) (v₃ - 2 * Real.pi) = su3Diag v₂ (-(v₁ + v₂)) := by
          have h1 : v₂ - 2 * Real.pi = v₂ + (-1 : ℤ) * (2 * Real.pi) := by push_cast; ring
          have h2 : v₃ - 2 * Real.pi = -(v₁ + v₂) + (1 : ℤ) * (2 * Real.pi) := by
            push_cast; linarith
          rw [h1, h2]
          exact su3Diag_add_two_pi_int v₂ (-(v₁ + v₂)) (-1) 1
        rw [hshift, ← hf]; group
      calc
        (Q₀⁻¹ * R' * su3CycleLeft⁻¹) * su3Diag (v₂ - 2 * Real.pi) (v₃ - 2 * Real.pi) *
            (Q₀⁻¹ * R' * su3CycleLeft⁻¹)⁻¹
            = Q₀⁻¹ * (R' * (su3CycleLeft⁻¹ * su3Diag (v₂ - 2 * Real.pi) (v₃ - 2 * Real.pi) *
                (su3CycleLeft⁻¹)⁻¹) * R'⁻¹) * (Q₀⁻¹)⁻¹ := by group
        _ = Q₀⁻¹ * (R' * su3Diag v₁ v₂ * R'⁻¹) * (Q₀⁻¹)⁻¹ := by rw [hcyc]
        _ = Q₀⁻¹ * su3Diag α β * (Q₀⁻¹)⁻¹ := by rw [hR']
        _ = U := hU0

/-! ### Explicit 6-Parameter Flag Manifold Chart `su3FlagQ` -/

/-- Phase factor `diag(1, e^{i b₁}, e^{i b₂}) ∈ U(3)`. -/
noncomputable def flagD1 (b₁ b₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, Complex.exp (Complex.I * b₁), Complex.exp (Complex.I * b₂)]

/-- Real `(1, 2)`-plane rotation `S₁₂(a₂) ∈ SO(3)`. -/
noncomputable def flagS12 (a₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0;
     0, (Real.cos a₂ : ℂ), -(Real.sin a₂ : ℂ);
     0, (Real.sin a₂ : ℂ), (Real.cos a₂ : ℂ)]

/-- Real `(0, 1)`-plane rotation `S₀₁(a₁) ∈ SO(3)`. -/
noncomputable def flagS01 (a₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Real.cos a₁ : ℂ), (Real.sin a₁ : ℂ), 0;
     -(Real.sin a₁ : ℂ), (Real.cos a₁ : ℂ), 0;
     0, 0, 1]

/-- Complex `(1, 2)`-plane block `T₁₂(a₃, b₃) ∈ U(3)` with `det = e^{i b₃}`. -/
noncomputable def flagT12 (a₃ b₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0;
     0, (Real.cos a₃ : ℂ), -(Real.sin a₃ : ℂ);
     0, Complex.exp (Complex.I * b₃) * (Real.sin a₃ : ℂ),
        Complex.exp (Complex.I * b₃) * (Real.cos a₃ : ℂ)]

/-- Column-2 determinant-normalizing phase `diag(1, 1, e^{-i g}) ∈ U(3)`. -/
noncomputable def flagD3 (g : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 1, Complex.exp (-Complex.I * g)]

/-- Underlying `3 × 3` matrix of the 6-parameter flag chart `Q(a₁, a₂, b₁, b₂, a₃, b₃)`. -/
noncomputable def su3FlagMat (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  flagD1 b₁ b₂ * flagS12 a₂ * flagS01 a₁ * flagT12 a₃ b₃ * flagD3 (b₁ + b₂ + b₃)

theorem exp_I_mul_conj_mul (t : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ))) *
      Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : (starRingEnd ℂ) (Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) = 0 := by
    simp [Complex.conj_ofReal]
  rw [h0, Complex.exp_zero]

theorem exp_neg_I_mul_conj_mul (t : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(Complex.I * (t : ℂ)))) *
      Complex.exp (-(Complex.I * (t : ℂ))) = 1 := by
  have h : -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
  rw [h]; exact exp_I_mul_conj_mul (-t)

theorem conj_cos_ofReal (a : ℝ) :
    (starRingEnd ℂ) (Complex.cos (a : ℂ)) = Complex.cos (a : ℂ) := by
  rw [← Complex.ofReal_cos, Complex.conj_ofReal]

theorem conj_sin_ofReal (a : ℝ) :
    (starRingEnd ℂ) (Complex.sin (a : ℂ)) = Complex.sin (a : ℂ) := by
  rw [← Complex.ofReal_sin, Complex.conj_ofReal]

theorem flagD1_mem_unitary (b₁ b₂ : ℝ) : flagD1 b₁ b₂ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flagD1, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three, exp_I_mul_conj_mul]

theorem flagS12_mem_unitary (a₂ : ℝ) : flagS12 a₂ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hsc : Complex.cos (a₂ : ℂ) * Complex.cos (a₂ : ℂ) +
      Complex.sin (a₂ : ℂ) * Complex.sin (a₂ : ℂ) = 1 := by
    rw [← sq, ← sq, Complex.cos_sq_add_sin_sq]
  have hsc' : Complex.sin (a₂ : ℂ) * Complex.sin (a₂ : ℂ) +
      Complex.cos (a₂ : ℂ) * Complex.cos (a₂ : ℂ) = 1 := by linear_combination hsc
  have h01 : -(Complex.cos (a₂ : ℂ) * Complex.sin (a₂ : ℂ)) +
      Complex.sin (a₂ : ℂ) * Complex.cos (a₂ : ℂ) = 0 := by ring
  have h10 : -(Complex.sin (a₂ : ℂ) * Complex.cos (a₂ : ℂ)) +
      Complex.cos (a₂ : ℂ) * Complex.sin (a₂ : ℂ) = 0 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flagS12, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three,
      conj_cos_ofReal, conj_sin_ofReal, hsc, hsc', h01, h10]

theorem flagS01_mem_unitary (a₁ : ℝ) : flagS01 a₁ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hsc : Complex.cos (a₁ : ℂ) * Complex.cos (a₁ : ℂ) +
      Complex.sin (a₁ : ℂ) * Complex.sin (a₁ : ℂ) = 1 := by
    rw [← sq, ← sq, Complex.cos_sq_add_sin_sq]
  have hsc' : Complex.sin (a₁ : ℂ) * Complex.sin (a₁ : ℂ) +
      Complex.cos (a₁ : ℂ) * Complex.cos (a₁ : ℂ) = 1 := by linear_combination hsc
  have h01 : Complex.cos (a₁ : ℂ) * Complex.sin (a₁ : ℂ) +
      -(Complex.sin (a₁ : ℂ) * Complex.cos (a₁ : ℂ)) = 0 := by ring
  have h10 : Complex.sin (a₁ : ℂ) * Complex.cos (a₁ : ℂ) +
      -(Complex.cos (a₁ : ℂ) * Complex.sin (a₁ : ℂ)) = 0 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flagS01, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three,
      conj_cos_ofReal, conj_sin_ofReal, hsc, hsc', h01, h10]

theorem flagT12_mem_unitary (a₃ b₃ : ℝ) :
    flagT12 a₃ b₃ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hsc : Complex.cos (a₃ : ℂ) * Complex.cos (a₃ : ℂ) +
      Complex.sin (a₃ : ℂ) * Complex.sin (a₃ : ℂ) = 1 := by
    rw [← sq, ← sq, Complex.cos_sq_add_sin_sq]
  have he := exp_I_mul_conj_mul b₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flagT12, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three,
      conj_cos_ofReal, conj_sin_ofReal]
  · linear_combination hsc + Complex.sin (a₃ : ℂ) ^ 2 * he
  · linear_combination Complex.sin (a₃ : ℂ) * Complex.cos (a₃ : ℂ) * he
  · linear_combination Complex.sin (a₃ : ℂ) * Complex.cos (a₃ : ℂ) * he
  · linear_combination hsc + Complex.cos (a₃ : ℂ) ^ 2 * he

theorem flagD3_mem_unitary (g : ℝ) : flagD3 g ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flagD3, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three,
      exp_neg_I_mul_conj_mul]

theorem su3FlagMat_mem_unitary (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) :
    su3FlagMat a₁ a₂ b₁ b₂ a₃ b₃ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  unfold su3FlagMat
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (Submonoid.mul_mem _ (flagD1_mem_unitary b₁ b₂) (flagS12_mem_unitary a₂))
        (flagS01_mem_unitary a₁))
      (flagT12_mem_unitary a₃ b₃))
    (flagD3_mem_unitary (b₁ + b₂ + b₃))

theorem su3FlagMat_det (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) :
    (su3FlagMat a₁ a₂ b₁ b₂ a₃ b₃).det = 1 := by
  unfold su3FlagMat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  have hd1 : (flagD1 b₁ b₂).det =
      Complex.exp (Complex.I * b₁) * Complex.exp (Complex.I * b₂) := by
    simp [flagD1, Matrix.det_diagonal, Fin.prod_univ_three]
  have hs12 : (flagS12 a₂).det = 1 := by
    rw [Matrix.det_fin_three]; simp only [flagS12, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsc : (Real.cos a₂ : ℂ) * (Real.cos a₂ : ℂ) + (Real.sin a₂ : ℂ) * (Real.sin a₂ : ℂ) = 1 :=
      by rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    linear_combination hsc
  have hs01 : (flagS01 a₁).det = 1 := by
    rw [Matrix.det_fin_three]; simp only [flagS01, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsc : (Real.cos a₁ : ℂ) * (Real.cos a₁ : ℂ) + (Real.sin a₁ : ℂ) * (Real.sin a₁ : ℂ) = 1 :=
      by rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    linear_combination hsc
  have ht12 : (flagT12 a₃ b₃).det = Complex.exp (Complex.I * b₃) := by
    rw [Matrix.det_fin_three]; simp only [flagT12, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsc : (Real.cos a₃ : ℂ) * (Real.cos a₃ : ℂ) + (Real.sin a₃ : ℂ) * (Real.sin a₃ : ℂ) = 1 :=
      by rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    linear_combination Complex.exp (Complex.I * b₃) * hsc
  have hd3 : (flagD3 (b₁ + b₂ + b₃)).det = Complex.exp (-Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)) := by
    simp [flagD3, Matrix.det_diagonal, Fin.prod_univ_three]
  rw [hd1, hs12, hs01, ht12, hd3, mul_one, mul_one, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  have h0 : Complex.I * (b₁ : ℂ) + Complex.I * (b₂ : ℂ) + Complex.I * (b₃ : ℂ) +
      -Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero]

/-- Explicit 6-parameter flag element `Q(a₁, a₂, b₁, b₂, a₃, b₃) ∈ SU(3)`. -/
noncomputable def su3FlagQ (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) : SU3 :=
  ⟨⟨su3FlagMat a₁ a₂ b₁ b₂ a₃ b₃, su3FlagMat_mem_unitary a₁ a₂ b₁ b₂ a₃ b₃⟩,
    su3FlagMat_det a₁ a₂ b₁ b₂ a₃ b₃⟩

theorem su3FlagQ_entry_00 (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) :
    (su3FlagQ a₁ a₂ b₁ b₂ a₃ b₃).mat 0 0 = (Real.cos a₁ : ℂ) := by
  simp [su3FlagQ, su3FlagMat, SU3.mat, flagD1, flagS12, flagS01, flagT12, flagD3,
    Matrix.mul_apply, Fin.sum_univ_three]

theorem su3FlagQ_entry_10 (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) :
    (su3FlagQ a₁ a₂ b₁ b₂ a₃ b₃).mat 1 0 =
      -Complex.exp (Complex.I * b₁) * (Real.sin a₁ : ℂ) * (Real.cos a₂ : ℂ) := by
  simp [su3FlagQ, su3FlagMat, SU3.mat, flagD1, flagS12, flagS01, flagT12, flagD3,
    Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem su3FlagQ_entry_20 (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) :
    (su3FlagQ a₁ a₂ b₁ b₂ a₃ b₃).mat 2 0 =
      -Complex.exp (Complex.I * b₂) * (Real.sin a₁ : ℂ) * (Real.sin a₂ : ℂ) := by
  simp [su3FlagQ, su3FlagMat, SU3.mat, flagD1, flagS12, flagS01, flagT12, flagD3,
    Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem su3FlagQ_entry_01 (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) :
    (su3FlagQ a₁ a₂ b₁ b₂ a₃ b₃).mat 0 1 = (Real.sin a₁ : ℂ) * (Real.cos a₃ : ℂ) := by
  simp [su3FlagQ, su3FlagMat, SU3.mat, flagD1, flagS12, flagS01, flagT12, flagD3,
    Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Conjugation Chart `Φ : ℝ⁸ → SU(3)`, Injectivity, and Compact Surjectivity -/

/-- Open 8-dimensional domain `su3WeylAlcove × (0, π/2)² × (-π, π)² × (0, π/2) × (-π, π)`. -/
def su3ChartOpen : Set (Fin 8 → ℝ) :=
  {x | (x 0, x 1) ∈ su3WeylAlcove ∧
    0 < x 2 ∧ x 2 < Real.pi / 2 ∧
    0 < x 3 ∧ x 3 < Real.pi / 2 ∧
    -Real.pi < x 4 ∧ x 4 < Real.pi ∧
    -Real.pi < x 5 ∧ x 5 < Real.pi ∧
    0 < x 6 ∧ x 6 < Real.pi / 2 ∧
    -Real.pi < x 7 ∧ x 7 < Real.pi}

/-- Compact 8-dimensional polytope `su3WeylAlcoveClosed × [0, π/2]² × [-π, π]² × [0, π/2] × [-π, π]`
covering `SU(3)` under `su3ConjChart`. -/
def su3ChartCompact : Set (Fin 8 → ℝ) :=
  {x | (x 0, x 1) ∈ su3WeylAlcoveClosed ∧
    0 ≤ x 2 ∧ x 2 ≤ Real.pi / 2 ∧
    0 ≤ x 3 ∧ x 3 ≤ Real.pi / 2 ∧
    -Real.pi ≤ x 4 ∧ x 4 ≤ Real.pi ∧
    -Real.pi ≤ x 5 ∧ x 5 ≤ Real.pi ∧
    0 ≤ x 6 ∧ x 6 ≤ Real.pi / 2 ∧
    -Real.pi ≤ x 7 ∧ x 7 ≤ Real.pi}

theorem su3ChartOpen_subset_compact : su3ChartOpen ⊆ su3ChartCompact := by
  rintro x ⟨h0, h2l, h2r, h3l, h3r, h4l, h4r, h5l, h5r, h6l, h6r, h7l, h7r⟩
  exact ⟨su3WeylAlcove_subset_closed h0, h2l.le, h2r.le, h3l.le, h3r.le, h4l.le, h4r.le,
    h5l.le, h5r.le, h6l.le, h6r.le, h7l.le, h7r.le⟩

theorem isOpen_su3ChartOpen : IsOpen su3ChartOpen := by
  have hc : ∀ i : Fin 8, Continuous (fun x : Fin 8 → ℝ => x i) := fun i => continuous_apply i
  have h0 : IsOpen {x : Fin 8 → ℝ | (x 0, x 1) ∈ su3WeylAlcove} :=
    isOpen_su3WeylAlcove.preimage ((hc 0).prodMk (hc 1))
  have h2 : IsOpen {x : Fin 8 → ℝ | 0 < x 2 ∧ x 2 < Real.pi / 2} :=
    (isOpen_lt continuous_const (hc 2)).inter (isOpen_lt (hc 2) continuous_const)
  have h3 : IsOpen {x : Fin 8 → ℝ | 0 < x 3 ∧ x 3 < Real.pi / 2} :=
    (isOpen_lt continuous_const (hc 3)).inter (isOpen_lt (hc 3) continuous_const)
  have h4 : IsOpen {x : Fin 8 → ℝ | -Real.pi < x 4 ∧ x 4 < Real.pi} :=
    (isOpen_lt continuous_const (hc 4)).inter (isOpen_lt (hc 4) continuous_const)
  have h5 : IsOpen {x : Fin 8 → ℝ | -Real.pi < x 5 ∧ x 5 < Real.pi} :=
    (isOpen_lt continuous_const (hc 5)).inter (isOpen_lt (hc 5) continuous_const)
  have h6 : IsOpen {x : Fin 8 → ℝ | 0 < x 6 ∧ x 6 < Real.pi / 2} :=
    (isOpen_lt continuous_const (hc 6)).inter (isOpen_lt (hc 6) continuous_const)
  have h7 : IsOpen {x : Fin 8 → ℝ | -Real.pi < x 7 ∧ x 7 < Real.pi} :=
    (isOpen_lt continuous_const (hc 7)).inter (isOpen_lt (hc 7) continuous_const)
  have heq : su3ChartOpen = {x : Fin 8 → ℝ | (x 0, x 1) ∈ su3WeylAlcove} ∩
      {x : Fin 8 → ℝ | 0 < x 2 ∧ x 2 < Real.pi / 2} ∩
      {x : Fin 8 → ℝ | 0 < x 3 ∧ x 3 < Real.pi / 2} ∩
      {x : Fin 8 → ℝ | -Real.pi < x 4 ∧ x 4 < Real.pi} ∩
      {x : Fin 8 → ℝ | -Real.pi < x 5 ∧ x 5 < Real.pi} ∩
      {x : Fin 8 → ℝ | 0 < x 6 ∧ x 6 < Real.pi / 2} ∩
      {x : Fin 8 → ℝ | -Real.pi < x 7 ∧ x 7 < Real.pi} := by
    ext x; simp only [su3ChartOpen, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact (((((h0.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7

/-- Explicit conjugation chart `Φ(x) = Q(x₂..x₇) · su3Diag(x₀, x₁) · Q(x₂..x₇)⁻¹`. -/
noncomputable def su3ConjChart (x : Fin 8 → ℝ) : SU3 :=
  su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) * su3Diag (x 0) (x 1) *
    (su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7))⁻¹

theorem continuous_su3FlagQ :
    Continuous (fun x : Fin 8 → ℝ => su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)) := by
  rw [SU3.isInducing_mat.continuous_iff]
  have hc : ∀ i : Fin 8, Continuous (fun x : Fin 8 → ℝ => x i) := fun i => continuous_apply i
  have hcos : ∀ i : Fin 8, Continuous (fun x : Fin 8 → ℝ => (Real.cos (x i) : ℂ)) := fun i =>
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (hc i))
  have hsin : ∀ i : Fin 8, Continuous (fun x : Fin 8 → ℝ => (Real.sin (x i) : ℂ)) := fun i =>
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (hc i))
  have hexp : ∀ i : Fin 8, Continuous (fun x : Fin 8 → ℝ => Complex.exp (Complex.I * (x i : ℂ))) :=
    fun i => Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (hc i)))
  have hD1 : Continuous (fun x : Fin 8 → ℝ => flagD1 (x 4) (x 5)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [flagD1]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hexp 4
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hexp 5
  have hS12 : Continuous (fun x : Fin 8 → ℝ => flagS12 (x 3)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [flagS12]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hcos 3
    · exact (hsin 3).neg
    · exact continuous_const
    · exact hsin 3
    · exact hcos 3
  have hS01 : Continuous (fun x : Fin 8 → ℝ => flagS01 (x 2)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [flagS01]
    · exact hcos 2
    · exact hsin 2
    · exact continuous_const
    · exact (hsin 2).neg
    · exact hcos 2
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hT12 : Continuous (fun x : Fin 8 → ℝ => flagT12 (x 6) (x 7)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [flagT12]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hcos 6
    · exact (hsin 6).neg
    · exact continuous_const
    · exact (hexp 7).mul (hsin 6)
    · exact (hexp 7).mul (hcos 6)
  have hD3 : Continuous (fun x : Fin 8 → ℝ => flagD3 (x 4 + x 5 + x 7)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [flagD3]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (((hc 4).add (hc 5)).add (hc 7))))
  exact (((hD1.matrix_mul hS12).matrix_mul hS01).matrix_mul hT12).matrix_mul hD3

theorem continuous_su3ConjChart : Continuous su3ConjChart :=
  (continuous_su3FlagQ.mul
    (continuous_su3Diag.comp ((continuous_apply 0).prodMk (continuous_apply 1)))).mul
    continuous_su3FlagQ.inv

private theorem exp_I_injOn_Ioo {a b : ℝ} (ha : -Real.pi < a ∧ a < Real.pi)
    (hb : -Real.pi < b ∧ b < Real.pi)
    (h : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ))) : a = b := by
  rw [exp_I_eq_iff] at h
  rcases h with ⟨k, rfl⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have h2 : (k : ℝ) < 1 := by nlinarith
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < 1 := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  simp [hk0]

/-- Global injectivity of `su3ConjChart` on the open chart domain `su3ChartOpen`. -/
theorem injOn_su3ConjChart : Set.InjOn su3ConjChart su3ChartOpen := by
  intro x hx y hy hEq
  rcases hx with ⟨hx0, hx2l, hx2r, hx3l, hx3r, hx4l, hx4r, hx5l, hx5r, hx6l, hx6r, hx7l, hx7r⟩
  rcases hy with ⟨hy0, hy2l, hy2r, hy3l, hy3r, hy4l, hy4r, hy5l, hy5r, hy6l, hy6r, hy7l, hy7r⟩
  set Qx : SU3 := su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  set Qy : SU3 := su3FlagQ (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)
  have hconj : (Qy⁻¹ * Qx) * su3Diag (x 0) (x 1) * (Qy⁻¹ * Qx)⁻¹ = su3Diag (y 0) (y 1) := by
    change Qx * su3Diag (x 0) (x 1) * Qx⁻¹ = Qy * su3Diag (y 0) (y 1) * Qy⁻¹ at hEq
    calc
      (Qy⁻¹ * Qx) * su3Diag (x 0) (x 1) * (Qy⁻¹ * Qx)⁻¹
          = Qy⁻¹ * (Qx * su3Diag (x 0) (x 1) * Qx⁻¹) * Qy := by group
      _ = Qy⁻¹ * (Qy * su3Diag (y 0) (y 1) * Qy⁻¹) * Qy := by rw [hEq]
      _ = su3Diag (y 0) (y 1) := by group
  have hθ : (x 0, x 1) = (y 0, y 1) := su3WeylAlcove_eq_of_conj hx0 hy0 hconj
  have hx0y0 : x 0 = y 0 := congrArg Prod.fst hθ
  have hx1y1 : x 1 = y 1 := congrArg Prod.snd hθ
  set W : SU3 := Qy⁻¹ * Qx
  have hcomm : W.mat * (su3Diag (x 0) (x 1)).mat = (su3Diag (x 0) (x 1)).mat * W.mat := by
    rw [← hx0y0, ← hx1y1] at hconj
    have hm := congrArg SU3.mat hconj
    simp only [SU3.mat_mul, SU3.mat_inv] at hm
    calc
      W.mat * (su3Diag (x 0) (x 1)).mat
          = (W.mat * (su3Diag (x 0) (x 1)).mat * W.matᴴ) * W.mat := by
            rw [Matrix.mul_assoc, W.conjTranspose_mul_self, Matrix.mul_one]
      _ = (su3Diag (x 0) (x 1)).mat * W.mat := by rw [hm]
  have hW_off : ∀ i j : Fin 3, i ≠ j → W.mat i j = 0 := by
    intro i j hij
    have hdiag_mul : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
        (M * (su3Diag (x 0) (x 1)).mat) i j = M i j * (su3Diag (x 0) (x 1)).mat j j ∧
        ((su3Diag (x 0) (x 1)).mat * M) i j = (su3Diag (x 0) (x 1)).mat i i * M i j := by
      intro M
      constructor
      · simp [su3Diag, SU3.mat, Matrix.mul_diagonal]
      · simp [su3Diag, SU3.mat, Matrix.diagonal_mul]
    have hij_eq := congrFun (congrFun hcomm i) j
    rw [(hdiag_mul W.mat).1, (hdiag_mul W.mat).2] at hij_eq
    have hfac : ((su3Diag (x 0) (x 1)).mat j j - (su3Diag (x 0) (x 1)).mat i i) *
        W.mat i j = 0 := by
      linear_combination hij_eq
    have hne := sub_ne_zero.mpr (su3Diag_entries_pairwise_ne hx0 j i hij.symm)
    exact (mul_eq_zero.mp hfac).resolve_left hne
  have hQx_eq : Qx.mat = Qy.mat * W.mat := by
    have : Qx = Qy * W := by dsimp [W]; group
    rw [this, SU3.mat_mul]
  have hcol : ∀ j : Fin 3, Qx.mat 0 j = Qy.mat 0 j * W.mat j j := fun j => by
    rw [hQx_eq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j
    · simp [hW_off 1 0 (by decide), hW_off 2 0 (by decide)]
    · simp [hW_off 0 1 (by decide), hW_off 2 1 (by decide)]
    · simp [hW_off 0 2 (by decide), hW_off 1 2 (by decide)]
  have hW_unit : ∀ j : Fin 3, ‖W.mat j j‖ = 1 := fun j => by
    have hdiag : (W.matᴴ * W.mat) j j = 1 := by rw [W.conjTranspose_mul_self]; simp
    have hsum : star (W.mat j j) * W.mat j j = 1 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three] at hdiag
      fin_cases j
      · simpa [hW_off 1 0 (by decide), hW_off 2 0 (by decide)] using hdiag
      · simpa [hW_off 0 1 (by decide), hW_off 2 1 (by decide)] using hdiag
      · simpa [hW_off 0 2 (by decide), hW_off 1 2 (by decide)] using hdiag
    have hns := congrArg Complex.re hsum
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hns
    nlinarith [norm_nonneg (W.mat j j)]
  have hW00 : W.mat 0 0 = 1 := by
    have h0 := hcol 0
    rw [su3FlagQ_entry_00, su3FlagQ_entry_00] at h0
    have hc_pos_x : 0 < Real.cos (x 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx2r⟩
    have hc_pos_y : 0 < Real.cos (y 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy2r⟩
    have hnorm : Real.cos (x 2) = Real.cos (y 2) := by
      have hn := congrArg norm h0
      rw [norm_mul, hW_unit 0, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hc_pos_x.le, Real.norm_of_nonneg hc_pos_y.le] at hn
      exact hn
    rw [hnorm] at h0
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos_y.ne') (by simpa using h0.symm)
  have hW11 : W.mat 1 1 = 1 := by
    have h1 := hcol 1
    rw [su3FlagQ_entry_01, su3FlagQ_entry_01] at h1
    have hpos_x : 0 < Real.sin (x 2) * Real.cos (x 6) :=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi hx2l (by linarith))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, hx6r⟩)
    have hpos_y : 0 < Real.sin (y 2) * Real.cos (y 6) :=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi hy2l (by linarith))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, hy6r⟩)
    have hnorm : Real.sin (x 2) * Real.cos (x 6) = Real.sin (y 2) * Real.cos (y 6) := by
      have hn := congrArg norm h1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, norm_mul, hW_unit 1, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hpos_x.le,
        Real.norm_of_nonneg hpos_y.le] at hn
      exact hn
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hnorm] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos_y.ne') (by simpa using h1.symm)
  have hW22 : W.mat 2 2 = 1 := by
    have hd := W.det_eq_one
    rw [Matrix.det_fin_three] at hd
    simp only [hW_off 0 1 (by decide), hW_off 0 2 (by decide), hW_off 1 0 (by decide),
      hW_off 1 2 (by decide), hW_off 2 0 (by decide), hW_off 2 1 (by decide),
      hW00, hW11, mul_zero, zero_mul, sub_zero, add_zero, one_mul] at hd
    exact hd
  have hQ_eq : Qx = Qy := by
    have hW1 : W = 1 := by
      apply SU3.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hW00, hW11, hW22, hW_off 0 1 (by decide), hW_off 0 2 (by decide),
          hW_off 1 0 (by decide), hW_off 1 2 (by decide), hW_off 2 0 (by decide),
          hW_off 2 1 (by decide)]
    have : Qy⁻¹ * Qx = 1 := hW1
    calc Qx = Qy * (Qy⁻¹ * Qx) := by group
      _ = Qy * 1 := by rw [this]
      _ = Qy := mul_one Qy
  have hx2y2 : x 2 = y 2 := by
    have h00 := congrFun (congrFun (congrArg SU3.mat hQ_eq) 0) 0
    rw [su3FlagQ_entry_00, su3FlagQ_entry_00] at h00
    have hcos : Real.cos (x 2) = Real.cos (y 2) := Complex.ofReal_injective h00
    exact Real.injOn_cos ⟨hx2l.le, by linarith⟩ ⟨hy2l.le, by linarith⟩ hcos
  have hs2_pos : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx2l (by linarith)
  have hx3y3 : x 3 = y 3 := by
    have h10 := congrFun (congrFun (congrArg SU3.mat hQ_eq) 1) 0
    rw [su3FlagQ_entry_10, su3FlagQ_entry_10, hx2y2] at h10
    have hn := congrArg norm h10
    have he1 : ‖Complex.exp (Complex.I * (x 4 : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (x 4)
    have he2 : ‖Complex.exp (Complex.I * (y 4 : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (y 4)
    have hcx : 0 < Real.cos (x 3) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx3r⟩
    have hcy : 0 < Real.cos (y 3) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy3r⟩
    have hsy : 0 < Real.sin (y 2) := Real.sin_pos_of_pos_of_lt_pi hy2l (by linarith)
    simp only [norm_mul, norm_neg, he1, he2, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hsy.le, Real.norm_of_nonneg hcx.le, Real.norm_of_nonneg hcy.le] at hn
    have hcos : Real.cos (x 3) = Real.cos (y 3) := mul_left_cancel₀ hsy.ne' hn
    exact Real.injOn_cos ⟨hx3l.le, by linarith⟩ ⟨hy3l.le, by linarith⟩ hcos
  have hx4y4 : x 4 = y 4 := by
    have h10 := congrFun (congrFun (congrArg SU3.mat hQ_eq) 1) 0
    rw [su3FlagQ_entry_10, su3FlagQ_entry_10, hx2y2, hx3y3] at h10
    have hnz : -(Real.sin (y 2) : ℂ) * (Real.cos (y 3) : ℂ) ≠ 0 := by
      have hs : 0 < Real.sin (y 2) := Real.sin_pos_of_pos_of_lt_pi hy2l (by linarith)
      have hc : 0 < Real.cos (y 3) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy3r⟩
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs.ne'))
        (Complex.ofReal_ne_zero.mpr hc.ne')
    have heq : Complex.exp (Complex.I * (x 4 : ℂ)) = Complex.exp (Complex.I * (y 4 : ℂ)) :=
      mul_right_cancel₀ hnz (by linear_combination h10)
    exact exp_I_injOn_Ioo ⟨hx4l, hx4r⟩ ⟨hy4l, hy4r⟩ heq
  have hx5y5 : x 5 = y 5 := by
    have h20 := congrFun (congrFun (congrArg SU3.mat hQ_eq) 2) 0
    rw [su3FlagQ_entry_20, su3FlagQ_entry_20, hx2y2, hx3y3] at h20
    have hnz : -(Real.sin (y 2) : ℂ) * (Real.sin (y 3) : ℂ) ≠ 0 := by
      have hs2 : 0 < Real.sin (y 2) := Real.sin_pos_of_pos_of_lt_pi hy2l (by linarith)
      have hs3 : 0 < Real.sin (y 3) := Real.sin_pos_of_pos_of_lt_pi hy3l (by linarith)
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs2.ne'))
        (Complex.ofReal_ne_zero.mpr hs3.ne')
    have heq : Complex.exp (Complex.I * (x 5 : ℂ)) = Complex.exp (Complex.I * (y 5 : ℂ)) :=
      mul_right_cancel₀ hnz (by linear_combination h20)
    exact exp_I_injOn_Ioo ⟨hx5l, hx5r⟩ ⟨hy5l, hy5r⟩ heq
  have htail_eq : flagT12 (x 6) (x 7) * flagD3 (x 4 + x 5 + x 7) =
      flagT12 (y 6) (y 7) * flagD3 (y 4 + y 5 + y 7) := by
    set M : Matrix (Fin 3) (Fin 3) ℂ := flagD1 (y 4) (y 5) * flagS12 (y 3) * flagS01 (y 2)
    have hM_unit : Mᴴ * M = 1 := by
      have hmem : M ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
        Submonoid.mul_mem _
          (Submonoid.mul_mem _ (flagD1_mem_unitary (y 4) (y 5)) (flagS12_mem_unitary (y 3)))
          (flagS01_mem_unitary (y 2))
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hmem
    have hQm := congrArg SU3.mat hQ_eq
    simp only [Qx, Qy, su3FlagQ, su3FlagMat, SU3.mat, hx2y2, hx3y3, hx4y4, hx5y5] at hQm
    rw [hx4y4, hx5y5]
    calc
      flagT12 (x 6) (x 7) * flagD3 (y 4 + y 5 + x 7)
          = (Mᴴ * M) * (flagT12 (x 6) (x 7) * flagD3 (y 4 + y 5 + x 7)) := by
            rw [hM_unit, Matrix.one_mul]
      _ = Mᴴ * (M * flagT12 (x 6) (x 7) * flagD3 (y 4 + y 5 + x 7)) := by
            simp only [Matrix.mul_assoc]
      _ = Mᴴ * (M * flagT12 (y 6) (y 7) * flagD3 (y 4 + y 5 + y 7)) := by
            rw [hQm]
      _ = (Mᴴ * M) * (flagT12 (y 6) (y 7) * flagD3 (y 4 + y 5 + y 7)) := by
            simp only [Matrix.mul_assoc]
      _ = flagT12 (y 6) (y 7) * flagD3 (y 4 + y 5 + y 7) := by rw [hM_unit, Matrix.one_mul]
  have hx6y6 : x 6 = y 6 := by
    have h11 := congrFun (congrFun htail_eq 1) 1
    simp only [flagT12, flagD3, Matrix.mul_diagonal, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_one] at h11
    have hcos : Real.cos (x 6) = Real.cos (y 6) := Complex.ofReal_injective h11
    exact Real.injOn_cos ⟨hx6l.le, by linarith⟩ ⟨hy6l.le, by linarith⟩ hcos
  have hx7y7 : x 7 = y 7 := by
    have h21 := congrFun (congrFun htail_eq 2) 1
    have h21' : Complex.exp (Complex.I * (x 7 : ℂ)) * (Real.sin (y 6) : ℂ) =
        Complex.exp (Complex.I * (y 7 : ℂ)) * (Real.sin (y 6) : ℂ) := by
      have h1 : (flagT12 (x 6) (x 7) * flagD3 (x 4 + x 5 + x 7)) 2 1 =
          Complex.exp (Complex.I * (x 7 : ℂ)) * (Real.sin (y 6) : ℂ) := by
        simp [flagT12, flagD3, Matrix.mul_diagonal, hx6y6]
      have h2 : (flagT12 (y 6) (y 7) * flagD3 (y 4 + y 5 + y 7)) 2 1 =
          Complex.exp (Complex.I * (y 7 : ℂ)) * (Real.sin (y 6) : ℂ) := by
        simp [flagT12, flagD3, Matrix.mul_diagonal]
      exact h1.symm.trans (h21.trans h2)
    have hs6 : 0 < Real.sin (y 6) := Real.sin_pos_of_pos_of_lt_pi hy6l (by linarith)
    have heq : Complex.exp (Complex.I * (x 7 : ℂ)) = Complex.exp (Complex.I * (y 7 : ℂ)) :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hs6.ne') h21'
    exact exp_I_injOn_Ioo ⟨hx7l, hx7r⟩ ⟨hy7l, hy7r⟩ heq
  ext k
  fin_cases k <;> assumption

private theorem exists_polar_phase (z : ℂ) :
    ∃ φ : ℝ, -Real.pi ≤ φ ∧ φ ≤ Real.pi ∧
      z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  refine ⟨z.arg, (Complex.arg_mem_Ioc z).1.le, (Complex.arg_mem_Ioc z).2, ?_⟩
  rw [mul_comm Complex.I (z.arg : ℂ)]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Every `Q₀ : SU3` can be right-multiplied by a diagonal `SU(3)` matrix into the image
of `su3FlagQ` on the compact box `[0, π/2]² × [-π, π]² × [0, π/2] × [-π, π]`. -/
theorem exists_su3FlagQ_diag_eq (Q₀ : SU3) :
    ∃ (a₁ a₂ b₁ b₂ a₃ b₃ : ℝ) (D : SU3),
      (∀ i j : Fin 3, i ≠ j → D.mat i j = 0) ∧
      0 ≤ a₁ ∧ a₁ ≤ Real.pi / 2 ∧
      0 ≤ a₂ ∧ a₂ ≤ Real.pi / 2 ∧
      -Real.pi ≤ b₁ ∧ b₁ ≤ Real.pi ∧
      -Real.pi ≤ b₂ ∧ b₂ ≤ Real.pi ∧
      0 ≤ a₃ ∧ a₃ ≤ Real.pi / 2 ∧
      -Real.pi ≤ b₃ ∧ b₃ ≤ Real.pi ∧
      Q₀ * D = su3FlagQ a₁ a₂ b₁ b₂ a₃ b₃ := by
  -- Step 1: Rotate column 0 so entry (0, 0) is nonnegative real
  obtain ⟨ψ₀, _, _, hψ₀⟩ := exists_polar_phase (Q₀.mat 0 0)
  let D₀ : SU3 := su3Diag (-ψ₀) ψ₀
  set Q₁ : SU3 := Q₀ * D₀
  have hQ1_00 : Q₁.mat 0 0 = (‖Q₀.mat 0 0‖ : ℂ) := by
    change (Q₀ * D₀).mat 0 0 = _
    rw [SU3.mat_mul]
    have hD0 : D₀.mat = Matrix.diagonal ![Complex.exp (Complex.I * (-ψ₀ : ℝ)),
        Complex.exp (Complex.I * ψ₀), Complex.exp (-Complex.I * ((-ψ₀ : ℝ) + ψ₀))] := rfl
    rw [hD0, Matrix.mul_diagonal, Matrix.cons_val_zero]
    conv_lhs => rw [hψ₀]
    rw [mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (ψ₀ : ℂ) + Complex.I * ((-ψ₀ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, mul_one]
  have hnorm_col0 : ‖Q₁.mat 0 0‖ ^ 2 + ‖Q₁.mat 1 0‖ ^ 2 + ‖Q₁.mat 2 0‖ ^ 2 = 1 := by
    have hd : (Q₁.matᴴ * Q₁.mat) 0 0 = 1 := by rw [Q₁.conjTranspose_mul_self]; simp
    have hre := congrArg Complex.re hd
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three,
      Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre
    linarith
  have hr0_le : ‖Q₀.mat 0 0‖ ≤ 1 := by
    have h0 : ‖Q₁.mat 0 0‖ = ‖Q₀.mat 0 0‖ := by
      rw [hQ1_00, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (Q₀.mat 0 0), sq_nonneg ‖Q₁.mat 1 0‖, sq_nonneg ‖Q₁.mat 2 0‖]
  set a₁ : ℝ := Real.arccos ‖Q₀.mat 0 0‖
  have ha1_mem : 0 ≤ a₁ ∧ a₁ ≤ Real.pi / 2 :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (norm_nonneg _)⟩
  have hcos_a1 : Real.cos a₁ = ‖Q₀.mat 0 0‖ :=
    Real.cos_arccos (by linarith [norm_nonneg (Q₀.mat 0 0)]) hr0_le
  have hsin_a1_sq : Real.sin a₁ ^ 2 = ‖Q₁.mat 1 0‖ ^ 2 + ‖Q₁.mat 2 0‖ ^ 2 := by
    have h0 : ‖Q₁.mat 0 0‖ = Real.cos a₁ := by
      rw [hQ1_00, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hcos_a1]
    nlinarith [Real.sin_sq_add_cos_sq a₁]
  have hsin_a1_nn : 0 ≤ Real.sin a₁ := Real.sin_nonneg_of_nonneg_of_le_pi ha1_mem.1 (by linarith)
  -- Step 2: Choose a₂ ∈ [0, π/2] and b₁, b₂ ∈ [-π, π] matching column 0 of Q₁
  have ha2_ex : ∃ a₂ b₁ b₂ : ℝ,
      0 ≤ a₂ ∧ a₂ ≤ Real.pi / 2 ∧ -Real.pi ≤ b₁ ∧ b₁ ≤ Real.pi ∧
      -Real.pi ≤ b₂ ∧ b₂ ≤ Real.pi ∧
      Q₁.mat 1 0 = -Complex.exp (Complex.I * b₁) * (Real.sin a₁ : ℂ) * (Real.cos a₂ : ℂ) ∧
      Q₁.mat 2 0 = -Complex.exp (Complex.I * b₂) * (Real.sin a₁ : ℂ) * (Real.sin a₂ : ℂ) := by
    by_cases hs1 : Real.sin a₁ = 0
    · have h10 : Q₁.mat 1 0 = 0 := by
        have : ‖Q₁.mat 1 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Q₁.mat 1 0‖, sq_nonneg ‖Q₁.mat 2 0‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have h20 : Q₁.mat 2 0 = 0 := by
        have : ‖Q₁.mat 2 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Q₁.mat 1 0‖, sq_nonneg ‖Q₁.mat 2 0‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      refine ⟨0, 0, 0, le_rfl, by positivity, by linarith [Real.pi_pos], Real.pi_pos.le,
        by linarith [Real.pi_pos], Real.pi_pos.le, ?_, ?_⟩
      · simp [h10, hs1]
      · simp [h20, hs1]
    · have hs1_pos : 0 < Real.sin a₁ := lt_of_le_of_ne hsin_a1_nn (Ne.symm hs1)
      have hrat_le : ‖Q₁.mat 1 0‖ / Real.sin a₁ ≤ 1 := by
        rw [div_le_one hs1_pos]
        nlinarith [norm_nonneg (Q₁.mat 1 0), sq_nonneg ‖Q₁.mat 2 0‖]
      set a₂ : ℝ := Real.arccos (‖Q₁.mat 1 0‖ / Real.sin a₁)
      have ha2_mem : 0 ≤ a₂ ∧ a₂ ≤ Real.pi / 2 :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (by positivity)⟩
      have hcos_a2 : Real.cos a₂ = ‖Q₁.mat 1 0‖ / Real.sin a₁ :=
        Real.cos_arccos (by linarith [div_nonneg (norm_nonneg (Q₁.mat 1 0)) hs1_pos.le]) hrat_le
      have hsin_a2_nn : 0 ≤ Real.sin a₂ :=
        Real.sin_nonneg_of_nonneg_of_le_pi ha2_mem.1 (by linarith)
      have hprod1 : Real.sin a₁ * Real.cos a₂ = ‖Q₁.mat 1 0‖ := by
        rw [hcos_a2, mul_div_cancel₀ _ hs1_pos.ne']
      have hprod2 : Real.sin a₁ * Real.sin a₂ = ‖Q₁.mat 2 0‖ := by
        have hsq : (Real.sin a₁ * Real.sin a₂) ^ 2 = ‖Q₁.mat 2 0‖ ^ 2 := by
          have h1 : (Real.sin a₁ * Real.sin a₂) ^ 2 + (Real.sin a₁ * Real.cos a₂) ^ 2 =
              Real.sin a₁ ^ 2 := by
            have := Real.sin_sq_add_cos_sq a₂
            nlinarith [sq_nonneg (Real.sin a₁)]
          rw [hprod1] at h1
          linarith [hsin_a1_sq]
        nlinarith [mul_nonneg hs1_pos.le hsin_a2_nn, norm_nonneg (Q₁.mat 2 0)]
      obtain ⟨b₁, hb1l, hb1r, hb1⟩ := exists_polar_phase (-Q₁.mat 1 0)
      obtain ⟨b₂, hb2l, hb2r, hb2⟩ := exists_polar_phase (-Q₁.mat 2 0)
      refine ⟨a₂, b₁, b₂, ha2_mem.1, ha2_mem.2, hb1l, hb1r, hb2l, hb2r, ?_, ?_⟩
      · rw [norm_neg, ← hprod1] at hb1
        have h1 : Q₁.mat 1 0 = -(((Real.sin a₁ * Real.cos a₂ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (b₁ : ℂ))) := neg_eq_iff_eq_neg.mp hb1
        rw [h1]; push_cast; ring
      · rw [norm_neg, ← hprod2] at hb2
        have h2 : Q₁.mat 2 0 = -(((Real.sin a₁ * Real.sin a₂ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (b₂ : ℂ))) := neg_eq_iff_eq_neg.mp hb2
        rw [h2]; push_cast; ring
  rcases ha2_ex with ⟨a₂, b₁, b₂, ha2l, ha2r, hb1l, hb1r, hb2l, hb2r, hQ1_10, hQ1_20⟩
  -- Step 3: Pull back by M = flagD1 b₁ b₂ * flagS12 a₂ * flagS01 a₁
  set M : Matrix (Fin 3) (Fin 3) ℂ := flagD1 b₁ b₂ * flagS12 a₂ * flagS01 a₁
  have hM_unit : M ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (flagD1_mem_unitary b₁ b₂) (flagS12_mem_unitary a₂))
      (flagS01_mem_unitary a₁)
  have hM_col0 : M 0 0 = Q₁.mat 0 0 ∧ M 1 0 = Q₁.mat 1 0 ∧ M 2 0 = Q₁.mat 2 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ1_00, ← hcos_a1]
      simp [M, flagD1, flagS12, flagS01, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hQ1_10]
      simp [M, flagD1, flagS12, flagS01, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · rw [hQ1_20]
      simp [M, flagD1, flagS12, flagS01, Matrix.mul_apply, Fin.sum_univ_three]; ring
  set W₀ : Matrix (Fin 3) (Fin 3) ℂ := Mᴴ * Q₁.mat
  have hW0_unit : W₀ ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    Submonoid.mul_mem _ (Unitary.star_mem hM_unit) Q₁.toUnitary.2
  have hW0_col0 : W₀ 0 0 = 1 ∧ W₀ 1 0 = 0 ∧ W₀ 2 0 = 0 := by
    have hM_hm : Mᴴ * M = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM_unit
    have hcol : ∀ i : Fin 3, W₀ i 0 = (Mᴴ * M) i 0 := fun i => by
      simp only [W₀, Matrix.mul_apply, Fin.sum_univ_three, hM_col0.1, hM_col0.2.1, hM_col0.2.2]
    refine ⟨by rw [hcol 0, hM_hm]; simp, by rw [hcol 1, hM_hm]; simp,
      by rw [hcol 2, hM_hm]; simp⟩
  have hW0_row0 : W₀ 0 1 = 0 ∧ W₀ 0 2 = 0 := by
    have hWW : W₀ * W₀ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW0_unit
    have h00 : (W₀ * W₀ᴴ) 0 0 = 1 := by rw [hWW]; simp
    have hre := congrArg Complex.re h00
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, hW0_col0.1,
      Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re, norm_one, one_pow] at hre
    have h1 : ‖W₀ 0 1‖ = 0 := by
      nlinarith only [hre, sq_nonneg ‖W₀ 0 1‖, sq_nonneg ‖W₀ 0 2‖, norm_nonneg (W₀ 0 1)]
    have h2 : ‖W₀ 0 2‖ = 0 := by
      nlinarith only [hre, h1, sq_nonneg ‖W₀ 0 2‖, norm_nonneg (W₀ 0 2)]
    exact ⟨norm_eq_zero.mp h1, norm_eq_zero.mp h2⟩
  -- Step 4: Rotate column 1 (and compensate column 2) so W₁ 1 1 ∈ ℝ≥0
  obtain ⟨ψ₁, _, _, hψ₁⟩ := exists_polar_phase (W₀ 1 1)
  let D₁ : SU3 := su3Diag 0 (-ψ₁)
  set W₁ : Matrix (Fin 3) (Fin 3) ℂ := W₀ * D₁.mat
  have hW1_unit : W₁ ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    Submonoid.mul_mem _ hW0_unit D₁.toUnitary.2
  have hD1_entries : D₁.mat = Matrix.diagonal ![1, Complex.exp (Complex.I * (-ψ₁ : ℝ)),
      Complex.exp (Complex.I * (ψ₁ : ℝ))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, su3Diag, SU3.mat]
  have hW1_col0 : W₁ 0 0 = 1 ∧ W₁ 1 0 = 0 ∧ W₁ 2 0 = 0 := by
    simp [W₁, hD1_entries, Matrix.mul_diagonal, hW0_col0]
  have hW1_row0 : W₁ 0 1 = 0 ∧ W₁ 0 2 = 0 := by
    simp [W₁, hD1_entries, Matrix.mul_diagonal, hW0_row0]
  have hW1_11 : W₁ 1 1 = (‖W₀ 1 1‖ : ℂ) := by
    have hm : W₁ 1 1 = W₀ 1 1 * Complex.exp (Complex.I * (-ψ₁ : ℝ)) := by
      simp [W₁, hD1_entries, Matrix.mul_diagonal]
    rw [hm]
    conv_lhs => rw [hψ₁]
    rw [mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (ψ₁ : ℂ) + Complex.I * ((-ψ₁ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, mul_one]
  have hnorm_col1 : ‖W₁ 1 1‖ ^ 2 + ‖W₁ 2 1‖ ^ 2 = 1 := by
    have hWW : W₁ᴴ * W₁ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW1_unit
    have h11 : (W₁ᴴ * W₁) 1 1 = 1 := by rw [hWW]; simp
    have hre := congrArg Complex.re h11
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, hW1_row0.1,
      zero_add, Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hre
    linarith only [hre]
  have hr1_le : ‖W₀ 1 1‖ ≤ 1 := by
    have h0 : ‖W₁ 1 1‖ = ‖W₀ 1 1‖ := by
      rw [hW1_11, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith only [h0, hnorm_col1, norm_nonneg (W₀ 1 1), sq_nonneg ‖W₁ 2 1‖]
  set a₃ : ℝ := Real.arccos ‖W₀ 1 1‖
  have ha3_mem : 0 ≤ a₃ ∧ a₃ ≤ Real.pi / 2 :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (norm_nonneg _)⟩
  have hcos_a3 : Real.cos a₃ = ‖W₀ 1 1‖ :=
    Real.cos_arccos (by linarith [norm_nonneg (W₀ 1 1)]) hr1_le
  have hsin_a3_nn : 0 ≤ Real.sin a₃ := Real.sin_nonneg_of_nonneg_of_le_pi ha3_mem.1 (by linarith)
  have hsin_a3 : Real.sin a₃ = ‖W₁ 2 1‖ := by
    have h0 : ‖W₁ 1 1‖ = Real.cos a₃ := by
      rw [hW1_11, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hcos_a3]
    have hsq : Real.sin a₃ ^ 2 = ‖W₁ 2 1‖ ^ 2 := by
      have hpyth := Real.sin_sq_add_cos_sq a₃
      rw [h0] at hnorm_col1
      linarith only [hpyth, hnorm_col1]
    nlinarith only [hsq, hsin_a3_nn, norm_nonneg (W₁ 2 1)]
  obtain ⟨b₃, hb3l, hb3r, hb3⟩ := exists_polar_phase (W₁ 2 1)
  have hW1_21 : W₁ 2 1 = Complex.exp (Complex.I * b₃) * (Real.sin a₃ : ℂ) := by
    rw [hb3, ← hsin_a3]; ring
  -- Step 5: Match T₁₂(a₃, b₃)ᴴ * W₁ = flagD3 (b₁ + b₂ + b₃)
  set Z : Matrix (Fin 3) (Fin 3) ℂ := (flagT12 a₃ b₃)ᴴ * W₁
  have hZ_unit : Z ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    Submonoid.mul_mem _ (Unitary.star_mem (flagT12_mem_unitary a₃ b₃)) hW1_unit
  have hT12_hm : (flagT12 a₃ b₃)ᴴ * flagT12 a₃ b₃ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (flagT12_mem_unitary a₃ b₃)
  have hZ_col0 : Z 0 0 = 1 ∧ Z 1 0 = 0 ∧ Z 2 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Z, flagT12, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, hW1_col0]
  have hZ_col1 : Z 0 1 = 0 ∧ Z 1 1 = 1 ∧ Z 2 1 = 0 := by
    have hT01 : flagT12 a₃ b₃ 0 1 = 0 := by simp [flagT12]
    have hT11 : flagT12 a₃ b₃ 1 1 = (Real.cos a₃ : ℂ) := by simp [flagT12]
    have hT21 : flagT12 a₃ b₃ 2 1 = Complex.exp (Complex.I * b₃) * (Real.sin a₃ : ℂ) := by
      simp [flagT12]
    have hcol : ∀ i : Fin 3, Z i 1 = ((flagT12 a₃ b₃)ᴴ * flagT12 a₃ b₃) i 1 := fun i => by
      simp only [Z, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hW1_row0.1, hW1_11, ← hcos_a3, hW1_21, hT01, hT11, hT21]
    exact ⟨by rw [hcol 0, hT12_hm]; simp, by rw [hcol 1, hT12_hm]; simp,
      by rw [hcol 2, hT12_hm]; simp⟩
  have hZ_off2 : Z 0 2 = 0 ∧ Z 1 2 = 0 := by
    have hZZ : Z * Zᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hZ_unit
    have h00 : (Z * Zᴴ) 0 0 = 1 := by rw [hZZ]; simp
    have h11 : (Z * Zᴴ) 1 1 = 1 := by rw [hZZ]; simp
    have hre0 := congrArg Complex.re h00
    have hre1 := congrArg Complex.re h11
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, hZ_col0.1, hZ_col1.1,
      hZ_col0.2.1, hZ_col1.2.1, zero_add, add_zero, Complex.add_re, Complex.one_re,
      Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      norm_one, norm_zero, one_pow, zero_pow (by decide : 2 ≠ 0)] at hre0 hre1
    exact ⟨norm_eq_zero.mp (by nlinarith only [hre0, sq_nonneg ‖Z 0 2‖, norm_nonneg (Z 0 2)]),
      norm_eq_zero.mp (by nlinarith only [hre1, sq_nonneg ‖Z 1 2‖, norm_nonneg (Z 1 2)])⟩
  have hZ_22 : Z 2 2 = Complex.exp (-Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)) := by
    have hQ1_det : (Q₁.mat * D₁.mat).det = 1 := by
      rw [Matrix.det_mul, Q₁.det_eq_one, D₁.det_eq_one, mul_one]
    have hM_mul : M * flagT12 a₃ b₃ * Z = Q₁.mat * D₁.mat := by
      have hM_mh : M * Mᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hM_unit
      have hT_mh : flagT12 a₃ b₃ * (flagT12 a₃ b₃)ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (flagT12_mem_unitary a₃ b₃)
      calc
        M * flagT12 a₃ b₃ * Z
            = M * (flagT12 a₃ b₃ * (flagT12 a₃ b₃)ᴴ) * (Mᴴ * Q₁.mat * D₁.mat) := by
              simp only [Z, W₁, W₀, Matrix.mul_assoc]
        _ = (M * Mᴴ) * Q₁.mat * D₁.mat := by
              rw [hT_mh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q₁.mat * D₁.mat := by rw [hM_mh, Matrix.one_mul]
    have hdetZ : (M * flagT12 a₃ b₃).det * Z.det = 1 := by
      rw [← Matrix.det_mul, hM_mul, hQ1_det]
    have hdet_MT : (M * flagT12 a₃ b₃).det =
        Complex.exp (Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)) := by
      have hflag := su3FlagMat_det a₁ a₂ b₁ b₂ a₃ b₃
      unfold su3FlagMat at hflag
      rw [Matrix.det_mul] at hflag
      have hd3 : (flagD3 (b₁ + b₂ + b₃)).det =
          Complex.exp (-Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)) := by
        simp [flagD3, Matrix.det_diagonal, Fin.prod_univ_three]
      rw [hd3] at hflag
      have hprod : Complex.exp (Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; have : Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ) +
            -Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      exact mul_right_cancel₀ (Complex.exp_ne_zero (-Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)))
        (by simpa [M] using hflag.trans hprod.symm)
    have hdet_Z_val : Z.det = Z 2 2 := by
      rw [Matrix.det_fin_three]
      simp [hZ_col0, hZ_col1, hZ_off2]
    rw [hdet_MT, hdet_Z_val] at hdetZ
    have hprod : Complex.exp (Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; have : Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ) +
          -Complex.I * ((b₁ + b₂ + b₃ : ℝ) : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hdetZ.trans hprod.symm)
  have hZ_eq : Z = flagD3 (b₁ + b₂ + b₃) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [flagD3, hZ_col0, hZ_col1, hZ_off2, hZ_22]
  refine ⟨a₁, a₂, b₁, b₂, a₃, b₃, D₀ * D₁, ?_, ha1_mem.1, ha1_mem.2, ha2l, ha2r, hb1l, hb1r,
    hb2l, hb2r, ha3_mem.1, ha3_mem.2, hb3l, hb3r, ?_⟩
  · intro i j hij
    rw [SU3.mat_mul]
    simp only [D₀, D₁, su3Diag, SU3.mat, Matrix.diagonal_mul_diagonal]
    exact Matrix.diagonal_apply_ne _ hij
  · apply SU3.ext
    have hM_mh : M * Mᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hM_unit
    have hT_mh : flagT12 a₃ b₃ * (flagT12 a₃ b₃)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (flagT12_mem_unitary a₃ b₃)
    simp only [su3FlagQ, su3FlagMat, SU3.mat]
    calc
      Q₀.mat * (D₀.mat * D₁.mat)
          = (M * Mᴴ) * (Q₁.mat * D₁.mat) := by
            rw [hM_mh, Matrix.one_mul]; simp [Q₁, SU3.mat_mul, Matrix.mul_assoc]
      _ = M * (flagT12 a₃ b₃ * (flagT12 a₃ b₃)ᴴ) * W₁ := by
            rw [hT_mh, Matrix.mul_one]; simp only [W₁, W₀, Matrix.mul_assoc]
      _ = M * flagT12 a₃ b₃ * Z := by simp only [Z, Matrix.mul_assoc]
      _ = flagD1 b₁ b₂ * flagS12 a₂ * flagS01 a₁ * flagT12 a₃ b₃ * flagD3 (b₁ + b₂ + b₃) := by
            rw [hZ_eq]

/-- Surjectivity of `su3ConjChart` from the compact polytope `su3ChartCompact` onto `SU(3)`. -/
theorem surjOn_su3ConjChart_compact : Set.SurjOn su3ConjChart su3ChartCompact Set.univ := by
  intro U _
  obtain ⟨Q₀, p, hp, hQ₀⟩ := U.exists_conj_su3Diag_alcove
  obtain ⟨a₁, a₂, b₁, b₂, a₃, b₃, D, hD_diag, ha1l, ha1r, ha2l, ha2r, hb1l, hb1r, hb2l, hb2r,
    ha3l, ha3r, hb3l, hb3r, hQD⟩ := exists_su3FlagQ_diag_eq Q₀
  refine ⟨![p.1, p.2, a₁, a₂, b₁, b₂, a₃, b₃], ?_, ?_⟩
  · exact ⟨hp, ha1l, ha1r, ha2l, ha2r, hb1l, hb1r, hb2l, hb2r, ha3l, ha3r, hb3l, hb3r⟩
  · have hD_comm : D * su3Diag p.1 p.2 = su3Diag p.1 p.2 * D := by
      apply SU3.ext; ext i j
      rw [SU3.mat_mul, SU3.mat_mul]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> simp [su3Diag, SU3.mat, mul_comm]
      · have hDij : D.mat i j = 0 := hD_diag i j hij
        change (D.mat * (su3Diag p.1 p.2).mat) i j = ((su3Diag p.1 p.2).mat * D.mat) i j
        have hd : (su3Diag p.1 p.2).mat = Matrix.diagonal ![Complex.exp (Complex.I * p.1),
            Complex.exp (Complex.I * p.2), Complex.exp (-Complex.I * (p.1 + p.2))] := rfl
        rw [hd, Matrix.mul_diagonal, Matrix.diagonal_mul, hDij, zero_mul, mul_zero]
    have hconjD : D * su3Diag p.1 p.2 * D⁻¹ = su3Diag p.1 p.2 := by
      rw [hD_comm]; group
    change su3FlagQ a₁ a₂ b₁ b₂ a₃ b₃ * su3Diag p.1 p.2 * (su3FlagQ a₁ a₂ b₁ b₂ a₃ b₃)⁻¹ = U
    rw [← hQD]
    calc
      (Q₀ * D) * su3Diag p.1 p.2 * (Q₀ * D)⁻¹
          = Q₀ * (D * su3Diag p.1 p.2 * D⁻¹) * Q₀⁻¹ := by group
      _ = Q₀ * su3Diag p.1 p.2 * Q₀⁻¹ := by rw [hconjD]
      _ = U := hQ₀

end

end BotgeAnalysisLean
