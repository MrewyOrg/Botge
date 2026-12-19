/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3HeatKernel
public import BotgeAnalysisLean.SU3Weingarten
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite-`N` `SU(3)` Makeenko–Migdal Equations and 4-Face Loop Calculus

Formalizes the finite-`N` continuum loop calculus on `(SU(3), su3Haar)`:

1. Explicit skew-Hermitian Gell-Mann basis `gellMannT : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ`
   (`T_a = (i / 2) λ_a`), exact Casimir sums, and finite Fierz identities.
2. Explicit one-parameter subgroups `su3OneParam`, right-invariant Lie derivatives `su3LieDeriv`,
   Laplacian `su3Laplacian`, coordinate-trace Laplacians, and the pointwise 4-face
   Fierz–Laplacian crossing identity (Driver–Gabriel–Hall–Kemp 2017).
3. Exact low-degree heat-kernel entry integrals (`(1, 0)`, `(0, 1)`, `(1, 1)` via zero-`sqrt`
   `irrepSpace 1 1 ⊕ ℂ · I₃`), closed-form 4-face expectations, and the finite-`N`
   Makeenko–Migdal PDE.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter Matrix MeasureTheory Topology
open scoped InnerProductSpace

/-! ### Part 1: Skew-Hermitian Gell-Mann Basis and Finite Fierz Identities -/

/-- Explicit skew-Hermitian Gell-Mann generators `T_a = (i / 2) λ_a` for `su(3)` (`a : Fin 8`). -/
noncomputable def gellMannT : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => ![![0, Complex.I / 2, 0], ![Complex.I / 2, 0, 0], ![0, 0, 0]]
  | 1 => ![![0, 1 / 2, 0], ![-(1 / 2), 0, 0], ![0, 0, 0]]
  | 2 => ![![Complex.I / 2, 0, 0], ![0, -(Complex.I / 2), 0], ![0, 0, 0]]
  | 3 => ![![0, 0, Complex.I / 2], ![0, 0, 0], ![Complex.I / 2, 0, 0]]
  | 4 => ![![0, 0, 1 / 2], ![0, 0, 0], ![-(1 / 2), 0, 0]]
  | 5 => ![![0, 0, 0], ![0, 0, Complex.I / 2], ![0, Complex.I / 2, 0]]
  | 6 => ![![0, 0, 0], ![0, 0, 1 / 2], ![0, -(1 / 2), 0]]
  | 7 => ![![Complex.I / (2 * (Real.sqrt 3 : ℂ)), 0, 0],
           ![0, Complex.I / (2 * (Real.sqrt 3 : ℂ)), 0],
           ![0, 0, -Complex.I / (Real.sqrt 3 : ℂ)]]

private theorem inv_sqrt3_mul_self :
    ((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹ = (1 / 3 : ℂ) := by
  have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  field_simp [hne]
  rw [sq]
  exact h.symm

private theorem sqrt3_c_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- Each skew-Hermitian Gell-Mann generator satisfies `T_aᴴ = -T_a`. -/
theorem gellMannT_skewHerm (a : Fin 8) : (gellMannT a)ᴴ = -gellMannT a := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, neg_div]

/-- Each Gell-Mann generator is traceless: `Tr(T_a) = 0`. -/
theorem gellMannT_trace (a : Fin 8) : (gellMannT a).trace = 0 := by
  fin_cases a <;> simp [gellMannT, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

/-- Trace orthogonality of the Gell-Mann basis: `Tr(T_a T_b) = -(1/2) δ_{ab}`. -/
theorem gellMannT_ortho (a b : Fin 8) :
    (gellMannT a * gellMannT b).trace = if a = b then -(1 / 2 : ℂ) else 0 := by
  have hsq : ((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹ = (1 / 3 : ℂ) := inv_sqrt3_mul_self
  have hsq2 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_c_sq
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    simp only [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add]
  all_goals
    first
    | (ring_nf; norm_num [Complex.I_sq, hsq]; done)
    | (field_simp [hne]; norm_num [Complex.I_sq, hsq2])

/-- Matrix Fierz completeness identity for the skew-Hermitian Gell-Mann basis:
`∑_{a=1}^8 T_a Y T_a = -(1/2) Tr(Y) I₃ + (1/6) Y`. -/
theorem sum_gellMannT_mul_mat_mul (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a : Fin 8, gellMannT a * Y * gellMannT a =
      (-(1 / 2 : ℂ) * Y.trace) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 / 6 : ℂ) • Y := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_c_sq
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sum_apply, Fin.sum_univ_eight, Matrix.mul_apply, Fin.sum_univ_three,
      gellMannT, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
      Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
  all_goals
    field_simp [hne]
    simp only [hsq, Complex.I_sq]
    ring

/-- Quadratic Casimir of the fundamental representation: `∑_a T_a² = -(4/3) I₃`. -/
theorem sum_gellMannT_sq :
    ∑ a : Fin 8, gellMannT a * gellMannT a = -(4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := sum_gellMannT_mul_mat_mul (1 : Matrix (Fin 3) (Fin 3) ℂ)
  simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h
  rw [h]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

/-- Double-commutator adjoint Casimir: `∑_a [T_a, [T_a, Y]] = -3 Y + Tr(Y) I₃`. -/
theorem sum_gellMannT_double_comm (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a : Fin 8, (gellMannT a * (gellMannT a * Y - Y * gellMannT a) -
        (gellMannT a * Y - Y * gellMannT a) * gellMannT a) =
      -(3 : ℂ) • Y + Y.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hexp : ∀ a : Fin 8,
      gellMannT a * (gellMannT a * Y - Y * gellMannT a) -
        (gellMannT a * Y - Y * gellMannT a) * gellMannT a =
      (gellMannT a * gellMannT a) * Y - (2 : ℂ) • (gellMannT a * Y * gellMannT a) +
        Y * (gellMannT a * gellMannT a) := fun a => by
    ext i j; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.smul_sum, sum_gellMannT_sq, sum_gellMannT_mul_mat_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
  ring

/-- Trace Fierz identity: `∑_a Tr(M₁ T_a M₂ T_a) = -(1/2) Tr(M₁) Tr(M₂) + (1/6) Tr(M₁ M₂)`. -/
theorem sum_gellMannT_trace_fierz (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a : Fin 8, (M₁ * gellMannT a * M₂ * gellMannT a).trace =
      -(1 / 2 : ℂ) * M₁.trace * M₂.trace + (1 / 6 : ℂ) * (M₁ * M₂).trace := by
  have h1 : ∑ a : Fin 8, (M₁ * gellMannT a * M₂ * gellMannT a).trace =
      (M₁ * ∑ a : Fin 8, gellMannT a * M₂ * gellMannT a).trace := by
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => by simp only [Matrix.mul_assoc]
  rw [h1, sum_gellMannT_mul_mat_mul, Matrix.mul_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.mul_one, smul_eq_mul, smul_eq_mul]
  ring

/-! ### Part 2: One-Parameter Subgroups, Lie Derivatives, and 4-Face Fierz–Laplacian -/

/-- Elementary 2×2 unitary rotation embedded into rows/columns `(i, j)` of a 3×3 matrix. -/
noncomputable def su3Rot (i j : Fin 3) (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun r k =>
    if r = i ∧ k = i then c
    else if r = j ∧ k = j then c
    else if r = i ∧ k = j then s
    else if r = j ∧ k = i then -star s
    else if r = k then 1 else 0

/-- Elementary 1-parameter `SU(2) ↪ SU(3)` subgroup acting on coordinates `(i, j)` with phase `ph`.
-/
noncomputable def su3OneParamSub (i j : Fin 3) (hij : i < j) (ph : ℂ) (s : ℝ)
    (hph : ‖ph‖ = 1) : SU3 :=
  ⟨⟨su3Rot i j (Real.cos (s / 2)) (ph * Real.sin (s / 2)), by
    have hps : (starRingEnd ℂ) ph * ph = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hph]; norm_num
    have hps' : ph * (starRingEnd ℂ) ph = 1 := by rwa [mul_comm]
    have hc : Complex.cos ((s : ℂ) / 2) ^ 2 + Complex.sin ((s : ℂ) / 2) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq _
    have hsc : (starRingEnd ℂ) (Complex.cos ((s : ℂ) / 2)) = Complex.cos ((s : ℂ) / 2) := by
      rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, Complex.conj_ofReal]
    have hss : (starRingEnd ℂ) (Complex.sin ((s : ℂ) / 2)) = Complex.sin ((s : ℂ) / 2) := by
      rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, Complex.conj_ofReal]
    rw [Matrix.mem_unitaryGroup_iff]
    ext r k
    rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))
    all_goals
      fin_cases r <;> fin_cases k <;>
        simp only [su3Rot, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, and_self, and_false, false_and,
          Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat,
          zero_mul, add_zero, zero_add]
      all_goals
        simp only [Complex.star_def, map_mul, hsc, hss, Complex.conj_conj,
          map_neg, map_zero, map_one]
        first
        | (ring; done)
        | (linear_combination hc + Complex.sin ((s : ℂ) / 2) ^ 2 * hps')⟩, by
    have hps : ph * (starRingEnd ℂ) ph = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hph]; norm_num
    have hc : Complex.cos ((s : ℂ) / 2) ^ 2 + Complex.sin ((s : ℂ) / 2) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq _
    have hss : (starRingEnd ℂ) (Complex.sin ((s : ℂ) / 2)) = Complex.sin ((s : ℂ) / 2) := by
      rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, Complex.conj_ofReal]
    rw [Matrix.det_fin_three]
    fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))
    all_goals
      simp only [su3Rot, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, and_self, and_false, false_and,
        Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat,
        mul_zero, zero_mul, add_zero, mul_one, one_mul, neg_zero, mul_neg]
      simp only [Complex.star_def, map_mul, hss]
      linear_combination hc + Complex.sin ((s : ℂ) / 2) ^ 2 * hps⟩

/-- Explicit one-parameter subgroup `exp(s · T_a) ∈ SU(3)` for each Gell-Mann generator `T_a`. -/
noncomputable def su3OneParam : Fin 8 → ℝ → SU3
  | 0, s => su3OneParamSub 0 1 (by decide) Complex.I s Complex.norm_I
  | 1, s => su3OneParamSub 0 1 (by decide) 1 s norm_one
  | 2, s => su3Diag (s / 2) (-(s / 2))
  | 3, s => su3OneParamSub 0 2 (by decide) Complex.I s Complex.norm_I
  | 4, s => su3OneParamSub 0 2 (by decide) 1 s norm_one
  | 5, s => su3OneParamSub 1 2 (by decide) Complex.I s Complex.norm_I
  | 6, s => su3OneParamSub 1 2 (by decide) 1 s norm_one
  | 7, s => su3Diag (s / (2 * Real.sqrt 3)) (s / (2 * Real.sqrt 3))

theorem su3OneParam_zero (a : Fin 8) : su3OneParam a 0 = 1 := by
  apply SU3.ext; rw [SU3.mat_one]; ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [SU3.mat, su3OneParam, su3OneParamSub, su3Rot, su3Diag,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]

private theorem hasDerivAt_cos_half (s : ℝ) :
    HasDerivAt (fun r : ℝ => (Real.cos (r / 2) : ℂ)) (-(Real.sin (s / 2) : ℂ) / 2) s := by
  have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2 : ℝ) s := (hasDerivAt_id s).div_const 2
  have h2 := (Real.hasDerivAt_cos (s / 2)).comp s h1
  refine h2.ofReal_comp.congr_deriv ?_
  push_cast; ring

private theorem hasDerivAt_sin_half (s : ℝ) :
    HasDerivAt (fun r : ℝ => (Real.sin (r / 2) : ℂ)) ((Real.cos (s / 2) : ℂ) / 2) s := by
  have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2 : ℝ) s := (hasDerivAt_id s).div_const 2
  have h2 := (Real.hasDerivAt_sin (s / 2)).comp s h1
  refine h2.ofReal_comp.congr_deriv ?_
  push_cast; ring

private theorem hasDerivAt_exp_I_mul (c s : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((c * r : ℝ) : ℂ)))
      ((Complex.I * (c : ℂ)) * Complex.exp (Complex.I * ((c * s : ℝ) : ℂ))) s := by
  have h1 : HasDerivAt (fun r : ℝ => ((c * r : ℝ) : ℂ)) (c : ℂ) s := by
    have hr := ((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c)
    exact hr.ofReal_comp
  have h2 := (h1.const_mul Complex.I).cexp
  exact h2.congr_deriv (by ring)

/-- Derivative of each matrix entry of `su3OneParam a` equals `(exp(s T_a) · T_a)_{ij}`. -/
theorem hasDerivAt_su3OneParam_entry (a : Fin 8) (i j : Fin 3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (su3OneParam a r).mat i j)
      (((su3OneParam a s).mat * gellMannT a) i j) s := by
  have hsq : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hcos_I : HasDerivAt (fun r : ℝ => (Real.cos (r / 2) : ℂ))
      (Complex.I * (Real.sin (s / 2) : ℂ) * (Complex.I / 2)) s :=
    (hasDerivAt_cos_half s).congr_deriv (by ring_nf; simp only [Complex.I_sq]; ring)
  have hcos_I' : HasDerivAt (fun r : ℝ => (Real.cos (r / 2) : ℂ))
      (-(Real.sin (s / 2) : ℂ) * (1 / 2)) s :=
    (hasDerivAt_cos_half s).congr_deriv (by ring)
  have hsin_I : HasDerivAt (fun r : ℝ => Complex.I * (Real.sin (r / 2) : ℂ))
      ((Real.cos (s / 2) : ℂ) * (Complex.I / 2)) s :=
    ((hasDerivAt_sin_half s).const_mul Complex.I).congr_deriv (by ring)
  have hsin_r : HasDerivAt (fun r : ℝ => (Real.sin (r / 2) : ℂ))
      ((Real.cos (s / 2) : ℂ) * (1 / 2)) s :=
    (hasDerivAt_sin_half s).congr_deriv (by ring)
  have hsin_nr : HasDerivAt (fun r : ℝ => -(Real.sin (r / 2) : ℂ))
      ((Real.cos (s / 2) : ℂ) * -(1 / 2)) s :=
    (hasDerivAt_sin_half s).neg.congr_deriv (by ring)
  have hdiag (c : ℝ) : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (c * r : ℝ)))
      (Complex.exp (Complex.I * (c * s : ℝ)) * (Complex.I * c)) s :=
    (hasDerivAt_exp_I_mul c s).congr_deriv (by ring)
  have hrot_i (k₁ k₂ : Fin 3) (hk : k₁ < k₂) :
      HasDerivAt (fun r : ℝ => (su3OneParamSub k₁ k₂ hk Complex.I r Complex.norm_I).mat i j)
        (((su3OneParamSub k₁ k₂ hk Complex.I s Complex.norm_I).mat *
          Matrix.of (fun p q => if (p = k₁ ∧ q = k₂) ∨ (p = k₂ ∧ q = k₁)
            then Complex.I / 2 else 0)) i j)
        s := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases k₁ <;> fin_cases k₂ <;> try (exact absurd hk (by decide))
    all_goals
      fin_cases i <;> fin_cases j <;>
        simp only [su3OneParamSub, su3Rot, SU3.mat, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, and_self, and_false, false_and, or_self, or_false, false_or,
          star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
          mul_zero, zero_mul, add_zero, zero_add, neg_mul]
      all_goals first
        | exact hasDerivAt_const s (0 : ℂ)
        | exact hasDerivAt_const s (1 : ℂ)
        | exact hcos_I
        | exact hcos_I.congr_deriv (by ring)
        | exact hsin_I
        | exact hsin_I.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)
  have hrot_1 (k₁ k₂ : Fin 3) (hk : k₁ < k₂) :
      HasDerivAt (fun r : ℝ => (su3OneParamSub k₁ k₂ hk 1 r norm_one).mat i j)
        (((su3OneParamSub k₁ k₂ hk 1 s norm_one).mat *
          Matrix.of (fun p q => if p = k₁ ∧ q = k₂ then (1 / 2 : ℂ)
            else if p = k₂ ∧ q = k₁ then -(1 / 2 : ℂ) else 0)) i j)
        s := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases k₁ <;> fin_cases k₂ <;> try (exact absurd hk (by decide))
    all_goals
      fin_cases i <;> fin_cases j <;>
        simp only [su3OneParamSub, su3Rot, SU3.mat, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, and_self, and_false, false_and,
          Complex.star_def, Complex.conj_ofReal,
          mul_zero, zero_mul, add_zero, zero_add, one_mul]
      all_goals first
        | exact hasDerivAt_const s (0 : ℂ)
        | exact hasDerivAt_const s (1 : ℂ)
        | exact hcos_I'
        | exact hcos_I'.congr_deriv (by ring)
        | exact hsin_r
        | exact hsin_nr
  have hdiagMat (c₁ c₂ : ℝ) :
      HasDerivAt (fun r : ℝ => (su3Diag (c₁ * r) (c₂ * r)).mat i j)
        (((su3Diag (c₁ * s) (c₂ * s)).mat * Matrix.diagonal
          ![Complex.I * c₁, Complex.I * c₂, -(Complex.I * (c₁ + c₂))]) i j) s := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [su3Diag, SU3.mat, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add]
    all_goals first
      | exact hasDerivAt_const s (0 : ℂ)
      | exact hdiag c₁
      | exact hdiag c₂
      | exact ((hdiag (-(c₁ + c₂))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => by congr 1; push_cast; ring)).congr_deriv
          (by congr 1; · congr 1; push_cast; ring
              · push_cast; ring)
  have hgI (m : Fin 8) (k₁ k₂ : Fin 3) (hm : gellMannT m = Matrix.of (fun p q =>
      if (p = k₁ ∧ q = k₂) ∨ (p = k₂ ∧ q = k₁) then Complex.I / 2 else 0)) (hk : k₁ < k₂)
      (h : ∀ r, su3OneParam m r = su3OneParamSub k₁ k₂ hk Complex.I r Complex.norm_I) :
      HasDerivAt (fun r => (su3OneParam m r).mat i j)
        (((su3OneParam m s).mat * gellMannT m) i j) s := by
    rw [show (fun r => (su3OneParam m r).mat i j) = _ from funext fun r => by rw [h r], h s, hm]
    exact hrot_i k₁ k₂ hk
  have hg1 (m : Fin 8) (k₁ k₂ : Fin 3) (hm : gellMannT m = Matrix.of (fun p q =>
      if p = k₁ ∧ q = k₂ then (1 / 2 : ℂ) else if p = k₂ ∧ q = k₁ then -(1 / 2 : ℂ) else 0))
      (hk : k₁ < k₂) (h : ∀ r, su3OneParam m r = su3OneParamSub k₁ k₂ hk 1 r norm_one) :
      HasDerivAt (fun r => (su3OneParam m r).mat i j)
        (((su3OneParam m s).mat * gellMannT m) i j) s := by
    rw [show (fun r => (su3OneParam m r).mat i j) = _ from funext fun r => by rw [h r], h s, hm]
    exact hrot_1 k₁ k₂ hk
  have hgD (m : Fin 8) (c₁ c₂ : ℝ) (hm : gellMannT m = Matrix.diagonal
      ![Complex.I * c₁, Complex.I * c₂, -(Complex.I * (c₁ + c₂))])
      (h : ∀ r, su3OneParam m r = su3Diag (c₁ * r) (c₂ * r)) :
      HasDerivAt (fun r => (su3OneParam m r).mat i j)
        (((su3OneParam m s).mat * gellMannT m) i j) s := by
    rw [show (fun r => (su3OneParam m r).mat i j) = _ from funext fun r => by rw [h r], h s, hm]
    exact hdiagMat c₁ c₂
  fin_cases a
  · exact hgI 0 0 1 (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) (by decide) (fun _ => rfl)
  · exact hg1 1 0 1 (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) (by decide) (fun _ => rfl)
  · exact hgD 2 (1 / 2) (-(1 / 2)) (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring)
      (fun r => by simp only [su3OneParam]; congr 1 <;> ring)
  · exact hgI 3 0 2 (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) (by decide) (fun _ => rfl)
  · exact hg1 4 0 2 (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) (by decide) (fun _ => rfl)
  · exact hgI 5 1 2 (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) (by decide) (fun _ => rfl)
  · exact hg1 6 1 2 (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) (by decide) (fun _ => rfl)
  · exact hgD 7 (1 / (2 * Real.sqrt 3)) (1 / (2 * Real.sqrt 3)) (by
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [gellMannT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      all_goals field_simp [hsq]
      norm_num)
      (fun r => by simp only [su3OneParam]; congr 1 <;> ring)

private theorem hasDerivAt_su3OneParam_inv_entry (a : Fin 8) (i j : Fin 3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (su3OneParam a r)⁻¹.mat i j)
      ((-(gellMannT a * (su3OneParam a s)⁻¹.mat)) i j) s := by
  have hst : (fun r : ℝ => (su3OneParam a r)⁻¹.mat i j) =
      fun r : ℝ => star ((su3OneParam a r).mat j i) := by
    funext r; rw [SU3.mat_inv, Matrix.conjTranspose_apply]
  rw [hst]
  have hd := hasDerivAt_su3OneParam_entry a j i s
  have hdc : HasDerivAt (fun r : ℝ => (starRingEnd ℂ) ((su3OneParam a r).mat j i))
      ((starRingEnd ℂ) (((su3OneParam a s).mat * gellMannT a) j i)) s :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hd
  refine hdc.congr_deriv ?_
  have hmat : ((su3OneParam a s).mat * gellMannT a)ᴴ = -(gellMannT a * (su3OneParam a s)⁻¹.mat) :=
    by rw [Matrix.conjTranspose_mul, gellMannT_skewHerm, Matrix.neg_mul, SU3.mat_inv]
  have hij := congrFun (congrFun hmat i) j
  simpa [Matrix.conjTranspose_apply] using hij

private theorem hasDerivAt_mat_mul_entry {f g : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {f' g' : Matrix (Fin 3) (Fin 3) ℂ} {s : ℝ}
    (hf : ∀ i j, HasDerivAt (fun r => f r i j) (f' i j) s)
    (hg : ∀ i j, HasDerivAt (fun r => g r i j) (g' i j) s)
    (i j : Fin 3) :
    HasDerivAt (fun r => (f r * g r) i j) ((f' * g s + f s * g') i j) s := by
  have hsum : HasDerivAt (fun r => ∑ k : Fin 3, f r i k * g r k j)
      (∑ k : Fin 3, (f' i k * g s k j + f s i k * g' k j)) s :=
    HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)
  refine hsum.congr_deriv ?_
  simp [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]

private theorem hasDerivAt_const_mul_mat (C : Matrix (Fin 3) (Fin 3) ℂ)
    {g : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {g' : Matrix (Fin 3) (Fin 3) ℂ} {s : ℝ}
    (hg : ∀ i j, HasDerivAt (fun r => g r i j) (g' i j) s) (i j : Fin 3) :
    HasDerivAt (fun r => (C * g r) i j) ((C * g') i j) s :=
  (hasDerivAt_mat_mul_entry (f := fun _ => C) (f' := 0)
    (fun r k => hasDerivAt_const s (C r k)) hg i j).congr_deriv (by simp)

private theorem hasDerivAt_mat_mul_const {f : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {f' : Matrix (Fin 3) (Fin 3) ℂ} (C : Matrix (Fin 3) (Fin 3) ℂ) {s : ℝ}
    (hf : ∀ i j, HasDerivAt (fun r => f r i j) (f' i j) s) (i j : Fin 3) :
    HasDerivAt (fun r => (f r * C) i j) ((f' * C) i j) s :=
  (hasDerivAt_mat_mul_entry (g := fun _ => C) (g' := 0)
    hf (fun r k => hasDerivAt_const s (C r k)) i j).congr_deriv (by simp)

private theorem hasDerivAt_trace_fn {f : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {f' : Matrix (Fin 3) (Fin 3) ℂ} {s : ℝ}
    (hf : ∀ i j, HasDerivAt (fun r => f r i j) (f' i j) s) :
    HasDerivAt (fun r => (f r).trace) f'.trace s := by
  simpa [Matrix.trace, Matrix.diag] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hf i i

/-- Right-invariant Lie derivative `(X_a f)(U) = d/ds|_{s=0} f(U exp(s T_a))` on `SU(3)`. -/
noncomputable def su3LieDeriv (a : Fin 8) (f : SU3 → ℂ) (U : SU3) : ℂ :=
  deriv (fun s : ℝ => f (U * su3OneParam a s)) 0

/-- Bi-invariant Casimir Laplacian `Δ f = ∑_{a=1}^8 X_a² f` on `SU(3)`. -/
noncomputable def su3Laplacian (f : SU3 → ℂ) (U : SU3) : ℂ :=
  ∑ a : Fin 8, su3LieDeriv a (su3LieDeriv a f) U

private theorem su3LieDeriv_trace_mul (a : Fin 8) (A B : Matrix (Fin 3) (Fin 3) ℂ) (U : SU3) :
    su3LieDeriv a (fun X => (A * X.mat * B).trace) U = (A * U.mat * gellMannT a * B).trace := by
  unfold su3LieDeriv
  have hf := hasDerivAt_trace_fn fun i j =>
    hasDerivAt_mat_mul_const B
      (hasDerivAt_const_mul_mat A
        (hasDerivAt_const_mul_mat U.mat (fun u v => hasDerivAt_su3OneParam_entry a u v 0))) i j
  have hcongr : (fun s : ℝ => (A * (U * su3OneParam a s).mat * B).trace) =
      fun s : ℝ => (A * (U.mat * (su3OneParam a s).mat) * B).trace := by
    funext s; rw [SU3.mat_mul]
  rw [hcongr, hf.deriv]
  simp [su3OneParam_zero, SU3.mat_one, Matrix.mul_assoc]

/-- Exact Laplacian of `X ↦ Tr(A X B)`: `Δ Tr(A X B) = -(4/3) Tr(A X B)`. -/
theorem su3Laplacian_trace_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) (U : SU3) :
    su3Laplacian (fun X => (A * X.mat * B).trace) U = -(4 / 3 : ℂ) * (A * U.mat * B).trace := by
  unfold su3Laplacian
  have hterm : ∀ a : Fin 8,
      su3LieDeriv a (su3LieDeriv a (fun X => (A * X.mat * B).trace)) U =
        (A * U.mat * (gellMannT a * gellMannT a) * B).trace := fun a => by
    have hfun : su3LieDeriv a (fun X => (A * X.mat * B).trace) =
        fun X => (A * X.mat * (gellMannT a * B)).trace := by
      funext X; rw [su3LieDeriv_trace_mul]; simp only [Matrix.mul_assoc]
    rw [hfun, su3LieDeriv_trace_mul]; simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_gellMannT_sq,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

private theorem su3LieDeriv_trace_inv_mul (a : Fin 8) (A B : Matrix (Fin 3) (Fin 3) ℂ) (U : SU3) :
    su3LieDeriv a (fun X => (A * X⁻¹.mat * B).trace) U =
      -(A * gellMannT a * U⁻¹.mat * B).trace := by
  unfold su3LieDeriv
  have hinv : ∀ s : ℝ, (U * su3OneParam a s)⁻¹.mat = (su3OneParam a s)⁻¹.mat * U⁻¹.mat :=
    fun s => by rw [_root_.mul_inv_rev, SU3.mat_mul]
  have hf := hasDerivAt_trace_fn fun i j =>
    hasDerivAt_mat_mul_const B
      (hasDerivAt_const_mul_mat A
        (hasDerivAt_mat_mul_const U⁻¹.mat
          (fun u v => hasDerivAt_su3OneParam_inv_entry a u v 0))) i j
  have hcongr : (fun s : ℝ => (A * (U * su3OneParam a s)⁻¹.mat * B).trace) =
      fun s : ℝ => (A * ((su3OneParam a s)⁻¹.mat * U⁻¹.mat) * B).trace := by
    funext s; rw [hinv s]
  rw [hcongr, hf.deriv]
  simp [su3OneParam_zero, SU3.mat_one, Matrix.mul_assoc]

/-- Exact Laplacian of `X ↦ Tr(A X⁻¹ B)`: `Δ Tr(A X⁻¹ B) = -(4/3) Tr(A X⁻¹ B)`. -/
theorem su3Laplacian_trace_inv_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) (U : SU3) :
    su3Laplacian (fun X => (A * X⁻¹.mat * B).trace) U = -(4 / 3 : ℂ) * (A * U⁻¹.mat * B).trace := by
  unfold su3Laplacian
  have hterm : ∀ a : Fin 8,
      su3LieDeriv a (su3LieDeriv a (fun X => (A * X⁻¹.mat * B).trace)) U =
        (A * (gellMannT a * gellMannT a) * U⁻¹.mat * B).trace := fun a => by
    have hfun : su3LieDeriv a (fun X => (A * X⁻¹.mat * B).trace) =
        fun X => -((A * gellMannT a) * X⁻¹.mat * B).trace := by
      funext X; rw [su3LieDeriv_trace_inv_mul]
    rw [hfun]
    have hneg : su3LieDeriv a (fun X => -((A * gellMannT a) * X⁻¹.mat * B).trace) U =
        -su3LieDeriv a (fun X => ((A * gellMannT a) * X⁻¹.mat * B).trace) U := by
      unfold su3LieDeriv; exact deriv.neg
    rw [hneg, su3LieDeriv_trace_inv_mul]; simp only [neg_neg, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_gellMannT_sq, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]

private theorem su3LieDeriv_trace_conj (a : Fin 8) (A B : Matrix (Fin 3) (Fin 3) ℂ) (U : SU3) :
    su3LieDeriv a (fun X => (X⁻¹.mat * A * X.mat * B).trace) U =
      ((U⁻¹.mat * A * U.mat * gellMannT a - gellMannT a * (U⁻¹.mat * A * U.mat)) * B).trace := by
  unfold su3LieDeriv
  have hcongr : (fun s : ℝ => ((U * su3OneParam a s)⁻¹.mat * A * (U * su3OneParam a s).mat *
      B).trace) = fun s : ℝ => ((su3OneParam a s)⁻¹.mat * (U⁻¹.mat * A * U.mat) *
        (su3OneParam a s).mat * B).trace := by
    funext s; rw [_root_.mul_inv_rev, SU3.mat_mul, SU3.mat_mul]; simp only [Matrix.mul_assoc]
  have hf := hasDerivAt_trace_fn fun i j =>
    hasDerivAt_mat_mul_const B
      (hasDerivAt_mat_mul_entry
        (f := fun s => (su3OneParam a s)⁻¹.mat * (U⁻¹.mat * A * U.mat))
        (g := fun s => (su3OneParam a s).mat)
        (hasDerivAt_mat_mul_const (U⁻¹.mat * A * U.mat)
          (fun u v => hasDerivAt_su3OneParam_inv_entry a u v 0))
        (fun u v => hasDerivAt_su3OneParam_entry a u v 0)) i j
  rw [hcongr, hf.deriv]
  simp only [su3OneParam_zero, inv_one, SU3.mat_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.neg_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg, Matrix.mul_assoc]
  ring

/-- Exact Laplacian of conjugation `X ↦ Tr(X⁻¹ A X B)`:
`Δ Tr(X⁻¹ A X B) = -3 Tr(X⁻¹ A X B) + Tr(A) Tr(B)`. -/
theorem su3Laplacian_trace_conj (A B : Matrix (Fin 3) (Fin 3) ℂ) (U : SU3) :
    su3Laplacian (fun X => (X⁻¹.mat * A * X.mat * B).trace) U =
      -(3 : ℂ) * (U⁻¹.mat * A * U.mat * B).trace + A.trace * B.trace := by
  unfold su3Laplacian
  have hterm : ∀ a : Fin 8,
      su3LieDeriv a (su3LieDeriv a (fun X => (X⁻¹.mat * A * X.mat * B).trace)) U =
        ((gellMannT a * (gellMannT a * (U⁻¹.mat * A * U.mat) -
            (U⁻¹.mat * A * U.mat) * gellMannT a) -
          (gellMannT a * (U⁻¹.mat * A * U.mat) -
            (U⁻¹.mat * A * U.mat) * gellMannT a) * gellMannT a) * B).trace := fun a => by
    have hfun : su3LieDeriv a (fun X => (X⁻¹.mat * A * X.mat * B).trace) =
        fun X => (X⁻¹.mat * A * X.mat * (gellMannT a * B)).trace -
          (X⁻¹.mat * A * X.mat * (B * gellMannT a)).trace := by
      funext X
      rw [su3LieDeriv_trace_conj, Matrix.sub_mul, Matrix.trace_sub]
      congr 1
      · simp only [Matrix.mul_assoc]
      · rw [Matrix.mul_assoc (gellMannT a) _ B, Matrix.trace_mul_comm (gellMannT a),
          Matrix.mul_assoc]
    rw [hfun]
    have hsub : su3LieDeriv a (fun X => (X⁻¹.mat * A * X.mat * (gellMannT a * B)).trace -
        (X⁻¹.mat * A * X.mat * (B * gellMannT a)).trace) U =
      su3LieDeriv a (fun X => (X⁻¹.mat * A * X.mat * (gellMannT a * B)).trace) U -
        su3LieDeriv a (fun X => (X⁻¹.mat * A * X.mat * (B * gellMannT a)).trace) U := by
      unfold su3LieDeriv
      have hd1 : DifferentiableAt ℝ (fun s => ((U * su3OneParam a s)⁻¹.mat * A *
          (U * su3OneParam a s).mat * (gellMannT a * B)).trace) 0 := by
        have hcongr : (fun s => ((U * su3OneParam a s)⁻¹.mat * A * (U * su3OneParam a s).mat *
            (gellMannT a * B)).trace) = fun s => ((su3OneParam a s)⁻¹.mat * (U⁻¹.mat * A * U.mat) *
              (su3OneParam a s).mat * (gellMannT a * B)).trace := by
          funext s; rw [_root_.mul_inv_rev, SU3.mat_mul, SU3.mat_mul]; simp only [Matrix.mul_assoc]
        rw [hcongr]
        exact (hasDerivAt_trace_fn fun i j =>
          hasDerivAt_mat_mul_const (gellMannT a * B)
            (hasDerivAt_mat_mul_entry
              (f := fun s => (su3OneParam a s)⁻¹.mat * (U⁻¹.mat * A * U.mat))
              (g := fun s => (su3OneParam a s).mat)
              (hasDerivAt_mat_mul_const (U⁻¹.mat * A * U.mat)
                (fun u v => hasDerivAt_su3OneParam_inv_entry a u v 0))
              (fun u v => hasDerivAt_su3OneParam_entry a u v 0)) i j).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun s => ((U * su3OneParam a s)⁻¹.mat * A *
          (U * su3OneParam a s).mat * (B * gellMannT a)).trace) 0 := by
        have hcongr : (fun s => ((U * su3OneParam a s)⁻¹.mat * A * (U * su3OneParam a s).mat *
            (B * gellMannT a)).trace) = fun s => ((su3OneParam a s)⁻¹.mat * (U⁻¹.mat * A * U.mat) *
              (su3OneParam a s).mat * (B * gellMannT a)).trace := by
          funext s; rw [_root_.mul_inv_rev, SU3.mat_mul, SU3.mat_mul]; simp only [Matrix.mul_assoc]
        rw [hcongr]
        exact (hasDerivAt_trace_fn fun i j =>
          hasDerivAt_mat_mul_const (B * gellMannT a)
            (hasDerivAt_mat_mul_entry
              (f := fun s => (su3OneParam a s)⁻¹.mat * (U⁻¹.mat * A * U.mat))
              (g := fun s => (su3OneParam a s).mat)
              (hasDerivAt_mat_mul_const (U⁻¹.mat * A * U.mat)
                (fun u v => hasDerivAt_su3OneParam_inv_entry a u v 0))
              (fun u v => hasDerivAt_su3OneParam_entry a u v 0)) i j).differentiableAt
      exact deriv_sub hd1 hd2
    rw [hsub, su3LieDeriv_trace_conj, su3LieDeriv_trace_conj]
    set Y := U⁻¹.mat * A * U.mat
    set T := gellMannT a
    have htr_cyc : ∀ P Q R : Matrix (Fin 3) (Fin 3) ℂ, (P * Q * R).trace = (R * P * Q).trace :=
      fun P Q R => by rw [Matrix.trace_mul_comm (P * Q) R, Matrix.mul_assoc]
    calc ((Y * T - T * Y) * (T * B)).trace - ((Y * T - T * Y) * (B * T)).trace
        = (Y * T * T * B).trace - (T * Y * T * B).trace -
            ((Y * T * B * T).trace - (T * Y * B * T).trace) := by
          simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
      _ = (Y * T * T * B).trace - (T * Y * T * B).trace -
            ((T * Y * T * B).trace - (T * T * Y * B).trace) := by
          rw [htr_cyc (Y * T) B T, htr_cyc (T * Y) B T]
          simp only [Matrix.mul_assoc]
      _ = ((T * (T * Y - Y * T) - (T * Y - Y * T) * T) * B).trace := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]; ring
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_gellMannT_double_comm,
    Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have htr_conj : (U⁻¹.mat * A * U.mat).trace = A.trace := by
    rw [Matrix.trace_mul_comm (U⁻¹.mat * A) U.mat, ← Matrix.mul_assoc,
      SU3.mat_inv, U.mul_conjTranspose_self, Matrix.one_mul]
  rw [htr_conj]

/-- Four-face crossing holonomy observable `Tr(X₃⁻¹ X₄⁻¹ M₁ X₂ X₃ M₂)`. -/
noncomputable def su3FourFaceObs (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) (_X₁ X₂ X₃ X₄ : SU3) : ℂ :=
  (X₃⁻¹.mat * X₄⁻¹.mat * M₁ * X₂.mat * X₃.mat * M₂).trace

/-- Pointwise finite-`N` `SU(3)` 4-face Fierz–Laplacian identity (Driver–Gabriel–Hall–Kemp 2017):
`(1/2)(Δ₁ - Δ₂ + Δ₃ - Δ₄) Tr(X₃⁻¹ X₄⁻¹ M₁ X₂ X₃ M₂) =
(1/2) Tr(X₄⁻¹ M₁ X₂) Tr(M₂) - (1/6) Tr(X₃⁻¹ X₄⁻¹ M₁ X₂ X₃ M₂)`. -/
theorem su3_four_face_fierz_laplacian (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ)
    (X₁ X₂ X₃ X₄ : SU3) :
    (1 / 2 : ℂ) *
        (su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ Y X₂ X₃ X₄) X₁ -
          su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ Y X₃ X₄) X₂ +
          su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ X₂ Y X₄) X₃ -
          su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ X₂ X₃ Y) X₄) =
      (1 / 2 : ℂ) * (X₄⁻¹.mat * M₁ * X₂.mat).trace * M₂.trace -
        (1 / 6 : ℂ) * su3FourFaceObs M₁ M₂ X₁ X₂ X₃ X₄ := by
  have hd1 : su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ Y X₂ X₃ X₄) X₁ = 0 := by
    unfold su3Laplacian su3LieDeriv su3FourFaceObs
    simp [deriv_const]
  have hd2 : su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ Y X₃ X₄) X₂ =
      -(4 / 3 : ℂ) * su3FourFaceObs M₁ M₂ X₁ X₂ X₃ X₄ := by
    have hfun : (fun Y : SU3 => su3FourFaceObs M₁ M₂ X₁ Y X₃ X₄) =
        fun Y => ((X₃⁻¹.mat * X₄⁻¹.mat * M₁) * Y.mat * (X₃.mat * M₂)).trace := by
      funext Y; simp only [su3FourFaceObs, Matrix.mul_assoc]
    rw [hfun, su3Laplacian_trace_mul]; simp only [su3FourFaceObs, Matrix.mul_assoc]
  have hd3 : su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ X₂ Y X₄) X₃ =
      -(3 : ℂ) * su3FourFaceObs M₁ M₂ X₁ X₂ X₃ X₄ + (X₄⁻¹.mat * M₁ * X₂.mat).trace * M₂.trace := by
    have hfun : (fun Y : SU3 => su3FourFaceObs M₁ M₂ X₁ X₂ Y X₄) =
        fun Y => (Y⁻¹.mat * (X₄⁻¹.mat * M₁ * X₂.mat) * Y.mat * M₂).trace := by
      funext Y; simp only [su3FourFaceObs, Matrix.mul_assoc]
    rw [hfun, su3Laplacian_trace_conj]; simp only [su3FourFaceObs, Matrix.mul_assoc]
  have hd4 : su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ X₂ X₃ Y) X₄ =
      -(4 / 3 : ℂ) * su3FourFaceObs M₁ M₂ X₁ X₂ X₃ X₄ := by
    have hfun : (fun Y : SU3 => su3FourFaceObs M₁ M₂ X₁ X₂ X₃ Y) =
        fun Y => (X₃⁻¹.mat * Y⁻¹.mat * (M₁ * X₂.mat * X₃.mat * M₂)).trace := by
      funext Y; simp only [su3FourFaceObs, Matrix.mul_assoc]
    rw [hfun, su3Laplacian_trace_inv_mul]; simp only [su3FourFaceObs, Matrix.mul_assoc]
  rw [hd1, hd2, hd3, hd4]; ring

/-! ### Part 3: Low-Degree Heat-Kernel Integrals and 4-Face Makeenko–Migdal PDE -/

/-- Any continuous complex function on compact `SU(3)` is Haar-integrable. -/
theorem integrable_su3_mm {f : SU3 → ℂ} (hf : Continuous f) : Integrable f su3Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- For `t > 0`, the complex-valued `SU(3)` heat kernel `U ↦ K_t(U)` is continuous. -/
theorem continuous_hk_c {t : ℝ} (ht : 0 < t) :
    Continuous fun U : SU3 => su3HeatKernelC (t : ℂ) U :=
  (continuous_su3HeatKernel_of_pos ht).comp
    ((continuous_const (y := (⟨t, le_rfl⟩ : Set.Ici t))).prodMk continuous_id)

private theorem integral_hk_tsum_mul {t : ℝ} (ht : 0 < t) {f : SU3 → ℂ} (hf : Continuous f) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U * f U ∂su3Haar =
      ∑' r : ℕ × ℕ,
        (irrepDim r.1 r.2 : ℂ) * Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) *
          ∫ U : SU3, su3MatChar r.1 r.2 U * f U ∂su3Haar := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hbound : ∀ U : SU3, ‖f U‖ ≤ M := fun U => hM U (Set.mem_univ U)
  have hM_nn : 0 ≤ M := (norm_nonneg (f 1)).trans (hbound 1)
  have heq : (fun U : SU3 => su3HeatKernelC (t : ℂ) U * f U) =
      fun U => ∑' r : ℕ × ℕ, su3HeatKernelTermC (t : ℂ) U r * f U := by
    funext U; exact tsum_mul_right.symm
  have hmeas : ∀ r : ℕ × ℕ,
      AEStronglyMeasurable (fun U : SU3 => su3HeatKernelTermC (t : ℂ) U r * f U) su3Haar :=
    fun r => by
      have hc : Continuous fun U : SU3 => su3HeatKernelTermC (t : ℂ) U r * f U := by
        unfold su3HeatKernelTermC
        exact ((continuous_const.mul (continuous_su3MatChar r.1 r.2)).mul continuous_const).mul hf
      exact hc.aestronglyMeasurable
  rw [heq, integral_tsum hmeas]
  · refine tsum_congr fun r => ?_
    have hrew : (fun U : SU3 => su3HeatKernelTermC (t : ℂ) U r * f U) =
        fun U => ((irrepDim r.1 r.2 : ℂ) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) *
          (su3MatChar r.1 r.2 U * f U) := by
      funext U; unfold su3HeatKernelTermC; ring
    rw [hrew, integral_const_mul]
  · refine ne_of_lt ?_
    have hbd : ∀ r : ℕ × ℕ,
        ∫⁻ U : SU3, ‖su3HeatKernelTermC (t : ℂ) U r * f U‖ₑ ∂su3Haar ≤
          ENNReal.ofReal (M * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := fun r => by
      calc ∫⁻ U : SU3, ‖su3HeatKernelTermC (t : ℂ) U r * f U‖ₑ ∂su3Haar
          ≤ ∫⁻ _ : SU3, ENNReal.ofReal (M * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) ∂su3Haar :=
            lintegral_mono fun U => by
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, mul_comm M]
              exact mul_le_mul (norm_su3HeatKernelTermC_le le_rfl U r) (hbound U)
                (norm_nonneg _) (by positivity)
        _ = ENNReal.ofReal (M * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := by
            simp [lintegral_const, measure_univ]
    calc ∑' r : ℕ × ℕ, ∫⁻ U : SU3, ‖su3HeatKernelTermC (t : ℂ) U r * f U‖ₑ ∂su3Haar
        ≤ ∑' r : ℕ × ℕ, ENNReal.ofReal (M * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := tsum_le_tsum hbd
      _ = ENNReal.ofReal (∑' r : ℕ × ℕ, M * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((summable_dim_sq_mul_exp_neg_casimir ht).mul_left M)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- Exact heat-kernel expectation of any `SU(3)` character:
`∫ K_t(U) χ_{p,q}(U) dU = d_{p,q} exp(-(t / 2) C₂(p, q))`. -/
theorem integral_su3HeatKernel_mul_char {t : ℝ} (ht : 0 < t) (p q : ℕ) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U * su3MatChar p q U ∂su3Haar =
      (irrepDim p q : ℂ) * Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ)) := by
  rw [integral_hk_tsum_mul ht (continuous_su3MatChar p q)]
  rw [tsum_eq_single (q, p)]
  · have horth : ∫ U : SU3, su3MatChar q p U * su3MatChar p q U ∂su3Haar = 1 := by
      have h := su3_char_conv q p q p 1 1
      have hrew : ∀ U : SU3, su3MatChar q p U * su3MatChar p q U =
          su3MatChar q p (1 * U) * su3MatChar q p (U⁻¹ * 1) := fun U => by
        rw [one_mul, mul_one, su3MatChar_inv]
      simp_rw [hrew]
      rw [h]
      simp [su3MatChar_one, (show (irrepDim q p : ℂ) ≠ 0 from
        Nat.cast_ne_zero.mpr (irrepDim_pos q p).ne')]
    rw [horth, mul_one, irrepDim_symm q p, irrepCasimir_symm q p]
  · intro r hr
    have horth : ∫ U : SU3, su3MatChar r.1 r.2 U * su3MatChar p q U ∂su3Haar = 0 := by
      have h := su3_char_conv r.1 r.2 q p 1 1
      have hrew : ∀ U : SU3, su3MatChar r.1 r.2 U * su3MatChar p q U =
          su3MatChar r.1 r.2 (1 * U) * su3MatChar q p (U⁻¹ * 1) := fun U => by
        rw [one_mul, mul_one, su3MatChar_inv]
      simp_rw [hrew]
      rw [h]
      have hne : ¬ (r.1 = q ∧ r.2 = p) := fun ⟨h1, h2⟩ => hr (Prod.ext h1 h2)
      simp [hne]
    rw [horth, mul_zero]

private theorem integral_char_mul_irrepMat (r : ℕ × ℕ) (p q : ℕ)
    (α β : Fin (irrepDim p q)) :
    ∫ U : SU3, su3MatChar r.1 r.2 U * su3IrrepMat p q U α β ∂su3Haar =
      if r = (q, p) ∧ α = β then (irrepDim p q : ℂ)⁻¹ else 0 := by
  let g : Fin (irrepDim r.2 r.1) → SU3 → ℂ := fun γ U =>
    su3IrrepMat p q U α β * star (su3IrrepMat r.2 r.1 U γ γ)
  have hg_cont : ∀ γ, Continuous (g γ) := fun γ =>
    (continuous_su3IrrepMat_entry p q α β).mul
      (continuous_star.comp (continuous_su3IrrepMat_entry r.2 r.1 γ γ))
  have hexp : ∀ U : SU3, su3MatChar r.1 r.2 U * su3IrrepMat p q U α β =
      ∑ γ : Fin (irrepDim r.2 r.1), g γ U := fun U => by
    have hch : su3MatChar r.1 r.2 U = star (su3MatChar r.2 r.1 U) := by
      rw [su3MatChar_star]
    rw [hch, ← su3IrrepMat_trace r.2 r.1 U]
    simp only [Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, g]
    refine Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finsetSum Finset.univ fun γ _ => integrable_su3_mm (hg_cont γ)]
  by_cases hr : r = (q, p)
  · rcases hr with rfl
    simp only [true_and]
    have hγ : ∀ γ : Fin (irrepDim p q),
        ∫ U : SU3, g γ U ∂su3Haar =
          if α = γ ∧ β = γ then (1 : ℂ) / irrepDim p q else 0 := fun γ => by
      simpa [g] using su3IrrepMat_orthogonality p q p q α β γ γ
    simp_rw [hγ]
    by_cases hab : α = β
    · subst hab; simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single α]
      · simp
      · intro γ _ h; simp [h.symm]
      · intro h; exact absurd (Finset.mem_univ α) h
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun γ _ => ?_
      rw [ite_eq_right (fun ⟨h1, h2⟩ => hab (h1.trans h2.symm))]
  · have hne : ¬ (p = r.2 ∧ q = r.1) := fun ⟨h1, h2⟩ => hr (Prod.ext h2.symm h1.symm)
    simp only [hr, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun γ _ => ?_
    simpa [g, hne] using su3IrrepMat_orthogonality p q r.2 r.1 α β γ γ

/-- Exact heat-kernel expectation of fundamental matrix entries:
`∫ K_t(U) U_{ij} dU = δ_{ij} exp(-(2/3) t)`. -/
theorem integral_su3HeatKernel_mat_entry {t : ℝ} (ht : 0 < t) (i j : Fin 3) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U * U.mat i j ∂su3Haar =
      if i = j then Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) else 0 := by
  let g : Fin (irrepDim 1 0) → Fin (irrepDim 1 0) → SU3 → ℂ := fun a b U =>
    (fundCob i a * star (fundCob j b)) * (su3HeatKernelC (t : ℂ) U * su3IrrepMat 1 0 U a b)
  have hg_cont : ∀ a b, Continuous (g a b) := fun a b =>
    continuous_const.mul ((continuous_hk_c ht).mul (continuous_su3IrrepMat_entry 1 0 a b))
  have hexp : ∀ U : SU3, su3HeatKernelC (t : ℂ) U * U.mat i j =
      ∑ a : Fin (irrepDim 1 0), ∑ b : Fin (irrepDim 1 0), g a b U := fun U => by
    rw [su3_mat_eq_irrepMat_10 U i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by dsimp [g]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finsetSum Finset.univ fun a _ => integrable_su3_mm
    (continuous_finsetSum _ fun b _ => hg_cont a b)]
  have hentry : ∀ a b : Fin (irrepDim 1 0),
      ∫ U : SU3, su3HeatKernelC (t : ℂ) U * su3IrrepMat 1 0 U a b ∂su3Haar =
        if a = b then Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) else 0 := fun a b => by
    rw [integral_hk_tsum_mul ht (continuous_su3IrrepMat_entry 1 0 a b)]
    rw [tsum_eq_single (0, 1)]
    · rw [integral_char_mul_irrepMat]
      have hd : (irrepDim 0 1 : ℂ) * (irrepDim 1 0 : ℂ)⁻¹ = 1 := by
        rw [irrepDim_zero_one, irrepDim_one_zero]; norm_num
      have hc : -((t : ℂ) / 2) * (irrepCasimir 0 1 : ℂ) = -(2 / 3 : ℂ) * (t : ℂ) := by
        rw [irrepCasimir_zero_one]; push_cast; ring
      by_cases hab : a = b
      · simp only [true_and, hab, ↓reduceIte, hc]
        calc (irrepDim 0 1 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) * (irrepDim 1 0 : ℂ)⁻¹
            = ((irrepDim 0 1 : ℂ) * (irrepDim 1 0 : ℂ)⁻¹) *
                Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) := by ring
          _ = Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) := by rw [hd, one_mul]
      · simp only [true_and, hab, ↓reduceIte, mul_zero]
    · intro r hr; rw [integral_char_mul_irrepMat]; simp [hr]
  have ha : ∀ a : Fin (irrepDim 1 0),
      ∫ U : SU3, ∑ b : Fin (irrepDim 1 0), g a b U ∂su3Haar =
        fundCob i a * star (fundCob j a) * Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) := fun a => by
    rw [integral_finsetSum Finset.univ fun b _ => integrable_su3_mm (hg_cont a b)]
    rw [Finset.sum_eq_single a]
    · dsimp only [g]; rw [integral_const_mul, hentry a a]; simp only [↓reduceIte]
    · intro b _ hb; dsimp only [g]; rw [integral_const_mul, hentry a b, ite_eq_right hb.symm]
      simp only [mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [ha, ← Finset.sum_mul, fundCob_mul_conjTranspose]
  by_cases hij : i = j <;> simp [hij]

/-- Exact heat-kernel expectation of inverse matrix entries:
`∫ K_t(U) (U⁻¹)_{ij} dU = δ_{ij} exp(-(2/3) t)`. -/
theorem integral_su3HeatKernel_inv_mat_entry {t : ℝ} (ht : 0 < t) (i j : Fin 3) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U * U⁻¹.mat i j ∂su3Haar =
      if i = j then Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) else 0 := by
  have hcomp := measurePreserving_su3Haar_inv.integral_comp
    (Homeomorph.inv SU3).measurableEmbedding
    (fun U : SU3 => su3HeatKernelC (t : ℂ) U * U.mat i j)
  have heq : ∀ U : SU3, su3HeatKernelC (t : ℂ) U⁻¹ * U⁻¹.mat i j =
      su3HeatKernelC (t : ℂ) U * U⁻¹.mat i j := fun U => by
    rw [← su3HeatKernelC_ofReal_eq, su3HeatKernel_inv, su3HeatKernelC_ofReal_eq]
  rw [← integral_su3HeatKernel_mat_entry ht i j, ← hcomp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => (heq U).symm)

/-! #### Zero-`sqrt` Adjoint Decomposition `M₃(ℂ) = ℂ · I₃ ⊕ sl₃(ℂ)` for `(1, 1)` -/

private def adjIdx (a c : Fin 3) : TensorIdx 1 1 := (fun _ => a, fun _ => c)

private noncomputable def adjBasisVec (a c : Fin 3) : TensorSpace 1 1 :=
  EuclideanSpace.single (adjIdx a c) 1

private noncomputable def trVec : TensorSpace 1 1 := ∑ k : Fin 3, adjBasisVec k k

private theorem adjIdx_eq_iff (x : TensorIdx 1 1) (a c : Fin 3) :
    (x = adjIdx a c) ↔ x.1 0 = a ∧ x.2 0 = c := by
  constructor
  · intro h; subst h; simp [adjIdx]
  · rintro ⟨h1, h2⟩
    exact Prod.ext (by funext k; fin_cases k; exact h1) (by funext k; fin_cases k; exact h2)

private theorem adj_mem_sym11 (T : TensorSpace 1 1) : T ∈ SymTensor 1 1 := by
  intro π ρ σ τ
  have hπ : π = Equiv.refl (Fin 1) := Subsingleton.elim _ _
  have hρ : ρ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
  simp [hπ, hρ]

private theorem adj_esingle_ofLp (x y : TensorIdx 1 1) :
    (EuclideanSpace.single x (1 : ℂ)).ofLp y = if y = x then 1 else 0 := by
  simp

private noncomputable def adj11Vec (a c : Fin 3) : irrepSpace 1 1 :=
  ⟨adjBasisVec a c - (if a = c then (1 / 3 : ℂ) else 0) • trVec, by
    let S : SymTensor 1 1 :=
      ⟨adjBasisVec a c - (if a = c then (1 / 3 : ℂ) else 0) • trVec, adj_mem_sym11 _⟩
    refine Submodule.mem_map.mpr ⟨S, ?_, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext; ext x
    change ∑ k : Fin 3, S.1.ofLp (Fin.cons k x.1, Fin.cons k x.2) = 0
    have hval : ∀ k : Fin 3, S.1.ofLp (Fin.cons k x.1, Fin.cons k x.2) =
        (if k = a ∧ k = c then (1 : ℂ) else 0) - (if a = c then (1 / 3 : ℂ) else 0) := fun k => by
      change (adjBasisVec a c).ofLp (Fin.cons k x.1, Fin.cons k x.2) -
          (if a = c then (1 / 3 : ℂ) else 0) *
            (∑ m : Fin 3, (adjBasisVec m m).ofLp (Fin.cons k x.1, Fin.cons k x.2)) = _
      simp only [adjBasisVec, adj_esingle_ofLp, adjIdx_eq_iff, Fin.cons_zero]
      have h1 : (∑ m : Fin 3, if k = m ∧ k = m then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp only [and_self, ↓reduceIte]
        · intro m _ hm; simp [hm.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      simp only [h1, mul_one]
    simp_rw [hval]
    by_cases hac : a = c
    · subst hac
      simp only [↓reduceIte, Fin.sum_univ_three]
      fin_cases a <;> norm_num
    · simp only [hac, ↓reduceIte, sub_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right (fun ⟨h1, h2⟩ => hac (h1.symm.trans h2))]⟩

private noncomputable def adj11Cob (p : Fin 3 × Fin 3) (α : Fin (irrepDim 1 1)) : ℂ :=
  ⟪adj11Vec p.1 p.2, irrepONB 1 1 α⟫_ℂ

private theorem inner_adjBasisVec (a c a' c' : Fin 3) :
    ⟪adjBasisVec a c, adjBasisVec a' c'⟫_ℂ = if a = a' ∧ c = c' then 1 else 0 := by
  simp only [adjBasisVec, EuclideanSpace.inner_single_left, map_one, one_mul,
    adj_esingle_ofLp, adjIdx]
  by_cases h1 : a = a' <;> by_cases h2 : c = c' <;> simp [h1, h2, funext_iff]

private theorem inner_trVec_irrep11 (v : irrepSpace 1 1) : ⟪trVec, v.1⟫_ℂ = 0 := by
  rcases Submodule.mem_map.mp v.2 with ⟨S, hS_ker, hSv⟩
  rw [← hSv]
  have hker := congrArg (fun w : SymTensor 0 0 => w.1.ofLp (Fin.elim0, Fin.elim0))
    (LinearMap.mem_ker.mp hS_ker)
  have hsum : ⟪trVec, S.1⟫_ℂ = ∑ k : Fin 3, S.1.ofLp (Fin.cons k Fin.elim0, Fin.cons k Fin.elim0) :=
    by
      rw [trVec, sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [adjBasisVec, EuclideanSpace.inner_single_left, map_one, one_mul]
      have heq_idx : adjIdx k k = (Fin.cons k Fin.elim0, Fin.cons k Fin.elim0) :=
        Prod.ext (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)
      rw [heq_idx]
  change ⟪trVec, S.1⟫_ℂ = 0
  rw [hsum]
  exact hker

private theorem inner_adj11Vec (a c a' c' : Fin 3) :
    ⟪adj11Vec a c, adj11Vec a' c'⟫_ℂ =
      (if a = a' ∧ c = c' then 1 else 0) - (1 / 3 : ℂ) * (if a = c ∧ a' = c' then 1 else 0) := by
  rw [Submodule.coe_inner]
  have htr_norm : ⟪trVec, trVec⟫_ℂ = 3 := by
    rw [trVec, sum_inner]
    have hk : ∀ k : Fin 3, ⟪adjBasisVec k k, ∑ m : Fin 3, adjBasisVec m m⟫_ℂ = 1 := fun k => by
      rw [inner_sum]; simp_rw [inner_adjBasisVec]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have htr_b : ∀ x y : Fin 3, ⟪adjBasisVec x y, trVec⟫_ℂ = if x = y then 1 else 0 := fun x y => by
    rw [trVec, inner_sum]; simp_rw [inner_adjBasisVec]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [ite_eq_right (fun ⟨h1, h2⟩ => hxy (h1.trans h2.symm))]
  have htr_l : ∀ x y : Fin 3, ⟪trVec, adjBasisVec x y⟫_ℂ = if x = y then 1 else 0 := fun x y => by
    rw [← inner_conj_symm, htr_b x y]; split_ifs <;> simp
  have h13 : (starRingEnd ℂ) (1 / 3 : ℂ) = 1 / 3 := by rw [map_div₀, map_one, map_ofNat]
  dsimp only [adj11Vec]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_adjBasisVec, htr_b, htr_l, htr_norm]
  by_cases h1 : a = c <;> by_cases h2 : a' = c' <;> simp [h1, h2]

private theorem adj11Cob_mul_conjTranspose (p q : Fin 3 × Fin 3) :
    ∑ α : Fin (irrepDim 1 1), adj11Cob p α * star (adj11Cob q α) =
      (if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) -
        (1 / 3 : ℂ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) := by
  have h := (irrepONB 1 1).sum_inner_mul_inner (adj11Vec p.1 p.2) (adj11Vec q.1 q.2)
  rw [← inner_adj11Vec p.1 p.2 q.1 q.2, ← h]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold adj11Cob; rw [← starRingEnd_apply, inner_conj_symm]

private theorem tensorAction_trVec (U : SU3) : tensorAction 1 1 U trVec = trVec := by
  ext x
  simp only [tensorAction_apply, trVec, WithLp.ofLp_sum, Finset.sum_apply, adjBasisVec,
    adj_esingle_ofLp]
  have hsum : ∑ y : TensorIdx 1 1, tensorActionMat 1 1 U x y *
        (∑ k : Fin 3, if y = adjIdx k k then (1 : ℂ) else 0) =
      ∑ k : Fin 3, U.mat (x.1 0) k * star (U.mat (x.2 0) k) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (adjIdx k k)]
    · simp [tensorActionMat, adjIdx]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hunit := congrFun (congrFun U.mul_conjTranspose_self (x.1 0)) (x.2 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hunit
  rw [hunit]
  by_cases h : x.1 0 = x.2 0
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (x.2 0)]
    · simp [adjIdx_eq_iff, h]
    · intro k _ hk; rw [ite_eq_right (fun heq => hk ((adjIdx_eq_iff x k k).mp heq).2.symm)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    rw [ite_eq_right (fun heq => h (((adjIdx_eq_iff x k k).mp heq).1.trans
      ((adjIdx_eq_iff x k k).mp heq).2.symm))]

private theorem su3_mat_mul_star_eq_adj11 (U : SU3) (a b c d : Fin 3) :
    U.mat a b * star (U.mat c d) =
      (if a = c ∧ b = d then (1 / 3 : ℂ) else 0) +
        ∑ α : Fin (irrepDim 1 1), ∑ β : Fin (irrepDim 1 1),
          adj11Cob (a, c) α * su3IrrepMat 1 1 U α β * star (adj11Cob (b, d) β) := by
  have hmat : ⟪adjBasisVec a c, tensorAction 1 1 U (adjBasisVec b d)⟫_ℂ =
      U.mat a b * star (U.mat c d) := by
    simp only [adjBasisVec, EuclideanSpace.inner_single_left, tensorAction_apply, map_one, one_mul]
    rw [Finset.sum_eq_single (adjIdx b d)]
    · simp [tensorActionMat, adjIdx]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hmat]
  have hsplit : ∀ x y : Fin 3, adjBasisVec x y =
      (adj11Vec x y).1 + (if x = y then (1 / 3 : ℂ) else 0) • trVec := fun x y => by
    dsimp [adj11Vec]; abel
  rw [hsplit a c, hsplit b d, map_add, map_smul, tensorAction_trVec,
    inner_add_left, inner_add_right, inner_add_right]
  have hc1 : ⟪trVec, tensorAction 1 1 U (adj11Vec b d).1⟫_ℂ = 0 :=
    inner_trVec_irrep11 (irrepAction 1 1 U (adj11Vec b d))
  have hc2 : ⟪(adj11Vec a c).1, trVec⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_trVec_irrep11, map_zero]
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hc1, hc2,
    mul_zero, mul_zero, add_zero, zero_add]
  have htr3 : ⟪trVec, trVec⟫_ℂ = 3 := by
    rw [trVec, sum_inner]
    have hk : ∀ k : Fin 3, ⟪adjBasisVec k k, ∑ m : Fin 3, adjBasisVec m m⟫_ℂ = 1 := fun k => by
      rw [inner_sum]; simp_rw [inner_adjBasisVec]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have h13 : (starRingEnd ℂ) (1 / 3 : ℂ) = 1 / 3 := by rw [map_div₀, map_one, map_ofNat]
  have hconst : (starRingEnd ℂ) (if a = c then (1 / 3 : ℂ) else 0) *
      ((if b = d then (1 / 3 : ℂ) else 0) * ⟪trVec, trVec⟫_ℂ) =
      if a = c ∧ b = d then (1 / 3 : ℂ) else 0 := by
    rw [htr3]; by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2, map_ofNat]
  have h11 : ⟪(adj11Vec a c).1, tensorAction 1 1 U (adj11Vec b d).1⟫_ℂ =
      ∑ α : Fin (irrepDim 1 1), ∑ β : Fin (irrepDim 1 1),
        adj11Cob (a, c) α * su3IrrepMat 1 1 U α β * star (adj11Cob (b, d) β) := by
    change ⟪adj11Vec a c, irrepAction 1 1 U (adj11Vec b d)⟫_ℂ = _
    have h1 : irrepAction 1 1 U (adj11Vec b d) =
        ∑ β : Fin (irrepDim 1 1),
          star (adj11Cob (b, d) β) • irrepAction 1 1 U (irrepONB 1 1 β) := by
      conv_lhs => rw [← (irrepONB 1 1).sum_repr' (adj11Vec b d)]
      rw [map_sum]; refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_smul]; congr 1; unfold adj11Cob; rw [← starRingEnd_apply, inner_conj_symm]
    have h2 : ∀ β : Fin (irrepDim 1 1),
        ⟪adj11Vec a c, irrepAction 1 1 U (irrepONB 1 1 β)⟫_ℂ =
          ∑ α : Fin (irrepDim 1 1), adj11Cob (a, c) α * su3IrrepMat 1 1 U α β := fun β => by
      have h := (irrepONB 1 1).sum_inner_mul_inner (adj11Vec a c)
        (irrepAction 1 1 U (irrepONB 1 1 β))
      rw [← h]; refine Finset.sum_congr rfl fun α _ => by rw [adj11Cob, su3IrrepMat_apply]
    rw [h1, inner_sum]; simp_rw [inner_smul_right, h2, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hconst, h11, add_comm]

/-- Exact heat-kernel expectation of adjoint-sector entries `U_{ab} conj(U_{cd})`:
`(1/3) δ_{ac} δ_{bd} + exp(-(3/2) t) (δ_{ab} δ_{cd} - (1/3) δ_{ac} δ_{bd})`. -/
theorem integral_su3HeatKernel_mat_mul_star {t : ℝ} (ht : 0 < t) (a b c d : Fin 3) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U * U.mat a b * star (U.mat c d) ∂su3Haar =
      (if a = c ∧ b = d then (1 / 3 : ℂ) else 0) +
        Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) *
          ((if a = b ∧ c = d then (1 : ℂ) else 0) -
            (if a = c ∧ b = d then (1 / 3 : ℂ) else 0)) := by
  let g : Fin (irrepDim 1 1) → Fin (irrepDim 1 1) → SU3 → ℂ := fun α β U =>
    (adj11Cob (a, c) α * star (adj11Cob (b, d) β)) *
      (su3HeatKernelC (t : ℂ) U * su3IrrepMat 1 1 U α β)
  have hg_cont : ∀ α β, Continuous (g α β) := fun α β =>
    continuous_const.mul ((continuous_hk_c ht).mul (continuous_su3IrrepMat_entry 1 1 α β))
  have hsplit : ∀ U : SU3, su3HeatKernelC (t : ℂ) U * U.mat a b * star (U.mat c d) =
      (if a = c ∧ b = d then (1 / 3 : ℂ) else 0) * su3HeatKernelC (t : ℂ) U +
        ∑ α : Fin (irrepDim 1 1), ∑ β : Fin (irrepDim 1 1), g α β U := fun U => by
    rw [mul_assoc, su3_mat_mul_star_eq_adj11 U a b c d, mul_add, mul_comm _ (su3HeatKernelC _ _)]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by dsimp [g]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_add
      (f := fun U => (if a = c ∧ b = d then (1 / 3 : ℂ) else 0) * su3HeatKernelC (t : ℂ) U)
      (g := fun U => ∑ α : Fin (irrepDim 1 1), ∑ β : Fin (irrepDim 1 1), g α β U)
      (integrable_su3_mm (continuous_const.mul (continuous_hk_c ht)))
      (integrable_su3_mm (continuous_finsetSum _ fun α _ =>
        continuous_finsetSum _ fun β _ => hg_cont α β))]
  have hk1 : ∫ U : SU3, su3HeatKernelC (t : ℂ) U ∂su3Haar = 1 := by
    have hc : Continuous fun U : SU3 => su3HeatKernel t U := by
      have hre : Continuous fun U : SU3 => (su3HeatKernelC (t : ℂ) U).re :=
        Complex.continuous_re.comp (continuous_hk_c ht)
      exact hre.congr fun U => by rw [← su3HeatKernelC_ofReal_eq, Complex.ofReal_re]
    have h := Complex.ofRealCLM.integral_comp_comm (μ := su3Haar)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [show (fun U : SU3 => su3HeatKernelC (t : ℂ) U) =
        fun U => Complex.ofRealCLM (su3HeatKernel t U) from funext fun U =>
          (su3HeatKernelC_ofReal_eq t U).symm, h, integral_su3HeatKernel_eq_one ht]
    simp
  rw [integral_const_mul, hk1, mul_one]
  congr 1
  have hentry : ∀ α β : Fin (irrepDim 1 1),
      ∫ U : SU3, su3HeatKernelC (t : ℂ) U * su3IrrepMat 1 1 U α β ∂su3Haar =
        if α = β then Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) else 0 := fun α β => by
    rw [integral_hk_tsum_mul ht (continuous_su3IrrepMat_entry 1 1 α β)]
    rw [tsum_eq_single (1, 1)]
    · rw [integral_char_mul_irrepMat]
      have hd : (irrepDim 1 1 : ℂ) * (irrepDim 1 1 : ℂ)⁻¹ = 1 := by
        rw [irrepDim_one_one]; norm_num
      have hc : -((t : ℂ) / 2) * (irrepCasimir 1 1 : ℂ) = -(3 / 2 : ℂ) * (t : ℂ) := by
        rw [irrepCasimir_one_one]; push_cast; ring
      by_cases hab : α = β
      · simp only [true_and, hab, ↓reduceIte, hc]
        calc (irrepDim 1 1 : ℂ) * Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) * (irrepDim 1 1 : ℂ)⁻¹
            = ((irrepDim 1 1 : ℂ) * (irrepDim 1 1 : ℂ)⁻¹) *
                Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) := by ring
          _ = Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) := by rw [hd, one_mul]
      · simp only [true_and, hab, ↓reduceIte, mul_zero]
    · intro r hr; rw [integral_char_mul_irrepMat]; simp [hr]
  rw [integral_finsetSum Finset.univ fun α _ => integrable_su3_mm
    (continuous_finsetSum _ fun β _ => hg_cont α β)]
  have hα : ∀ α : Fin (irrepDim 1 1),
      ∫ U : SU3, ∑ β : Fin (irrepDim 1 1), g α β U ∂su3Haar =
        adj11Cob (a, c) α * star (adj11Cob (b, d) α) * Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) :=
    fun α => by
      rw [integral_finsetSum Finset.univ fun β _ => integrable_su3_mm (hg_cont α β)]
      rw [Finset.sum_eq_single α]
      · dsimp only [g]; rw [integral_const_mul, hentry α α]; simp only [↓reduceIte]
      · intro β _ hβ; dsimp only [g]; rw [integral_const_mul, hentry α β, ite_eq_right hβ.symm]
        simp only [mul_zero]
      · intro h; exact absurd (Finset.mem_univ α) h
  simp_rw [hα, ← Finset.sum_mul, adj11Cob_mul_conjTranspose]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> by_cases h3 : a = c <;> by_cases h4 : b = d <;>
    simp [h1, h2, h3, h4] <;> ring

private theorem integral_hk_conj_trace {t : ℝ} (ht : 0 < t)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U * (U⁻¹.mat * A * U.mat * B).trace ∂su3Haar =
      (1 / 3 : ℂ) * A.trace * B.trace +
        Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) * ((A * B).trace - (1 / 3 : ℂ) * A.trace * B.trace) :=
  by
    let g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → SU3 → ℂ := fun a b c d U =>
      (A b c * B d a) * (su3HeatKernelC (t : ℂ) U * U.mat c d * star (U.mat b a))
    have hg_cont : ∀ a b c d, Continuous (g a b c d) := fun a b c d =>
      continuous_const.mul (((continuous_hk_c ht).mul
        ((continuous_apply d).comp ((continuous_apply c).comp SU3.continuous_mat))).mul
        (continuous_star.comp
          ((continuous_apply a).comp ((continuous_apply b).comp SU3.continuous_mat))))
    have hexp : ∀ U : SU3, su3HeatKernelC (t : ℂ) U * (U⁻¹.mat * A * U.mat * B).trace =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, g a b c d U := fun U => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, SU3.mat_inv,
        Matrix.conjTranspose_apply, Fin.sum_univ_three, g, Complex.star_def]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
    rw [integral_finsetSum Finset.univ fun a _ => integrable_su3_mm
      (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
        continuous_finsetSum _ fun d _ => hg_cont a b c d)]
    have ha : ∀ a : Fin 3,
        ∫ U : SU3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, g a b c d U ∂su3Haar =
        ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, (A b c * B d a) *
          ((if c = b ∧ d = a then (1 / 3 : ℂ) else 0) +
            Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) *
              ((if c = d ∧ b = a then (1 : ℂ) else 0) -
                (if c = b ∧ d = a then (1 / 3 : ℂ) else 0))) := fun a => by
      rw [integral_finsetSum Finset.univ fun b _ => integrable_su3_mm
        (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => hg_cont a b c d)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum Finset.univ fun c _ => integrable_su3_mm
        (continuous_finsetSum _ fun d _ => hg_cont a b c d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum Finset.univ fun d _ => integrable_su3_mm (hg_cont a b c d)]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [g]; rw [integral_const_mul, integral_su3HeatKernel_mat_mul_star ht c d b a]
    simp_rw [ha]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.isValue, ↓reduceIte, and_self, and_false, false_and,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    ring

/-- Four-face heat-kernel expectation `𝔼[Tr(X₃⁻¹ X₄⁻¹ M₁ X₂ X₃ M₂)]`. -/
noncomputable def su3FourFaceExp (t₁ t₂ t₃ t₄ : ℝ) (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  ∫ X₁ : SU3, ∫ X₂ : SU3, ∫ X₃ : SU3, ∫ X₄ : SU3,
    su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
      su3HeatKernelC (t₃ : ℂ) X₃ * su3HeatKernelC (t₄ : ℂ) X₄ *
      su3FourFaceObs M₁ M₂ X₁ X₂ X₃ X₄ ∂su3Haar ∂su3Haar ∂su3Haar ∂su3Haar

/-- Four-face split expectation `𝔼[Tr(X₄⁻¹ M₁ X₂) Tr(M₂)]`. -/
noncomputable def su3FourFaceSplitExp (t₁ t₂ t₃ t₄ : ℝ) (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  ∫ X₁ : SU3, ∫ X₂ : SU3, ∫ X₃ : SU3, ∫ X₄ : SU3,
    su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
      su3HeatKernelC (t₃ : ℂ) X₃ * su3HeatKernelC (t₄ : ℂ) X₄ *
      ((X₄⁻¹.mat * M₁ * X₂.mat).trace * M₂.trace) ∂su3Haar ∂su3Haar ∂su3Haar ∂su3Haar

/-- Heat-kernel expectation of `Tr(A U B)` equals `exp(-(2/3) t) Tr(A B)`. -/
theorem integral_hk_trace_mul {t : ℝ} (ht : 0 < t) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U * (A * U.mat * B).trace ∂su3Haar =
      Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) * (A * B).trace := by
  let g : Fin 3 → Fin 3 → Fin 3 → SU3 → ℂ := fun i j k U =>
    (A i j * B k i) * (su3HeatKernelC (t : ℂ) U * U.mat j k)
  have hg_cont : ∀ i j k, Continuous (g i j k) := fun i j k =>
    continuous_const.mul ((continuous_hk_c ht).mul
      ((continuous_apply k).comp ((continuous_apply j).comp SU3.continuous_mat)))
  have hexp : ∀ U : SU3, su3HeatKernelC (t : ℂ) U * (A * U.mat * B).trace =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, g i j k U := fun U => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, g]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_su3_mm
    (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => hg_cont i j k)]
  have hi : ∀ i : Fin 3, ∫ U : SU3, ∑ j : Fin 3, ∑ k : Fin 3, g i j k U ∂su3Haar =
      ∑ j : Fin 3, ∑ k : Fin 3, (A i j * B k i) *
        (if j = k then Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) else 0) := fun i => by
    rw [integral_finsetSum Finset.univ fun j _ => integrable_su3_mm
      (continuous_finsetSum _ fun k _ => hg_cont i j k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum Finset.univ fun k _ => integrable_su3_mm (hg_cont i j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [g]; rw [integral_const_mul, integral_su3HeatKernel_mat_entry ht j k]
  simp_rw [hi]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
    ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

/-- Heat-kernel expectation of `Tr(A U⁻¹ B)` equals `exp(-(2/3) t) Tr(A B)`. -/
theorem integral_hk_trace_inv_mul {t : ℝ} (ht : 0 < t) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U * (A * U⁻¹.mat * B).trace ∂su3Haar =
      Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) * (A * B).trace := by
  have hcomp := measurePreserving_su3Haar_inv.integral_comp
    (Homeomorph.inv SU3).measurableEmbedding
    (fun U : SU3 => su3HeatKernelC (t : ℂ) U * (A * U.mat * B).trace)
  rw [← integral_hk_trace_mul ht A B, ← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [← su3HeatKernelC_ofReal_eq t U⁻¹, su3HeatKernel_inv, su3HeatKernelC_ofReal_eq]

private theorem integral_hk_eq_one_c {t : ℝ} (ht : 0 < t) :
    ∫ U : SU3, su3HeatKernelC (t : ℂ) U ∂su3Haar = 1 := by
  have hc : Continuous fun U : SU3 => su3HeatKernel t U := by
    have hre : Continuous fun U : SU3 => (su3HeatKernelC (t : ℂ) U).re :=
      Complex.continuous_re.comp (continuous_hk_c ht)
    exact hre.congr fun U => by rw [← su3HeatKernelC_ofReal_eq, Complex.ofReal_re]
  have h := Complex.ofRealCLM.integral_comp_comm (μ := su3Haar)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [show (fun U : SU3 => su3HeatKernelC (t : ℂ) U) =
      fun U => Complex.ofRealCLM (su3HeatKernel t U) from funext fun U =>
        (su3HeatKernelC_ofReal_eq t U).symm, h, integral_su3HeatKernel_eq_one ht]
  simp

/-- Exact closed form of the 4-face heat-kernel expectation. -/
theorem su3FourFaceExp_eq {t₁ t₂ t₃ t₄ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht₃ : 0 < t₃) (ht₄ : 0 < t₄) (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FourFaceExp t₁ t₂ t₃ t₄ M₁ M₂ =
      Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) *
        ((1 / 3 : ℂ) * M₁.trace * M₂.trace +
          Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ)) *
            ((M₁ * M₂).trace - (1 / 3 : ℂ) * M₁.trace * M₂.trace)) := by
  unfold su3FourFaceExp
  have h4 : ∀ X₁ X₂ X₃ : SU3,
      ∫ X₄ : SU3, su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
        su3HeatKernelC (t₃ : ℂ) X₃ * su3HeatKernelC (t₄ : ℂ) X₄ *
        su3FourFaceObs M₁ M₂ X₁ X₂ X₃ X₄ ∂su3Haar =
      su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ * su3HeatKernelC (t₃ : ℂ) X₃ *
        (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) *
          (X₃⁻¹.mat * M₁ * X₂.mat * X₃.mat * M₂).trace) := fun X₁ X₂ X₃ => by
    have hrew : ∀ X₄ : SU3,
        su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
          su3HeatKernelC (t₃ : ℂ) X₃ * su3HeatKernelC (t₄ : ℂ) X₄ *
          su3FourFaceObs M₁ M₂ X₁ X₂ X₃ X₄ =
        (su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ * su3HeatKernelC (t₃ : ℂ) X₃) *
          (su3HeatKernelC (t₄ : ℂ) X₄ *
            (X₃⁻¹.mat * X₄⁻¹.mat * (M₁ * X₂.mat * X₃.mat * M₂)).trace) := fun X₄ => by
      simp only [su3FourFaceObs, Matrix.mul_assoc]; ring
    simp_rw [hrew, integral_const_mul, integral_hk_trace_inv_mul ht₄]
    simp only [Matrix.mul_assoc]
  simp_rw [h4]
  have h3 : ∀ X₁ X₂ : SU3,
      ∫ X₃ : SU3, su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
        su3HeatKernelC (t₃ : ℂ) X₃ *
        (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) *
          (X₃⁻¹.mat * M₁ * X₂.mat * X₃.mat * M₂).trace) ∂su3Haar =
      su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
        Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) *
        ((1 / 3 : ℂ) * (M₁ * X₂.mat).trace * M₂.trace +
          Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ)) *
            ((M₁ * X₂.mat * M₂).trace - (1 / 3 : ℂ) * (M₁ * X₂.mat).trace * M₂.trace)) :=
    fun X₁ X₂ => by
      have hrew : ∀ X₃ : SU3,
          su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
            su3HeatKernelC (t₃ : ℂ) X₃ *
            (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) *
              (X₃⁻¹.mat * M₁ * X₂.mat * X₃.mat * M₂).trace) =
          (su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
              Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ))) *
            (su3HeatKernelC (t₃ : ℂ) X₃ *
              (X₃⁻¹.mat * (M₁ * X₂.mat) * X₃.mat * M₂).trace) := fun X₃ => by
        simp only [Matrix.mul_assoc]; ring
      simp_rw [hrew, integral_const_mul, integral_hk_conj_trace ht₃]
  simp_rw [h3]
  have h2 : ∀ X₁ : SU3,
      ∫ X₂ : SU3, su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
        Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) *
        ((1 / 3 : ℂ) * (M₁ * X₂.mat).trace * M₂.trace +
          Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ)) *
            ((M₁ * X₂.mat * M₂).trace - (1 / 3 : ℂ) * (M₁ * X₂.mat).trace * M₂.trace)) ∂su3Haar =
      su3HeatKernelC (t₁ : ℂ) X₁ *
        (Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) *
          ((1 / 3 : ℂ) * M₁.trace * M₂.trace +
            Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ)) *
              ((M₁ * M₂).trace - (1 / 3 : ℂ) * M₁.trace * M₂.trace))) := fun X₁ => by
    have htr1 : Continuous fun X₂ : SU3 =>
        su3HeatKernelC (t₂ : ℂ) X₂ * (M₁ * X₂.mat * (1 : Matrix (Fin 3) (Fin 3) ℂ)).trace := by
      have hc : Continuous fun X₂ : SU3 => (M₁ * X₂.mat * (1 : Matrix (Fin 3) (Fin 3) ℂ)).trace :=
        by
          simp_rw [Matrix.mul_one]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply i).comp
              ((continuous_apply j).comp SU3.continuous_mat))
      exact (continuous_hk_c ht₂).mul hc
    have htr2 : Continuous fun X₂ : SU3 =>
        su3HeatKernelC (t₂ : ℂ) X₂ * (M₁ * X₂.mat * M₂).trace := by
      have hc : Continuous fun X₂ : SU3 => (M₁ * X₂.mat * M₂).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
          (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply k).comp
              ((continuous_apply j).comp SU3.continuous_mat))).mul continuous_const
      exact (continuous_hk_c ht₂).mul hc
    let c1 : ℂ := (1 / 3 : ℂ) * (1 - Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ))) * M₂.trace
    let c2 : ℂ := Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ))
    have hrew : ∀ X₂ : SU3,
        su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
          Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) *
          ((1 / 3 : ℂ) * (M₁ * X₂.mat).trace * M₂.trace +
            Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ)) *
              ((M₁ * X₂.mat * M₂).trace - (1 / 3 : ℂ) * (M₁ * X₂.mat).trace * M₂.trace)) =
        (su3HeatKernelC (t₁ : ℂ) X₁ * Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ))) *
          (c1 * (su3HeatKernelC (t₂ : ℂ) X₂ *
            (M₁ * X₂.mat * (1 : Matrix (Fin 3) (Fin 3) ℂ)).trace) +
            c2 * (su3HeatKernelC (t₂ : ℂ) X₂ * (M₁ * X₂.mat * M₂).trace)) := fun X₂ => by
      dsimp only [c1, c2]; rw [Matrix.mul_one]; ring
    simp_rw [hrew, integral_const_mul]
    rw [integral_add
      (f := fun X₂ => c1 * (su3HeatKernelC (t₂ : ℂ) X₂ *
        (M₁ * X₂.mat * (1 : Matrix (Fin 3) (Fin 3) ℂ)).trace))
      (g := fun X₂ => c2 * (su3HeatKernelC (t₂ : ℂ) X₂ * (M₁ * X₂.mat * M₂).trace))
      (integrable_su3_mm (continuous_const.mul htr1))
      (integrable_su3_mm (continuous_const.mul htr2)),
      integral_const_mul, integral_const_mul,
      integral_hk_trace_mul ht₂ M₁ 1, integral_hk_trace_mul ht₂ M₁ M₂, Matrix.mul_one]
    have hexp : Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) =
        Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (t₂ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; dsimp only [c1, c2]; ring
  simp_rw [h2]
  rw [integral_mul_const, integral_hk_eq_one_c ht₁, one_mul]

/-- Exact closed form of the 4-face split expectation. -/
theorem su3FourFaceSplitExp_eq {t₁ t₂ t₃ t₄ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht₃ : 0 < t₃) (ht₄ : 0 < t₄) (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FourFaceSplitExp t₁ t₂ t₃ t₄ M₁ M₂ =
      Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) * M₁.trace * M₂.trace := by
  unfold su3FourFaceSplitExp
  have h4 : ∀ X₁ X₂ X₃ : SU3,
      ∫ X₄ : SU3, su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
        su3HeatKernelC (t₃ : ℂ) X₃ * su3HeatKernelC (t₄ : ℂ) X₄ *
        ((X₄⁻¹.mat * M₁ * X₂.mat).trace * M₂.trace) ∂su3Haar =
      su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ * su3HeatKernelC (t₃ : ℂ) X₃ *
        (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * (M₁ * X₂.mat).trace * M₂.trace) :=
    fun X₁ X₂ X₃ => by
      have hrew : ∀ X₄ : SU3,
          su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
            su3HeatKernelC (t₃ : ℂ) X₃ * su3HeatKernelC (t₄ : ℂ) X₄ *
            ((X₄⁻¹.mat * M₁ * X₂.mat).trace * M₂.trace) =
          (su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
              su3HeatKernelC (t₃ : ℂ) X₃ * M₂.trace) *
            (su3HeatKernelC (t₄ : ℂ) X₄ * (1 * X₄⁻¹.mat * (M₁ * X₂.mat)).trace) := fun X₄ => by
        rw [Matrix.one_mul, Matrix.mul_assoc]; ring
      simp_rw [hrew, integral_const_mul, integral_hk_trace_inv_mul ht₄, Matrix.one_mul]; ring
  simp_rw [h4]
  have h3_eq : ∀ X₁ X₂ : SU3,
      ∫ X₃ : SU3, su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
        su3HeatKernelC (t₃ : ℂ) X₃ *
        (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * (M₁ * X₂.mat).trace * M₂.trace) ∂su3Haar =
      su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
        (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * (M₁ * X₂.mat).trace * M₂.trace) :=
    fun X₁ X₂ => by
      have hr : ∀ X₃ : SU3, su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
          su3HeatKernelC (t₃ : ℂ) X₃ *
          (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * (M₁ * X₂.mat).trace * M₂.trace) =
          (su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
            (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * (M₁ * X₂.mat).trace * M₂.trace)) *
          su3HeatKernelC (t₃ : ℂ) X₃ := fun X₃ => by ring
      simp_rw [hr, integral_const_mul, integral_hk_eq_one_c ht₃, mul_one]
  simp_rw [h3_eq]
  have h2 : ∀ X₁ : SU3,
      ∫ X₂ : SU3, su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
        (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * (M₁ * X₂.mat).trace * M₂.trace) ∂su3Haar =
      su3HeatKernelC (t₁ : ℂ) X₁ *
        (Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) * M₁.trace * M₂.trace) := fun X₁ => by
    have hrew : ∀ X₂ : SU3,
        su3HeatKernelC (t₁ : ℂ) X₁ * su3HeatKernelC (t₂ : ℂ) X₂ *
          (Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * (M₁ * X₂.mat).trace * M₂.trace) =
        (su3HeatKernelC (t₁ : ℂ) X₁ * Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * M₂.trace) *
          (su3HeatKernelC (t₂ : ℂ) X₂ * (M₁ * X₂.mat * 1).trace) := fun X₂ => by
      rw [Matrix.mul_one]; ring
    simp_rw [hrew, integral_const_mul, integral_hk_trace_mul ht₂, Matrix.mul_one]
    have hexp : Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) =
        Complex.exp (-(2 / 3 : ℂ) * (t₄ : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (t₂ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  simp_rw [h2, integral_mul_const, integral_hk_eq_one_c ht₁, one_mul]

/-- Derivative of `s ↦ exp(c s)` for real `c, s` viewed in `ℂ`. -/
theorem hasDerivAt_cexp_lin (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((c : ℂ) * (s : ℂ)))
      ((c : ℂ) * Complex.exp ((c : ℂ) * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).congr_deriv rfl
  exact ((h1.const_mul (c : ℂ)).cexp).congr_deriv (by ring)

/-- General finite-`N` `SU(3)` Makeenko–Migdal loop-splitting PDE at a 4-face crossing:
`(∂₁ - ∂₂ + ∂₃ - ∂₄) E₄ = (1/2) E_split - (1/6) E₄`. -/
theorem su3_makeenko_migdal_four_face {t₁ t₂ t₃ t₄ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₃ : 0 < t₃) (ht₄ : 0 < t₄)
    (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    deriv (fun s => su3FourFaceExp s t₂ t₃ t₄ M₁ M₂) t₁ -
        deriv (fun s => su3FourFaceExp t₁ s t₃ t₄ M₁ M₂) t₂ +
        deriv (fun s => su3FourFaceExp t₁ t₂ s t₄ M₁ M₂) t₃ -
        deriv (fun s => su3FourFaceExp t₁ t₂ t₃ s M₁ M₂) t₄ =
      (1 / 2 : ℂ) * su3FourFaceSplitExp t₁ t₂ t₃ t₄ M₁ M₂ -
        (1 / 6 : ℂ) * su3FourFaceExp t₁ t₂ t₃ t₄ M₁ M₂ := by
  let c₃ : ℂ := (1 / 3 : ℂ) * M₁.trace * M₂.trace +
    Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ)) * ((M₁ * M₂).trace - (1 / 3 : ℂ) * M₁.trace * M₂.trace)
  have hd1 : deriv (fun s => su3FourFaceExp s t₂ t₃ t₄ M₁ M₂) t₁ = 0 := by
    have hev : (fun s => su3FourFaceExp s t₂ t₃ t₄ M₁ M₂) =ᶠ[𝓝 t₁]
        fun _ => Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) * c₃ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht₁] with s hs
      exact su3FourFaceExp_eq hs ht₂ ht₃ ht₄ M₁ M₂
    rw [hev.deriv_eq, deriv_const]
  have hexp_split (u v : ℝ) :
      Complex.exp (-(2 / 3 : ℂ) * ((u : ℂ) + (v : ℂ))) =
        Complex.exp (-(2 / 3 : ℂ) * (u : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (v : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hderiv_lin (u v : ℝ) :
      deriv (fun s : ℝ => Complex.exp (-(2 / 3 : ℂ) * ((s : ℂ) + (v : ℂ))) * c₃) u =
        -(2 / 3 : ℂ) * (Complex.exp (-(2 / 3 : ℂ) * ((u : ℂ) + (v : ℂ))) * c₃) := by
    have hfun : (fun s : ℝ => Complex.exp (-(2 / 3 : ℂ) * ((s : ℂ) + (v : ℂ))) * c₃) =
        fun s : ℝ => Complex.exp (-(2 / 3 : ℂ) * (s : ℂ)) *
          (Complex.exp (-(2 / 3 : ℂ) * (v : ℂ)) * c₃) := funext fun s => by
      rw [hexp_split s v]; ring
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (-(2 / 3 : ℂ) * (s : ℂ)) *
          (Complex.exp (-(2 / 3 : ℂ) * (v : ℂ)) * c₃))
        ((-(2 / 3 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (u : ℂ))) *
          (Complex.exp (-(2 / 3 : ℂ) * (v : ℂ)) * c₃)) u := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
        (hasDerivAt_cexp_lin (-(2 / 3)) u).mul_const (Complex.exp (-(2 / 3 : ℂ) * (v : ℂ)) * c₃)
    rw [hfun, hd.deriv, hexp_split u v]; ring
  have hd2 : deriv (fun s => su3FourFaceExp t₁ s t₃ t₄ M₁ M₂) t₂ =
      -(2 / 3 : ℂ) * (Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) * c₃) := by
    have hev : (fun s => su3FourFaceExp t₁ s t₃ t₄ M₁ M₂) =ᶠ[𝓝 t₂]
        fun s => Complex.exp (-(2 / 3 : ℂ) * ((s : ℂ) + (t₄ : ℂ))) * c₃ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht₂] with s hs
      exact su3FourFaceExp_eq ht₁ hs ht₃ ht₄ M₁ M₂
    rw [hev.deriv_eq, hderiv_lin t₂ t₄]
  have hd4 : deriv (fun s => su3FourFaceExp t₁ t₂ t₃ s M₁ M₂) t₄ =
      -(2 / 3 : ℂ) * (Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) * c₃) := by
    have hev : (fun s => su3FourFaceExp t₁ t₂ t₃ s M₁ M₂) =ᶠ[𝓝 t₄]
        fun s => Complex.exp (-(2 / 3 : ℂ) * ((s : ℂ) + (t₂ : ℂ))) * c₃ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht₄] with s hs
      rw [su3FourFaceExp_eq ht₁ ht₂ ht₃ hs M₁ M₂, add_comm (t₂ : ℂ) (s : ℂ)]
    rw [hev.deriv_eq, hderiv_lin t₄ t₂, add_comm (t₄ : ℂ) (t₂ : ℂ)]
  have hd3 : deriv (fun s => su3FourFaceExp t₁ t₂ s t₄ M₁ M₂) t₃ =
      Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) *
        (-(3 / 2 : ℂ) * Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ)) *
          ((M₁ * M₂).trace - (1 / 3 : ℂ) * M₁.trace * M₂.trace)) := by
    have hev : (fun s => su3FourFaceExp t₁ t₂ s t₄ M₁ M₂) =ᶠ[𝓝 t₃]
        fun s => Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) *
          ((1 / 3 : ℂ) * M₁.trace * M₂.trace +
            Complex.exp (-(3 / 2 : ℂ) * (s : ℂ)) *
              ((M₁ * M₂).trace - (1 / 3 : ℂ) * M₁.trace * M₂.trace)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht₃] with s hs
      exact su3FourFaceExp_eq ht₁ ht₂ hs ht₄ M₁ M₂
    rw [hev.deriv_eq]
    let d₃ : ℂ := (M₁ * M₂).trace - (1 / 3 : ℂ) * M₁.trace * M₂.trace
    have h1 : HasDerivAt (fun s : ℝ => (1 / 3 : ℂ) * M₁.trace * M₂.trace +
        Complex.exp (-(3 / 2 : ℂ) * (s : ℂ)) * d₃)
        ((-(3 / 2 : ℂ) * Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ))) * d₃) t₃ := by
      have ha := ((hasDerivAt_cexp_lin (-(3 / 2)) t₃).mul_const d₃).const_add
        ((1 / 3 : ℂ) * M₁.trace * M₂.trace)
      simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using ha
    have h2 := h1.const_mul (Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))))
    rw [h2.deriv]
  rw [hd1, hd2, hd3, hd4, su3FourFaceExp_eq ht₁ ht₂ ht₃ ht₄ M₁ M₂,
    su3FourFaceSplitExp_eq ht₁ ht₂ ht₃ ht₄ M₁ M₂]
  dsimp only [c₃]; ring

end

end BotgeAnalysisLean
