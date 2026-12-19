/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3HeatKernel

/-!
# Twisted Genus-`g`, `b`-Boundary Holonomy Factorization, Sewing, and Handle Gluing

Develops exact 2D continuum `SU(3)` Yang–Mills partition functions on compact oriented surfaces
`Σ_{g,b}` with discrete `ℤ₃` magnetic flux `m ∈ ℕ` (modulo `3`):
1. Primitive cube root `su3Zeta`, center powers `su3CenterPow m`, and `irrepTriality` character
   eigenvalue `χ_{p,q}(z_ζ^m U) = ζ^{m · tri(p,q)} χ_{p,q}(U)`.
2. Single-handle commutator Haar integral
   `∬ χ_{p,q}(X [U, V]) dU dV = d_{p,q}⁻² χ_{p,q}(X)` via `su3_char_self_conv` and
   `su3_char_conv_inv`.
3. Recursive `(b + 2g)`-fold Haar integral `su3GenusBorderZ g m t C` (with Fubini equivalence to
   the product measure `Measure.pi` on `(Fin b → SU3) × (Fin g → SU3 × SU3)`) and its exact
   Peter–Weyl expansion uniformly for all `g, b, m : ℕ` and `t > 0`.
4. `ℤ₃`-graded separating pair-of-pants sewing (`t₁ + t₂`, `(m₁ + m₂) % 3`), non-separating
   handle gluing, and `ℤ₃` discrete `θ`-projection onto zero-triality (`PSU(3)`) irreps.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter MeasureTheory

/-! ### `ℤ₃` Center Powers and Character Triality -/

/-- Primitive cube root of unity `ζ = exp(2πi / 3)`. -/
noncomputable def su3Zeta : ℂ :=
  Complex.exp (2 * Real.pi / 3 * Complex.I)

theorem su3Zeta_cube : su3Zeta ^ 3 = 1 := by
  unfold su3Zeta
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℂ) * (2 * Real.pi / 3 * Complex.I) = 2 * Real.pi * Complex.I := by ring
  simp [h]

theorem su3Zeta_pow_mod_three (k : ℕ) : su3Zeta ^ k = su3Zeta ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, su3Zeta_cube, one_pow, one_mul]

theorem su3Zeta_ne_one : su3Zeta ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  unfold su3Zeta at him
  rw [show 2 * (Real.pi : ℂ) / 3 * Complex.I = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

theorem su3Zeta_sq_ne_one : su3Zeta ^ 2 ≠ 1 := by
  intro h
  have h1 : su3Zeta = 1 := by
    have hc := su3Zeta_cube
    have : su3Zeta ^ 3 = su3Zeta ^ 2 * su3Zeta := by ring
    rw [this, h, one_mul] at hc
    exact hc
  exact su3Zeta_ne_one h1

theorem su3Zeta_z3_sum (t : ℕ) :
    (1 / 3 : ℂ) * ∑ m ∈ Finset.range 3, su3Zeta ^ (m * t) =
      if t % 3 = 0 then 1 else 0 := by
  have hsum : ∑ m ∈ Finset.range 3, su3Zeta ^ (m * t) =
      1 + su3Zeta ^ (t % 3) + (su3Zeta ^ (t % 3)) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_mul, pow_zero, zero_add, one_mul]
    rw [su3Zeta_pow_mod_three t, show 2 * t = t * 2 by ring, pow_mul, su3Zeta_pow_mod_three t]
  rw [hsum]
  have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp [h0]; norm_num
  · simp only [h1, (by decide : ¬ (1 = 0)), ↓reduceIte, pow_one]
    have hfac : (su3Zeta - 1) * (1 + su3Zeta + su3Zeta ^ 2) = su3Zeta ^ 3 - 1 := by ring
    rw [su3Zeta_cube, sub_self] at hfac
    have hz0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr su3Zeta_ne_one)
    rw [hz0, mul_zero]
  · simp only [h2, (by decide : ¬ (2 = 0)), ↓reduceIte]
    have h4 : (su3Zeta ^ 2) ^ 2 = su3Zeta := by
      rw [← pow_mul, show 2 * 2 = 4 by norm_num, su3Zeta_pow_mod_three 4]; norm_num
    rw [h4]
    have hfac : (su3Zeta - 1) * (1 + su3Zeta ^ 2 + su3Zeta) = su3Zeta ^ 3 - 1 := by ring
    rw [su3Zeta_cube, sub_self] at hfac
    have hz0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr su3Zeta_ne_one)
    rw [hz0, mul_zero]

theorem su3Zeta_pow_cube (m : ℕ) : (su3Zeta ^ m) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, su3Zeta_cube, one_pow]

/-- Central element `z_ζ^m = ζ^m I_3 ∈ SU(3)`. -/
noncomputable def su3CenterPow (m : ℕ) : SU3 :=
  su3CenterElem (su3Zeta_pow_cube m)

theorem su3CenterPow_mul_su3Diag (m : ℕ) (θ₁ θ₂ : ℝ) :
    su3CenterPow m * su3Diag θ₁ θ₂ =
      su3Diag (θ₁ + (m : ℝ) * (2 * Real.pi / 3)) (θ₂ + (m : ℝ) * (2 * Real.pi / 3)) := by
  apply SU3.ext
  ext i j
  have hω : su3Zeta ^ m = Complex.exp (2 * Real.pi / 3 * Complex.I * (m : ℂ)) := by
    unfold su3Zeta
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hω3 : Complex.exp (2 * Real.pi / 3 * Complex.I * (m : ℂ)) =
      Complex.exp (-Complex.I * (2 * ((m : ℂ) * (2 * Real.pi / 3)))) := by
    have hdiv : Complex.exp (2 * Real.pi / 3 * Complex.I * (m : ℂ)) /
        Complex.exp (-Complex.I * (2 * ((m : ℂ) * (2 * Real.pi / 3)))) = 1 := by
      rw [← Complex.exp_sub]
      have harg : 2 * (Real.pi : ℂ) / 3 * Complex.I * (m : ℂ) -
          -Complex.I * (2 * ((m : ℂ) * (2 * Real.pi / 3))) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hdiv
  have hmat : ((su3CenterPow m).mat * (su3Diag θ₁ θ₂).mat) i j =
      (su3Diag (θ₁ + (m : ℝ) * (2 * Real.pi / 3)) (θ₂ + (m : ℝ) * (2 * Real.pi / 3))).mat i j := by
    have h1 : (su3CenterPow m).mat = Matrix.diagonal (fun _ : Fin 3 => su3Zeta ^ m) := by
      ext a b
      simp only [su3CenterPow, su3CenterElem, SU3.mat, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [h1]
    simp only [su3Diag, SU3.mat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [hω, ← Complex.exp_add]; congr 1; push_cast; ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hω, ← Complex.exp_add]; congr 1; push_cast; ring
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [hω, hω3, ← Complex.exp_add]; congr 1; push_cast; ring
    · simp only [hij, ↓reduceIte]
  exact hmat

theorem su3MatChar_mul_centerPow_raw (p q m : ℕ) (U : SU3) :
    su3MatChar p q (su3CenterPow m * U) = su3Zeta ^ (m * (p + 2 * q)) * su3MatChar p q U := by
  obtain ⟨Q, θ₁, θ₂, hQ⟩ := U.exists_conj_su3Diag
  have hconj : Q * (su3CenterPow m * U) * Q⁻¹ = su3CenterPow m * su3Diag θ₁ θ₂ := by
    calc Q * (su3CenterPow m * U) * Q⁻¹
        = (Q * su3CenterPow m) * U * Q⁻¹ := by simp [mul_assoc]
      _ = (su3CenterPow m * Q) * U * Q⁻¹ := by rw [su3CenterPow, ← su3CenterElem_comm]
      _ = su3CenterPow m * (Q * U * Q⁻¹) := by simp [mul_assoc]
      _ = su3CenterPow m * su3Diag θ₁ θ₂ := by rw [hQ]
  rw [← su3MatChar_conj p q Q (su3CenterPow m * U), hconj, su3CenterPow_mul_su3Diag,
    ← su3MatChar_conj p q Q U, hQ, su3MatChar_su3Diag, su3MatChar_su3Diag]
  have hrot : ∀ n : ℕ, ∀ a b : ℝ,
      su3Char p q (a + (n : ℝ) * (2 * Real.pi / 3)) (b + (n : ℝ) * (2 * Real.pi / 3)) =
        su3Zeta ^ (n * (p + 2 * q)) * su3Char p q a b := by
    intro n
    induction n with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      have ha : a + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / 3) =
          (a + (k : ℝ) * (2 * Real.pi / 3)) + 2 * Real.pi / 3 := by push_cast; ring
      have hb : b + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / 3) =
          (b + (k : ℝ) * (2 * Real.pi / 3)) + 2 * Real.pi / 3 := by push_cast; ring
      rw [ha, hb, su3Char_z3_rot, ih a b, ← mul_assoc]
      congr 1
      have hz : Complex.exp (2 * Real.pi / 3 * Complex.I * ((p + 2 * q : ℕ) : ℂ)) =
          su3Zeta ^ (p + 2 * q) := by
        unfold su3Zeta; rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [hz, ← pow_add]
      congr 1; ring
  exact hrot m θ₁ θ₂

theorem su3MatChar_mul_centerPow (p q m : ℕ) (U : SU3) :
    su3MatChar p q (su3CenterPow m * U) =
      su3Zeta ^ (m * irrepTriality p q) * su3MatChar p q U := by
  rw [su3MatChar_mul_centerPow_raw]
  congr 1
  unfold irrepTriality
  rw [su3Zeta_pow_mod_three (m * (p + 2 * q)), su3Zeta_pow_mod_three (m * ((p + 2 * q) % 3))]
  congr 1
  rw [Nat.mul_mod m (p + 2 * q) 3, Nat.mul_mod m ((p + 2 * q) % 3) 3, Nat.mod_mod]

/-! ### Single-Handle Integral and Recursive `(b + 2g)`-Fold Haar Integration -/

/-- Exact single-handle commutator Haar integral:
`∬ χ_{p,q}(X U V U⁻¹ V⁻¹) dU dV = d_{p,q}⁻² χ_{p,q}(X)`. -/
theorem su3_char_handle_integral (p q : ℕ) (X : SU3) :
    ∫ U : SU3, ∫ V : SU3, su3MatChar p q (X * U * V * U⁻¹ * V⁻¹) ∂su3Haar ∂su3Haar =
      ((irrepDim p q : ℂ) ^ 2)⁻¹ * su3MatChar p q X := by
  have hint : Integrable (fun uv : SU3 × SU3 =>
      su3MatChar p q (X * uv.1 * uv.2 * uv.1⁻¹ * uv.2⁻¹)) (su3Haar.prod su3Haar) := by
    have hc : Continuous (fun uv : SU3 × SU3 =>
        su3MatChar p q (X * uv.1 * uv.2 * uv.1⁻¹ * uv.2⁻¹)) :=
      (continuous_su3MatChar p q).comp
        ((((continuous_const.mul continuous_fst).mul continuous_snd).mul
          (continuous_inv.comp continuous_fst)).mul (continuous_inv.comp continuous_snd))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hint]
  have hinner : ∀ V : SU3,
      ∫ U : SU3, su3MatChar p q (X * U * V * U⁻¹ * V⁻¹) ∂su3Haar =
        (1 : ℂ) / (irrepDim p q : ℂ) * su3MatChar p q (X * V⁻¹) * su3MatChar p q (V * 1) := by
    intro V
    have hcyc : ∀ U : SU3,
        su3MatChar p q (X * U * V * U⁻¹ * V⁻¹) = su3MatChar p q ((V⁻¹ * X) * U * V * U⁻¹) := by
      intro U
      rw [su3MatChar_mul_comm p q (X * U * V * U⁻¹) V⁻¹]
      simp [mul_assoc]
    simp_rw [hcyc]
    rw [su3_char_self_conv p q (V⁻¹ * X) V, su3MatChar_mul_comm p q V⁻¹ X, mul_one]
  simp_rw [hinner, mul_assoc]
  rw [integral_const_mul, su3_char_conv_inv]
  simp only [and_self, ↓reduceIte, mul_one]
  have hd : (irrepDim p q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos p q).ne'
  field_simp [hd]

/-- Recursive `g`-handle commutator Haar integral operator. -/
noncomputable def su3HandleInt : ℕ → (SU3 → ℂ) → SU3 → ℂ
  | 0, f, X => f X
  | g + 1, f, X =>
      ∫ U : SU3, ∫ V : SU3, su3HandleInt g f (X * U * V * U⁻¹ * V⁻¹) ∂su3Haar ∂su3Haar

/-- Recursive `b`-whisker boundary Haar integral operator. -/
noncomputable def su3WhiskerInt : ∀ b : ℕ, (SU3 → ℂ) → (Fin b → SU3) → SU3 → ℂ
  | 0, f, _, X => f X
  | b + 1, f, C, X =>
      ∫ W : SU3, su3WhiskerInt b f (Fin.tail C) (X * (W * C 0 * W⁻¹)) ∂su3Haar

/-- Product of `g` handle commutators `[U_i, V_i] = U_i V_i U_i⁻¹ V_i⁻¹`. -/
noncomputable def su3HandleProd : ∀ {g : ℕ}, (Fin g → SU3 × SU3) → SU3
  | 0, _ => 1
  | _ + 1, h => (h 0).1 * (h 0).2 * (h 0).1⁻¹ * (h 0).2⁻¹ * su3HandleProd (Fin.tail h)

/-- Product of `b` whisker-conjugated boundary holonomies `W_j C_j W_j⁻¹`. -/
noncomputable def su3WhiskerProd : ∀ {b : ℕ}, (Fin b → SU3) → (Fin b → SU3) → SU3
  | 0, _, _ => 1
  | _ + 1, W, C => (W 0 * C 0 * (W 0)⁻¹) * su3WhiskerProd (Fin.tail W) (Fin.tail C)

theorem continuous_su3HandleProd : ∀ {g : ℕ}, Continuous (su3HandleProd (g := g))
  | 0 => continuous_const
  | _ + 1 =>
      let h0 : Continuous (fun h : Fin (_ + 1) → SU3 × SU3 => h 0) := continuous_apply 0
      let ht : Continuous (fun h : Fin (_ + 1) → SU3 × SU3 => Fin.tail h) :=
        continuous_pi fun j => continuous_apply j.succ
      ((((continuous_fst.comp h0).mul (continuous_snd.comp h0)).mul
        (continuous_inv.comp (continuous_fst.comp h0))).mul
        (continuous_inv.comp (continuous_snd.comp h0))).mul (continuous_su3HandleProd.comp ht)

theorem continuous_su3WhiskerProd : ∀ {b : ℕ},
    Continuous (fun p : (Fin b → SU3) × (Fin b → SU3) => su3WhiskerProd p.1 p.2)
  | 0 => continuous_const
  | b + 1 =>
      let w0 : Continuous (fun p : (Fin (b + 1) → SU3) × (Fin (b + 1) → SU3) => p.1 0) :=
        (continuous_apply (0 : Fin (b + 1))).comp continuous_fst
      let c0 : Continuous (fun p : (Fin (b + 1) → SU3) × (Fin (b + 1) → SU3) => p.2 0) :=
        (continuous_apply (0 : Fin (b + 1))).comp continuous_snd
      let wt : Continuous (fun p : (Fin (b + 1) → SU3) × (Fin (b + 1) → SU3) => Fin.tail p.1) :=
        continuous_pi fun j : Fin b => (continuous_apply j.succ).comp continuous_fst
      let ct : Continuous (fun p : (Fin (b + 1) → SU3) × (Fin (b + 1) → SU3) => Fin.tail p.2) :=
        continuous_pi fun j : Fin b => (continuous_apply j.succ).comp continuous_snd
      ((w0.mul c0).mul (continuous_inv.comp w0)).mul
        ((continuous_su3WhiskerProd (b := b)).comp (wt.prodMk ct))

theorem su3HandleInt_eq_pi {f : SU3 → ℂ} (hf : Continuous f) :
    ∀ (g : ℕ) (X : SU3),
      su3HandleInt g f X =
        ∫ h : Fin g → SU3 × SU3, f (X * su3HandleProd h)
          ∂(Measure.pi fun _ : Fin g => su3Haar.prod su3Haar)
  | 0, X => by
      simp [su3HandleInt, su3HandleProd, integral_const]
  | g + 1, X => by
      let μ := su3Haar.prod su3Haar
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g + 1) => SU3 × SU3) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (g + 1) => μ) 0
      have hcont_all : Continuous (fun h : Fin (g + 1) → SU3 × SU3 => f (X * su3HandleProd h)) :=
        hf.comp (continuous_const.mul continuous_su3HandleProd)
      have hint_all : Integrable (fun h : Fin (g + 1) → SU3 × SU3 => f (X * su3HandleProd h))
          (Measure.pi fun _ : Fin (g + 1) => μ) :=
        hcont_all.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsplit :
          ∫ h : Fin (g + 1) → SU3 × SU3, f (X * su3HandleProd h)
              ∂(Measure.pi fun _ : Fin (g + 1) => μ) =
            ∫ p : (SU3 × SU3) × (Fin g → SU3 × SU3),
              f (X * (p.1.1 * p.1.2 * p.1.1⁻¹ * p.1.2⁻¹) * su3HandleProd p.2)
              ∂(μ.prod (Measure.pi fun _ : Fin g => μ)) := by
        rw [← hmp.integral_comp e.measurableEmbedding]
        refine integral_congr_ae (ae_of_all _ fun h => ?_)
        change f (X * su3HandleProd h) =
          f (X * ((h 0).1 * (h 0).2 * (h 0).1⁻¹ * (h 0).2⁻¹) * su3HandleProd (Fin.tail h))
        congr 1; simp [su3HandleProd, mul_assoc]
      have hcont_p : Continuous (fun p : (SU3 × SU3) × (Fin g → SU3 × SU3) =>
          f (X * (p.1.1 * p.1.2 * p.1.1⁻¹ * p.1.2⁻¹) * su3HandleProd p.2)) :=
        hf.comp (((continuous_const.mul
          ((((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)).mul
            (continuous_inv.comp (continuous_fst.comp continuous_fst))).mul
            (continuous_inv.comp (continuous_snd.comp continuous_fst))))).mul
          (continuous_su3HandleProd.comp continuous_snd))
      have hint_p : Integrable (fun p : (SU3 × SU3) × (Fin g → SU3 × SU3) =>
          f (X * (p.1.1 * p.1.2 * p.1.1⁻¹ * p.1.2⁻¹) * su3HandleProd p.2))
          (μ.prod (Measure.pi fun _ : Fin g => μ)) :=
        hcont_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hsplit, integral_prod _ hint_p]
      have hcont_uv : Continuous (fun uv : SU3 × SU3 =>
          ∫ ht : Fin g → SU3 × SU3,
            f (X * (uv.1 * uv.2 * uv.1⁻¹ * uv.2⁻¹) * su3HandleProd ht)
            ∂(Measure.pi fun _ : Fin g => μ)) := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_p.continuousOn
        refine continuous_of_dominated
          (fun uv => by
            have hc : Continuous (fun ht : Fin g → SU3 × SU3 =>
                f (X * (uv.1 * uv.2 * uv.1⁻¹ * uv.2⁻¹) * su3HandleProd ht)) :=
              hf.comp (continuous_const.mul continuous_su3HandleProd)
            exact hc.aestronglyMeasurable)
          (fun uv => ae_of_all _ fun ht => hM (uv, ht) (Set.mem_univ _))
          (integrable_const M)
          (ae_of_all _ fun ht =>
            hf.comp ((continuous_const.mul
              (((continuous_fst.mul continuous_snd).mul
                (continuous_inv.comp continuous_fst)).mul
                (continuous_inv.comp continuous_snd))).mul continuous_const))
      rw [integral_prod _ (hcont_uv.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      simp only [su3HandleInt]
      refine integral_congr_ae (ae_of_all _ fun U => integral_congr_ae (ae_of_all _ fun V => ?_))
      exact su3HandleInt_eq_pi hf g (X * U * V * U⁻¹ * V⁻¹) |>.trans (by
        refine integral_congr_ae (ae_of_all _ fun ht => by simp [mul_assoc]))

theorem su3WhiskerInt_eq_pi {f : SU3 → ℂ} (hf : Continuous f) :
    ∀ (b : ℕ) (C : Fin b → SU3) (X : SU3),
      su3WhiskerInt b f C X =
        ∫ W : Fin b → SU3, f (X * su3WhiskerProd W C) ∂(Measure.pi fun _ : Fin b => su3Haar)
  | 0, _, X => by
      simp [su3WhiskerInt, su3WhiskerProd, integral_const]
  | b + 1, C, X => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b + 1) => SU3) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (b + 1) => su3Haar) 0
      have hsplit :
          ∫ W : Fin (b + 1) → SU3, f (X * su3WhiskerProd W C)
              ∂(Measure.pi fun _ : Fin (b + 1) => su3Haar) =
            ∫ p : SU3 × (Fin b → SU3),
              f (X * (p.1 * C 0 * p.1⁻¹) * su3WhiskerProd p.2 (Fin.tail C))
              ∂(su3Haar.prod (Measure.pi fun _ : Fin b => su3Haar)) := by
        rw [← hmp.integral_comp e.measurableEmbedding]
        refine integral_congr_ae (ae_of_all _ fun W => ?_)
        change f (X * su3WhiskerProd W C) =
          f (X * (W 0 * C 0 * (W 0)⁻¹) * su3WhiskerProd (Fin.tail W) (Fin.tail C))
        congr 1; simp [su3WhiskerProd, mul_assoc]
      have hcont_p : Continuous (fun p : SU3 × (Fin b → SU3) =>
          f (X * (p.1 * C 0 * p.1⁻¹) * su3WhiskerProd p.2 (Fin.tail C))) :=
        hf.comp ((continuous_const.mul
          ((continuous_fst.mul continuous_const).mul (continuous_inv.comp continuous_fst))).mul
          (continuous_su3WhiskerProd.comp (continuous_snd.prodMk continuous_const)))
      rw [hsplit, integral_prod _ (hcont_p.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      simp only [su3WhiskerInt]
      refine integral_congr_ae (ae_of_all _ fun W₀ => ?_)
      exact su3WhiskerInt_eq_pi hf b (Fin.tail C) (X * (W₀ * C 0 * W₀⁻¹))

theorem continuous_su3HandleInt {f : SU3 → ℂ} (hf : Continuous f) (g : ℕ) :
    Continuous (su3HandleInt g f) := by
  have heq : su3HandleInt g f = fun X : SU3 =>
      ∫ h : Fin g → SU3 × SU3, f (X * su3HandleProd h)
        ∂(Measure.pi fun _ : Fin g => su3Haar.prod su3Haar) :=
    funext (su3HandleInt_eq_pi hf g)
  rw [heq]
  have hcont_p : Continuous (fun p : SU3 × (Fin g → SU3 × SU3) => f (p.1 * su3HandleProd p.2)) :=
    hf.comp (continuous_fst.mul (continuous_su3HandleProd.comp continuous_snd))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_p.continuousOn
  refine continuous_of_dominated
    (fun X => (hcont_p.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun X => ae_of_all _ fun h => hM (X, h) (Set.mem_univ _))
    (integrable_const M)
    (ae_of_all _ fun h => hcont_p.comp (continuous_id.prodMk continuous_const))

theorem su3HandleInt_matChar (p q : ℕ) :
    ∀ (g : ℕ) (X : SU3),
      su3HandleInt g (su3MatChar p q) X =
        (((irrepDim p q : ℂ) ^ 2)⁻¹) ^ g * su3MatChar p q X
  | 0, X => by simp [su3HandleInt]
  | g + 1, X => by
      simp only [su3HandleInt, su3HandleInt_matChar p q g]
      simp_rw [integral_const_mul]
      rw [su3_char_handle_integral, pow_succ']
      ring

theorem su3WhiskerInt_matChar (p q : ℕ) :
    ∀ (b : ℕ) (C : Fin b → SU3) (X : SU3),
      su3WhiskerInt b (su3MatChar p q) C X =
        ((irrepDim p q : ℂ)⁻¹) ^ b * (∏ j : Fin b, su3MatChar p q (C j)) * su3MatChar p q X
  | 0, _, X => by simp [su3WhiskerInt]
  | b + 1, C, X => by
      simp only [su3WhiskerInt, su3WhiskerInt_matChar p q b]
      simp_rw [integral_const_mul, mul_assoc]
      have hconv : ∫ a : SU3, su3MatChar p q (X * (a * (C 0 * a⁻¹))) ∂su3Haar =
          (1 : ℂ) / (irrepDim p q : ℂ) * su3MatChar p q X * su3MatChar p q (C 0) := by
        simpa [mul_assoc] using su3_char_self_conv p q X (C 0)
      rw [hconv, Fin.prod_univ_succ, pow_succ']
      change _ = _
      simp only [Fin.tail_def, one_div]
      ring

/-! ### Bordered Partition Function, Factorized Expansion, Sewing, and Gluing -/

/-- Bordered genus-`g`, `b`-boundary, flux-`m` continuum 2D `SU(3)` Yang–Mills partition function
`Z_{Σ_{g,b}}^{(m)}(t; C₁, ..., C_b)` defined recursively over the `(b + 2g)`-fold Haar measure. -/
noncomputable def su3GenusBorderZ (g : ℕ) {b : ℕ} (m : ℕ) (t : ℝ) (C : Fin b → SU3) : ℂ :=
  su3WhiskerInt b (su3HandleInt g (fun Y => su3HeatKernelC (t : ℂ) Y)) C (su3CenterPow m)

/-- Closed genus-`g` twisted partition function `Z_{Σ_g}^{(m)}(t)`. -/
noncomputable def su3GenusZ (g m : ℕ) (t : ℝ) : ℂ :=
  su3GenusBorderZ g m t Fin.elim0

/-- Equivalence between the recursive definition `su3GenusBorderZ` and the single product Haar
integral over `SU(3)^b × SU(3)^{2g}` equipped with `Measure.pi`. -/
theorem su3GenusBorderZ_eq_pi (g : ℕ) {b : ℕ} (m : ℕ) {t : ℝ} (ht : 0 < t) (C : Fin b → SU3) :
    su3GenusBorderZ g m t C =
      ∫ p : (Fin b → SU3) × (Fin g → SU3 × SU3),
        su3HeatKernelC (t : ℂ) (su3CenterPow m * su3WhiskerProd p.1 C * su3HandleProd p.2)
        ∂((Measure.pi fun _ : Fin b => su3Haar).prod
          (Measure.pi fun _ : Fin g => su3Haar.prod su3Haar)) := by
  have hk_cont : Continuous (fun Y : SU3 => su3HeatKernelC (t : ℂ) Y) := by
    let p : SU3 → Set.Ici t × SU3 := fun Y => (⟨t, le_rfl⟩, Y)
    have hp : Continuous p := continuous_const.prodMk continuous_id
    exact (continuous_su3HeatKernel_of_pos ht).comp hp
  have hh_cont := continuous_su3HandleInt hk_cont g
  unfold su3GenusBorderZ
  rw [su3WhiskerInt_eq_pi hh_cont b C (su3CenterPow m)]
  simp_rw [su3HandleInt_eq_pi hk_cont g]
  have hcont_all : Continuous (fun p : (Fin b → SU3) × (Fin g → SU3 × SU3) =>
      su3HeatKernelC (t : ℂ) (su3CenterPow m * su3WhiskerProd p.1 C * su3HandleProd p.2)) :=
    hk_cont.comp (((continuous_const.mul
      (continuous_su3WhiskerProd.comp (continuous_fst.prodMk continuous_const))).mul
      (continuous_su3HandleProd.comp continuous_snd)))
  exact (integral_prod _ (hcont_all.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

/-- Exact Peter–Weyl expansion of `Z_{Σ_{g,b}}^{(m)}(t; C₁, ..., C_b)` uniformly for all
`g, b, m : ℕ` and `t > 0`. -/
theorem su3GenusBorderZ_eq_tsum (g : ℕ) {b : ℕ} (m : ℕ) {t : ℝ} (ht : 0 < t) (C : Fin b → SU3) :
    su3GenusBorderZ g m t C =
      ∑' r : ℕ × ℕ,
        su3Zeta ^ (m * irrepTriality r.1 r.2) *
          (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
          (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by
  let μ := (Measure.pi fun _ : Fin b => su3Haar).prod
    (Measure.pi fun _ : Fin g => su3Haar.prod su3Haar)
  have _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  rw [su3GenusBorderZ_eq_pi g m ht C]
  unfold su3HeatKernelC
  rw [integral_tsum (fun r => by
    have hc : Continuous (fun p : (Fin b → SU3) × (Fin g → SU3 × SU3) =>
        su3HeatKernelTermC (t : ℂ) (su3CenterPow m * su3WhiskerProd p.1 C * su3HandleProd p.2) r) :=
      (continuous_const.mul ((continuous_su3MatChar r.1 r.2).comp
        (((continuous_const.mul
          (continuous_su3WhiskerProd.comp (continuous_fst.prodMk continuous_const))).mul
          (continuous_su3HandleProd.comp continuous_snd))))).mul continuous_const
    exact hc.aestronglyMeasurable)]
  · refine tsum_congr fun r => ?_
    have hcont_r : Continuous (fun p : (Fin b → SU3) × (Fin g → SU3 × SU3) =>
        su3MatChar r.1 r.2 (su3CenterPow m * su3WhiskerProd p.1 C * su3HandleProd p.2)) :=
      (continuous_su3MatChar r.1 r.2).comp (((continuous_const.mul
        (continuous_su3WhiskerProd.comp (continuous_fst.prodMk continuous_const))).mul
        (continuous_su3HandleProd.comp continuous_snd)))
    have hrew : (fun p : (Fin b → SU3) × (Fin g → SU3 × SU3) =>
        su3HeatKernelTermC (t : ℂ)
          (su3CenterPow m * su3WhiskerProd p.1 C * su3HandleProd p.2) r) =
        fun p => ((irrepDim r.1 r.2 : ℂ) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) *
          su3MatChar r.1 r.2 (su3CenterPow m * su3WhiskerProd p.1 C * su3HandleProd p.2) := by
      funext p; unfold su3HeatKernelTermC; ring
    rw [hrew, integral_const_mul,
      integral_prod _
        (hcont_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have heval :
        (∫ W : Fin b → SU3, ∫ h : Fin g → SU3 × SU3,
            su3MatChar r.1 r.2 (su3CenterPow m * su3WhiskerProd W C * su3HandleProd h)
            ∂(Measure.pi fun _ : Fin g => su3Haar.prod su3Haar)
            ∂(Measure.pi fun _ : Fin b => su3Haar)) =
          ((irrepDim r.1 r.2 : ℂ)⁻¹) ^ b * (((irrepDim r.1 r.2 : ℂ) ^ 2)⁻¹) ^ g *
            (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
            su3MatChar r.1 r.2 (su3CenterPow m) := by
      simp_rw [← su3HandleInt_eq_pi (continuous_su3MatChar r.1 r.2) g,
        su3HandleInt_matChar r.1 r.2 g, integral_const_mul,
        ← su3WhiskerInt_eq_pi (continuous_su3MatChar r.1 r.2) b C,
        su3WhiskerInt_matChar r.1 r.2 b]
      ring
    rw [heval]
    have hcm : su3MatChar r.1 r.2 (su3CenterPow m) =
        su3Zeta ^ (m * irrepTriality r.1 r.2) * (irrepDim r.1 r.2 : ℂ) := by
      simpa [mul_one, su3MatChar_one] using su3MatChar_mul_centerPow r.1 r.2 m 1
    rw [hcm]
    have hd : (irrepDim r.1 r.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
    have hzpow :
        (irrepDim r.1 r.2 : ℂ) * (irrepDim r.1 r.2 : ℂ) *
          ((irrepDim r.1 r.2 : ℂ)⁻¹) ^ b * (((irrepDim r.1 r.2 : ℂ) ^ 2)⁻¹) ^ g =
        (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) := by
      rw [show 2 - 2 * (g : ℤ) - (b : ℤ) = (2 : ℤ) + (-(2 * (g : ℤ))) + (-(b : ℤ)) by omega,
        zpow_add₀ hd, zpow_add₀ hd, zpow_neg, zpow_neg, zpow_natCast,
        show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        pow_mul, ← inv_pow, ← inv_pow]
      have h2 : (irrepDim r.1 r.2 : ℂ) ^ (2 : ℤ) =
          (irrepDim r.1 r.2 : ℂ) * (irrepDim r.1 r.2 : ℂ) := by norm_cast; ring
      rw [h2]; ring
    calc ((irrepDim r.1 r.2 : ℂ) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) *
          (((irrepDim r.1 r.2 : ℂ)⁻¹) ^ b * (((irrepDim r.1 r.2 : ℂ) ^ 2)⁻¹) ^ g *
            (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
            (su3Zeta ^ (m * irrepTriality r.1 r.2) * (irrepDim r.1 r.2 : ℂ)))
        = su3Zeta ^ (m * irrepTriality r.1 r.2) *
            ((irrepDim r.1 r.2 : ℂ) * (irrepDim r.1 r.2 : ℂ) *
              ((irrepDim r.1 r.2 : ℂ)⁻¹) ^ b * (((irrepDim r.1 r.2 : ℂ) ^ 2)⁻¹) ^ g) *
            (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by ring
      _ = _ := by rw [hzpow]
  · refine ne_of_lt ?_
    have hbd : ∀ r : ℕ × ℕ,
        ∫⁻ p : (Fin b → SU3) × (Fin g → SU3 × SU3),
          ‖su3HeatKernelTermC (t : ℂ)
            (su3CenterPow m * su3WhiskerProd p.1 C * su3HandleProd p.2) r‖ₑ ∂μ ≤
          ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) := fun r => by
      calc _ ≤ ∫⁻ _ : (Fin b → SU3) × (Fin g → SU3 × SU3),
              ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
                Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) ∂μ :=
            lintegral_mono fun p => by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (norm_su3HeatKernelTermC_le le_rfl _ r)
        _ = _ := by simp [lintegral_const, measure_univ]
    calc _ ≤ ∑' r : ℕ × ℕ, ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) := tsum_le_tsum hbd
      _ = ENNReal.ofReal (∑' r : ℕ × ℕ, (irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            (summable_dim_sq_mul_exp_neg_casimir ht)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

private theorem norm_prod_su3MatChar_le (p q : ℕ) :
    ∀ {b : ℕ} (C : Fin b → SU3),
      ‖∏ j : Fin b, su3MatChar p q (C j)‖ ≤ (irrepDim p q : ℝ) ^ b
  | 0, _ => by simp
  | b + 1, C => by
      rw [Fin.prod_univ_succ, norm_mul, pow_succ']
      exact mul_le_mul (norm_su3MatChar_le p q (C 0))
        (norm_prod_su3MatChar_le p q (Fin.tail C)) (norm_nonneg _) (by positivity)

theorem summable_su3GenusBorderZ_term (g : ℕ) {b : ℕ} (m : ℕ) {t : ℝ} (ht : 0 < t)
    (C : Fin b → SU3) :
    Summable (fun r : ℕ × ℕ =>
      su3Zeta ^ (m * irrepTriality r.1 r.2) *
        (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
        (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
        Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) := by
  refine Summable.of_norm_bounded (summable_dim_sq_mul_exp_neg_casimir ht) fun r => ?_
  have hd_pos : (0 : ℝ) < (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
  have hd_ge1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
  have hζ : ‖su3Zeta ^ (m * irrepTriality r.1 r.2)‖ = 1 := by
    rw [norm_pow]; unfold su3Zeta
    rw [show 2 * (Real.pi : ℂ) / 3 * Complex.I = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hprod_le : ‖∏ j : Fin b, su3MatChar r.1 r.2 (C j)‖ ≤ (irrepDim r.1 r.2 : ℝ) ^ b :=
    norm_prod_su3MatChar_le r.1 r.2 C
  have hdim_le :
      (irrepDim r.1 r.2 : ℝ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) * (irrepDim r.1 r.2 : ℝ) ^ b ≤
        (irrepDim r.1 r.2 : ℝ) ^ 2 := by
    rw [← zpow_natCast (irrepDim r.1 r.2 : ℝ) b, ← zpow_add₀ hd_pos.ne',
      show 2 - 2 * (g : ℤ) - (b : ℤ) + (b : ℤ) = (2 : ℤ) - 2 * (g : ℤ) by omega,
      ← zpow_natCast (irrepDim r.1 r.2 : ℝ) 2]
    exact zpow_le_zpow_right₀ hd_ge1 (by omega)
  rw [norm_mul, norm_mul, norm_mul, hζ, one_mul, norm_zpow, Complex.norm_natCast, Complex.norm_exp]
  have hre : (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)).re = -(t / 2) * irrepCasimir r.1 r.2 :=
    by simp [Complex.mul_re, Complex.div_ofNat_re]
  rw [hre]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hprod_le (zpow_nonneg hd_pos.le _)).trans hdim_le)
    (Real.exp_pos _).le

theorem su3GenusZ_eq_tsum (g m : ℕ) {t : ℝ} (ht : 0 < t) :
    su3GenusZ g m t =
      ∑' r : ℕ × ℕ,
        su3Zeta ^ (m * irrepTriality r.1 r.2) *
          (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ)) *
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by
  simpa [su3GenusZ] using su3GenusBorderZ_eq_tsum g m ht Fin.elim0

theorem su3GenusZ_im_eq_zero (g m : ℕ) {t : ℝ} (ht : 0 < t) :
    (su3GenusZ g m t).im = 0 := by
  have hconj : star (su3GenusZ g m t) = su3GenusZ g m t := by
    let e : ℕ × ℕ ≃ ℕ × ℕ := Equiv.prodComm ℕ ℕ
    rw [su3GenusZ_eq_tsum g m ht, Complex.star_def, Complex.conj_tsum]
    calc ∑' r : ℕ × ℕ, starRingEnd ℂ
            (su3Zeta ^ (m * irrepTriality r.1 r.2) *
              (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ)) *
              Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)))
        = ∑' r : ℕ × ℕ,
            su3Zeta ^ (m * irrepTriality r.2 r.1) *
              (irrepDim r.2 r.1 : ℂ) ^ (2 - 2 * (g : ℤ)) *
              Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.2 r.1 : ℂ)) := by
          refine tsum_congr fun r => ?_
          have hζ_star : starRingEnd ℂ (su3Zeta ^ (m * irrepTriality r.1 r.2)) =
              su3Zeta ^ (m * irrepTriality r.2 r.1) := by
            rw [map_pow]
            have h1 : starRingEnd ℂ su3Zeta = su3Zeta ^ 2 := by
              unfold su3Zeta
              rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
              have hd : Complex.exp (starRingEnd ℂ (2 * Real.pi / 3 * Complex.I)) /
                  Complex.exp ((2 : ℂ) * (2 * Real.pi / 3 * Complex.I)) = 1 := by
                rw [← Complex.exp_sub]
                have harg : starRingEnd ℂ (2 * (Real.pi : ℂ) / 3 * Complex.I) -
                    (2 : ℂ) * (2 * Real.pi / 3 * Complex.I) = -(2 * Real.pi * Complex.I) := by
                  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofNat,
                    Complex.conj_I]
                  ring
                rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
              exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hd
            rw [h1, ← pow_mul, su3Zeta_pow_mod_three (2 * (m * irrepTriality r.1 r.2)),
              su3Zeta_pow_mod_three (m * irrepTriality r.2 r.1)]
            congr 1
            have htri : (2 * irrepTriality r.1 r.2) % 3 = irrepTriality r.2 r.1 := by
              unfold irrepTriality; omega
            rw [show 2 * (m * irrepTriality r.1 r.2) = m * (2 * irrepTriality r.1 r.2) by ring,
              Nat.mul_mod, htri, Nat.mod_mul_mod]
          simp only [map_mul, map_zpow₀, Complex.conj_natCast, hζ_star, ← Complex.exp_conj,
            irrepDim_symm r.2 r.1, irrepCasimir_symm r.2 r.1]
          congr 1
          simp only [map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]
      _ = _ := e.tsum_eq (fun r : ℕ × ℕ =>
          su3Zeta ^ (m * irrepTriality r.1 r.2) *
            (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)))
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem su3GenusZ_torus_eq (t : ℝ) (ht : 0 < t) :
    su3GenusZ 1 0 t = ∑' r : ℕ × ℕ, Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by
  rw [su3GenusZ_eq_tsum 1 0 ht]
  refine tsum_congr fun r => by simp

/-- `ℤ₃`-graded separating pair-of-pants sewing: both areas (`t₁ + t₂`) and discrete `ℤ₃` fluxes
(`(m₁ + m₂) % 3`) add under gluing a boundary holonomy `U` to `U⁻¹`. -/
theorem su3GenusBorderZ_pants_sewing (g₁ g₂ : ℕ) {b₁ b₂ : ℕ} (m₁ m₂ : ℕ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (C₁ : Fin b₁ → SU3) (C₂ : Fin b₂ → SU3) :
    ∫ U : SU3,
        su3GenusBorderZ g₁ m₁ t₁ (Fin.snoc C₁ U) *
          su3GenusBorderZ g₂ m₂ t₂ (Fin.snoc C₂ U⁻¹) ∂su3Haar =
      su3GenusBorderZ (g₁ + g₂) ((m₁ + m₂) % 3) (t₁ + t₂) (Fin.append C₁ C₂) := by
  let f₁ : SU3 → ℕ × ℕ → ℂ := fun U r =>
    su3Zeta ^ (m₁ * irrepTriality r.1 r.2) *
      (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g₁ : ℤ) - ((b₁ + 1 : ℕ) : ℤ)) *
      (∏ j : Fin (b₁ + 1), su3MatChar r.1 r.2 ((Fin.snoc C₁ U : Fin (b₁ + 1) → SU3) j)) *
      Complex.exp (-((t₁ : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))
  let f₂ : SU3 → ℕ × ℕ → ℂ := fun U r =>
    su3Zeta ^ (m₂ * irrepTriality r.1 r.2) *
      (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g₂ : ℤ) - ((b₂ + 1 : ℕ) : ℤ)) *
      (∏ j : Fin (b₂ + 1), su3MatChar r.1 r.2 ((Fin.snoc C₂ U⁻¹ : Fin (b₂ + 1) → SU3) j)) *
      Complex.exp (-((t₂ : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))
  have hpt : ∀ U : SU3,
      su3GenusBorderZ g₁ m₁ t₁ (Fin.snoc C₁ U) * su3GenusBorderZ g₂ m₂ t₂ (Fin.snoc C₂ U⁻¹) =
        ∑' p : (ℕ × ℕ) × (ℕ × ℕ), f₁ U p.1 * f₂ U p.2 := fun U => by
    rw [su3GenusBorderZ_eq_tsum g₁ m₁ ht₁, su3GenusBorderZ_eq_tsum g₂ m₂ ht₂]
    exact tsum_mul_tsum_of_summable_norm
      (summable_su3GenusBorderZ_term g₁ m₁ ht₁ (Fin.snoc C₁ U)).norm
      (summable_su3GenusBorderZ_term g₂ m₂ ht₂ (Fin.snoc C₂ U⁻¹)).norm
  simp_rw [hpt]
  have hdom : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
      ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 * Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) :=
    (summable_dim_sq_mul_exp_neg_casimir ht₁).mul_of_nonneg
      (summable_dim_sq_mul_exp_neg_casimir ht₂) (fun _ => by positivity) (fun _ => by positivity)
  have hbd_f : ∀ (g b m : ℕ) {t : ℝ} (ht : 0 < t) (C : Fin b → SU3) (U : SU3) (r : ℕ × ℕ),
      ‖su3Zeta ^ (m * irrepTriality r.1 r.2) *
          (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - ((b + 1 : ℕ) : ℤ)) *
          (∏ j : Fin (b + 1), su3MatChar r.1 r.2 ((Fin.snoc C U : Fin (b + 1) → SU3) j)) *
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))‖ ≤
        (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2) := by
    intro g b m t ht C U r
    have hd_pos : (0 : ℝ) < (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
    have hd_ge1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
    have hζ : ‖su3Zeta ^ (m * irrepTriality r.1 r.2)‖ = 1 := by
      rw [norm_pow]; unfold su3Zeta
      rw [show 2 * (Real.pi : ℂ) / 3 * Complex.I = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hprod : ‖∏ j : Fin (b + 1),
        su3MatChar r.1 r.2 ((Fin.snoc C U : Fin (b + 1) → SU3) j)‖ ≤
        (irrepDim r.1 r.2 : ℝ) ^ (b + 1) :=
      norm_prod_su3MatChar_le r.1 r.2 (Fin.snoc C U)
    have hdim : (irrepDim r.1 r.2 : ℝ) ^ (2 - 2 * (g : ℤ) - ((b + 1 : ℕ) : ℤ)) *
        (irrepDim r.1 r.2 : ℝ) ^ (b + 1) ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by
      rw [← zpow_natCast (irrepDim r.1 r.2 : ℝ) (b + 1), ← zpow_add₀ hd_pos.ne',
        show 2 - 2 * (g : ℤ) - ((b + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ) = (2 : ℤ) - 2 * (g : ℤ) by
          omega,
        ← zpow_natCast (irrepDim r.1 r.2 : ℝ) 2]
      exact zpow_le_zpow_right₀ hd_ge1 (by omega)
    rw [norm_mul, norm_mul, norm_mul, hζ, one_mul, norm_zpow, Complex.norm_natCast,
      Complex.norm_exp]
    have hre : (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)).re =
        -(t / 2) * irrepCasimir r.1 r.2 := by simp [Complex.mul_re, Complex.div_ofNat_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hprod (zpow_nonneg hd_pos.le _)).trans hdim)
      (Real.exp_pos _).le
  rw [integral_tsum (fun p => by
    have hc1 : Continuous (fun U : SU3 => f₁ U p.1) := by
      dsimp [f₁]
      refine (continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)).mul continuous_const
      refine Fin.lastCases ?_ ?_ j
      · simpa using continuous_su3MatChar p.1.1 p.1.2
      · intro i; simpa [Fin.snoc_castSucc] using continuous_const
    have hc2 : Continuous (fun U : SU3 => f₂ U p.2) := by
      dsimp [f₂]
      refine (continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)).mul continuous_const
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]
        exact (continuous_su3MatChar p.2.1 p.2.2).comp continuous_inv
      · intro i; simpa [Fin.snoc_castSucc] using continuous_const
    exact (hc1.mul hc2).aestronglyMeasurable)]
  · have hterm : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
        (∫ U : SU3, f₁ U p.1 * f₂ U p.2 ∂su3Haar) =
          if p.1 = p.2 then
            su3Zeta ^ (((m₁ + m₂) % 3) * irrepTriality p.1.1 p.1.2) *
              (irrepDim p.1.1 p.1.2 : ℂ) ^ (2 - 2 * ((g₁ + g₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ)) *
              (∏ j : Fin (b₁ + b₂), su3MatChar p.1.1 p.1.2 (Fin.append C₁ C₂ j)) *
              Complex.exp (-(((t₁ + t₂ : ℝ) : ℂ) / 2) * (irrepCasimir p.1.1 p.1.2 : ℂ))
          else 0 := fun p => by
      have hrew : (fun U : SU3 => f₁ U p.1 * f₂ U p.2) = fun U =>
          (su3Zeta ^ (m₁ * irrepTriality p.1.1 p.1.2) *
            su3Zeta ^ (m₂ * irrepTriality p.2.1 p.2.2) *
            (irrepDim p.1.1 p.1.2 : ℂ) ^ (2 - 2 * (g₁ : ℤ) - ((b₁ + 1 : ℕ) : ℤ)) *
            (irrepDim p.2.1 p.2.2 : ℂ) ^ (2 - 2 * (g₂ : ℤ) - ((b₂ + 1 : ℕ) : ℤ)) *
            (∏ j : Fin b₁, su3MatChar p.1.1 p.1.2 (C₁ j)) *
            (∏ j : Fin b₂, su3MatChar p.2.1 p.2.2 (C₂ j)) *
            Complex.exp (-((t₁ : ℂ) / 2) * (irrepCasimir p.1.1 p.1.2 : ℂ)) *
            Complex.exp (-((t₂ : ℂ) / 2) * (irrepCasimir p.2.1 p.2.2 : ℂ))) *
          (su3MatChar p.1.1 p.1.2 (1 * U) * su3MatChar p.2.1 p.2.2 (U⁻¹ * 1)) := by
        funext U; dsimp [f₁, f₂]
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, mul_one]; ring
      rw [hrew, integral_const_mul, su3_char_conv]
      by_cases hp : p.1 = p.2
      · rcases p with ⟨r, s⟩
        dsimp only at hp ⊢
        subst hp
        simp only [and_self, ↓reduceIte, mul_one, su3MatChar_one]
        have hd : (irrepDim r.1 r.2 : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
        have hζ : su3Zeta ^ (m₁ * irrepTriality r.1 r.2) *
            su3Zeta ^ (m₂ * irrepTriality r.1 r.2) =
            su3Zeta ^ (((m₁ + m₂) % 3) * irrepTriality r.1 r.2) := by
          rw [← pow_add, ← add_mul,
            su3Zeta_pow_mod_three ((m₁ + m₂) * irrepTriality r.1 r.2),
            su3Zeta_pow_mod_three (((m₁ + m₂) % 3) * irrepTriality r.1 r.2),
            Nat.mod_mul_mod]
        have hdim :
            (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g₁ : ℤ) - ((b₁ + 1 : ℕ) : ℤ)) *
              (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g₂ : ℤ) - ((b₂ + 1 : ℕ) : ℤ)) *
              ((1 : ℂ) / (irrepDim r.1 r.2 : ℂ) * (irrepDim r.1 r.2 : ℂ)) =
            (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * ((g₁ + g₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ)) := by
          rw [one_div, inv_mul_cancel₀ hd, mul_one, ← zpow_add₀ hd]
          congr 1; push_cast; omega
        have hexp : Complex.exp (-((t₁ : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) *
            Complex.exp (-((t₂ : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) =
            Complex.exp (-(((t₁ + t₂ : ℝ) : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have happ :
            (∏ j : Fin b₁, su3MatChar r.1 r.2 (C₁ j)) *
              (∏ j : Fin b₂, su3MatChar r.1 r.2 (C₂ j)) =
            ∏ j : Fin (b₁ + b₂), su3MatChar r.1 r.2 (Fin.append C₁ C₂ j) := by
          rw [Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]
        rw [← hζ, ← hdim, ← hexp, ← happ]; ring
      · have hne : ¬ (p.1.1 = p.2.1 ∧ p.1.2 = p.2.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [hp, hne]
    simp_rw [hterm]
    rw [su3GenusBorderZ_eq_tsum (g₁ + g₂) ((m₁ + m₂) % 3) (add_pos ht₁ ht₂) (Fin.append C₁ C₂)]
    have hdiag_sum : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        if p.1 = p.2 then
          su3Zeta ^ (((m₁ + m₂) % 3) * irrepTriality p.1.1 p.1.2) *
            (irrepDim p.1.1 p.1.2 : ℂ) ^ (2 - 2 * ((g₁ + g₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ)) *
            (∏ j : Fin (b₁ + b₂), su3MatChar p.1.1 p.1.2 (Fin.append C₁ C₂ j)) *
            Complex.exp (-(((t₁ + t₂ : ℝ) : ℂ) / 2) * (irrepCasimir p.1.1 p.1.2 : ℂ))
        else 0) := by
      refine Summable.of_norm_bounded hdom fun p => ?_
      split_ifs with hp
      · rcases p with ⟨r, s⟩
        dsimp only at hp ⊢
        subst hp
        have hd_pos : (0 : ℝ) < (irrepDim r.1 r.2 : ℝ) := by
          exact_mod_cast irrepDim_pos r.1 r.2
        have hd_ge1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by
          exact_mod_cast irrepDim_pos r.1 r.2
        have hζ : ‖su3Zeta ^ (((m₁ + m₂) % 3) * irrepTriality r.1 r.2)‖ = 1 := by
          rw [norm_pow]; unfold su3Zeta
          rw [show 2 * (Real.pi : ℂ) / 3 * Complex.I = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
        have hprod : ‖∏ j : Fin (b₁ + b₂), su3MatChar r.1 r.2 (Fin.append C₁ C₂ j)‖ ≤
            (irrepDim r.1 r.2 : ℝ) ^ (b₁ + b₂) :=
          norm_prod_su3MatChar_le r.1 r.2 (Fin.append C₁ C₂)
        have hdim :
            (irrepDim r.1 r.2 : ℝ) ^
                (2 - 2 * ((g₁ + g₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ)) *
              (irrepDim r.1 r.2 : ℝ) ^ (b₁ + b₂) ≤
            (irrepDim r.1 r.2 : ℝ) ^ 2 * (irrepDim r.1 r.2 : ℝ) ^ 2 := by
          rw [← zpow_natCast (irrepDim r.1 r.2 : ℝ) (b₁ + b₂), ← zpow_add₀ hd_pos.ne',
            show 2 - 2 * ((g₁ + g₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ) + ((b₁ + b₂ : ℕ) : ℤ) =
              (2 : ℤ) - 2 * ((g₁ + g₂ : ℕ) : ℤ) by omega, ← pow_add,
            ← zpow_natCast (irrepDim r.1 r.2 : ℝ) 4]
          exact zpow_le_zpow_right₀ hd_ge1 (by omega)
        rw [norm_mul, norm_mul, norm_mul, hζ, one_mul, norm_zpow, Complex.norm_natCast,
          Complex.norm_exp]
        have hre : (-(((t₁ + t₂ : ℝ) : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)).re =
            -((t₁ + t₂) / 2) * irrepCasimir r.1 r.2 := by
          simp [Complex.mul_re, Complex.div_ofNat_re]
        rw [hre]
        have hexp : Real.exp (-((t₁ + t₂) / 2) * irrepCasimir r.1 r.2) =
            Real.exp (-(t₁ / 2) * irrepCasimir r.1 r.2) *
              Real.exp (-(t₂ / 2) * irrepCasimir r.1 r.2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        calc _ ≤ ((irrepDim r.1 r.2 : ℝ) ^ 2 * (irrepDim r.1 r.2 : ℝ) ^ 2) *
                (Real.exp (-(t₁ / 2) * irrepCasimir r.1 r.2) *
                  Real.exp (-(t₂ / 2) * irrepCasimir r.1 r.2)) :=
              mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_left hprod (zpow_nonneg hd_pos.le _)).trans hdim)
                (by positivity)
          _ = _ := by ring
      · simp only [norm_zero]; positivity
    rw [hdiag_sum.tsum_prod' fun b =>
      summable_of_ne_finset_zero (s := {b}) fun c hc => by
        simp [Ne.symm (Finset.notMem_singleton.mp hc)]]
    exact tsum_congr fun r => by simp
  · refine ne_of_lt ?_
    have hbd : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
        ∫⁻ U : SU3, ‖f₁ U p.1 * f₂ U p.2‖ₑ ∂su3Haar ≤
          ENNReal.ofReal
            (((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
             ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 *
               Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) := fun p => by
      calc _ ≤ ∫⁻ _ : SU3, ENNReal.ofReal
              (((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
               ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 *
                 Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) ∂su3Haar :=
            lintegral_mono fun U => by
              rw [← ofReal_norm, norm_mul]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul
                (hbd_f g₁ b₁ m₁ ht₁ C₁ U p.1) (hbd_f g₂ b₂ m₂ ht₂ C₂ U⁻¹ p.2)
                (norm_nonneg _) (by positivity))
        _ = _ := by simp [lintegral_const, measure_univ]
    calc _ ≤ ∑' p : (ℕ × ℕ) × (ℕ × ℕ), ENNReal.ofReal
              (((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
               ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 *
                 Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) := tsum_le_tsum hbd
      _ = ENNReal.ofReal (∑' p : (ℕ × ℕ) × (ℕ × ℕ),
              ((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
              ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 *
                Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hdom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- Non-separating handle gluing: identifying two boundary holonomies `U, U⁻¹` increases genus
by `1` while keeping area `t` and discrete flux `m` unchanged. -/
theorem su3GenusBorderZ_handle_gluing (g : ℕ) {b : ℕ} (m : ℕ) {t : ℝ} (ht : 0 < t)
    (C : Fin b → SU3) :
    ∫ U : SU3, su3GenusBorderZ g m t (Fin.snoc (Fin.snoc C U) U⁻¹) ∂su3Haar =
      su3GenusBorderZ (g + 1) m t C := by
  simp_rw [su3GenusBorderZ_eq_tsum g m ht]
  rw [integral_tsum (fun r => by
    have hc : Continuous (fun U : SU3 =>
        su3Zeta ^ (m * irrepTriality r.1 r.2) *
          (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - ((b + 2 : ℕ) : ℤ)) *
          (∏ j : Fin (b + 2),
            su3MatChar r.1 r.2 ((Fin.snoc (Fin.snoc C U) U⁻¹ : Fin (b + 2) → SU3) j)) *
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) := by
      refine (continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)).mul continuous_const
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
        exact (continuous_su3MatChar r.1 r.2).comp continuous_inv
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · simpa [Fin.snoc_castSucc] using continuous_su3MatChar r.1 r.2
        · simpa [Fin.snoc_castSucc] using continuous_const
    exact hc.aestronglyMeasurable)]
  · rw [su3GenusBorderZ_eq_tsum (g + 1) m ht C]
    refine tsum_congr fun r => ?_
    have hrew : (fun U : SU3 =>
        su3Zeta ^ (m * irrepTriality r.1 r.2) *
          (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - ((b + 2 : ℕ) : ℤ)) *
          (∏ j : Fin (b + 2),
            su3MatChar r.1 r.2 ((Fin.snoc (Fin.snoc C U) U⁻¹ : Fin (b + 2) → SU3) j)) *
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) = fun U =>
        (su3Zeta ^ (m * irrepTriality r.1 r.2) *
          (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - ((b + 2 : ℕ) : ℤ)) *
          (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) *
        (su3MatChar r.1 r.2 (1 * U) * su3MatChar r.1 r.2 (U⁻¹ * 1)) := by
      funext U
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, mul_one]; ring
    rw [hrew, integral_const_mul, su3_char_conv]
    simp only [and_self, ↓reduceIte, mul_one, su3MatChar_one]
    have hd : (irrepDim r.1 r.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
    rw [one_div, inv_mul_cancel₀ hd, mul_one]
    have hexp_eq : 2 - 2 * (g : ℤ) - ((b + 2 : ℕ) : ℤ) = 2 - 2 * ((g + 1 : ℕ) : ℤ) - (b : ℤ) := by
      push_cast; omega
    rw [hexp_eq]
  · refine ne_of_lt ?_
    have hbd : ∀ r : ℕ × ℕ,
        ∫⁻ U : SU3,
          ‖su3Zeta ^ (m * irrepTriality r.1 r.2) *
            (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - ((b + 2 : ℕ) : ℤ)) *
            (∏ j : Fin (b + 2),
              su3MatChar r.1 r.2 ((Fin.snoc (Fin.snoc C U) U⁻¹ : Fin (b + 2) → SU3) j)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))‖ₑ ∂su3Haar ≤
          ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) := fun r => by
      calc _ ≤ ∫⁻ _ : SU3, ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) ∂su3Haar :=
            lintegral_mono fun U => by
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              have hd_pos : (0 : ℝ) < (irrepDim r.1 r.2 : ℝ) := by
                exact_mod_cast irrepDim_pos r.1 r.2
              have hd_ge1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by
                exact_mod_cast irrepDim_pos r.1 r.2
              have hζ : ‖su3Zeta ^ (m * irrepTriality r.1 r.2)‖ = 1 := by
                rw [norm_pow]; unfold su3Zeta
                rw [show 2 * (Real.pi : ℂ) / 3 * Complex.I = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I
                    by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
              have hprod : ‖∏ j : Fin (b + 2),
                  su3MatChar r.1 r.2 ((Fin.snoc (Fin.snoc C U) U⁻¹ : Fin (b + 2) → SU3) j)‖ ≤
                  (irrepDim r.1 r.2 : ℝ) ^ (b + 2) :=
                norm_prod_su3MatChar_le r.1 r.2 (Fin.snoc (Fin.snoc C U) U⁻¹)
              have hdim : (irrepDim r.1 r.2 : ℝ) ^ (2 - 2 * (g : ℤ) - ((b + 2 : ℕ) : ℤ)) *
                  (irrepDim r.1 r.2 : ℝ) ^ (b + 2) ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by
                rw [← zpow_natCast (irrepDim r.1 r.2 : ℝ) (b + 2), ← zpow_add₀ hd_pos.ne',
                  show 2 - 2 * (g : ℤ) - ((b + 2 : ℕ) : ℤ) + ((b + 2 : ℕ) : ℤ) =
                    (2 : ℤ) - 2 * (g : ℤ) by omega,
                  ← zpow_natCast (irrepDim r.1 r.2 : ℝ) 2]
                exact zpow_le_zpow_right₀ hd_ge1 (by omega)
              rw [norm_mul, norm_mul, norm_mul, hζ, one_mul, norm_zpow, Complex.norm_natCast,
                Complex.norm_exp]
              have hre : (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)).re =
                  -(t / 2) * irrepCasimir r.1 r.2 := by simp [Complex.mul_re, Complex.div_ofNat_re]
              rw [hre]
              exact mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_left hprod (zpow_nonneg hd_pos.le _)).trans hdim)
                (Real.exp_pos _).le
        _ = _ := by simp [lintegral_const, measure_univ]
    calc _ ≤ ∑' r : ℕ × ℕ, ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) := tsum_le_tsum hbd
      _ = ENNReal.ofReal (∑' r : ℕ × ℕ, (irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            (summable_dim_sq_mul_exp_neg_casimir ht)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- Discrete `ℤ₃` `θ`-projection onto zero-triality (`PSU(3)`) irreducible representations. -/
theorem su3GenusBorderZ_z3_projection (g : ℕ) {b : ℕ} {t : ℝ} (ht : 0 < t) (C : Fin b → SU3) :
    (1 / 3 : ℂ) * ∑ m ∈ Finset.range 3, su3GenusBorderZ g m t C =
      ∑' r : ℕ × ℕ,
        if irrepTriality r.1 r.2 = 0 then
          (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
            (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))
        else 0 := by
  have hs0 := summable_su3GenusBorderZ_term g 0 ht C
  have hs1 := summable_su3GenusBorderZ_term g 1 ht C
  have hs2 := summable_su3GenusBorderZ_term g 2 ht C
  simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    su3GenusBorderZ_eq_tsum g _ ht C]
  rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2, ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  have hz := su3Zeta_z3_sum (irrepTriality r.1 r.2)
  have hmod : irrepTriality r.1 r.2 % 3 = irrepTriality r.1 r.2 :=
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 3))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hz
  rw [hmod] at hz
  have hfac :
      (1 / 3 : ℂ) *
        (su3Zeta ^ (0 * irrepTriality r.1 r.2) *
            (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
            (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) +
          su3Zeta ^ (1 * irrepTriality r.1 r.2) *
            (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
            (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) +
          su3Zeta ^ (2 * irrepTriality r.1 r.2) *
            (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
            (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) =
        ((1 / 3 : ℂ) * (su3Zeta ^ (0 * irrepTriality r.1 r.2) +
          su3Zeta ^ (1 * irrepTriality r.1 r.2) +
          su3Zeta ^ (2 * irrepTriality r.1 r.2))) *
          ((irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
            (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) := by ring
  rw [hfac, hz]
  split_ifs <;> ring

end

end BotgeAnalysisLean
