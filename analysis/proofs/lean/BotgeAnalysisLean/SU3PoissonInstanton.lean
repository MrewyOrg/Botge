/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3A2Poisson
public import BotgeAnalysisLean.SU3GenusHolonomy
public import BotgeAnalysisLean.SU3HeatKernel
public import BotgeAnalysisLean.SU3ParabolicChambers

/-!
# `SU(3)` Heat-Kernel Instanton Expansion, Small-`t` Limits, and Torus Dual

Combines the 2D `A₂` Poisson summation and `D_φ` operator (`SU3A2Poisson`) with the 6-Weyl-chamber
partition (`su3ChamberEmb`) to establish the continuum `SU(3)` instanton expansion:
1. Exact `6`-chamber identities for `su3ChamberEmb` linking `a² + ab + b²`, `a + 2b`, and
   `a b (a + b)` to `irrepCasimir`, `irrepTriality`, and `irrepDim`.
2. Weyl-regularized heat-kernel Poisson formula `su3HeatKernel_weyl_poisson`.
3. Center-twisted sphere instanton expansion `su3Sphere_instanton_expansion` (and link to
   `su3GenusZ 0 m t`), with zero L'Hôpital via `dPhi3_sq_a2Theta_eq_dual`.
4. Small-`t` asymptotics on `S²`: `t⁴ K_t(1) → 16√3 π` and
   `t⁶ e^{8π²/(3t)} K_t(z_ζ) → 512√3 π⁵` (unique `s = 1` shell `{(0,0), (-1,0), (0,-1)}`).
5. Row 9 leading `s = 1` shell `su3TwistedSphereLead32` and zero-calculus tail bound `< 10⁻¹⁸`.

The genus-1 torus (`g = 1`) theta decomposition, Poisson dual, and small-`t` limit live in
`BotgeAnalysisLean.SU3TorusPoisson`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter Topology

/-! ### Part 1: Six-Weyl-Chamber Identities and `D_φ` Spectral Representations -/

private theorem su3ChamberEmb_quad (i : Fin 6) (p q : ℕ) :
    ((su3ChamberEmb (i, (p, q))).1 : ℝ) ^ 2 +
        (su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 +
        ((su3ChamberEmb (i, (p, q))).2 : ℝ) ^ 2 =
      3 * irrepCasimir p q + 3 := by
  unfold irrepCasimir
  fin_cases i <;> simp only [su3ChamberEmb] <;> push_cast <;> ring

theorem su3ChamberEmb_triality_mod (i : Fin 6) (p q : ℕ) :
    su3Zeta ^ ((su3ChamberEmb (i, (p, q))).1 + 2 * (su3ChamberEmb (i, (p, q))).2) =
      su3Zeta ^ irrepTriality p q := by
  have hz3 : su3Zeta ^ (3 : ℤ) = 1 := by exact_mod_cast su3Zeta_cube
  have hmod : ∀ a b : ℤ, a % 3 = b % 3 → su3Zeta ^ a = su3Zeta ^ b := fun a b h => by
    have hsplit : ∀ n : ℤ, su3Zeta ^ n = su3Zeta ^ (n % 3) := fun n => by
      conv_lhs => rw [← Int.mul_ediv_add_emod n 3, zpow_add₀ (by
        unfold su3Zeta; exact Complex.exp_ne_zero _), zpow_mul, hz3, one_zpow, one_mul]
    rw [hsplit a, hsplit b, h]
  have hnat : su3Zeta ^ irrepTriality p q = su3Zeta ^ ((irrepTriality p q : ℤ)) :=
    (zpow_natCast su3Zeta _).symm
  rw [hnat]
  apply hmod
  unfold irrepTriality
  fin_cases i <;> simp only [su3ChamberEmb] <;> omega

private theorem su3ChamberEmb_prod_ab (i : Fin 6) (p q : ℕ) :
    (su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 *
        ((su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2) =
      (if i.val < 3 then (2 : ℤ) else (-2 : ℤ)) * (irrepDim p q : ℤ) := by
  have h := su3ChamberEmb_prod i p q
  split_ifs at h ⊢ <;> linarith

private theorem su3ChamberEmb_altPoly (p q : ℕ) (φ₁ φ₂ : ℝ) :
    ∑ i : Fin 6,
        ((if i.val < 3 then (1 : ℂ) else (-1 : ℂ)) *
          Complex.exp (Complex.I *
            (((su3ChamberEmb (i, (p, q))).1 : ℝ) * φ₁ +
              ((su3ChamberEmb (i, (p, q))).2 : ℝ) * (φ₁ + φ₂) : ℝ))) =
      altPoly (p + q + 2) (q + 1) 0 φ₁ φ₂ := by
  simp only [Fin.sum_univ_six, su3ChamberEmb]
  have hf3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have hf4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have hf5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, hf3, hf4, hf5, Nat.reduceLT,
    ↓reduceIte, one_mul, neg_one_mul]
  unfold altPoly weylWeight
  have heq : ∀ (x y : ℂ), x = y → Complex.exp x = Complex.exp y :=
    fun _ _ h => congrArg Complex.exp h
  have h0 : Complex.exp (Complex.I * (((((p : ℤ) + 1 : ℤ) : ℝ) * φ₁ +
        (((q : ℤ) + 1 : ℤ) : ℝ) * (φ₁ + φ₂) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((((p + q + 2 : ℤ) - (0 : ℤ) : ℤ) : ℝ) * φ₁ +
        (((q + 1 : ℤ) - (0 : ℤ) : ℤ) : ℝ) * φ₂ : ℝ) : ℂ)) := heq _ _ (by push_cast; ring)
  have h1 : Complex.exp (Complex.I * ((((-(p + q + 2 : ℤ) : ℤ) : ℝ) * φ₁ +
        (((p : ℤ) + 1 : ℤ) : ℝ) * (φ₁ + φ₂) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((((0 : ℤ) - (q + 1 : ℤ) : ℤ) : ℝ) * φ₁ +
        (((p + q + 2 : ℤ) - (q + 1 : ℤ) : ℤ) : ℝ) * φ₂ : ℝ) : ℂ)) := heq _ _ (by push_cast; ring)
  have h2 : Complex.exp (Complex.I * (((((q : ℤ) + 1 : ℤ) : ℝ) * φ₁ +
        ((-(p + q + 2 : ℤ) : ℤ) : ℝ) * (φ₁ + φ₂) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((((q + 1 : ℤ) - (p + q + 2 : ℤ) : ℤ) : ℝ) * φ₁ +
        (((0 : ℤ) - (p + q + 2 : ℤ) : ℤ) : ℝ) * φ₂ : ℝ) : ℂ)) := heq _ _ (by push_cast; ring)
  have h3 : Complex.exp (Complex.I * ((((-((q : ℤ) + 1) : ℤ) : ℝ) * φ₁ +
        ((-((p : ℤ) + 1) : ℤ) : ℝ) * (φ₁ + φ₂) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((((0 : ℤ) - (p + q + 2 : ℤ) : ℤ) : ℝ) * φ₁ +
        (((q + 1 : ℤ) - (p + q + 2 : ℤ) : ℤ) : ℝ) * φ₂ : ℝ) : ℂ)) := heq _ _ (by push_cast; ring)
  have h4 : Complex.exp (Complex.I * ((((p + q + 2 : ℤ) : ℝ) * φ₁ +
        ((-((q : ℤ) + 1) : ℤ) : ℝ) * (φ₁ + φ₂) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((((p + q + 2 : ℤ) - (q + 1 : ℤ) : ℤ) : ℝ) * φ₁ +
        (((0 : ℤ) - (q + 1 : ℤ) : ℤ) : ℝ) * φ₂ : ℝ) : ℂ)) := heq _ _ (by push_cast; ring)
  have h5 : Complex.exp (Complex.I * ((((-((p : ℤ) + 1) : ℤ) : ℝ) * φ₁ +
        (((p + q + 2 : ℤ) : ℝ) * (φ₁ + φ₂) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((((q + 1 : ℤ) - (0 : ℤ) : ℤ) : ℝ) * φ₁ +
        (((p + q + 2 : ℤ) - (0 : ℤ) : ℤ) : ℝ) * φ₂ : ℝ) : ℂ)) := heq _ _ (by push_cast; ring)
  simp only [Int.cast_add, Int.cast_neg, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, Int.cast_zero, Int.cast_ofNat,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero]
    at h0 h1 h2 h3 h4 h5 ⊢
  rw [h0, h1, h2, h3, h4, h5]
  ring

theorem a2ThetaTerm_chamber_eq (t : ℝ) (i : Fin 6) (p q : ℕ) (φ₁ φ₂ : ℝ) :
    a2ThetaTerm t φ₁ φ₂ (su3ChamberEmb (i, (p, q))) =
      Complex.exp (-(t : ℂ) / 2) *
        Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ)) *
        Complex.exp (Complex.I *
          (((su3ChamberEmb (i, (p, q))).1 : ℝ) * φ₁ +
            ((su3ChamberEmb (i, (p, q))).2 : ℝ) * (φ₁ + φ₂) : ℝ)) := by
  unfold a2ThetaTerm
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hq := su3ChamberEmb_quad i p q
  have hqC : ((((su3ChamberEmb (i, (p, q))).1 ^ 2 +
      (su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 +
      (su3ChamberEmb (i, (p, q))).2 ^ 2 : ℤ) : ℝ) : ℂ) =
      3 * (irrepCasimir p q : ℂ) + 3 := by
    exact_mod_cast hq
  rw [hqC]; ring

/-! ### Part 2: Weyl Heat-Kernel Poisson Formula and Center-Twisted Sphere Expansion -/

theorem exp_center_phase (m : ℕ) (a b : ℤ) :
    Complex.exp (Complex.I *
        (((a : ℝ) * ((m : ℝ) * (2 * Real.pi / 3)) +
          (b : ℝ) * ((m : ℝ) * (2 * Real.pi / 3) + (m : ℝ) * (2 * Real.pi / 3)) : ℝ) : ℂ)) =
      (su3Zeta ^ (a + 2 * b)) ^ m := by
  unfold su3Zeta
  rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Exact Weyl-regularized `SU(3)` heat-kernel Poisson summation formula. -/
theorem su3HeatKernel_weyl_poisson {t : ℝ} (ht : 0 < t) (φ₁ φ₂ : ℝ) :
    su3WeylJ φ₁ φ₂ * su3HeatKernel t (su3Diag φ₁ φ₂) =
      (16 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / t ^ 4) *
        ∑' k : ℤ × ℤ,
          a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t) := by
  have hspec : dPhi3 (a2Theta t) φ₁ φ₂ =
      (-2 * Complex.exp (-(t : ℂ) / 2)) *
        ((su3WeylJ φ₁ φ₂ : ℂ) * su3HeatKernelC (t : ℂ) (su3Diag φ₁ φ₂)) := by
    rw [dPhi3_a2Theta ht φ₁ φ₂]
    have hsum : Summable (fun ab : ℤ × ℤ =>
        (-Complex.I * ((ab.1 * ab.2 * (ab.1 + ab.2) : ℤ) : ℂ)) * a2ThetaTerm t φ₁ φ₂ ab) := by
      refine Summable.of_norm_bounded (summable_a2Theta_poly ht 3 0 |> fun h =>
        (summable_a2Theta_poly ht 0 3).add h |> fun h' =>
          (summable_a2Theta_poly ht 2 1).add (summable_a2Theta_poly ht 1 2) |> fun h'' =>
            h'.add h'') fun ab => ?_
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast,
        norm_a2ThetaTerm]
      push_cast
      have hbd : |(ab.1 : ℝ) * ab.2 * (ab.1 + ab.2)| ≤
          |(ab.1 : ℝ)| ^ 2 * |(ab.2 : ℝ)| + |(ab.1 : ℝ)| * |(ab.2 : ℝ)| ^ 2 := by
        rw [abs_mul, abs_mul]
        calc |(ab.1 : ℝ)| * |(ab.2 : ℝ)| * |(ab.1 : ℝ) + (ab.2 : ℝ)|
            ≤ |(ab.1 : ℝ)| * |(ab.2 : ℝ)| * (|(ab.1 : ℝ)| + |(ab.2 : ℝ)|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
          _ = |(ab.1 : ℝ)| ^ 2 * |(ab.2 : ℝ)| + |(ab.1 : ℝ)| * |(ab.2 : ℝ)| ^ 2 := by ring
      have hE : 0 ≤ Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + ab.1 * ab.2 + ab.2 ^ 2)) :=
        (Real.exp_pos _).le
      calc _ ≤ (|(ab.1 : ℝ)| ^ 2 * |(ab.2 : ℝ)| + |(ab.1 : ℝ)| * |(ab.2 : ℝ)| ^ 2) * _ :=
            mul_le_mul_of_nonneg_right hbd hE
        _ ≤ _ := by
            simp only [pow_zero, one_mul, mul_one, pow_one]
            nlinarith [pow_nonneg (abs_nonneg (ab.1 : ℝ)) 3,
              pow_nonneg (abs_nonneg (ab.2 : ℝ)) 3, hE]
    rw [tsum_int_pair_eq_six_chambers hsum fun ab h => by
      rcases h with h | h | h <;> simp [h]]
    rw [su3WeylJ_ofReal_eq, su3HeatKernelC, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun ⟨p, q⟩ => ?_
    simp_rw [a2ThetaTerm_chamber_eq, su3ChamberEmb_prod_ab]
    have hpull : (∑ i : Fin 6,
          (-Complex.I * (((if i.val < 3 then (2 : ℤ) else (-2 : ℤ)) *
              (irrepDim p q : ℤ) : ℤ) : ℂ)) *
            (Complex.exp (-(t : ℂ) / 2) *
              Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ)) *
              Complex.exp (Complex.I *
                (((su3ChamberEmb (i, (p, q))).1 : ℝ) * φ₁ +
                  ((su3ChamberEmb (i, (p, q))).2 : ℝ) * (φ₁ + φ₂) : ℝ)))) =
        (-2 * Complex.exp (-(t : ℂ) / 2)) * (Complex.I * (irrepDim p q : ℂ) *
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ))) *
          ∑ i : Fin 6,
            ((if i.val < 3 then (1 : ℂ) else (-1 : ℂ)) *
              Complex.exp (Complex.I *
                (((su3ChamberEmb (i, (p, q))).1 : ℝ) * φ₁ +
                  ((su3ChamberEmb (i, (p, q))).2 : ℝ) * (φ₁ + φ₂) : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> push_cast <;> ring
    rw [hpull, su3ChamberEmb_altPoly]
    unfold su3HeatKernelTermC
    rw [su3MatChar_su3Diag]
    have hcm := su3Char_mul_altPoly p q φ₁ φ₂
    unfold irrepShift at hcm
    push_cast at hcm
    linear_combination 2 * Complex.exp (-(t : ℂ) / 2) * Complex.I *
      Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ)) * (irrepDim p q : ℂ) * hcm
  have hdual := dPhi3_a2Theta_eq_dual ht φ₁ φ₂
  rw [hspec] at hdual
  have hcancel : (su3WeylJ φ₁ φ₂ : ℂ) * su3HeatKernelC (t : ℂ) (su3Diag φ₁ φ₂) =
      ((16 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / t ^ 4 : ℝ) : ℂ) *
        ∑' k : ℤ × ℤ,
          ((a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t) : ℝ) : ℂ) :=
    by
      have hne : (-2 * Complex.exp (-(t : ℂ) / 2)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
      have hmul := congrArg ((-2 * Complex.exp (-(t : ℂ) / 2))⁻¹ * ·) hdual
      rw [inv_mul_cancel_left₀ hne] at hmul
      rw [hmul, ← mul_assoc]
      have hpref : (-2 * Complex.exp (-(t : ℂ) / 2))⁻¹ *
            ((-(32 * Real.sqrt 3 * Real.pi / t ^ 4) : ℝ) : ℂ) =
          ((16 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / t ^ 4 : ℝ) : ℂ) := by
        rw [show (-(t : ℂ) / 2) = -(((t / 2 : ℝ) : ℂ)) by push_cast; ring,
          mul_inv, Complex.exp_neg, inv_inv,
          show (-2 : ℂ)⁻¹ = ((-1 / 2 : ℝ) : ℂ) by push_cast; norm_num]
        push_cast; ring
      rw [hpref]; congr 1
      refine tsum_congr fun k => ?_
      unfold a2DualTerm; push_cast; congr 2; ring
  have hre := congrArg Complex.re hcancel
  have hs_real : Summable (fun k : ℤ × ℤ =>
      a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
        Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t)) := by
    have hbd : Summable (fun k : ℤ × ℤ =>
        ‖(a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) : ℂ) *
          a2DualTerm t φ₁ φ₂ k‖) := by
      let M : ℝ := max |φ₁| |φ₂|
      have hdom := summable_a2Dual_poly ht (by positivity : 0 ≤ M) 3 0
      have hdom' := summable_a2Dual_poly ht (by positivity : 0 ≤ M) 0 3
      have hsum := ((hdom.add hdom').mul_left 16)
      have hsum' : Summable (fun k : ℤ × ℤ =>
          16 * ((M + 2 * Real.pi * |(k.1 : ℝ)|) ^ 3 + (M + 2 * Real.pi * |(k.2 : ℝ)|) ^ 3) *
            Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
              ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / t)) :=
        hsum.congr fun k => by simp only [pow_zero, one_mul, mul_one]; ring
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum'
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        set a : ℝ := M + 2 * Real.pi * |(k.1 : ℝ)|
        set b : ℝ := M + 2 * Real.pi * |(k.2 : ℝ)|
        have ha0 : 0 ≤ a := by positivity
        have hb0 : 0 ≤ b := by positivity
        have b1 : |φ₁ + 2 * Real.pi * k.1| ≤ a :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            linarith [le_max_left |φ₁| |φ₂|])
        have b2 : |φ₂ + 2 * Real.pi * k.2| ≤ b :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            linarith [le_max_right |φ₁| |φ₂|])
        have hP : |a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2)| ≤
            16 * (a ^ 3 + b ^ 3) := by
          unfold a2RootProd; rw [abs_mul, abs_mul]
          have h1 : |(φ₁ + 2 * Real.pi * k.1) - (φ₂ + 2 * Real.pi * k.2)| ≤ a + b :=
            (abs_sub _ _).trans (by linarith)
          have h2 : |2 * (φ₁ + 2 * Real.pi * k.1) + (φ₂ + 2 * Real.pi * k.2)| ≤ 2 * (a + b) := by
            have := abs_add_le (2 * (φ₁ + 2 * Real.pi * k.1)) (φ₂ + 2 * Real.pi * k.2)
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
          have h3 : |(φ₁ + 2 * Real.pi * k.1) + 2 * (φ₂ + 2 * Real.pi * k.2)| ≤ 2 * (a + b) := by
            have := abs_add_le (φ₁ + 2 * Real.pi * k.1) (2 * (φ₂ + 2 * Real.pi * k.2))
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
          calc _ ≤ (a + b) * (2 * (a + b)) * (2 * (a + b)) :=
                mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
                  (abs_nonneg _) (by positivity)
            _ = 4 * (a + b) ^ 3 := by ring
            _ ≤ 16 * (a ^ 3 + b ^ 3) := by
                rcases le_total a b with h | h <;> nlinarith [sq_nonneg (a - b)]
        have hE := norm_a2DualTerm_le ht (φ₁ := φ₁) (φ₂ := φ₂) (M := M)
          (le_max_left _ _) (le_max_right _ _) k
        exact mul_le_mul hP hE (norm_nonneg _) (by positivity)
    exact (Complex.reCLM.summable (Summable.of_norm hbd)).congr fun k => by
      unfold a2DualTerm
      simp only [Complex.reCLM_apply, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
      congr 2; ring
  have hRHS_re : (((16 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / t ^ 4 : ℝ) : ℂ) *
      ∑' k : ℤ × ℤ,
        ((a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
          Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t) : ℝ) : ℂ)).re
      = (16 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / t ^ 4) *
        ∑' k : ℤ × ℤ,
          a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hRHS_re] at hre
  simpa [su3HeatKernel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre

/-- Exact center-twisted sphere instanton expansion (`m ∈ {0, 1, 2}`). -/
theorem su3Sphere_instanton_expansion (m : ℕ) {t : ℝ} (ht : 0 < t) :
    su3HeatKernel t (su3CenterPow m) =
      (8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7)) *
        ∑' k : ℤ × ℤ,
          a2Poly t ((m : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi * k.1)
              ((m : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi * k.2) *
            Real.exp (-a2NormSq ((m : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi * k.1)
              ((m : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi * k.2) / t) := by
  set φ : ℝ := (m : ℝ) * (2 * Real.pi / 3)
  have hspec : dPhi3 (dPhi3 (a2Theta t)) φ φ =
      (-24 * Complex.exp (-(t : ℂ) / 2)) * su3HeatKernelC (t : ℂ) (su3CenterPow m) := by
    rw [dPhi3_sq_a2Theta ht φ φ]
    have hsum : Summable (fun ab : ℤ × ℤ =>
        -(((ab.1 * ab.2 * (ab.1 + ab.2) : ℤ) : ℂ) ^ 2) * a2ThetaTerm t φ φ ab) := by
      refine Summable.of_norm_bounded ((summable_a2Theta_poly ht 6 0).add
        (summable_a2Theta_poly ht 0 6) |>.mul_left 4) fun ab => ?_
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_intCast, norm_a2ThetaTerm]
      push_cast
      have hbd : |(ab.1 : ℝ) * ab.2 * (ab.1 + ab.2)| ^ 2 ≤
          4 * (|(ab.1 : ℝ)| ^ 6 + |(ab.2 : ℝ)| ^ 6) := by
        set a := |(ab.1 : ℝ)|; set b := |(ab.2 : ℝ)|
        have ha : 0 ≤ a := abs_nonneg _; have hb : 0 ≤ b := abs_nonneg _
        have h1 : |((ab.1 : ℝ) * ab.2 * (ab.1 + ab.2))| ≤ a * b * (a + b) := by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        calc _ ≤ (a * b * (a + b)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ ≤ (max a b * max a b * (2 * max a b)) ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul (mul_le_mul (le_max_left _ _) (le_max_right _ _) hb (by positivity))
                  (by linarith [le_max_left a b, le_max_right a b]) (by positivity) (by positivity))
                2
          _ = 4 * (max a b) ^ 6 := by ring
          _ ≤ 4 * (a ^ 6 + b ^ 6) := by
              rcases max_choice a b with h | h <;> rw [h] <;>
                linarith [pow_nonneg ha 6, pow_nonneg hb 6]
      have hE : 0 ≤ Real.exp (-(t / 6) * ((ab.1 : ℝ) ^ 2 + ab.1 * ab.2 + ab.2 ^ 2)) :=
        (Real.exp_pos _).le
      calc _ ≤ (4 * (|(ab.1 : ℝ)| ^ 6 + |(ab.2 : ℝ)| ^ 6)) * _ :=
            mul_le_mul_of_nonneg_right hbd hE
        _ = _ := by simp only [pow_zero, one_mul, mul_one]; ring
    rw [tsum_int_pair_eq_six_chambers hsum fun ab h => by
      rcases h with h | h | h <;> simp [h]]
    rw [su3HeatKernelC, ← tsum_mul_left]
    refine tsum_congr fun ⟨p, q⟩ => ?_
    have hpull : (∑ i : Fin 6,
          -((((su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 *
              ((su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2) : ℤ) : ℂ) ^ 2) *
            a2ThetaTerm t φ φ (su3ChamberEmb (i, (p, q)))) =
        (-24 * Complex.exp (-(t : ℂ) / 2)) *
          ((irrepDim p q : ℂ) ^ 2 * su3Zeta ^ (m * irrepTriality p q) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ))) := by
      have hterm : ∀ i : Fin 6,
          -((((su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 *
              ((su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2) : ℤ) : ℂ) ^ 2) *
            a2ThetaTerm t φ φ (su3ChamberEmb (i, (p, q))) =
          (-4 * Complex.exp (-(t : ℂ) / 2)) *
            ((irrepDim p q : ℂ) ^ 2 * su3Zeta ^ (m * irrepTriality p q) *
              Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ))) := fun i => by
        rw [a2ThetaTerm_chamber_eq, su3ChamberEmb_prod_ab, exp_center_phase m,
          su3ChamberEmb_triality_mod, ← pow_mul, mul_comm (irrepTriality p q) m]
        split_ifs <;> push_cast <;> ring
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [hpull]
    unfold su3HeatKernelTermC
    have hcm : su3MatChar p q (su3CenterPow m) =
        su3Zeta ^ (m * irrepTriality p q) * (irrepDim p q : ℂ) := by
      simpa [mul_one, su3MatChar_one] using su3MatChar_mul_centerPow p q m 1
    rw [hcm]; ring
  have hdual := dPhi3_sq_a2Theta_eq_dual ht φ φ
  rw [hspec] at hdual
  have hne : (-24 * Complex.exp (-(t : ℂ) / 2)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hcancel : su3HeatKernelC (t : ℂ) (su3CenterPow m) =
      ((8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7) : ℝ) : ℂ) *
        ∑' k : ℤ × ℤ,
          ((a2Poly t (φ + 2 * Real.pi * k.1) (φ + 2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (φ + 2 * Real.pi * k.1) (φ + 2 * Real.pi * k.2) / t) : ℝ) : ℂ) :=
    by
      have hmul := congrArg ((-24 * Complex.exp (-(t : ℂ) / 2))⁻¹ * ·) hdual
      rw [inv_mul_cancel_left₀ hne] at hmul
      rw [hmul, ← mul_assoc]
      have hpref : (-24 * Complex.exp (-(t : ℂ) / 2))⁻¹ *
            ((-(64 * Real.sqrt 3 * Real.pi / t ^ 7) : ℝ) : ℂ) =
          ((8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7) : ℝ) : ℂ) := by
        rw [show (-(t : ℂ) / 2) = -(((t / 2 : ℝ) : ℂ)) by push_cast; ring,
          mul_inv, Complex.exp_neg, inv_inv,
          show (-24 : ℂ)⁻¹ = ((-1 / 24 : ℝ) : ℂ) by push_cast; norm_num]
        push_cast; ring
      rw [hpref]; congr 1
      refine tsum_congr fun k => ?_
      unfold a2DualTerm; push_cast; congr 2; ring
  have hre := congrArg Complex.re hcancel
  have hRHS_re : (((8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7) : ℝ) : ℂ) *
      ∑' k : ℤ × ℤ,
        ((a2Poly t (φ + 2 * Real.pi * k.1) (φ + 2 * Real.pi * k.2) *
          Real.exp (-a2NormSq (φ + 2 * Real.pi * k.1) (φ + 2 * Real.pi * k.2) / t) : ℝ) : ℂ)).re
      = (8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7)) *
        ∑' k : ℤ × ℤ,
          a2Poly t (φ + 2 * Real.pi * k.1) (φ + 2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (φ + 2 * Real.pi * k.1) (φ + 2 * Real.pi * k.2) / t) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hRHS_re] at hre
  exact hre

/-- Genus-zero sphere partition function equals the center-twisted heat kernel. -/
theorem su3GenusZ_zero_eq_heatKernel (m : ℕ) {t : ℝ} (ht : 0 < t) :
    su3GenusZ 0 m t = (su3HeatKernel t (su3CenterPow m) : ℂ) := by
  have h1 : su3GenusZ 0 m t = su3HeatKernelC (t : ℂ) (su3CenterPow m) := by
    rw [su3GenusZ_eq_tsum 0 m ht, su3HeatKernelC]
    refine tsum_congr fun ⟨p, q⟩ => ?_
    unfold su3HeatKernelTermC
    have hcm : su3MatChar p q (su3CenterPow m) =
        su3Zeta ^ (m * irrepTriality p q) * (irrepDim p q : ℂ) := by
      simpa [mul_one, su3MatChar_one] using su3MatChar_mul_centerPow p q m 1
    rw [hcm]; simp only [Nat.cast_zero, mul_zero, sub_zero, zpow_two]; ring
  rw [h1]
  exact Complex.ext rfl (by
    rw [← h1, Complex.ofReal_im]; exact su3GenusZ_im_eq_zero 0 m ht)

/-! ### Part 3: Small-`t` Asymptotics on `S²` and Row 9 Tail Bound -/

private theorem abs_a2Poly_le_of_norm {t r : ℝ} (ht : 0 < t) (y₁ y₂ : ℝ)
    (hr : r = a2NormSq y₁ y₂) (hl : 16 * t ≤ r) :
    |a2Poly t y₁ y₂| ≤ 3 * r ^ 3 := by
  have hP := a2RootProd_sq_le y₁ y₂
  rw [← hr] at hP
  have hP0 : 0 ≤ 4 * a2RootProd y₁ y₂ ^ 2 := by positivity
  have hr0 : 0 ≤ r := by linarith
  have ht_le : t ≤ r / 16 := by linarith
  have ht2 : t ^ 2 ≤ (r / 16) ^ 2 := pow_le_pow_left₀ ht.le ht_le 2
  have ht3 : t ^ 3 ≤ (r / 16) ^ 3 := pow_le_pow_left₀ ht.le ht_le 3
  have h1 : 6 * t ^ 3 ≤ r ^ 3 / 4 := by
    have hcube : (r / 16) ^ 3 = r ^ 3 / 4096 := by ring
    linarith [hcube, pow_nonneg hr0 3]
  have h2 : 18 * t ^ 2 * r ≤ r ^ 3 / 4 := by
    have := mul_le_mul_of_nonneg_right ht2 hr0
    linarith [show (r / 16) ^ 2 * r = r ^ 3 / 256 by ring, pow_nonneg hr0 3]
  have h3 : 9 * t * r ^ 2 ≤ 9 * r ^ 3 / 16 := by
    have := mul_le_mul_of_nonneg_right ht_le (sq_nonneg r)
    linarith [show r / 16 * r ^ 2 = r ^ 3 / 16 by ring]
  have hpoly_nn : 0 ≤ 6 * t ^ 3 ∧ 0 ≤ 18 * t ^ 2 * r ∧ 0 ≤ 9 * t * r ^ 2 :=
    ⟨by positivity, by positivity, by positivity⟩
  unfold a2Poly; rw [← hr]
  rw [abs_le]; constructor <;> linarith [hP, hP0, hpoly_nn.1, hpoly_nn.2.1, hpoly_nn.2.2]

private theorem cube_mul_exp_neg_div_30_le {r : ℝ} (hr : 0 ≤ r) :
    r ^ 3 * Real.exp (-r / 30) ≤ 162000 := by
  have hx : 0 ≤ r / 30 := by positivity
  have hbd : (r / 30) ^ 3 / 6 ≤ Real.exp (r / 30) := by
    have := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at this
    nlinarith [sq_nonneg (r / 30)]
  rw [show -r / 30 = -(r / 30) by ring, Real.exp_neg]
  have he : 0 < Real.exp (r / 30) := Real.exp_pos _
  rw [mul_inv_le_iff₀ he]
  nlinarith

private theorem twisted_shell_s_ge_one (k : ℤ × ℤ) :
    let s : ℤ := 3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1
    1 ≤ s ∧ (s = 1 ∨ 4 ≤ s) ∧
      (s = 1 ↔ k = (0, 0) ∨ k = (-1, 0) ∨ k = (0, -1)) := by
  intro s
  have h2 : 6 * s = (3 * k.1 + 1) ^ 2 + (3 * k.2 + 1) ^ 2 + (3 * k.1 + 3 * k.2 + 2) ^ 2 := by
    dsimp [s]; ring
  have hmod : s % 3 = 1 := by
    have hs_eq : s = 3 * (k.1 ^ 2 + k.1 * k.2 + k.2 ^ 2 + k.1 + k.2) + 1 := by dsimp [s]; ring
    rw [hs_eq]; omega
  have hs1 : 1 ≤ s := by
    have hnn : 0 ≤ 6 * s := by rw [h2]; positivity
    omega
  have hdich : s = 1 ∨ 4 ≤ s := by omega
  have hiff : s = 1 ↔ k = (0, 0) ∨ k = (-1, 0) ∨ k = (0, -1) := by
    constructor
    · intro h
      have hq : k.1 ^ 2 + k.2 ^ 2 + (k.1 + k.2 + 1) ^ 2 = 1 := by
        have h' : 3 * (k.1 ^ 2 + k.1 * k.2 + k.2 ^ 2 + k.1 + k.2) + 1 = 1 := by
          dsimp [s] at h; linarith
        linarith [show k.1 ^ 2 + k.2 ^ 2 + (k.1 + k.2 + 1) ^ 2 =
          2 * (k.1 ^ 2 + k.1 * k.2 + k.2 ^ 2 + k.1 + k.2) + 1 by ring]
      have hb1 : -1 ≤ k.1 ∧ k.1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hb2 : -1 ≤ k.2 ∧ k.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      rcases k with ⟨a, b⟩
      have : a = 0 ∨ a = 1 ∨ a = -1 := by omega
      have : b = 0 ∨ b = 1 ∨ b = -1 := by omega
      rcases this with rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl <;>
        first | (simp; done) | (exfalso; simp only at hq; norm_num at hq)
    · rintro (rfl | rfl | rfl) <;> decide
  exact ⟨hs1, hdich, hiff⟩

private theorem twisted_shell_normSq (k : ℤ × ℤ) :
    a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1) (2 * Real.pi / 3 + 2 * Real.pi * k.2) =
      (8 * Real.pi ^ 2 / 3) *
        ((3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 : ℤ) : ℝ) := by
  unfold a2NormSq; push_cast; ring

private theorem twisted_shell_s_ge_abs_sum {k : ℤ × ℤ}
    (hs : 4 ≤ 3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1) :
    (33 / 2 : ℝ) *
        ((3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 : ℤ) : ℝ) - 64 ≥
      |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
  set a : ℝ := (k.1 : ℝ); set b : ℝ := (k.2 : ℝ)
  set s : ℝ := 3 * a ^ 2 + 3 * a * b + 3 * b ^ 2 + 3 * a + 3 * b + 1
  have hs4 : 4 ≤ s := by
    have h : (4 : ℝ) ≤ ((3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 : ℤ) :
        ℝ) := by exact_mod_cast hs
    push_cast at h
    exact h
  have hs_eq : ((3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 : ℤ) : ℝ) = s :=
    by dsimp [s, a, b]; push_cast; ring
  rw [hs_eq]
  have hsq : 3 * (a ^ 2 + b ^ 2) ≤ 2 * s + 1 := by
    have h1 : 0 ≤ (a + b + 1) ^ 2 := sq_nonneg _
    have heq : 2 * s - 3 * (a ^ 2 + b ^ 2) = 3 * (a + b + 1) ^ 2 - 1 := by dsimp [s]; ring
    linarith
  by_cases hs5 : 5 ≤ s
  · have hab : |a| + |b| ≤ a ^ 2 + b ^ 2 + 1 := by
      have ha : 0 ≤ |a| ^ 2 - |a| + 1 / 4 := by nlinarith [sq_nonneg (|a| - 1 / 2)]
      have hb : 0 ≤ |b| ^ 2 - |b| + 1 / 4 := by nlinarith [sq_nonneg (|b| - 1 / 2)]
      rw [sq_abs a] at ha
      rw [sq_abs b] at hb
      linarith
    linarith
  · have hs4_eq : 3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 = 4 := by
      have hlt : ((3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 : ℤ) : ℝ) <
          (5 : ℤ) := by rw [hs_eq]; push_cast; linarith
      have hltZ : 3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 < 5 :=
        Int.cast_lt.mp hlt
      omega
    have hle_sum : (|a| + |b|) ^ 2 ≤ 6 := by
      have hcs : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
        have := sq_nonneg (|a| - |b|)
        nlinarith [sq_abs a, sq_abs b]
      have hs4_r : s = 4 := by rw [← hs_eq, hs4_eq]; norm_num
      linarith
    have hlt3 : |a| + |b| < 3 := by nlinarith [abs_nonneg a, abs_nonneg b]
    have hlt3' : ((|k.1| + |k.2| : ℤ) : ℝ) < (3 : ℤ) := by
      dsimp [a, b] at hlt3; push_cast; exact hlt3
    have hlt3Z : |k.1| + |k.2| < 3 := Int.cast_lt.mp hlt3'
    have hle2Z : |k.1| + |k.2| ≤ 2 := by omega
    have hle2 : |a| + |b| ≤ 2 := by
      have h : ((|k.1| + |k.2| : ℤ) : ℝ) ≤ (2 : ℤ) := Int.cast_le.mpr hle2Z
      dsimp [a, b]; push_cast at h ⊢; exact h
    have hs4_r : s = 4 := by rw [← hs_eq, hs4_eq]; norm_num
    linarith

private theorem summable_exp_neg_abs_pair {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ × ℤ => Real.exp (-c * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) := by
  have h1d : Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
    have hnat : Summable (fun m : ℕ => Real.exp (-c * (m : ℝ))) := by
      have : (fun m : ℕ => Real.exp (-c * (m : ℝ))) = fun m => (Real.exp (-c)) ^ m :=
        funext fun m => by rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this]
      exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨hnat.congr fun m => by simp, hnat.congr fun m => by simp [abs_neg]⟩
  exact (h1d.mul_of_nonneg h1d (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr
    fun k => by rw [← Real.exp_add]; congr 1; ring

private theorem tsum_exp_neg_abs_pair_eq {c : ℝ} (hc : 0 < c) :
    ∑' k : ℤ × ℤ, Real.exp (-c * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) =
      ((1 + Real.exp (-c)) / (1 - Real.exp (-c))) ^ 2 := by
  have h1d : ∑' n : ℤ, Real.exp (-c * |(n : ℝ)|) =
      (1 + Real.exp (-c)) / (1 - Real.exp (-c)) := by
    have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpos : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
    have hgeom : ∑' m : ℕ, (Real.exp (-c)) ^ m = (1 - Real.exp (-c))⁻¹ :=
      tsum_geometric_of_lt_one hpos hr
    have hs_n : Summable (fun m : ℕ => Real.exp (-c * (m : ℝ))) :=
      (summable_geometric_of_lt_one hpos hr).congr fun m => by
        rw [← Real.exp_nat_mul]; congr 1; ring
    have heq_pos : ∑' m : ℕ, Real.exp (-c * |(m : ℝ)|) = (1 - Real.exp (-c))⁻¹ := by
      rw [← hgeom]; exact tsum_congr fun m => by rw [← Real.exp_nat_mul]; simp [mul_comm]
    have heq_neg : ∑' m : ℕ, Real.exp (-c * |((-(m + 1 : ℕ) : ℤ) : ℝ)|) =
        Real.exp (-c) * (1 - Real.exp (-c))⁻¹ := by
      rw [← hgeom, ← tsum_mul_left]; refine tsum_congr fun m => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; rw [abs_neg,
        abs_of_nonneg (by positivity)]; ring
    have hsp := (summable_exp_neg_abs_pair hc).comp_injective
      (show Function.Injective (fun n : ℤ => (n, (0 : ℤ))) from fun _ _ h => congrArg Prod.fst h)
    have hsp' : Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) :=
      hsp.congr fun n => by simp [abs_zero]
    have hnat_s : Summable (fun m : ℕ => Real.exp (-c * |(m : ℝ)|)) :=
      hs_n.congr fun m => by simp
    have hneg_s : Summable (fun m : ℕ => Real.exp (-c * |((-(m + 1 : ℕ) : ℤ) : ℝ)|)) :=
      (hs_n.mul_left (Real.exp (-c))).congr fun m => by
        rw [← Real.exp_add]; congr 1; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; ring
    have hsum_int : ∑' n : ℤ, Real.exp (-c * |(n : ℝ)|) =
        ∑' m : ℕ, Real.exp (-c * |(m : ℝ)|) +
          ∑' m : ℕ, Real.exp (-c * |((-(m + 1 : ℕ) : ℤ) : ℝ)|) := by
      let e : ℕ ⊕ ℕ ≃ ℤ :=
        { toFun := Sum.elim Int.ofNat (fun m => -(m + 1 : ℤ))
          invFun := fun n => if 0 ≤ n then Sum.inl n.toNat else Sum.inr (-n - 1).toNat
          left_inv := fun x => by cases x with | inl n => simp | inr n => simp; omega
          right_inv := fun n => by
            by_cases h : 0 ≤ n
            · simp [h]
            · simp only [h, ↓reduceIte, Sum.elim_inr]; omega }
      rw [← e.tsum_eq]
      exact hnat_s.tsum_sum hneg_s
    rw [hsum_int, heq_pos, heq_neg]; field_simp [(show 1 - Real.exp (-c) ≠ 0 by linarith)]
  have hs1 : Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) :=
    ((summable_exp_neg_abs_pair hc).comp_injective
      (show Function.Injective (fun n : ℤ => (n, (0 : ℤ))) from fun _ _ h => congrArg Prod.fst h))
      |>.congr fun n => by simp
  have hprod : ∑' k : ℤ × ℤ, Real.exp (-c * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) =
      (∑' n : ℤ, Real.exp (-c * |(n : ℝ)|)) * (∑' n : ℤ, Real.exp (-c * |(n : ℝ)|)) := by
    have hrew : (fun k : ℤ × ℤ => Real.exp (-c * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) =
        fun k => Real.exp (-c * |(k.1 : ℝ)|) * Real.exp (-c * |(k.2 : ℝ)|) :=
      funext fun k => by rw [← Real.exp_add]; congr 1; ring
    rw [hrew, (hs1.tsum_mul_tsum hs1 (by rw [← hrew]; exact summable_exp_neg_abs_pair hc)).symm]
  rw [hprod, h1d, ← sq]

/-- Leading `s = 1` shell contribution to `1000 * su3HeatKernel (3 / 2) (su3CenterPow 1)`. -/
noncomputable def su3TwistedSphereLead32 : ℝ :=
  1000 * (8 * Real.sqrt 3 * Real.pi * Real.exp (3 / 4) / (3 / 2 : ℝ) ^ 7) *
    (81 / 4 - 108 * Real.pi ^ 2 + 96 * Real.pi ^ 4) *
    Real.exp (-16 * Real.pi ^ 2 / 9)

/-- Zero-calculus tail bound for Row 9: `|1000 * K_{3/2}(z_ζ) - su3TwistedSphereLead32| < 10⁻¹⁸`. -/
theorem su3TwistedSphere_32_tail_bound :
    |1000 * su3HeatKernel (3 / 2) (su3CenterPow 1) - su3TwistedSphereLead32| <
      (1 : ℝ) / 10 ^ 18 := by
  have ht : (0 : ℝ) < 3 / 2 := by norm_num
  rw [su3Sphere_instanton_expansion 1 ht]
  set f : ℤ × ℤ → ℝ := fun k =>
    a2Poly (3 / 2) (2 * Real.pi / 3 + 2 * Real.pi * k.1) (2 * Real.pi / 3 + 2 * Real.pi * k.2) *
      Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
        (2 * Real.pi / 3 + 2 * Real.pi * k.2) / (3 / 2))
  set C : ℝ := 1000 * (8 * Real.sqrt 3 * Real.pi * Real.exp (3 / 4) / (3 / 2 : ℝ) ^ 7)
  let hS : Finset (ℤ × ℤ) := {(0, 0), (-1, 0), (0, -1)}
  have hlead_sum : ∑ k ∈ hS, f k =
      3 * (81 / 4 - 108 * Real.pi ^ 2 + 96 * Real.pi ^ 4) *
        Real.exp (-16 * Real.pi ^ 2 / 9) := by
    simp only [hS, Finset.sum_insert (by decide : (0, 0) ∉ ({(-1, 0), (0, -1)} : Finset (ℤ × ℤ))),
      Finset.sum_insert (by decide : (-1, 0) ∉ ({(0, -1)} : Finset (ℤ × ℤ))),
      Finset.sum_singleton, f]
    unfold a2Poly a2NormSq a2RootProd
    push_cast; ring_nf
  have hs_abs : Summable (fun k : ℤ × ℤ =>
      (3 * 162000 * Real.exp (-64)) * Real.exp (-1 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) :=
    (summable_exp_neg_abs_pair (by norm_num : (0 : ℝ) < 1)).mul_left _
  have hterm_bd : ∀ k : ℤ × ℤ,
      |if k ∈ hS then (0 : ℝ) else f k| ≤
        (3 * 162000 * Real.exp (-64)) * Real.exp (-1 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := fun k => by
    split_ifs with hk
    · simp only [abs_zero]; positivity
    · have hs_info := twisted_shell_s_ge_one k
      have hne : k ≠ (0, 0) ∧ k ≠ (-1, 0) ∧ k ≠ (0, -1) := by simpa [hS] using hk
      have hs4 : 4 ≤ 3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 := by
        rcases hs_info.2.1 with h1 | h4
        · exfalso; rcases hs_info.2.2.mp h1 with h | h | h <;> tauto
        · exact h4
      set s : ℝ := ((3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 : ℤ) : ℝ)
      set r : ℝ := a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
        (2 * Real.pi / 3 + 2 * Real.pi * k.2)
      have hr_eq : r = (8 * Real.pi ^ 2 / 3) * s := twisted_shell_normSq k
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hr_ge_24 : 24 ≤ r := by
        have hs4' : (4 : ℝ) ≤ s := by dsimp [s]; exact_mod_cast hs4
        have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        nlinarith [hr_eq, hs4', hpi2]
      have hpoly := abs_a2Poly_le_of_norm ht _ _ rfl (by norm_num; linarith)
      have harg : (19 / 30) * r ≥ (33 / 2) * s := by
        have hpi2 : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
        have hs0 : (0 : ℝ) ≤ s := by dsimp [s]; exact_mod_cast (by omega : (0 : ℤ) ≤ _)
        nlinarith [hr_eq, hpi2, hs0]
      have h16 := twisted_shell_s_ge_abs_sum hs4
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |a2Poly (3 / 2) _ _| * Real.exp (-r / (3 / 2))
          ≤ (3 * r ^ 3) * (Real.exp (-r / 30) * Real.exp (-(19 / 30) * r)) := by
            rw [← Real.exp_add, show -r / 30 + -(19 / 30) * r = -r / (3 / 2) by ring]
            exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
        _ = 3 * (r ^ 3 * Real.exp (-r / 30)) * Real.exp (-(19 / 30) * r) := by ring
        _ ≤ 3 * 162000 * Real.exp (-(|(k.1 : ℝ)| + |(k.2 : ℝ)|) - 64) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (cube_mul_exp_neg_div_30_le (by linarith)) (by norm_num))
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
        _ = _ := by
            rw [mul_assoc (3 * 162000), ← Real.exp_add]; congr 2; ring
  have hs_tail : Summable (fun k : ℤ × ℤ => if k ∈ hS then (0 : ℝ) else f k) :=
    Summable.of_norm_bounded hs_abs fun k => by simpa [Real.norm_eq_abs] using hterm_bd k
  have hsplit_eq : 1000 * ((8 * Real.sqrt 3 * Real.pi * Real.exp ((3 / 2 : ℝ) / 2) /
        (3 * (3 / 2 : ℝ) ^ 7)) * ∑' k : ℤ × ℤ, f k) - su3TwistedSphereLead32 =
      (C / 3) * ∑' k : ℤ × ℤ, if k ∈ hS then (0 : ℝ) else f k := by
    have hfin_sum : ∑' k : ℤ × ℤ, (if k ∈ hS then f k else 0) = ∑ k ∈ hS, f k :=
      tsum_eq_sum fun k hk => ite_eq_right hk
    have hdecomp : ∑' k : ℤ × ℤ, f k =
        (∑ k ∈ hS, f k) + ∑' k : ℤ × ℤ, (if k ∈ hS then (0 : ℝ) else f k) := by
      rw [← hfin_sum, ← (summable_of_ne_finset_zero (s := hS) fun k hk => ite_eq_right hk).tsum_add
        hs_tail]
      exact tsum_congr fun k => by split_ifs <;> ring
    change 1000 * ((8 * Real.sqrt 3 * Real.pi * Real.exp ((3 / 2 : ℝ) / 2) /
      (3 * (3 / 2 : ℝ) ^ 7)) * ∑' k : ℤ × ℤ, f k) - su3TwistedSphereLead32 = _
    rw [hdecomp, hlead_sum]; unfold su3TwistedSphereLead32; dsimp [C]
    rw [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num]; ring
  rw [Nat.cast_one, one_mul]
  rw [hsplit_eq, abs_mul, abs_of_pos (by dsimp [C]; positivity)]
  have htail_le : |∑' k : ℤ × ℤ, if k ∈ hS then (0 : ℝ) else f k| ≤
      3 * 162000 * Real.exp (-64) * ((1 + Real.exp (-1)) / (1 - Real.exp (-1))) ^ 2 := by
    have hnorm_s : Summable (fun k : ℤ × ℤ => ‖if k ∈ hS then (0 : ℝ) else f k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [Real.norm_eq_abs] using hterm_bd k) hs_abs
    calc _ ≤ ∑' k : ℤ × ℤ, |if k ∈ hS then (0 : ℝ) else f k| :=
          norm_tsum_le_tsum_norm hnorm_s
      _ ≤ ∑' k : ℤ × ℤ, (3 * 162000 * Real.exp (-64)) * Real.exp (-1 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))
          := Summable.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hterm_bd k)
            hnorm_s hs_abs
      _ = _ := by rw [tsum_mul_left, tsum_exp_neg_abs_pair_eq one_pos]
  have he1 : Real.exp (-1) < 1 / 2.7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hfrac : ((1 + Real.exp (-1)) / (1 - Real.exp (-1))) ^ 2 ≤ 5 := by
    have h1 : (1 + Real.exp (-1)) / (1 - Real.exp (-1)) ≤ 2.2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h0 : 0 ≤ (1 + Real.exp (-1)) / (1 - Real.exp (-1)) :=
      div_nonneg (by positivity) (by linarith)
    nlinarith
  have hsqrt3 : Real.sqrt 3 < 1.74 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hC_le : C / 3 ≤ 2000 := by
    dsimp [C]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have he34 : Real.exp (3 / 4) < 2.15 := by
      have hp4 : (Real.exp (3 / 4)) ^ 4 < (2.15 : ℝ) ^ 4 := by
        calc (Real.exp (3 / 4)) ^ 4
            = Real.exp ((4 : ℕ) * (3 / 4)) := (Real.exp_nat_mul (3 / 4) 4).symm
          _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
          _ < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9])
              (Real.exp_pos 1).le (by norm_num)
          _ < (2.15 : ℝ) ^ 4 := by norm_num
      nlinarith [Real.exp_pos (3 / 4), sq_nonneg (Real.exp (3 / 4)),
        pow_nonneg (Real.exp_pos (3 / 4)).le 2, pow_nonneg (Real.exp_pos (3 / 4)).le 3]
    have hnum : 8 * Real.sqrt 3 * Real.pi * Real.exp (3 / 4) < 8 * 1.74 * 3.15 * 2.15 := by
      have h1 : 8 * Real.sqrt 3 < 8 * 1.74 := by linarith
      have h2 : 8 * Real.sqrt 3 * Real.pi < 8 * 1.74 * 3.15 :=
        mul_lt_mul h1 hpi.le Real.pi_pos (by norm_num)
      exact mul_lt_mul h2 he34.le (Real.exp_pos _) (by norm_num)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    calc 1000 * (8 * Real.sqrt 3 * Real.pi * Real.exp (3 / 4) / (3 / 2 : ℝ) ^ 7)
        ≤ 1000 * (8 * 1.74 * 3.15 * 2.15 / (3 / 2 : ℝ) ^ 7) := by
          gcongr
      _ ≤ 2000 * 3 := by norm_num
  have hexp64 : Real.exp (-64) < 1 / (6 * 10 ^ 27) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 64) (by norm_num)]
    have h2 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp : (2.718 : ℝ) ^ 64 < Real.exp 64 := by
      calc (2.718 : ℝ) ^ 64 < (Real.exp 1) ^ 64 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
        _ = Real.exp 64 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (6 : ℝ) * 10 ^ 27 < (2.718 : ℝ) ^ 64 := by norm_num
    linarith
  calc (C / 3) * |∑' k : ℤ × ℤ, if k ∈ hS then (0 : ℝ) else f k|
      ≤ (C / 3) * (3 * 162000 * Real.exp (-64) * 5) :=
        mul_le_mul_of_nonneg_left
          (htail_le.trans (mul_le_mul_of_nonneg_left hfrac (by positivity)))
          (by dsimp [C]; positivity)
    _ ≤ 2000 * (3 * 162000 * Real.exp (-64) * 5) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ < 2000 * (3 * 162000 * (1 / (6 * 10 ^ 27)) * 5) := by linarith [hexp64]
    _ < (1 : ℝ) / 10 ^ 18 := by norm_num

/-! ### Part 4: Small-`t` Asymptotics on `S²` -/

theorem a2NormSq_nonzero_ge_one {k : ℤ × ℤ} (hk : k ∉ ({(0, 0)} : Finset (ℤ × ℤ))) :
    1 ≤ a2NormSq (0 + 2 * Real.pi * k.1) (0 + 2 * Real.pi * k.2) := by
  have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    by_contra h; push Not at h; exact hk (Finset.mem_singleton.mpr (Prod.ext h.1 h.2))
  have hs := a2NormSq_ge_sum_sq (0 + 2 * Real.pi * k.1) (0 + 2 * Real.pi * k.2)
  have hge1 : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
    rcases hne with h | h
    · have h1 : (1 : ℤ) ≤ |k.1| := Int.one_le_abs h
      have hsq : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith [sq_abs k.1] : (1 : ℤ) ≤ k.1 ^ 2)
      linarith [sq_nonneg (k.2 : ℝ)]
    · have h1 : (1 : ℤ) ≤ |k.2| := Int.one_le_abs h
      have hsq : (1 : ℝ) ≤ (k.2 : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith [sq_abs k.2] : (1 : ℤ) ≤ k.2 ^ 2)
      linarith [sq_nonneg (k.1 : ℝ)]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2 : (2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) =
      (0 + 2 * Real.pi * (k.1 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (k.2 : ℝ)) ^ 2 := by ring
  nlinarith

theorem tendsto_a2Dual_tail_zero (φ₁ φ₂ : ℝ) (d : ℕ) (S : Finset (ℤ × ℤ))
    (c₀ : ℝ) (hc₀ : ∀ k : ℤ × ℤ, k ∉ S →
      c₀ ≤ a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2))
    (hc₀_pos : 0 < c₀) (P : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ y₁ y₂ : ℝ, |P y₁ y₂| ≤ C * (1 + |y₁| + |y₂|) ^ d) :
    Tendsto (fun t : ℝ => Real.exp (c₀ / (2 * t)) *
        ∑' k : ℤ × ℤ,
          if k ∈ S then (0 : ℝ) else
            P (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
              Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t))
      (𝓝[>] 0) (nhds 0) := by
  let M : ℝ := max |φ₁| |φ₂|
  have hM : 0 ≤ M := by positivity
  have hdom : Summable (fun k : ℤ × ℤ =>
      C * ((1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|)) ^ d *
        Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
          ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / 2))) :=
    (summable_a2Dual_w (t := 2) (by norm_num) hM d).mul_left C
  have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k : ℤ × ℤ,
      ‖Real.exp (c₀ / (2 * t)) * (if k ∈ S then (0 : ℝ) else
        P (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
          Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t))‖ ≤
      C * ((1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|)) ^ d *
        Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
          ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ⟨ht, ht1⟩ k
    split_ifs with hk
    · simp only [mul_zero, norm_zero]; positivity
    · have hc := hc₀ k hk
      set y₁ := φ₁ + 2 * Real.pi * k.1; set y₂ := φ₂ + 2 * Real.pi * k.2
      set r := a2NormSq y₁ y₂
      have hexp : Real.exp (c₀ / (2 * t)) * Real.exp (-r / t) ≤ Real.exp (-r / 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h1 : c₀ / (2 * t) ≤ r / (2 * t) := div_le_div_of_nonneg_right hc (by positivity)
        have h2 : r / 2 ≤ r / (2 * t) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have h1' : 2 * t ≤ 2 := by linarith
          exact mul_le_mul_of_nonneg_left h1' (a2NormSq_nonneg y₁ y₂)
        have hneg : -r / t = -(2 * (r / (2 * t))) := by ring
        linarith
      have hW : 1 + |y₁| + |y₂| ≤
          1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|) := by
        have b1 : |y₁| ≤ M + 2 * Real.pi * |(k.1 : ℝ)| := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          linarith [le_max_left |φ₁| |φ₂|])
        have b2 : |y₂| ≤ M + 2 * Real.pi * |(k.2 : ℝ)| := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          linarith [le_max_right |φ₁| |φ₂|])
        linarith
      have hns : Real.exp (-r / 2) ≤
          Real.exp (-((2 * Real.pi * (k.1 : ℝ)) ^ 2 / 2 - M ^ 2 +
            ((2 * Real.pi * (k.2 : ℝ)) ^ 2 / 2 - M ^ 2)) / 2) := by
        have hn := norm_a2DualTerm_le (t := 2) (φ₁ := φ₁) (φ₂ := φ₂) (M := M) (by norm_num)
          (le_max_left _ _) (le_max_right _ _) k
        unfold a2DualTerm at hn
        rw [← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re] at hn
        simpa only [neg_div, r, y₁, y₂] using hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc Real.exp (c₀ / (2 * t)) * (|P y₁ y₂| * Real.exp (-r / t))
          = |P y₁ y₂| * (Real.exp (c₀ / (2 * t)) * Real.exp (-r / t)) := by ring
        _ ≤ (C * (1 + (M + 2 * Real.pi * |(k.1 : ℝ)|) + (M + 2 * Real.pi * |(k.2 : ℝ)|)) ^ d) *
              Real.exp (-r / 2) := mul_le_mul ((hP y₁ y₂).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW d) hC))
              hexp (by positivity) (by positivity)
        _ ≤ _ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hns (by positivity)) hC
  have h0_lim : Tendsto (fun t : ℝ => ∑' k : ℤ × ℤ,
      Real.exp (c₀ / (2 * t)) * (if k ∈ S then (0 : ℝ) else
        P (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
          Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t)))
      (𝓝[>] 0) (nhds (∑' _k : ℤ × ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun k => ?_) hbd
    split_ifs with hk
    · simp only [mul_zero]; exact tendsto_const_nhds
    · have hc := hc₀ k hk
      have hpos : 0 < a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) - c₀ / 2 := by
        linarith
      have he : Tendsto (fun t : ℝ => Real.exp (-(a2NormSq (φ₁ + 2 * Real.pi * k.1)
          (φ₂ + 2 * Real.pi * k.2) - c₀ / 2) / t)) (𝓝[>] 0) (nhds 0) :=
        Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero)).congr fun t => by
            dsimp [Function.comp_def]; ring)
      simpa only [mul_zero] using
        (he.const_mul (P (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2))).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t _
          rw [mul_left_comm (Real.exp (c₀ / (2 * t))), ← Real.exp_add]; congr 2; ring)
  simp only [tsum_zero] at h0_lim
  exact h0_lim.congr fun t => by rw [← tsum_mul_left]

private theorem a2Poly_abs_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (y₁ y₂ : ℝ) :
    |a2Poly t y₁ y₂| ≤ 900 * (1 + |y₁| + |y₂|) ^ 6 := by
  set W : ℝ := 1 + |y₁| + |y₂|
  have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg y₁, abs_nonneg y₂]
  have ⟨h1, h2⟩ := abs_le_of_w (x := y₁) (y := y₂)
  have hr : a2NormSq y₁ y₂ ≤ 6 * W ^ 2 := by
    unfold a2NormSq
    have : y₁ ^ 2 ≤ W ^ 2 := by nlinarith [abs_nonneg y₁, sq_abs y₁]
    have : y₂ ^ 2 ≤ W ^ 2 := by nlinarith [abs_nonneg y₂, sq_abs y₂]
    have : y₁ * y₂ ≤ W ^ 2 := by nlinarith [abs_nonneg y₁, abs_nonneg y₂, le_abs_self (y₁ * y₂)]
    linarith
  have hr0 := a2NormSq_nonneg y₁ y₂
  have hP := a2RootProd_sq_le y₁ y₂
  have hW2 : 1 ≤ W ^ 2 := by nlinarith
  have hW4 : 1 ≤ W ^ 4 := by nlinarith
  have hW6 : 1 ≤ W ^ 6 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 := by nlinarith
  have h6 : 6 * t ^ 3 ≤ 6 * W ^ 6 := by linarith
  have h18 : 18 * t ^ 2 * a2NormSq y₁ y₂ ≤ 108 * W ^ 6 := by
    have hm : t ^ 2 * a2NormSq y₁ y₂ ≤ 1 * (6 * W ^ 2) := mul_le_mul ht2 hr hr0 (by norm_num)
    have hW26 : W ^ 2 ≤ W ^ 6 := by nlinarith [hW4, sq_nonneg W]
    linarith
  have h9 : 9 * t * a2NormSq y₁ y₂ ^ 2 ≤ 324 * W ^ 6 := by
    have hsq : a2NormSq y₁ y₂ ^ 2 ≤ 36 * W ^ 4 := by
      have := pow_le_pow_left₀ hr0 hr 2; linarith [show (6 * W ^ 2) ^ 2 = 36 * W ^ 4 by ring]
    have hm : t * a2NormSq y₁ y₂ ^ 2 ≤ 1 * (36 * W ^ 4) :=
      mul_le_mul ht1 hsq (sq_nonneg _) (by norm_num)
    have hW46 : W ^ 4 ≤ W ^ 6 := by nlinarith [hW2, pow_nonneg (by linarith : 0 ≤ W) 4]
    linarith
  have h4 : 4 * a2RootProd y₁ y₂ ^ 2 ≤ 432 * W ^ 6 := by
    have hcube : a2NormSq y₁ y₂ ^ 3 ≤ 216 * W ^ 6 := by
      have := pow_le_pow_left₀ hr0 hr 3; linarith [show (6 * W ^ 2) ^ 3 = 216 * W ^ 6 by ring]
    linarith [hP, hcube]
  have hnn : 0 ≤ 6 * t ^ 3 ∧ 0 ≤ 18 * t ^ 2 * a2NormSq y₁ y₂ ∧
      0 ≤ 9 * t * a2NormSq y₁ y₂ ^ 2 ∧ 0 ≤ 4 * a2RootProd y₁ y₂ ^ 2 :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  unfold a2Poly; rw [abs_le]
  constructor <;> linarith [h6, h18, h9, h4, hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2]

/-- Small-`t` asymptotic on untwisted `S²`: `t⁴ · K_t(1) → 16√3 π` as `t → 0⁺`. -/
theorem tendsto_su3Sphere_untwisted_small_t :
    Tendsto (fun t : ℝ => t ^ 4 * su3HeatKernel t 1) (𝓝[>] 0) (nhds (16 * Real.sqrt 3 * Real.pi)) :=
  by
  have h1eq : (1 : SU3) = su3CenterPow 0 := by
    apply SU3.ext; ext i j
    simp [su3CenterPow, su3CenterElem]; rfl
  have htail := tendsto_a2Dual_tail_zero 0 0 6 {(0, 0)} 1 (fun _ hk => a2NormSq_nonzero_ge_one hk)
    one_pos (fun y₁ y₂ => 900 * (1 + |y₁| + |y₂|) ^ 6) 900 (by norm_num)
    (fun y₁ y₂ => by rw [abs_of_nonneg (by positivity)])
  have ht_exp : Tendsto (fun t : ℝ => t⁻¹ ^ 3 * Real.exp (-1 / (2 * t))) (𝓝[>] 0) (nhds 0) := by
    have hc := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_inv_nhdsGT_zero)
    have hc' := hc.const_mul (8 : ℝ)
    rw [mul_zero] at hc'
    refine hc'.congr fun t => ?_; dsimp only [Function.comp_def]; ring_nf
  have htail_zero : Tendsto (fun t : ℝ =>
      t⁻¹ ^ 3 * ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else
        a2Poly t (2 * Real.pi * k.1) (2 * Real.pi * k.2) *
          Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t))
      (𝓝[>] 0) (nhds 0) := by
    have hmul := ht_exp.mul htail
    rw [mul_zero] at hmul
    refine squeeze_zero_norm' ?_ hmul
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ⟨ht, ht1⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < t⁻¹ ^ 3)]
    have hpos : 0 ≤ Real.exp (1 / (2 * t)) * ∑' k : ℤ × ℤ,
        if k ∈ ({(0, 0)} : Finset (ℤ × ℤ)) then (0 : ℝ) else
          900 * (1 + |0 + 2 * Real.pi * k.1| + |0 + 2 * Real.pi * k.2|) ^ 6 *
            Real.exp (-a2NormSq (0 + 2 * Real.pi * k.1) (0 + 2 * Real.pi * k.2) / t) :=
      mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => by split_ifs <;> positivity)
    have hfact : ∀ V : ℝ, t⁻¹ ^ 3 * Real.exp (-1 / (2 * t)) * (Real.exp (1 / (2 * t)) * V) =
        t⁻¹ ^ 3 * V := fun V => by
      rw [show t⁻¹ ^ 3 * Real.exp (-1 / (2 * t)) * (Real.exp (1 / (2 * t)) * V) =
          t⁻¹ ^ 3 * (Real.exp (-1 / (2 * t)) * Real.exp (1 / (2 * t))) * V by ring,
        ← Real.exp_add, show -1 / (2 * t) + 1 / (2 * t) = 0 by ring, Real.exp_zero, mul_one]
    rw [hfact _]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd_sum : Summable (fun k : ℤ × ℤ =>
        if k ∈ ({(0, 0)} : Finset (ℤ × ℤ)) then (0 : ℝ) else
          900 * (1 + |0 + 2 * Real.pi * k.1| + |0 + 2 * Real.pi * k.2|) ^ 6 *
            Real.exp (-a2NormSq (0 + 2 * Real.pi * k.1) (0 + 2 * Real.pi * k.2) / t)) := by
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        ((summable_a2Dual_w ht (by norm_num : (0 : ℝ) ≤ 0) 6).mul_left 900)
      split_ifs
      · positivity
      · have hn := norm_a2DualTerm_le ht (φ₁ := 0) (φ₂ := 0) (M := 0) (by simp) (by simp) k
        unfold a2DualTerm at hn
        rw [← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re] at hn
        simp only [zero_add, neg_div] at hn ⊢
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hn (by positivity)) (by norm_num)
    have hle : ∀ k : ℤ × ℤ,
        |if k = (0, 0) then (0 : ℝ) else
          a2Poly t (2 * Real.pi * k.1) (2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t)| ≤
        if k ∈ ({(0, 0)} : Finset (ℤ × ℤ)) then (0 : ℝ) else
          900 * (1 + |0 + 2 * Real.pi * k.1| + |0 + 2 * Real.pi * k.2|) ^ 6 *
            Real.exp (-a2NormSq (0 + 2 * Real.pi * k.1) (0 + 2 * Real.pi * k.2) / t) := fun k => by
      simp only [Finset.mem_singleton, zero_add]
      split_ifs
      · simp
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (a2Poly_abs_bound ht ht1.le _ _) (Real.exp_pos _).le
    have hnorm_s : Summable (fun k : ℤ × ℤ =>
        ‖if k = (0, 0) then (0 : ℝ) else
          a2Poly t (2 * Real.pi * k.1) (2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [Real.norm_eq_abs] using hle k) hbd_sum
    exact (norm_tsum_le_tsum_norm hnorm_s).trans
      (Summable.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hle k) hnorm_s hbd_sum)
  have hmain : Tendsto (fun t : ℝ =>
      (8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / 3) * (6 +
        t⁻¹ ^ 3 * ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else
          a2Poly t (2 * Real.pi * k.1) (2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t)))
      (𝓝[>] 0) (nhds (16 * Real.sqrt 3 * Real.pi)) := by
    have hpre : Tendsto (fun t : ℝ => 8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / 3)
        (𝓝[>] 0) (nhds (8 * Real.sqrt 3 * Real.pi / 3)) := by
      have hc : Continuous (fun t : ℝ => 8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / 3) := by
        fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hpre.mul ((tendsto_const_nhds (x := (6 : ℝ))).add htail_zero)
    simpa [add_zero, show (8 * Real.sqrt 3 * Real.pi / 3) * 6 = 16 * Real.sqrt 3 * Real.pi by ring]
      using hprod
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [h1eq, su3Sphere_instanton_expansion 0 ht0]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  set g : ℤ × ℤ → ℝ := fun k =>
    a2Poly t (2 * Real.pi * k.1) (2 * Real.pi * k.2) *
      Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t)
  have hg0 : g (0, 0) = 6 * t ^ 3 := by dsimp [g]; unfold a2Poly a2NormSq a2RootProd; simp
  have hgs : Summable g := by
    refine Summable.of_norm_bounded ((summable_a2Dual_w ht0 (by norm_num : (0 : ℝ) ≤ 0) 6).mul_left
      (900 * max 1 (t ^ 3))) fun k => ?_
    have hn := norm_a2DualTerm_le ht0 (φ₁ := 0) (φ₂ := 0) (M := 0) (by simp) (by simp) k
    unfold a2DualTerm at hn
    rw [← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re] at hn
    simp only [zero_add] at hn
    have hp : |a2Poly t (2 * Real.pi * k.1) (2 * Real.pi * k.2)| ≤
        900 * max 1 (t ^ 3) * (1 + |2 * Real.pi * k.1| + |2 * Real.pi * k.2|) ^ 6 := by
      set y₁ := 2 * Real.pi * (k.1 : ℝ); set y₂ := 2 * Real.pi * (k.2 : ℝ)
      set W := 1 + |y₁| + |y₂|
      have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg y₁, abs_nonneg y₂]
      have ⟨hy1, hy2⟩ := abs_le_of_w (x := y₁) (y := y₂)
      have hr : a2NormSq y₁ y₂ ≤ 6 * W ^ 2 := by
        unfold a2NormSq
        have h1 : y₁ ^ 2 ≤ W ^ 2 := by nlinarith [abs_nonneg y₁, sq_abs y₁]
        have h2 : y₂ ^ 2 ≤ W ^ 2 := by nlinarith [abs_nonneg y₂, sq_abs y₂]
        have h3 : y₁ * y₂ ≤ W ^ 2 := by
          nlinarith [abs_nonneg y₁, abs_nonneg y₂, le_abs_self (y₁ * y₂)]
        linarith
      have hr0 := a2NormSq_nonneg y₁ y₂
      have hP := a2RootProd_sq_le y₁ y₂
      have hW2 : 1 ≤ W ^ 2 := by nlinarith
      have hW4 : 1 ≤ W ^ 4 := by nlinarith
      have hW6 : 1 ≤ W ^ 6 := by nlinarith
      have hm1 : (1 : ℝ) ≤ max 1 (t ^ 3) := le_max_left _ _
      have hmt3 : t ^ 3 ≤ max 1 (t ^ 3) := le_max_right _ _
      have hM0 : 0 ≤ max 1 (t ^ 3) := by positivity
      have hmt1 : t ≤ max 1 (t ^ 3) := by
        by_cases h : t ≤ 1
        · exact h.trans hm1
        · push Not at h
          have : t * 1 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) ht0.le
          exact (by linarith : t ≤ t ^ 3).trans hmt3
      have hmt2 : t ^ 2 ≤ max 1 (t ^ 3) := by
        by_cases h : t ≤ 1
        · exact (by nlinarith : t ^ 2 ≤ 1).trans hm1
        · push Not at h
          have : t ^ 2 * 1 ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left h.le (sq_nonneg t)
          exact (by linarith : t ^ 2 ≤ t ^ 3).trans hmt3
      have hr_sq : a2NormSq y₁ y₂ ^ 2 ≤ 36 * W ^ 4 := by
        have := pow_le_pow_left₀ hr0 hr 2; linarith [show (6 * W ^ 2) ^ 2 = 36 * W ^ 4 by ring]
      have hr_cu : a2NormSq y₁ y₂ ^ 3 ≤ 216 * W ^ 6 := by
        have := pow_le_pow_left₀ hr0 hr 3; linarith [show (6 * W ^ 2) ^ 3 = 216 * W ^ 6 by ring]
      have h6 : 6 * t ^ 3 ≤ 6 * max 1 (t ^ 3) * W ^ 6 := by
        have := mul_le_mul hmt3 hW6 zero_le_one hM0; linarith
      have h18 : 18 * t ^ 2 * a2NormSq y₁ y₂ ≤ 108 * max 1 (t ^ 3) * W ^ 6 := by
        have := mul_le_mul hmt2 hr hr0 hM0
        have := mul_le_mul_of_nonneg_left hW2 (by positivity : 0 ≤ 6 * max 1 (t ^ 3))
        have hW26 : W ^ 2 ≤ W ^ 6 := by
          have := mul_le_mul_of_nonneg_left hW4 (sq_nonneg W); linarith
        linarith [mul_le_mul_of_nonneg_left hW26 (by positivity : 0 ≤ 108 * max 1 (t ^ 3))]
      have h9 : 9 * t * a2NormSq y₁ y₂ ^ 2 ≤ 324 * max 1 (t ^ 3) * W ^ 6 := by
        have := mul_le_mul hmt1 hr_sq (sq_nonneg _) hM0
        have hW46 : W ^ 4 ≤ W ^ 6 := by
          have := mul_le_mul_of_nonneg_left hW2 (pow_nonneg (by linarith : 0 ≤ W) 4); linarith
        linarith [mul_le_mul_of_nonneg_left hW46 (by positivity : 0 ≤ 324 * max 1 (t ^ 3))]
      have h4 : 4 * a2RootProd y₁ y₂ ^ 2 ≤ 432 * max 1 (t ^ 3) * W ^ 6 := by
        have := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ 432 * W ^ 6)
        linarith [hP, hr_cu]
      have hnn : 0 ≤ 6 * t ^ 3 ∧ 0 ≤ 18 * t ^ 2 * a2NormSq y₁ y₂ ∧
          0 ≤ 9 * t * a2NormSq y₁ y₂ ^ 2 ∧ 0 ≤ 4 * a2RootProd y₁ y₂ ^ 2 :=
        ⟨by positivity, by positivity, by positivity, by positivity⟩
      unfold a2Poly; rw [abs_le]
      constructor <;> linarith [h6, h18, h9, h4, hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp only [neg_div, zero_add] at hn ⊢
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hp
    exact (mul_le_mul hp hn (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hsplit : ∑' k : ℤ × ℤ, g k = g (0, 0) +
      ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else g k := by
    have h0s : Summable (fun k : ℤ × ℤ => if k = (0, 0) then g k else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by simp at hk; simp [hk]
    have hts : Summable (fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℝ) else g k) :=
      (hgs.sub h0s).congr fun k => by split_ifs <;> ring
    rw [show g (0, 0) = ∑' k : ℤ × ℤ, if k = (0, 0) then g k else 0 from
      (tsum_ite_eq (0, 0) (fun k => g k)).symm, ← h0s.tsum_add hts]
    exact tsum_congr fun k => by split_ifs <;> ring
  set T := ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else g k
  change _ = t ^ 4 * (8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7) *
    ∑' k : ℤ × ℤ, g k)
  rw [hsplit, hg0]
  field_simp [ht0.ne']

private theorem twisted_shell_sum_eq (t : ℝ) :
    let S : Finset (ℤ × ℤ) := {(0, 0), (-1, 0), (0, -1)}
    ∑ k ∈ S, a2Poly t (2 * Real.pi / 3 + 2 * Real.pi * k.1)
        (2 * Real.pi / 3 + 2 * Real.pi * k.2) *
      Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
        (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t) =
      3 * (6 * t ^ 3 - 48 * t ^ 2 * Real.pi ^ 2 + 64 * t * Real.pi ^ 4) *
        Real.exp (-8 * Real.pi ^ 2 / (3 * t)) := by
  intro S
  simp only [S, Finset.sum_insert (by decide : (0, 0) ∉ ({(-1, 0), (0, -1)} : Finset (ℤ × ℤ))),
    Finset.sum_insert (by decide : (-1, 0) ∉ ({(0, -1)} : Finset (ℤ × ℤ))),
    Finset.sum_singleton]
  unfold a2Poly a2NormSq a2RootProd; push_cast; ring_nf

private theorem twisted_tail_tendsto_zero :
    let S : Finset (ℤ × ℤ) := {(0, 0), (-1, 0), (0, -1)}
    Tendsto (fun t : ℝ =>
      (t⁻¹ * Real.exp (8 * Real.pi ^ 2 / (3 * t)) / 3) *
        ∑' k : ℤ × ℤ, if k ∈ S then (0 : ℝ) else
          a2Poly t (2 * Real.pi / 3 + 2 * Real.pi * k.1)
              (2 * Real.pi / 3 + 2 * Real.pi * k.2) *
            Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
              (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t))
      (𝓝[>] 0) (nhds 0) := by
  intro S
  have htail := tendsto_a2Dual_tail_zero (2 * Real.pi / 3) (2 * Real.pi / 3) 6 S
    (32 * Real.pi ^ 2 / 3)
    (fun k hk => by
      have hs := twisted_shell_s_ge_one k
      have hne : ¬(k = (0, 0) ∨ k = (-1, 0) ∨ k = (0, -1)) := by simpa [S] using hk
      have hs4 : 4 ≤ 3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 :=
        hs.2.1.resolve_left (fun h1 => hne (hs.2.2.mp h1))
      rw [twisted_shell_normSq k]
      have : (4 : ℝ) ≤ ((3 * k.1 ^ 2 + 3 * k.1 * k.2 + 3 * k.2 ^ 2 + 3 * k.1 + 3 * k.2 + 1 : ℤ) : ℝ)
        := by exact_mod_cast hs4
      nlinarith [Real.pi_pos])
    (by positivity) (fun y₁ y₂ => 900 * (1 + |y₁| + |y₂|) ^ 6) 900 (by norm_num)
    (fun y₁ y₂ => by rw [abs_of_nonneg (by positivity)])
  have ht_exp : Tendsto (fun t : ℝ => t⁻¹ * Real.exp (-8 * Real.pi ^ 2 / (3 * t)))
      (𝓝[>] 0) (nhds 0) := by
    have hc := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 8 * Real.pi ^ 2 / 3)
        tendsto_inv_nhdsGT_zero)
    have hc' := hc.const_mul ((8 * Real.pi ^ 2 / 3)⁻¹)
    rw [mul_zero] at hc'
    refine hc'.congr fun t => ?_; dsimp only [Function.comp_def]; field_simp [Real.pi_pos.ne']
  have hm := (ht_exp.mul htail).const_mul (1 / 3 : ℝ)
  rw [mul_zero, mul_zero] at hm
  refine squeeze_zero_norm' ?_ hm
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ⟨ht, ht1⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have hfactor : ∀ V : ℝ, (1 / 3 : ℝ) * (t⁻¹ * Real.exp (-8 * Real.pi ^ 2 / (3 * t)) *
      (Real.exp (32 * Real.pi ^ 2 / 3 / (2 * t)) * V)) =
      (t⁻¹ * Real.exp (8 * Real.pi ^ 2 / (3 * t)) / 3) * V := fun V => by
    rw [show (1 / 3 : ℝ) * (t⁻¹ * Real.exp (-8 * Real.pi ^ 2 / (3 * t)) *
          (Real.exp (32 * Real.pi ^ 2 / 3 / (2 * t)) * V)) =
        (t⁻¹ / 3) * (Real.exp (-8 * Real.pi ^ 2 / (3 * t)) *
          Real.exp (32 * Real.pi ^ 2 / 3 / (2 * t))) * V by ring,
      ← Real.exp_add, show -8 * Real.pi ^ 2 / (3 * t) + 32 * Real.pi ^ 2 / 3 / (2 * t) =
        8 * Real.pi ^ 2 / (3 * t) by ring]; ring
  rw [hfactor _]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbd_s : Summable (fun k : ℤ × ℤ =>
      if k ∈ S then (0 : ℝ) else
        900 * (1 + |2 * Real.pi / 3 + 2 * Real.pi * k.1| +
          |2 * Real.pi / 3 + 2 * Real.pi * k.2|) ^ 6 *
          Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
            (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t)) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
      ((summable_a2Dual_w ht (by positivity : 0 ≤ 2 * Real.pi / 3) 6).mul_left 900)
    split_ifs
    · positivity
    · have hn := norm_a2DualTerm_le ht (φ₁ := 2 * Real.pi / 3) (φ₂ := 2 * Real.pi / 3)
        (M := 2 * Real.pi / 3) (by rw [abs_of_pos (by positivity)])
        (by rw [abs_of_pos (by positivity)]) k
      unfold a2DualTerm at hn
      rw [← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re] at hn
      have b1 : |2 * Real.pi / 3 + 2 * Real.pi * k.1| ≤
          2 * Real.pi / 3 + 2 * Real.pi * |(k.1 : ℝ)| :=
        (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * Real.pi / 3),
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)])
      have b2 : |2 * Real.pi / 3 + 2 * Real.pi * k.2| ≤
          2 * Real.pi / 3 + 2 * Real.pi * |(k.2 : ℝ)| :=
        (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * Real.pi / 3),
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)])
      rw [mul_assoc]
      simp only [neg_div] at hn ⊢
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (by linarith) 6) hn
        (Real.exp_pos _).le (by positivity))
        (by norm_num)
  have hle : ∀ k : ℤ × ℤ, |if k ∈ S then (0 : ℝ) else
      a2Poly t (2 * Real.pi / 3 + 2 * Real.pi * k.1)
          (2 * Real.pi / 3 + 2 * Real.pi * k.2) *
        Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
          (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t)| ≤
      if k ∈ S then (0 : ℝ) else
        900 * (1 + |2 * Real.pi / 3 + 2 * Real.pi * k.1| +
          |2 * Real.pi / 3 + 2 * Real.pi * k.2|) ^ 6 *
          Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
            (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t) := fun k => by
    split_ifs
    · simp
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (a2Poly_abs_bound ht ht1.le _ _) (Real.exp_pos _).le
  have hnorm_s : Summable (fun k : ℤ × ℤ => ‖if k ∈ S then (0 : ℝ) else
      a2Poly t (2 * Real.pi / 3 + 2 * Real.pi * k.1)
          (2 * Real.pi / 3 + 2 * Real.pi * k.2) *
        Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
          (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hle k) hbd_s
  exact (norm_tsum_le_tsum_norm hnorm_s).trans
    (Summable.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hle k) hnorm_s hbd_s)

private theorem summable_twisted_poly_exp {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun k : ℤ × ℤ =>
      a2Poly t (2 * Real.pi / 3 + 2 * Real.pi * k.1)
          (2 * Real.pi / 3 + 2 * Real.pi * k.2) *
        Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
          (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t)) := by
  have hdom := (summable_a2Dual_w ht (by positivity : 0 ≤ 2 * Real.pi / 3) 6).mul_left 900
  refine Summable.of_norm_bounded hdom fun k => ?_
  set y₁ : ℝ := 2 * Real.pi / 3 + 2 * Real.pi * k.1
  set y₂ : ℝ := 2 * Real.pi / 3 + 2 * Real.pi * k.2
  have hn := norm_a2DualTerm_le ht (φ₁ := 2 * Real.pi / 3) (φ₂ := 2 * Real.pi / 3)
    (M := 2 * Real.pi / 3) (by rw [abs_of_pos (by positivity)])
    (by rw [abs_of_pos (by positivity)]) k
  unfold a2DualTerm at hn
  rw [← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re] at hn
  have b1 : |y₁| ≤ 2 * Real.pi / 3 + 2 * Real.pi * |(k.1 : ℝ)| :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * Real.pi / 3),
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)])
  have b2 : |y₂| ≤ 2 * Real.pi / 3 + 2 * Real.pi * |(k.2 : ℝ)| :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * Real.pi / 3),
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)])
  have hWle : 1 + |y₁| + |y₂| ≤
      1 + (2 * Real.pi / 3 + 2 * Real.pi * |(k.1 : ℝ)|) +
        (2 * Real.pi / 3 + 2 * Real.pi * |(k.2 : ℝ)|) := by linarith [b1, b2]
  have hp : |a2Poly t y₁ y₂| ≤ 900 * (1 + |y₁| + |y₂|) ^ 6 := a2Poly_abs_bound ht ht1 y₁ y₂
  have hp' : |a2Poly t y₁ y₂| ≤
      900 * (1 + (2 * Real.pi / 3 + 2 * Real.pi * |(k.1 : ℝ)|) +
        (2 * Real.pi / 3 + 2 * Real.pi * |(k.2 : ℝ)|)) ^ 6 :=
    hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hWle 6) (by norm_num))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hn' : Real.exp (-a2NormSq y₁ y₂ / t) ≤
      Real.exp (-((2 * Real.pi * k.1) ^ 2 / 2 - (2 * Real.pi / 3) ^ 2 +
        ((2 * Real.pi * k.2) ^ 2 / 2 - (2 * Real.pi / 3) ^ 2)) / t) := by
    simpa only [neg_div] using hn
  calc |a2Poly t y₁ y₂| * Real.exp (-a2NormSq y₁ y₂ / t)
      ≤ (900 * (1 + (2 * Real.pi / 3 + 2 * Real.pi * |(k.1 : ℝ)|) +
            (2 * Real.pi / 3 + 2 * Real.pi * |(k.2 : ℝ)|)) ^ 6) *
          Real.exp (-((2 * Real.pi * k.1) ^ 2 / 2 - (2 * Real.pi / 3) ^ 2 +
            ((2 * Real.pi * k.2) ^ 2 / 2 - (2 * Real.pi / 3) ^ 2)) / t) :=
        mul_le_mul hp' hn' (Real.exp_pos _).le (by positivity)
    _ = 900 * ((1 + (2 * Real.pi / 3 + 2 * Real.pi * |(k.1 : ℝ)|) +
            (2 * Real.pi / 3 + 2 * Real.pi * |(k.2 : ℝ)|)) ^ 6 *
          Real.exp (-((2 * Real.pi * k.1) ^ 2 / 2 - (2 * Real.pi / 3) ^ 2 +
            ((2 * Real.pi * k.2) ^ 2 / 2 - (2 * Real.pi / 3) ^ 2)) / t)) := mul_assoc _ _ _

/-- Small-`t` asymptotic on center-twisted `S²`: `t⁶ e^{8π²/(3t)} K_t(z_ζ) → 512√3 π⁵`. -/
theorem tendsto_su3Sphere_twisted_small_t :
    Tendsto (fun t : ℝ => t ^ 6 * Real.exp (8 * Real.pi ^ 2 / (3 * t)) *
        su3HeatKernel t (su3CenterPow 1))
      (𝓝[>] 0) (nhds (512 * Real.sqrt 3 * Real.pi ^ 5)) := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (-1, 0), (0, -1)}
  have hmain : Tendsto (fun t : ℝ =>
      (8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2)) *
        ((6 * t ^ 2 - 48 * t * Real.pi ^ 2 + 64 * Real.pi ^ 4) +
          (t⁻¹ * Real.exp (8 * Real.pi ^ 2 / (3 * t)) / 3) *
            ∑' k : ℤ × ℤ, if k ∈ S then (0 : ℝ) else
              a2Poly t (2 * Real.pi / 3 + 2 * Real.pi * k.1)
                  (2 * Real.pi / 3 + 2 * Real.pi * k.2) *
                Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
                  (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t)))
      (𝓝[>] 0) (nhds (512 * Real.sqrt 3 * Real.pi ^ 5)) := by
    have hpre : Tendsto (fun t : ℝ => 8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2))
        (𝓝[>] 0) (nhds (8 * Real.sqrt 3 * Real.pi)) := by
      have hc : Continuous (fun t : ℝ => 8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2)) := by
        fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hpoly : Tendsto (fun t : ℝ => 6 * t ^ 2 - 48 * t * Real.pi ^ 2 + 64 * Real.pi ^ 4)
        (𝓝[>] 0) (nhds (64 * Real.pi ^ 4)) := by
      have hc : Continuous (fun t : ℝ => 6 * t ^ 2 - 48 * t * Real.pi ^ 2 + 64 * Real.pi ^ 4) := by
        fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [add_zero, show (8 * Real.sqrt 3 * Real.pi) * (64 * Real.pi ^ 4) =
      512 * Real.sqrt 3 * Real.pi ^ 5 by ring] using hpre.mul (hpoly.add twisted_tail_tendsto_zero)
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ⟨ht, ht1⟩
  rw [su3Sphere_instanton_expansion 1 ht, Nat.cast_one, one_mul]
  let g : ℤ × ℤ → ℝ := fun k =>
    a2Poly t (2 * Real.pi / 3 + 2 * Real.pi * k.1) (2 * Real.pi / 3 + 2 * Real.pi * k.2) *
      Real.exp (-a2NormSq (2 * Real.pi / 3 + 2 * Real.pi * k.1)
        (2 * Real.pi / 3 + 2 * Real.pi * k.2) / t)
  have hS_sum : ∑ k ∈ S, g k =
      3 * (6 * t ^ 3 - 48 * t ^ 2 * Real.pi ^ 2 + 64 * t * Real.pi ^ 4) *
        Real.exp (-8 * Real.pi ^ 2 / (3 * t)) := twisted_shell_sum_eq t
  have hfin : Summable (fun k : ℤ × ℤ => if k ∈ S then g k else 0) :=
    summable_of_ne_finset_zero (s := S) fun k hk => by simp [hk]
  have hgs : Summable g := summable_twisted_poly_exp ht ht1.le
  have hts : Summable (fun k : ℤ × ℤ => if k ∈ S then (0 : ℝ) else g k) :=
    (hgs.sub hfin).congr fun k => by split_ifs <;> ring
  have hsplit : ∑' k : ℤ × ℤ, g k = (∑ k ∈ S, g k) +
      ∑' k : ℤ × ℤ, if k ∈ S then (0 : ℝ) else g k := by
    have hfin_eq : ∑' k : ℤ × ℤ, (if k ∈ S then g k else 0) = ∑ k ∈ S, g k := by
      rw [tsum_eq_sum (s := S) fun k hk => by simp [hk]]
      exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
    rw [← hfin_eq, ← hfin.tsum_add hts]
    exact tsum_congr fun k => by split_ifs <;> ring
  change _ = t ^ 6 * Real.exp (8 * Real.pi ^ 2 / (3 * t)) *
    ((8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7)) * ∑' k : ℤ × ℤ, g k)
  rw [hsplit, hS_sum]
  have hec : Real.exp (8 * Real.pi ^ 2 / (3 * t)) * Real.exp (-8 * Real.pi ^ 2 / (3 * t)) = 1 := by
    rw [← Real.exp_add, show 8 * Real.pi ^ 2 / (3 * t) + -8 * Real.pi ^ 2 / (3 * t) = 0 by ring,
      Real.exp_zero]
  have hL : ∀ T : ℝ, t ^ 6 * Real.exp (8 * Real.pi ^ 2 / (3 * t)) *
        ((8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7)) *
          (3 * (6 * t ^ 3 - 48 * t ^ 2 * Real.pi ^ 2 + 64 * t * Real.pi ^ 4) *
            Real.exp (-8 * Real.pi ^ 2 / (3 * t)) + T)) =
      8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) *
        ((6 * t ^ 2 - 48 * t * Real.pi ^ 2 + 64 * Real.pi ^ 4) *
            (Real.exp (8 * Real.pi ^ 2 / (3 * t)) * Real.exp (-8 * Real.pi ^ 2 / (3 * t))) +
          t⁻¹ * Real.exp (8 * Real.pi ^ 2 / (3 * t)) / 3 * T) := fun T => by
    field_simp [ht.ne']
  symm
  rw [hL _, hec, mul_one]

end
end BotgeAnalysisLean
