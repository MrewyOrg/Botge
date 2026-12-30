/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.ManyBody.FermionicFock
public import BotgeQuantum2Lean.SpectralAsymptotics.LiebThirring
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Unconditional 3D kinetic Lieb–Thirring inequality

Derives the unconditional 3D fermionic kinetic Lieb–Thirring inequality from the potential
Lieb–Thirring theorem (`BotgeQuantum2Lean.SpectralAsymptotics.liebThirring_3D` at `γ = 1`) via
Hermitian diagonalization and Legendre–Fenchel duality with monotone truncation:

* `slaterDensity u x`: one-body density `ρ_u(x) = ∑ j, ‖(u j).1 x‖²` of an orthonormal orbital
  family `u : Fin N → (freeLaplacian 3).domain`, with `∫ ρ_u = N`.
* `ltKineticConst3D`: explicit constant `(3 / 5) * (2 / (5 * ltConst3D 1)) ^ (2 / 3) > 0`.
* `legendre_five_thirds`: exact pointwise Legendre–Fenchel inequality
  `ρ * V - L * V^{5/2} ≤ (3 / 5) * (2 / (5 * L))^{2/3} * ρ^{5/3}`.
* `kinetic_liebThirring_3D`: for every orthonormal `u : Fin N → (freeLaplacian 3).domain`,
  `ρ_u^{5/3}` is integrable and `ltKineticConst3D * ∫ ρ_u^{5/3} ≤ ∑ j, Re ⟪u_j, (-Δ) u_j⟫`.
* `thm_fermionic_fock_lt`: Lecture 4 capstone (`thm:q3-fermionic-fock-lt`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal Matrix
open Filter MeasureTheory Set

namespace BotgeQuantum3Lean.ManyBody

open BotgeQuantum2Lean.Core BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics
  BotgeQuantum2Lean.SpectralAsymptotics

/-- One-body density `ρ_u(x) = ∑_j ‖u_j(x)‖²` associated with `N` orbitals in `H²(ℝ³)`. -/
def slaterDensity {N : ℕ} (u : Fin N → (freeLaplacian 3).domain) (x : Rn 3) : ℝ :=
  ∑ j : Fin N, ‖(u j).1 x‖ ^ 2

theorem slaterDensity_nonneg {N : ℕ} (u : Fin N → (freeLaplacian 3).domain) (x : Rn 3) :
    0 ≤ slaterDensity u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem slaterDensity_integrable {N : ℕ} (u : Fin N → (freeLaplacian 3).domain) :
    Integrable (slaterDensity u) volume :=
  integrable_finsetSum _ fun j _ => (Lp.memLp (u j).1).integrable_norm_pow (by norm_num)

theorem slaterDensity_integral_eq {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1)) :
    ∫ x : Rn 3, slaterDensity u x = (N : ℝ) := by
  unfold slaterDensity
  rw [integral_finsetSum _ fun j _ => (Lp.memLp (u j).1).integrable_norm_pow (by norm_num)]
  calc ∑ j : Fin N, ∫ x : Rn 3, ‖(u j).1 x‖ ^ 2
      = ∑ j : Fin N, ‖(u j).1‖ ^ 2 := Finset.sum_congr rfl fun j _ =>
        (L2_norm_sq_eq_integral (u j).1).symm
    _ = ∑ _ : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by rw [hu.1 j, one_pow]
    _ = (N : ℝ) := by simp

/-- Explicit positive constant in the 3D kinetic Lieb–Thirring inequality:
`K_LT = (3 / 5) * (2 / (5 * ltConst3D 1)) ^ (2 / 3)`. -/
def ltKineticConst3D : ℝ :=
  (3 / 5 : ℝ) * (2 / (5 * ltConst3D 1)) ^ ((2 : ℝ) / 3)

theorem ltConst3D_one_pos : 0 < ltConst3D 1 := by
  rw [ltConst3D_one]; positivity

theorem ltKineticConst3D_pos : 0 < ltKineticConst3D := by
  unfold ltKineticConst3D
  have := ltConst3D_one_pos
  positivity

/-- **Pointwise Legendre–Fenchel inequality** for conjugate exponents `5/3` and `5/2`:
for `ρ ≥ 0`, `V ≥ 0`, and `L > 0`,
`ρ * V - L * V^{5/2} ≤ (3 / 5) * (2 / (5 * L))^{2/3} * ρ^{5/3}`. -/
theorem legendre_five_thirds {ρ V L : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (hL : 0 < L) :
    ρ * V - L * V ^ ((5 : ℝ) / 2) ≤
      (3 / 5 : ℝ) * (2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by
  -- Young's inequality: `a * b ≤ a^p / p + b^q / q` with `p = 5/3`, `q = 5/2`.
  set a : ℝ := (2 / (5 * L)) ^ ((2 : ℝ) / 5) * ρ
  set b : ℝ := ((5 * L) / 2) ^ ((2 : ℝ) / 5) * V
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a * b = ρ * V := by
    dsimp only [a, b]
    have hcan : (2 / (5 * L)) ^ ((2 : ℝ) / 5) * ((5 * L) / 2) ^ ((2 : ℝ) / 5) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have h1 : 2 / (5 * L) * ((5 * L) / 2) = 1 := by field_simp [hL.ne']
      rw [h1, Real.one_rpow]
    calc _ = ((2 / (5 * L)) ^ ((2 : ℝ) / 5) * ((5 * L) / 2) ^ ((2 : ℝ) / 5)) * (ρ * V) := by ring
      _ = ρ * V := by rw [hcan, one_mul]
  have hy := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (3 : ℝ) / 5) (w₂ := (2 : ℝ) / 5)
    (p₁ := a ^ ((5 : ℝ) / 3)) (p₂ := b ^ ((5 : ℝ) / 2))
    (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
  have hL_eq :
      (a ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) * (b ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) = a * b := by
    rw [← Real.rpow_mul ha, ← Real.rpow_mul hb]
    norm_num
  have ha_pow : (3 / 5 : ℝ) * a ^ ((5 : ℝ) / 3) =
      (3 / 5 : ℝ) * (2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by
    dsimp only [a]
    rw [Real.mul_rpow (by positivity) hρ, ← Real.rpow_mul (by positivity)]
    norm_num; ring
  have hb_pow : (2 / 5 : ℝ) * b ^ ((5 : ℝ) / 2) = L * V ^ ((5 : ℝ) / 2) := by
    dsimp only [b]
    rw [Real.mul_rpow (by positivity) hV, ← Real.rpow_mul (by positivity)]
    norm_num; ring
  rw [hL_eq, hab, ha_pow, hb_pow] at hy
  linarith

/-- Lower bound on `ρ * V - L * V^{5/2}` when `0 ≤ V ≤ (2 / (5 * L) * ρ)^{2/3}`. -/
private lemma legendre_five_thirds_nonneg {ρ V L : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (hL : 0 < L)
    (hVle : V ≤ (2 / (5 * L) * ρ) ^ ((2 : ℝ) / 3)) :
    0 ≤ ρ * V - L * V ^ ((5 : ℝ) / 2) := by
  have h32 : V ^ ((3 : ℝ) / 2) ≤ 2 / (5 * L) * ρ := by
    calc V ^ ((3 : ℝ) / 2)
        ≤ ((2 / (5 * L) * ρ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hV hVle (by norm_num)
      _ = 2 / (5 * L) * ρ := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
  have hsplit : V ^ ((5 : ℝ) / 2) = V * V ^ ((3 : ℝ) / 2) := by
    by_cases hv : V = 0
    · rw [hv, Real.zero_rpow (by norm_num), zero_mul]
    · have hp : 0 < V := lt_of_le_of_ne hV (Ne.symm hv)
      rw [← Real.rpow_one_add' hp.le (by norm_num)]; congr 1; norm_num
  rw [hsplit]
  have h1 : L * V ^ ((3 : ℝ) / 2) ≤ (2 / 5 : ℝ) * ρ := by
    calc L * V ^ ((3 : ℝ) / 2)
        ≤ L * (2 / (5 * L) * ρ) := mul_le_mul_of_nonneg_left h32 hL.le
      _ = (2 / 5 : ℝ) * ρ := by field_simp [hL.ne']
  nlinarith

/-- Monotonicity of `v ↦ v * ρ - L * v^{5/2}` on `[0, (2 / (5 * L) * ρ)^{2/3}]`. -/
private lemma legendre_five_thirds_mono {ρ L v₁ v₂ : ℝ} (hρ : 0 ≤ ρ) (hL : 0 < L)
    (hv₁ : 0 ≤ v₁) (hle : v₁ ≤ v₂) (hv₂ : v₂ ≤ (2 / (5 * L) * ρ) ^ ((2 : ℝ) / 3)) :
    v₁ * ρ - L * v₁ ^ ((5 : ℝ) / 2) ≤ v₂ * ρ - L * v₂ ^ ((5 : ℝ) / 2) := by
  let g : ℝ → ℝ := fun v => v * ρ - L * v ^ ((5 : ℝ) / 2)
  have hmono : MonotoneOn g (Icc 0 ((2 / (5 * L) * ρ) ^ ((2 : ℝ) / 3))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact ((continuous_id.mul continuous_const).sub
        (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))).continuousOn
    · intro v hv
      have hp : 0 < v := by
        simp only [interior_Icc] at hv; exact hv.1
      have hd : DifferentiableAt ℝ g v :=
        ((differentiableAt_id.mul_const ρ).sub
          ((Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 2) (Or.inl hp.ne')).differentiableAt
            |>.const_mul L))
      exact hd.differentiableWithinAt
    · intro v hv
      have hv' : v ∈ Ioo 0 ((2 / (5 * L) * ρ) ^ ((2 : ℝ) / 3)) := by
        simpa [interior_Icc] using hv
      have hd : HasDerivAt g (ρ - (5 / 2 : ℝ) * L * v ^ ((3 : ℝ) / 2)) v := by
        have h1 : HasDerivAt (fun x : ℝ => x * ρ) ρ v := by
          simpa using (hasDerivAt_id v).mul_const ρ
        have h2 : HasDerivAt (fun x : ℝ => L * x ^ ((5 : ℝ) / 2))
            ((5 / 2 : ℝ) * L * v ^ ((3 : ℝ) / 2)) v := by
          refine ((Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 2)
            (Or.inl hv'.1.ne')).const_mul L).congr_deriv ?_
          norm_num; ring
        exact h1.sub h2
      rw [hd.deriv]
      have h32 : v ^ ((3 : ℝ) / 2) ≤ 2 / (5 * L) * ρ := by
        calc v ^ ((3 : ℝ) / 2)
            ≤ ((2 / (5 * L) * ρ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow hv'.1.le hv'.2.le (by norm_num)
          _ = 2 / (5 * L) * ρ := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
      have hbd : (5 / 2 : ℝ) * L * v ^ ((3 : ℝ) / 2) ≤ ρ := by
        calc (5 / 2 : ℝ) * L * v ^ ((3 : ℝ) / 2)
            ≤ (5 / 2 : ℝ) * L * (2 / (5 * L) * ρ) :=
              mul_le_mul_of_nonneg_left h32 (by positivity)
          _ = ρ := by field_simp [hL.ne']
      linarith
  exact hmono ⟨hv₁, hle.trans hv₂⟩ ⟨hv₁.trans hle, hv₂⟩ hle

/-- Equality in `legendre_five_thirds` at the maximizer `v* = (2 / (5 * L) * ρ)^{2/3}`. -/
private lemma legendre_five_thirds_eq_at_opt {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 < L) :
    let v := (2 / (5 * L) * ρ) ^ ((2 : ℝ) / 3)
    ρ * v - L * v ^ ((5 : ℝ) / 2) =
      (3 / 5 : ℝ) * (2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by
  intro v
  have h1 : ρ * v = (2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by
    dsimp only [v]
    rw [Real.mul_rpow (by positivity) hρ]
    by_cases hρ0 : ρ = 0
    · rw [hρ0, zero_mul, Real.zero_rpow (by norm_num), mul_zero]
    · have hp : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
      calc ρ * ((2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((2 : ℝ) / 3))
          = (2 / (5 * L)) ^ ((2 : ℝ) / 3) * (ρ * ρ ^ ((2 : ℝ) / 3)) := by ring
        _ = (2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by
            rw [← Real.rpow_one_add' hp.le (by norm_num)]; congr 2; norm_num
  have h2 : L * v ^ ((5 : ℝ) / 2) =
      (2 / 5 : ℝ) * (2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by
    dsimp only [v]
    rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (5 / 2) = 1 + 2 / 3 by norm_num,
      Real.rpow_add' (by positivity) (by norm_num), Real.rpow_one,
      Real.mul_rpow (by positivity) hρ]
    have hcoeff : L * (2 / (5 * L)) = (2 / 5 : ℝ) := by field_simp [hL.ne']
    calc L * ((2 / (5 * L) * ρ) * ((2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((2 : ℝ) / 3)))
        = (L * (2 / (5 * L))) * (2 / (5 * L)) ^ ((2 : ℝ) / 3) *
            (ρ * ρ ^ ((2 : ℝ) / 3)) := by ring
      _ = (2 / 5 : ℝ) * (2 / (5 * L)) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by
          rw [hcoeff]
          by_cases hρ0 : ρ = 0
          · rw [hρ0, zero_mul, Real.zero_rpow (by norm_num), mul_zero]
          · have hp : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
            rw [← Real.rpow_one_add' hp.le (by norm_num)]; congr 2; norm_num
  rw [h1, h2]; ring

private def dualMatrix {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (V : Rn 3 → ℝ) : Matrix (Fin N) (Fin N) ℂ := fun j k =>
  ⟪(u j).1, freeLaplacian 3 (u k)⟫_ℂ -
    ∫ x : Rn 3, (V x : ℂ) * star ((u j).1 x) * (u k).1 x

private lemma dualMatrix_isHermitian {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (V : Rn 3 → ℝ) : (dualMatrix u V).IsHermitian := by
  ext j k
  change star (dualMatrix u V k j) = dualMatrix u V j k
  dsimp only [dualMatrix]
  rw [star_sub]
  congr 1
  · rw [Complex.star_def, inner_conj_symm]
    exact (isSymmetric_of_isSelfAdjoint (freeLaplacian_isSelfAdjoint 3)).2 (u j) (u k)
  · rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    ring

private lemma dualMatrix_quad_re {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (V : Rn 3 → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    (hVpair_int : ∀ j k : Fin N,
      Integrable (fun x : Rn 3 => (V x : ℂ) * star ((u j).1 x) * (u k).1 x) volume)
    (d : Fin N → ℂ) :
    (⟪(∑ j : Fin N, d j • u j).1, freeLaplacian 3 (∑ j : Fin N, d j • u j)⟫_ℂ).re -
      ∫ x : Rn 3, V x * ‖(∑ j : Fin N, d j • u j).1 x‖ ^ 2 =
    (⟪WithLp.toLp 2 d, WithLp.toLp 2 ((dualMatrix u V).mulVec d)⟫_ℂ).re := by
  have hval : (∑ j : Fin N, d j • u j).1 = ∑ j : Fin N, d j • (u j).1 := by
    change ((freeLaplacian 3).domain.subtype (∑ j : Fin N, d j • u j)) = _
    rw [map_sum]; rfl
  have hT : ⟪(∑ j : Fin N, d j • u j).1, freeLaplacian 3 (∑ j : Fin N, d j • u j)⟫_ℂ =
      ∑ j : Fin N, ∑ k : Fin N, star (d j) * d k * ⟪(u j).1, freeLaplacian 3 (u k)⟫_ℂ := by
    have hmap : freeLaplacian 3 (∑ j : Fin N, d j • u j) =
        ∑ k : Fin N, d k • freeLaplacian 3 (u k) := by
      calc (freeLaplacian 3).toFun (∑ j : Fin N, d j • u j)
          = ∑ k : Fin N, (freeLaplacian 3).toFun (d k • u k) :=
            map_sum (freeLaplacian 3).toFun _ _
        _ = ∑ k : Fin N, d k • (freeLaplacian 3).toFun (u k) :=
            Finset.sum_congr rfl fun k _ => map_smul (freeLaplacian 3).toFun _ _
    rw [hval, hmap, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.star_def]; ring
  have hV_eq : ((∫ x : Rn 3, V x * ‖(∑ j : Fin N, d j • u j).1 x‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin N, ∑ k : Fin N,
        star (d j) * d k * ∫ x : Rn 3, (V x : ℂ) * star ((u j).1 x) * (u k).1 x := by
    have hcoe : ((∑ j : Fin N, d j • u j).1 : Rn 3 → ℂ) =ᵐ[volume]
        fun x => ∑ j : Fin N, d j * (u j).1 x := by
      rw [hval]
      induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
      | empty =>
        exact (Lp.coeFn_zero ℂ 2 (volume : Measure (Rn 3))).mono fun _ _ => by simp
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (d a • (u a).1) (∑ j ∈ s, d j • (u j).1),
          Lp.coeFn_smul (d a) (u a).1, ih] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    have hnorm_pt : (fun x : Rn 3 => ((V x * ‖(∑ j : Fin N, d j • u j).1 x‖ ^ 2 : ℝ) : ℂ))
        =ᵐ[volume] fun x : Rn 3 =>
          ∑ j : Fin N, ∑ k : Fin N,
            star (d j) * d k * ((V x : ℂ) * star ((u j).1 x) * (u k).1 x) := by
      filter_upwards [hcoe] with x hx
      rw [hx, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
        ← Complex.star_def, mul_comm (∑ j, d j * (u j).1 x), Complex.star_def, map_sum]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul]; ring
    have hsum_int : ∀ j : Fin N, Integrable (fun x : Rn 3 =>
        ∑ k : Fin N, star (d j) * d k * ((V x : ℂ) * star ((u j).1 x) * (u k).1 x)) volume :=
      fun j => integrable_finsetSum _ fun k _ => (hVpair_int j k).const_mul _
    have hint_r : Integrable (fun x : Rn 3 =>
        V x * ‖(∑ j : Fin N, d j • u j).1 x‖ ^ 2) volume := by
      refine (((Lp.memLp (∑ j : Fin N, d j • u j).1).integrable_norm_pow
        (by norm_num)).const_mul M).mono'
        (hVm.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hVnn x) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hVbd x) (sq_nonneg _)
    change Complex.ofRealCLM (∫ x : Rn 3, V x * ‖(∑ j : Fin N, d j • u j).1 x‖ ^ 2) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_r]
    calc ∫ x : Rn 3, ((V x * ‖(∑ j : Fin N, d j • u j).1 x‖ ^ 2 : ℝ) : ℂ)
        = ∫ x : Rn 3, ∑ j : Fin N, ∑ k : Fin N,
            star (d j) * d k * ((V x : ℂ) * star ((u j).1 x) * (u k).1 x) :=
          integral_congr_ae hnorm_pt
      _ = ∑ j : Fin N, ∑ k : Fin N,
            star (d j) * d k * ∫ x : Rn 3, (V x : ℂ) * star ((u j).1 x) * (u k).1 x := by
          rw [integral_finsetSum _ fun j _ => hsum_int j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun k _ => (hVpair_int j k).const_mul _]
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hdiff_c : ⟪(∑ j : Fin N, d j • u j).1, freeLaplacian 3 (∑ j : Fin N, d j • u j)⟫_ℂ -
      ((∫ x : Rn 3, V x * ‖(∑ j : Fin N, d j • u j).1 x‖ ^ 2 : ℝ) : ℂ) =
      ⟪WithLp.toLp 2 d, WithLp.toLp 2 ((dualMatrix u V).mulVec d)⟫_ℂ := by
    rw [hT, hV_eq, EuclideanSpace.inner_eq_star_dotProduct]
    dsimp only [dotProduct, Matrix.mulVec, dualMatrix]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change star (d j) * d k * _ - star (d j) * d k * _ =
      (_ - _) * d k * star (d j)
    ring
  have := congrArg Complex.re hdiff_c
  simpa [Complex.sub_re, Complex.ofReal_re] using this

private lemma dualMatrix_diag_pot_re {f : Rn 3 → ℂ} {V : Rn 3 → ℝ}
    (hint : Integrable (fun x : Rn 3 => V x * ‖f x‖ ^ 2) volume) :
    (∫ x : Rn 3, (V x : ℂ) * star (f x) * f x).re = ∫ x : Rn 3, V x * ‖f x‖ ^ 2 := by
  have heq : (fun x : Rn 3 => (V x : ℂ) * star (f x) * f x) =
      fun x => ((V x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ (f x)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [heq]
  exact (congrArg Complex.re (Complex.ofRealCLM.integral_comp_comm hint)).trans
    (Complex.ofReal_re _)

private lemma dualMatrix_trace_re {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (V : Rn 3 → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M) :
    ((dualMatrix u V).trace).re =
      (∑ j : Fin N, (⟪(u j).1, freeLaplacian 3 (u j)⟫_ℂ).re) -
        ∫ x : Rn 3, V x * slaterDensity u x := by
  have hterm_int : ∀ j : Fin N, Integrable (fun x : Rn 3 => V x * ‖(u j).1 x‖ ^ 2) volume :=
    fun j => by
      have hdom : Integrable (fun x : Rn 3 => M * ‖(u j).1 x‖ ^ 2) volume :=
        ((Lp.memLp (u j).1).integrable_norm_pow (by norm_num)).const_mul M
      have hmeas : AEStronglyMeasurable (fun x : Rn 3 => V x * ‖(u j).1 x‖ ^ 2) volume :=
        hVm.mul ((Lp.aestronglyMeasurable (u j).1).norm.pow 2)
      refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hVnn x) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hVbd x) (sq_nonneg _)
  rw [Matrix.trace, Complex.re_sum]
  have hdiag : ∀ j : Fin N,
      (Matrix.diag (dualMatrix u V) j).re =
        (⟪(u j).1, freeLaplacian 3 (u j)⟫_ℂ).re - ∫ x : Rn 3, V x * ‖(u j).1 x‖ ^ 2 := fun j => by
    simp only [Matrix.diag, dualMatrix, Complex.sub_re]
    rw [dualMatrix_diag_pot_re (hterm_int j)]
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib]
  congr 1
  unfold slaterDensity
  rw [← integral_finsetSum _ fun j _ => hterm_int j]
  congr 1; funext x; rw [Finset.mul_sum]

/-- Dual bound for bounded nonnegative integrable potentials via `LiebThirring.liebThirring_3D`
and Hermitian diagonalization. -/
theorem kinetic_dual_bound_3D {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (V : Rn 3 → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    (hVint : Integrable V volume) :
    ∫ x : Rn 3, (V x * slaterDensity u x - ltConst3D 1 * (V x) ^ ((5 : ℝ) / 2)) ≤
      ∑ j : Fin N, (⟪(u j).1, freeLaplacian 3 (u j)⟫_ℂ).re := by
  have hVp_int : Integrable (fun x : Rn 3 => (V x) ^ ((5 : ℝ) / 2)) volume := by
    refine (hVint.const_mul (M ^ ((3 : ℝ) / 2))).mono'
      ((hVm.aemeasurable.pow_const _).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hVnn x) _)]
    by_cases hv : V x = 0
    · rw [hv, Real.zero_rpow (by norm_num), mul_zero]
    · have hp : 0 < V x := lt_of_le_of_ne (hVnn x) (Ne.symm hv)
      calc (V x) ^ ((5 : ℝ) / 2)
          = (V x) ^ ((3 : ℝ) / 2) * V x := by
            rw [← Real.rpow_add_one hp.ne']; congr 1; norm_num
        _ ≤ M ^ ((3 : ℝ) / 2) * V x :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hVnn x) (hVbd x) (by norm_num)) (hVnn x)
  have hVρ_int : Integrable (fun x : Rn 3 => V x * slaterDensity u x) volume := by
    refine ((slaterDensity_integrable u).const_mul M).mono'
      (hVm.mul (slaterDensity_integrable u).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hVnn x) (slaterDensity_nonneg u x))]
    exact mul_le_mul_of_nonneg_right (hVbd x) (slaterDensity_nonneg u x)
  have hVpair_int : ∀ j k : Fin N,
      Integrable (fun x : Rn 3 => (V x : ℂ) * star ((u j).1 x) * (u k).1 x) volume := fun j k => by
    have hmul : Integrable (fun x : Rn 3 => star ((u j).1 x) * (u k).1 x) volume :=
      (Lp.memLp (u j).1).star.integrable_mul (Lp.memLp (u k).1)
    refine (hmul.norm.const_mul M).mono'
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable hVm).mul
        (Lp.aestronglyMeasurable (u j).1).star).mul (Lp.aestronglyMeasurable (u k).1))
      (Eventually.of_forall fun x => ?_)
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hVnn x)]
    exact mul_le_mul_of_nonneg_right (hVbd x) (norm_nonneg _)
  let A : Matrix (Fin N) (Fin N) ℂ := dualMatrix u V
  have hA_herm : A.IsHermitian := dualMatrix_isHermitian u V
  let b := hA_herm.eigenvectorBasis
  let ev := hA_herm.eigenvalues
  let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N => ev k < 0
  let e : Fin S.card ≃ {k : Fin N // k ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
  let w : Fin S.card → (freeLaplacian 3).domain := fun p =>
    ∑ j : Fin N, b (e p).1 j • u j
  let μ : Fin S.card → ℝ := fun p => -ev (e p).1
  have hμ_nn : ∀ p : Fin S.card, 0 ≤ μ p := fun p => by
    have hp : ev (e p).1 < 0 := (Finset.mem_filter.mp (e p).2).2
    dsimp only [μ]; linarith
  have hinner_u_b : ∀ (c₁ c₂ : Fin N → ℂ),
      ⟪(∑ j : Fin N, c₁ j • u j).1, (∑ k : Fin N, c₂ k • u k).1⟫_ℂ =
        ∑ j : Fin N, star (c₁ j) * c₂ j := by
    intro c₁ c₂
    have hval : ∀ c : Fin N → ℂ, (∑ j : Fin N, c j • u j).1 = ∑ j : Fin N, c j • (u j).1 :=
      fun c => by
        change ((freeLaplacian 3).domain.subtype (∑ j : Fin N, c j • u j)) = _
        rw [map_sum]; rfl
    rw [hval, hval, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right]
    have horth : ∀ k : Fin N, ⟪(u j).1, (u k).1⟫_ℂ = if j = k then 1 else 0 := fun k => by
      by_cases h : j = k
      · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hu.1 j]; norm_num
      · rw [ite_eq_right h, hu.2 h]
    simp [horth]
  have hw_orth : Orthonormal ℂ (fun p : Fin S.card => (w p).1) := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [hinner_u_b]
    have hb_eq : ⟪b (e p).1, b (e q).1⟫_ℂ = if (e p).1 = (e q).1 then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal (e p).1 (e q).1
    have hsum_eq : ∑ j : Fin N, star (b (e p).1 j) * b (e q).1 j = ⟪b (e p).1, b (e q).1⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      dsimp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum_eq, hb_eq]
    by_cases h : p = q
    · subst h; simp
    · have hne : (e p).1 ≠ (e q).1 := fun heq => h (e.injective (Subtype.ext heq))
      simp [h, hne]
  have hquad_A : ∀ d : Fin N → ℂ,
      (⟪(∑ j : Fin N, d j • u j).1, freeLaplacian 3 (∑ j : Fin N, d j • u j)⟫_ℂ).re -
        ∫ x : Rn 3, V x * ‖(∑ j : Fin N, d j • u j).1 x‖ ^ 2 =
      (⟪WithLp.toLp 2 d, WithLp.toLp 2 (A.mulVec d)⟫_ℂ).re :=
    dualMatrix_quad_re u V hVm hVnn hVbd hVpair_int
  have hsub : ∀ c : Fin S.card → ℂ,
      (⟪(∑ p, c p • w p).1, freeLaplacian 3 (∑ p, c p • w p)⟫_ℂ).re +
        ∑ p : Fin S.card, ‖c p‖ ^ 2 * μ p ≤
      ∫ x : Rn 3, V x * ‖(∑ p, c p • w p).1 x‖ ^ 2 := by
    intro c
    let d : Fin N → ℂ := fun j => ∑ p : Fin S.card, c p * b (e p).1 j
    have hlin : ∑ p : Fin S.card, c p • w p = ∑ j : Fin N, d j • u j := by
      dsimp only [w, d]
      simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have hd_eig : A.mulVec d =
        fun j => ∑ p : Fin S.card, (c p * (ev (e p).1 : ℂ)) * b (e p).1 j := by
      funext j
      have hmul : A.mulVec d j = ∑ p : Fin S.card, c p * A.mulVec (b (e p).1) j := by
        dsimp only [Matrix.mulVec, dotProduct, d]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmul]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hev := congrFun (hA_herm.mulVec_eigenvectorBasis (e p).1) j
      simp only [Pi.smul_apply, Complex.real_smul] at hev
      rw [hev]; ring
    have hq_val : (⟪WithLp.toLp 2 d, WithLp.toLp 2 (A.mulVec d)⟫_ℂ).re =
        -∑ p : Fin S.card, ‖c p‖ ^ 2 * μ p := by
      have hc_eq : ⟪WithLp.toLp 2 d, WithLp.toLp 2 (A.mulVec d)⟫_ℂ =
          ∑ p : Fin S.card, ((‖c p‖ ^ 2 * ev (e p).1 : ℝ) : ℂ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, hd_eig]
        dsimp only [dotProduct, d]
        have horth_b : ∀ p q : Fin S.card,
            ∑ j : Fin N, star (b (e p).1 j) * b (e q).1 j = if p = q then 1 else 0 := by
          intro p q
          have hb_eq := orthonormal_iff_ite.mp b.orthonormal (e p).1 (e q).1
          have hsum_eq : ∑ j : Fin N, star (b (e p).1 j) * b (e q).1 j =
              ⟪b (e p).1, b (e q).1⟫_ℂ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            dsimp only [dotProduct]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hsum_eq, hb_eq]
          by_cases h : p = q
          · subst h; simp
          · have hne : (e p).1 ≠ (e q).1 := fun heq => h (e.injective (Subtype.ext heq))
            simp [h, hne]
        have hexp : ∑ j : Fin N,
            (∑ q : Fin S.card, (c q * (ev (e q).1 : ℂ)) * b (e q).1 j) *
              star (∑ p : Fin S.card, c p * b (e p).1 j) =
            ∑ p : Fin S.card, ∑ q : Fin S.card,
              star (c p) * c q * (ev (e q).1 : ℂ) *
                ∑ j : Fin N, star (b (e p).1 j) * b (e q).1 j := by
          simp_rw [Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          trans (∑ q : Fin S.card, ∑ p : Fin S.card,
            starRingEnd ℂ (c p) * c q * (ev (e q).1 : ℂ) *
              ∑ j : Fin N, starRingEnd ℂ (b (e p).1 j) * b (e q).1 j)
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp only [map_mul]; ring
          · simp_rw [← Finset.mul_sum]
            exact Finset.sum_comm (s := (Finset.univ : Finset (Fin S.card)))
              (t := (Finset.univ : Finset (Fin S.card)))
              (f := fun q p : Fin S.card =>
                starRingEnd ℂ (c p) * c q * (ev (e q).1 : ℂ) *
                  ∑ j : Fin N, starRingEnd ℂ (b (e p).1 j) * b (e q).1 j)
        change ∑ j : Fin N,
            (∑ q : Fin S.card, (c q * (ev (e q).1 : ℂ)) * b (e q).1 j) *
              star (∑ p : Fin S.card, c p * b (e p).1 j) = _
        rw [hexp]
        simp_rw [horth_b, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, mul_comm (starRingEnd ℂ (c p)), Complex.mul_conj',
          Complex.ofReal_mul, Complex.ofReal_pow]
      rw [hc_eq]
      rw [show (∑ p : Fin S.card, ((‖c p‖ ^ 2 * ev (e p).1 : ℝ) : ℂ)).re =
          ∑ p : Fin S.card, ‖c p‖ ^ 2 * ev (e p).1 by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Complex.ofReal_mul, pow_two, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp only [μ]; ring
    rw [hlin]
    have := hquad_A d
    rw [hq_val] at this
    linarith
  have hlt := liebThirring_3D V hVm hM hVnn hVbd hVint (γ := 1) (by norm_num) w hw_orth μ hμ_nn hsub
  simp only [Real.rpow_one, show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num] at hlt
  have htr_ge : -∑ p : Fin S.card, μ p ≤ (A.trace).re := by
    have htr_eq : A.trace = ∑ k : Fin N, (ev k : ℂ) := hA_herm.trace_eq_sum_eigenvalues
    rw [htr_eq]
    rw [show (∑ k : Fin N, (ev k : ℂ)).re = ∑ k : Fin N, ev k by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => Complex.ofReal_re _]
    have hsplit : ∑ k : Fin N, ev k = ∑ k ∈ S, ev k + ∑ k ∈ Sᶜ, ev k :=
      (Finset.sum_add_sum_compl S ev).symm
    have hc_nn : 0 ≤ ∑ k ∈ Sᶜ, ev k := Finset.sum_nonneg fun k hk => by
      have hnot : ¬ ev k < 0 := fun hlt =>
        (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
      linarith
    have hS_eq : ∑ k ∈ S, ev k = -∑ p : Fin S.card, μ p := by
      have h1 : ∑ p : Fin S.card, -μ p = ∑ k : {k : Fin N // k ∈ S}, ev k.1 := by
        refine Fintype.sum_equiv e _ _ fun p => by dsimp only [μ]; ring
      rw [← Finset.sum_coe_sort S ev, ← h1, Finset.sum_neg_distrib]
    linarith
  have htr_lhs : (A.trace).re =
      (∑ j : Fin N, (⟪(u j).1, freeLaplacian 3 (u j)⟫_ℂ).re) -
        ∫ x : Rn 3, V x * slaterDensity u x :=
    dualMatrix_trace_re u V hVm hVnn hVbd
  rw [integral_sub hVρ_int (hVp_int.const_mul (ltConst3D 1)), integral_const_mul]
  linarith

/-- **Unconditional 3D Kinetic Lieb–Thirring Inequality**: for every finite orthonormal family
`u : Fin N → (freeLaplacian 3).domain`, `ρ_u^{5/3}` is integrable and
`ltKineticConst3D * ∫_{ℝ³} ρ_u(x)^{5/3} dx ≤ ∑ j, Re ⟪u_j, (-Δ) u_j⟫`. -/
theorem kinetic_liebThirring_3D {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1)) :
    Integrable (fun x : Rn 3 => (slaterDensity u x) ^ ((5 : ℝ) / 3)) volume ∧
    ltKineticConst3D * ∫ x : Rn 3, (slaterDensity u x) ^ ((5 : ℝ) / 3) ≤
      ∑ j : Fin N, (⟪(u j).1, freeLaplacian 3 (u j)⟫_ℂ).re := by
  set L : ℝ := ltConst3D 1
  have hL : 0 < L := ltConst3D_one_pos
  set T : ℝ := ∑ j : Fin N, (⟪(u j).1, freeLaplacian 3 (u j)⟫_ℂ).re
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ => freeLaplacian_inner_re_nonneg 3 (u j)
  let Vopt : Rn 3 → ℝ := fun x => (2 / (5 * L) * slaterDensity u x) ^ ((2 : ℝ) / 3)
  let Vseq : ℕ → Rn 3 → ℝ := fun k x =>
    (Metric.closedBall (0 : Rn 3) (k : ℝ)).indicator (fun y => min (k : ℝ) (Vopt y)) x
  let Gseq : ℕ → Rn 3 → ℝ := fun k x =>
    Vseq k x * slaterDensity u x - L * (Vseq k x) ^ ((5 : ℝ) / 2)
  have hρ_meas : AEStronglyMeasurable (slaterDensity u) volume :=
    (slaterDensity_integrable u).aestronglyMeasurable
  have hVopt_meas : AEStronglyMeasurable Vopt volume :=
    ((hρ_meas.const_mul (2 / (5 * L))).aemeasurable.pow_const _).aestronglyMeasurable
  have hV_meas : ∀ k : ℕ, AEStronglyMeasurable (Vseq k) volume := fun k =>
    (aestronglyMeasurable_const.inf hVopt_meas).indicator measurableSet_closedBall
  have hV_nn : ∀ k x, 0 ≤ Vseq k x := fun k x => by
    dsimp only [Vseq]; by_cases hx : x ∈ Metric.closedBall (0 : Rn 3) (k : ℝ)
    · rw [Set.indicator_of_mem hx]; exact le_min (Nat.cast_nonneg k) (Real.rpow_nonneg
        (mul_nonneg (by positivity) (slaterDensity_nonneg u x)) _)
    · simp [hx]
  have hV_le_k : ∀ k x, Vseq k x ≤ (k : ℝ) := fun k x => by
    dsimp only [Vseq]; by_cases hx : x ∈ Metric.closedBall (0 : Rn 3) (k : ℝ)
    · rw [Set.indicator_of_mem hx]; exact min_le_left _ _
    · rw [Set.indicator_of_notMem hx]; exact Nat.cast_nonneg k
  have hV_le_opt : ∀ k x, Vseq k x ≤ Vopt x := fun k x => by
    dsimp only [Vseq]; by_cases hx : x ∈ Metric.closedBall (0 : Rn 3) (k : ℝ)
    · rw [Set.indicator_of_mem hx]; exact min_le_right _ _
    · rw [Set.indicator_of_notMem hx]; exact Real.rpow_nonneg
        (mul_nonneg (by positivity) (slaterDensity_nonneg u x)) _
  have hV_int : ∀ k : ℕ, Integrable (Vseq k) volume := fun k => by
    have hdom : Integrable ((Metric.closedBall (0 : Rn 3) (k : ℝ)).indicator
        (fun _ => (k : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    refine hdom.mono' (hV_meas k) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hV_nn k x)]
    by_cases hx : x ∈ Metric.closedBall (0 : Rn 3) (k : ℝ)
    · rw [Set.indicator_of_mem hx]; exact hV_le_k k x
    · dsimp only [Vseq]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hG_nn : ∀ k x, 0 ≤ Gseq k x := fun k x => by
    dsimp only [Gseq]
    rw [mul_comm (Vseq k x)]
    exact legendre_five_thirds_nonneg (slaterDensity_nonneg u x) (hV_nn k x) hL (hV_le_opt k x)
  have hG_mono : Monotone fun k => fun x => ENNReal.ofReal (Gseq k x) := by
    intro k₁ k₂ hle x
    refine ENNReal.ofReal_le_ofReal ?_
    have hV_le : Vseq k₁ x ≤ Vseq k₂ x := by
      dsimp only [Vseq]
      by_cases hx1 : x ∈ Metric.closedBall (0 : Rn 3) (k₁ : ℝ)
      · have hx2 : x ∈ Metric.closedBall (0 : Rn 3) (k₂ : ℝ) :=
          Metric.closedBall_subset_closedBall (by exact_mod_cast hle) hx1
        rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
        exact min_le_min_right _ (by exact_mod_cast hle)
      · rw [Set.indicator_of_notMem hx1]
        by_cases hx2 : x ∈ Metric.closedBall (0 : Rn 3) (k₂ : ℝ)
        · rw [Set.indicator_of_mem hx2]; exact le_min (Nat.cast_nonneg k₂) (Real.rpow_nonneg
            (mul_nonneg (by positivity) (slaterDensity_nonneg u x)) _)
        · simp [hx2]
    exact legendre_five_thirds_mono (slaterDensity_nonneg u x) hL (hV_nn k₁ x) hV_le
      (hV_le_opt k₂ x)
  have hG_sup : ∀ x : Rn 3,
      (⨆ k : ℕ, ENNReal.ofReal (Gseq k x)) =
        ENNReal.ofReal (ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3)) := by
    intro x
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max ‖x‖ (Vopt x))
    have hle_all : ∀ k : ℕ,
        ENNReal.ofReal (Gseq k x) ≤
          ENNReal.ofReal (ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3)) := fun k => by
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [Gseq, ltKineticConst3D]
      rw [mul_comm (Vseq k x)]
      exact legendre_five_thirds (slaterDensity_nonneg u x) (hV_nn k x) hL
    have heq_k₀ : Gseq k₀ x = ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3) := by
      have hx : x ∈ Metric.closedBall (0 : Rn 3) (k₀ : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_left _ _).trans hk₀
      have hv : Vseq k₀ x = Vopt x := by
        dsimp only [Vseq]
        rw [Set.indicator_of_mem hx, min_eq_right ((le_max_right _ _).trans hk₀)]
      dsimp only [Gseq, ltKineticConst3D]
      rw [hv, mul_comm (Vopt x)]
      exact legendre_five_thirds_eq_at_opt (slaterDensity_nonneg u x) hL
    exact le_antisymm (iSup_le hle_all) (heq_k₀ ▸ le_iSup (fun k => ENNReal.ofReal (Gseq k x)) k₀)
  have hG_lint_le : ∀ k : ℕ,
      ∫⁻ x : Rn 3, ENNReal.ofReal (Gseq k x) ≤ ENNReal.ofReal T := by
    intro k
    have hG_int : Integrable (Gseq k) volume := by
      have h1 : Integrable (fun x : Rn 3 => Vseq k x * slaterDensity u x) volume := by
        refine ((slaterDensity_integrable u).const_mul (k : ℝ)).mono'
          ((hV_meas k).mul hρ_meas) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hV_nn k x) (slaterDensity_nonneg u x))]
        exact mul_le_mul_of_nonneg_right (hV_le_k k x) (slaterDensity_nonneg u x)
      have h2 : Integrable (fun x : Rn 3 => (Vseq k x) ^ ((5 : ℝ) / 2)) volume := by
        refine ((hV_int k).const_mul ((k : ℝ) ^ ((3 : ℝ) / 2))).mono'
          (((hV_meas k).aemeasurable.pow_const _).aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hV_nn k x) _)]
        by_cases hv : Vseq k x = 0
        · rw [hv, Real.zero_rpow (by norm_num), mul_zero]
        · have hp : 0 < Vseq k x := lt_of_le_of_ne (hV_nn k x) (Ne.symm hv)
          calc (Vseq k x) ^ ((5 : ℝ) / 2)
              = (Vseq k x) ^ ((3 : ℝ) / 2) * Vseq k x := by
                rw [← Real.rpow_add_one hp.ne']; congr 1; norm_num
            _ ≤ (k : ℝ) ^ ((3 : ℝ) / 2) * Vseq k x :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (hV_nn k x) (hV_le_k k x) (by norm_num)) (hV_nn k x)
      exact h1.sub (h2.const_mul L)
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall (hG_nn k))]
    exact ENNReal.ofReal_le_ofReal
      (kinetic_dual_bound_3D u hu (Vseq k) (hV_meas k) (Nat.cast_nonneg k) (hV_nn k) (hV_le_k k)
        (hV_int k))
  have hG_aem : ∀ k : ℕ, AEMeasurable (fun x : Rn 3 => ENNReal.ofReal (Gseq k x)) volume :=
    fun k => ENNReal.measurable_ofReal.comp_aemeasurable
      (((hV_meas k).mul hρ_meas).sub
        (((hV_meas k).aemeasurable.pow_const _).aestronglyMeasurable.const_mul L)).aemeasurable
  have hlint_bd : ∫⁻ x : Rn 3,
      ENNReal.ofReal (ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3)) ≤
      ENNReal.ofReal T := by
    calc ∫⁻ x : Rn 3, ENNReal.ofReal (ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3))
        = ∫⁻ x : Rn 3, ⨆ k : ℕ, ENNReal.ofReal (Gseq k x) :=
          lintegral_congr fun x => (hG_sup x).symm
      _ = ⨆ k : ℕ, ∫⁻ x : Rn 3, ENNReal.ofReal (Gseq k x) :=
          lintegral_iSup' hG_aem (Eventually.of_forall fun x k₁ k₂ hle => hG_mono hle x)
      _ ≤ ENNReal.ofReal T := iSup_le hG_lint_le
  have hmeas_53 : AEStronglyMeasurable (fun x : Rn 3 => (slaterDensity u x) ^ ((5 : ℝ) / 3))
      volume := (hρ_meas.aemeasurable.pow_const _).aestronglyMeasurable
  have hint_53 : Integrable (fun x : Rn 3 => (slaterDensity u x) ^ ((5 : ℝ) / 3)) volume := by
    have hlt_top : ∫⁻ x : Rn 3,
        ‖ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3)‖ₑ < ⊤ := by
      have heq : (fun x : Rn 3 =>
          ‖ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3)‖ₑ) =
          fun x => ENNReal.ofReal (ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3)) := by
        funext x
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg ltKineticConst3D_pos.le
          (Real.rpow_nonneg (slaterDensity_nonneg u x) _))]
      rw [heq]
      exact lt_of_le_of_lt hlint_bd ENNReal.ofReal_lt_top
    have hint_mul : Integrable
        (fun x : Rn 3 => ltKineticConst3D * (slaterDensity u x) ^ ((5 : ℝ) / 3)) volume :=
      ⟨hmeas_53.const_mul _, hlt_top⟩
    have h := hint_mul.const_mul ltKineticConst3D⁻¹
    refine h.congr (Eventually.of_forall fun x => ?_)
    field_simp [ltKineticConst3D_pos.ne']
  refine ⟨hint_53, ?_⟩
  rw [← integral_const_mul]
  have heq := ofReal_integral_eq_lintegral_ofReal (hint_53.const_mul ltKineticConst3D)
    (Eventually.of_forall fun x => mul_nonneg ltKineticConst3D_pos.le
      (Real.rpow_nonneg (slaterDensity_nonneg u x) _))
  rw [← heq] at hlint_bd
  exact (ENNReal.ofReal_le_ofReal_iff hT_nn).mp hlint_bd

/-- **Theorem 2.1 (`thm:q3-fermionic-fock-lt`)**: bundles the exact CAR algebra, Pauli exclusion
one-body density-matrix bound, Slater determinant Pauli vanishing, and the unconditional 3D
kinetic Lieb–Thirring inequality. -/
theorem thm_fermionic_fock_lt :
    (∀ (m : ℕ) (j k : Fin m),
      create m j = (annihilate m j).adjoint ∧
      annihilate m j ∘L annihilate m k + annihilate m k ∘L annihilate m j = 0 ∧
      create m j ∘L create m k + create m k ∘L create m j = 0 ∧
      annihilate m j ∘L create m k + create m k ∘L annihilate m j =
        if j = k then (1 : FermionFock m →L[ℂ] FermionFock m) else 0) ∧
    (∀ (m : ℕ) (Ψ : FermionFock m),
      (∀ v : EuclideanSpace ℂ (Fin m),
        0 ≤ (⟪v, WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec v.ofLp)⟫_ℂ).re ∧
        (⟪v, WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec v.ofLp)⟫_ℂ).re ≤ ‖v‖ ^ 2 * ‖Ψ‖ ^ 2) ∧
      ∑ j : Fin m, (oneBodyDM Ψ j j).re ≤ (m : ℝ) * ‖Ψ‖ ^ 2) ∧
    (∀ (N : ℕ) (X : Type*) (u : Fin N → X → ℂ) {j k : Fin N},
      j ≠ k → u j = u k → ∀ x : Fin N → X, slaterDet u x = 0) ∧
    (∀ (N : ℕ) (u : Fin N → (freeLaplacian 3).domain),
      Orthonormal ℂ (fun j => (u j).1) →
      Integrable (fun x : Rn 3 => (slaterDensity u x) ^ ((5 : ℝ) / 3)) volume ∧
      ltKineticConst3D * ∫ x : Rn 3, (slaterDensity u x) ^ ((5 : ℝ) / 3) ≤
        ∑ j : Fin N, (⟪(u j).1, freeLaplacian 3 (u j)⟫_ℂ).re) :=
  ⟨fun m j k => ⟨create_eq_adjoint_annihilate m j, car_annihilate_annihilate m j k,
      car_create_create m j k, car_anticomm m j k⟩,
   fun _ Ψ => ⟨(pauli_oneBody_density_bound Ψ).2.1, (pauli_oneBody_density_bound Ψ).2.2⟩,
   fun _ _ u _ _ hjk heq x => slaterDet_eq_zero_of_eq u hjk heq x,
   fun _ u hu => kinetic_liebThirring_3D u hu⟩

end BotgeQuantum3Lean.ManyBody
