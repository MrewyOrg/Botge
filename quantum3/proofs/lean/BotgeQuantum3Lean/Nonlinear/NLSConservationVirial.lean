/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Nonlinear.NLSWellPosedness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# NLS Conservation Laws, Glassey Virial Blow-Up, and Exact 1D Cubic Soliton

Formalizes the analytic conservation, global-a-priori, blow-up, and soliton mechanisms for the
power-type nonlinear Schrödinger equation `i ∂_t u = -Δ u + λ |u|^{2σ} u`:

* `nlsMass`, `nlsEnergy`: mass `‖u‖²` and Hamiltonian energy `K + (λ / (σ + 1)) P`.
* `nls_mass_conservation_ode`: exact conservation `‖u(t)‖ = ‖u(0)‖` for any Hilbert-space
  solution of `u'(t) = -i (H u(t) + N(u(t)))` with real quadratic forms.
* `nls_energy_conservation_ode` and `nls_defocusing_apriori_H1`: energy conservation and uniform
  defocusing `H¹` a priori control `‖u(t)‖² + K(t) ≤ ‖u(0)‖² + E₀`.
* `glassey_virial_rhs_le_sixteen_energy`, `glassey_quadratic_upper_bound`, and
  `glassey_finite_time_blowup`: Glassey's virial convexity inequality
  `V(t) ≤ V(0) + V'(0) t + 8 E₀ t²` and finite-time blow-up for negative-energy mass-critical or
  supercritical (`n σ ≥ 2`, `λ ≤ 0`, `E₀ < 0`) solutions.
* `soliton1D` and `soliton1D_ode`: exact 1D focusing cubic soliton
  `Q_a(x) = √(2a) / cosh(√a x)` solving `-Q_a'' + a Q_a = Q_a³` everywhere on `ℝ`.
* `thm_nls_conservation_virial`: capstone theorem (`thm:q3-nls-conservation-virial`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex Real

namespace BotgeQuantum3Lean.Nonlinear

/-! ### Mass and energy functionals -/

/-- `L²` mass functional `M(u) = ‖u‖²`. -/
def nlsMass {ℋ : Type*} [NormedAddCommGroup ℋ] (u : ℋ) : ℝ :=
  ‖u‖ ^ 2

/-- Power-type NLS Hamiltonian energy `E(K, P) = K + (λ / (σ + 1)) P`. -/
def nlsEnergy (lam σ K P : ℝ) : ℝ :=
  K + (lam / (σ + 1)) * P

/-- **Exact NLS mass conservation**: if `u : ℝ → ℋ` satisfies
`u'(t) = -i (H(u(t)) + N(u(t)))` with real expectation values `Im ⟪v, H v⟫ = 0` and
`Im ⟪v, N v⟫ = 0`, then `d/dt ‖u(t)‖² = 0` and `‖u(t)‖ = ‖u(0)‖` for all `t ∈ ℝ`. -/
theorem nls_mass_conservation_ode {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {u : ℝ → ℋ} {H N : ℋ → ℋ}
    (hode : ∀ t : ℝ, HasDerivAt u (-Complex.I • (H (u t) + N (u t))) t)
    (hH_real : ∀ v : ℋ, (⟪v, H v⟫_ℂ).im = 0)
    (hN_real : ∀ v : ℋ, (⟪v, N v⟫_ℂ).im = 0) :
    (∀ t : ℝ, HasDerivAt (fun s => nlsMass (u s)) 0 t) ∧
    (∀ t : ℝ, ‖u t‖ = ‖u 0‖) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => nlsMass (u s)) 0 t := fun t => by
    have hre : HasDerivAt (fun s => ‖u s‖ ^ 2)
        (2 * (⟪u t, -Complex.I • (H (u t) + N (u t))⟫_ℂ).re) t := by
      let _ : InnerProductSpace ℝ ℋ := InnerProductSpace.complexToReal
      have h := (hode t).inner ℝ (hode t)
      have heq : (fun s : ℝ => @inner ℝ ℋ _ (u s) (u s)) = fun s => ‖u s‖ ^ 2 := by
        ext s; exact real_inner_self_eq_norm_sq (u s)
      rw [heq] at h
      refine h.congr_deriv ?_
      rw [real_inner_comm (u t) _]
      change (⟪u t, -Complex.I • (H (u t) + N (u t))⟫_ℂ).re +
        (⟪u t, -Complex.I • (H (u t) + N (u t))⟫_ℂ).re = _
      ring
    refine hre.congr_deriv ?_
    rw [inner_smul_right, inner_add_right, neg_mul, Complex.neg_re,
      show (Complex.I * (⟪u t, H (u t)⟫_ℂ + ⟪u t, N (u t)⟫_ℂ)).re =
        -((⟪u t, H (u t)⟫_ℂ).im + (⟪u t, N (u t)⟫_ℂ).im) by
          simp [Complex.mul_re, Complex.add_im]]
    rw [hH_real, hN_real]; ring
  refine ⟨hd, fun t => ?_⟩
  have hconst : ∀ s : ℝ, nlsMass (u s) = nlsMass (u 0) := fun s =>
    is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0
  have hsq : ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := hconst t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Exact energy conservation** along differentiable trajectories with `E'(t) = 0`. -/
theorem nls_energy_conservation_ode {lam σ : ℝ} {K P : ℝ → ℝ}
    (hd : ∀ t : ℝ, HasDerivAt (fun s => nlsEnergy lam σ (K s) (P s)) 0 t) (t : ℝ) :
    nlsEnergy lam σ (K t) (P t) = nlsEnergy lam σ (K 0) (P 0) :=
  is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0

/-- **Defocusing `H¹` a priori control**: when `λ ≥ 0`, `σ ≥ 0`, `K ≥ 0`, `P ≥ 0`, mass and energy
conservation bound the kinetic energy and `H¹` norm uniformly for all time. -/
theorem nls_defocusing_apriori_H1 {lam σ M₀ E₀ m k p : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hp : 0 ≤ p)
    (hmass : m = M₀) (hen : nlsEnergy lam σ k p = E₀) :
    k ≤ E₀ ∧ m + k ≤ M₀ + E₀ := by
  have hterm : 0 ≤ (lam / (σ + 1)) * p :=
    mul_nonneg (div_nonneg hlam (by linarith)) hp
  unfold nlsEnergy at hen
  exact ⟨by linarith, by linarith⟩

/-! ### Glassey virial identity and finite-time blow-up -/

/-- **Glassey virial RHS bound**: in the mass-critical or mass-supercritical focusing regime
(`n σ ≥ 2`, `λ ≤ 0`, `σ ≥ 0`, `P ≥ 0`),
`8 (2 K + (n σ / (σ + 1)) λ P) ≤ 16 E(K, P)`. -/
theorem glassey_virial_rhs_le_sixteen_energy {n : ℕ} {lam σ K P : ℝ}
    (hlam : lam ≤ 0) (hσ : 0 ≤ σ) (hP : 0 ≤ P) (hcrit : 2 ≤ (n : ℝ) * σ) :
    8 * (2 * K + ((n : ℝ) * σ / (σ + 1)) * lam * P) ≤ 16 * nlsEnergy lam σ K P := by
  unfold nlsEnergy
  have hden : 0 < σ + 1 := by linarith
  have hlp : lam * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hP
  have hfrac : 2 / (σ + 1) ≤ (n : ℝ) * σ / (σ + 1) :=
    div_le_div_of_nonneg_right hcrit hden.le
  have hmul : ((n : ℝ) * σ / (σ + 1)) * (lam * P) ≤ (2 / (σ + 1)) * (lam * P) :=
    mul_le_mul_of_nonpos_right hfrac hlp
  have h1 : 8 * (2 * K + ((n : ℝ) * σ / (σ + 1)) * lam * P) =
      16 * K + 8 * (((n : ℝ) * σ / (σ + 1)) * (lam * P)) := by ring
  have h2 : 16 * (K + lam / (σ + 1) * P) =
      16 * K + 8 * ((2 / (σ + 1)) * (lam * P)) := by ring
  linarith

/-- **Quadratic upper bound from `V''(t) ≤ 16 E₀`**: integrating twice on `[0, t]` gives
`V(t) ≤ V(0) + V'(0) t + 8 E₀ t²` for every `t ≥ 0`. -/
theorem glassey_quadratic_upper_bound {V V' V'' : ℝ → ℝ} {E₀ : ℝ}
    (hV : ∀ t : ℝ, 0 ≤ t → HasDerivAt V (V' t) t)
    (hV' : ∀ t : ℝ, 0 ≤ t → HasDerivAt V' (V'' t) t)
    (hbd : ∀ t : ℝ, 0 ≤ t → V'' t ≤ 16 * E₀) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 + V' 0 * t + 8 * E₀ * t ^ 2 := by
  have hf1 : ∀ s ∈ Set.Icc (0 : ℝ) t, V' s ≤ V' 0 + 16 * E₀ * s := fun s hs => by
    let g₁ : ℝ → ℝ := fun r => V' 0 + 16 * E₀ * r - V' r
    have hg₁_d : ∀ r ∈ Set.Icc (0 : ℝ) s, HasDerivAt g₁ (16 * E₀ - V'' r) r := fun r hr => by
      have hlin : HasDerivAt (fun x : ℝ => V' 0 + 16 * E₀ * x) (16 * E₀) r :=
        ((hasDerivAt_const r (V' 0)).add ((hasDerivAt_id r).const_mul (16 * E₀))).congr_deriv
          (by ring)
      exact hlin.sub (hV' r hr.1)
    have hmono : MonotoneOn g₁ (Set.Icc (0 : ℝ) s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun r hr => (hg₁_d r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hg₁_d r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [(hg₁_d r (interior_subset hr)).deriv]
          linarith [hbd r (interior_subset hr).1])
    have h0 := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    dsimp only [g₁] at h0; linarith
  let g₂ : ℝ → ℝ := fun s => V 0 + V' 0 * s + 8 * E₀ * s ^ 2 - V s
  have hg₂_d : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g₂ (V' 0 + 16 * E₀ * s - V' s) s :=
    fun s hs => by
      have h1 : HasDerivAt (fun r : ℝ => V 0 + V' 0 * r) (V' 0) s :=
        ((hasDerivAt_const s (V 0)).add ((hasDerivAt_id s).const_mul (V' 0))).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun r : ℝ => 8 * E₀ * r ^ 2) (16 * E₀ * s) s := by
        have hp := (hasDerivAt_pow 2 s).const_mul (8 * E₀)
        refine hp.congr_deriv ?_; push_cast; ring
      exact (h1.add h2).sub (hV s hs.1)
  have hmono₂ : MonotoneOn g₂ (Set.Icc (0 : ℝ) t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun r hr => (hg₂_d r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hg₂_d r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [(hg₂_d r (interior_subset hr)).deriv]
        linarith [hf1 r (interior_subset hr)])
  have h0 := hmono₂ ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [g₂] at h0; linarith

/-- **Glassey finite-time blow-up criterion**: if `E₀ < 0`, no nonnegative global variance curve
`V(t) ≥ 0` can obey `V(t) ≤ V(0) + V'(0) t + 8 E₀ t²` for all `t ≥ 0`. -/
theorem glassey_finite_time_blowup {V₀ V₀' E₀ : ℝ} (hE : E₀ < 0) :
    ∃ T : ℝ, 0 < T ∧ V₀ + V₀' * T + 8 * E₀ * T ^ 2 < 0 := by
  have hc : 0 < -8 * E₀ := by linarith
  set T : ℝ := 1 + (|V₀| + |V₀'|) / (-8 * E₀)
  have hT_pos : 0 < T := by positivity
  refine ⟨T, hT_pos, ?_⟩
  have h1 : V₀ ≤ |V₀| := le_abs_self V₀
  have h2 : V₀' ≤ |V₀'| := le_abs_self V₀'
  have h3 : 1 ≤ T := by
    dsimp only [T]; linarith [div_nonneg (add_nonneg (abs_nonneg V₀) (abs_nonneg V₀')) hc.le]
  have h4 : |V₀| + |V₀'| < (-8 * E₀) * T := by
    dsimp only [T]
    have hmul : (-8 * E₀) * (1 + (|V₀| + |V₀'|) / (-8 * E₀)) =
        (-8 * E₀) + (|V₀| + |V₀'|) := by field_simp [hc.ne', hE.ne]; ring
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hT_pos.le,
    mul_le_mul_of_nonneg_left h3 (abs_nonneg V₀)]

/-! ### Exact 1D focusing cubic `sech` soliton -/

/-- Exact 1D focusing cubic soliton profile `Q_a(x) = √(2a) / cosh(√a x)`. -/
def soliton1D (a x : ℝ) : ℝ :=
  Real.sqrt (2 * a) / Real.cosh (Real.sqrt a * x)

/-- First spatial derivative `Q_a'(x) = -√(2a) √a sinh(√a x) / cosh²(√a x)`. -/
def soliton1DDeriv (a x : ℝ) : ℝ :=
  -(Real.sqrt (2 * a) * Real.sqrt a * Real.sinh (Real.sqrt a * x)) /
    (Real.cosh (Real.sqrt a * x)) ^ 2

/-- Exact ODE verification for the 1D focusing cubic soliton: for `a > 0` and all `x ∈ ℝ`,
`Q_a` is smooth with `Q_a'(x) = soliton1DDeriv a x` and
`Q_a''(x) = a Q_a(x) - Q_a(x)³`, i.e., `-Q_a'' + a Q_a = Q_a³`. -/
theorem soliton1D_ode {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (soliton1D a) (soliton1DDeriv a x) x ∧
    HasDerivAt (soliton1DDeriv a) (a * soliton1D a x - (soliton1D a x) ^ 3) x := by
  set k : ℝ := Real.sqrt a
  set c : ℝ := Real.sqrt (2 * a)
  have hk_sq : k ^ 2 = a := Real.sq_sqrt ha.le
  have hc_sq : c ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hcosh_pos : 0 < Real.cosh (k * x) := Real.cosh_pos (k * x)
  have hcosh_ne : Real.cosh (k * x) ≠ 0 := hcosh_pos.ne'
  have harg : HasDerivAt (fun y : ℝ => k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hch : HasDerivAt (fun y : ℝ => Real.cosh (k * y)) (Real.sinh (k * x) * k) x :=
    (Real.hasDerivAt_cosh (k * x)).comp x harg
  have hsh : HasDerivAt (fun y : ℝ => Real.sinh (k * y)) (Real.cosh (k * x) * k) x :=
    (Real.hasDerivAt_sinh (k * x)).comp x harg
  constructor
  · have hq := (hasDerivAt_const x c).div hch hcosh_ne
    refine hq.congr_deriv ?_
    unfold soliton1DDeriv
    dsimp only [k, c]
    ring
  · have hnum : HasDerivAt (fun y : ℝ => -(c * k * Real.sinh (k * y)))
        (-(c * k * (Real.cosh (k * x) * k))) x :=
      (hsh.const_mul (c * k)).neg
    have hden : HasDerivAt (fun y : ℝ => (Real.cosh (k * y)) ^ 2)
        (2 * Real.cosh (k * x) * (Real.sinh (k * x) * k)) x := by
      have hp := hch.pow 2
      refine hp.congr_deriv ?_; push_cast; ring
    have hq := hnum.div hden (pow_ne_zero 2 hcosh_ne)
    refine hq.congr_deriv ?_
    have hhy : Real.cosh (k * x) ^ 2 - Real.sinh (k * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    unfold soliton1D
    dsimp only [k, c]
    field_simp [hcosh_ne]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * a), Real.sq_sqrt ha.le]
    dsimp only [k] at hhy
    linear_combination -2 * a * hhy

/-- **Theorem 4.2 (`thm:q3-nls-conservation-virial`)**:
Bundles exact NLS mass conservation, defocusing `H¹` a priori control, Glassey's virial quadratic
bound and finite-time blow-up criterion for `n σ ≥ 2`, `λ ≤ 0`, `E₀ < 0`, and the exact 1D
focusing cubic `sech` soliton ODE. -/
theorem thm_nls_conservation_virial :
    (∀ {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
      {u : ℝ → ℋ} {H N : ℋ → ℋ},
      (∀ t : ℝ, HasDerivAt u (-Complex.I • (H (u t) + N (u t))) t) →
      (∀ v : ℋ, (⟪v, H v⟫_ℂ).im = 0) →
      (∀ v : ℋ, (⟪v, N v⟫_ℂ).im = 0) →
      ∀ t : ℝ, ‖u t‖ = ‖u 0‖) ∧
    (∀ {lam σ M₀ E₀ m k p : ℝ}, 0 ≤ lam → 0 ≤ σ → 0 ≤ p →
      m = M₀ → nlsEnergy lam σ k p = E₀ → k ≤ E₀ ∧ m + k ≤ M₀ + E₀) ∧
    (∀ {n : ℕ} {lam σ K P : ℝ}, lam ≤ 0 → 0 ≤ σ → 0 ≤ P → 2 ≤ (n : ℝ) * σ →
      8 * (2 * K + ((n : ℝ) * σ / (σ + 1)) * lam * P) ≤ 16 * nlsEnergy lam σ K P) ∧
    (∀ {V₀ V₀' E₀ : ℝ}, E₀ < 0 → ∃ T : ℝ, 0 < T ∧ V₀ + V₀' * T + 8 * E₀ * T ^ 2 < 0) ∧
    (∀ {a : ℝ}, 0 < a → ∀ x : ℝ,
      HasDerivAt (soliton1D a) (soliton1DDeriv a x) x ∧
      HasDerivAt (soliton1DDeriv a) (a * soliton1D a x - (soliton1D a x) ^ 3) x) :=
  ⟨fun hode hH hN => (nls_mass_conservation_ode hode hH hN).2,
   fun hlam hσ hp hm he => nls_defocusing_apriori_H1 hlam hσ hp hm he,
   fun hlam hσ hP hcrit => glassey_virial_rhs_le_sixteen_energy hlam hσ hP hcrit,
   fun hE => glassey_finite_time_blowup hE,
   fun ha x => soliton1D_ode ha x⟩

end BotgeQuantum3Lean.Nonlinear
