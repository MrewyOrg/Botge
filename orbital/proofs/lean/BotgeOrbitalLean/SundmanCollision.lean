/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.SundmanInequality

/-!
# Sundman no-triple-collision floor and positive-energy dispersion

Proves:
* the unconditional lower bound `U ≥ c0 / √I` with `c0 = (sum (m_i m_j)^(3/2)) / √M > 0`;
* the binary-clearance Sundman inequality `2 H I + 2 K √I ≥ L^2` and explicit positive floors
  on `I` for `H < 0`, `H = 0`, and `H > 0` whenever `L ≠ 0`;
* strict convexity and quadratic escape `I(t) ≥ I(0) + I'(0) t + 2 H t^2` for positive energy.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Pairwise mass constant `sum_{i<j} m_i m_j`. -/
def pairMassSum (m : Masses) : ℝ := m.m1 * m.m2 + m.m1 * m.m3 + m.m2 * m.m3

theorem pairMassSum_pos (m : Masses) : 0 < pairMassSum m := by
  unfold pairMassSum
  have := m.hm1; have := m.hm2; have := m.hm3
  positivity

/-- Unconditional potential lower-bound constant `c0 = (sum (m_i m_j)^(3/2)) / √M`. -/
noncomputable def sundmanC0 (m : Masses) : ℝ :=
  (Real.sqrt ((m.m1 * m.m2) ^ 3) + Real.sqrt ((m.m1 * m.m3) ^ 3) +
      Real.sqrt ((m.m2 * m.m3) ^ 3)) / Real.sqrt m.M

theorem sundmanC0_pos (m : Masses) : 0 < sundmanC0 m := by
  unfold sundmanC0
  have := m.hm1; have := m.hm2; have := m.hm3; have := m.M_pos
  positivity

/-- Individual pairwise bound: in the COM frame, `m_i m_j r_{ij}^2 ≤ M I`. -/
theorem pair_distSq_le_MI (m : Masses) (s : State3)
    (hcx : m.m1 * s.q1.x + m.m2 * s.q2.x + m.m3 * s.q3.x = 0)
    (hcy : m.m1 * s.q1.y + m.m2 * s.q2.y + m.m3 * s.q3.y = 0) :
    m.m1 * m.m2 * distSq s.q1 s.q2 ≤ m.M * inertia m s ∧
      m.m1 * m.m3 * distSq s.q1 s.q3 ≤ m.M * inertia m s ∧
      m.m2 * m.m3 * distSq s.q2 s.q3 ≤ m.M * inertia m s := by
  have hlag := lagrange_inertia_pairwise m s hcx hcy
  have hM : 0 < m.M := m.M_pos
  have hsum : m.M * inertia m s =
      m.m1 * m.m2 * distSq s.q1 s.q2 +
      m.m1 * m.m3 * distSq s.q1 s.q3 +
      m.m2 * m.m3 * distSq s.q2 s.q3 := by
    rw [hlag]; field_simp [ne_of_gt hM]
  have h12 : 0 ≤ m.m1 * m.m2 * distSq s.q1 s.q2 := by
    have := m.hm1; have := m.hm2; have := distSq_nonneg s.q1 s.q2; positivity
  have h13 : 0 ≤ m.m1 * m.m3 * distSq s.q1 s.q3 := by
    have := m.hm1; have := m.hm3; have := distSq_nonneg s.q1 s.q3; positivity
  have h23 : 0 ≤ m.m2 * m.m3 * distSq s.q2 s.q3 := by
    have := m.hm2; have := m.hm3; have := distSq_nonneg s.q2 s.q3; positivity
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Helper for one pair: `m_i m_j / r_{ij} ≥ √((m_i m_j)^3) / √(M I)`. -/
private theorem pair_potential_ge {mi mj r2 MI : ℝ}
    (hmi : 0 < mi) (hmj : 0 < mj) (hr2 : 0 < r2) (hMI : 0 < MI)
    (hle : mi * mj * r2 ≤ MI) :
    Real.sqrt ((mi * mj) ^ 3) / Real.sqrt MI ≤ mi * mj / Real.sqrt r2 := by
  have hsr : 0 < Real.sqrt r2 := Real.sqrt_pos.mpr hr2
  have hsMI : 0 < Real.sqrt MI := Real.sqrt_pos.mpr hMI
  rw [div_le_div_iff₀ hsMI hsr]
  have hsq_l : (Real.sqrt ((mi * mj) ^ 3) * Real.sqrt r2) ^ 2 = (mi * mj) ^ 3 * r2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hr2)]
  have hsq_r : (mi * mj * Real.sqrt MI) ^ 2 = (mi * mj) ^ 2 * MI := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hMI)]
  have hineq : (mi * mj) ^ 3 * r2 ≤ (mi * mj) ^ 2 * MI := by
    have hpos : 0 ≤ (mi * mj) ^ 2 := by positivity
    nlinarith
  have hl0 : 0 ≤ Real.sqrt ((mi * mj) ^ 3) * Real.sqrt r2 := by positivity
  have hr0 : 0 ≤ mi * mj * Real.sqrt MI := by positivity
  nlinarith

/-- Unconditional potential lower bound `U ≥ c0 / √I` in the center-of-mass frame. -/
theorem potentialU_ge_c0_div_sqrt_I (m : Masses) (s : State3)
    (hcf : CollisionFree s)
    (hcx : m.m1 * s.q1.x + m.m2 * s.q2.x + m.m3 * s.q3.x = 0)
    (hcy : m.m1 * s.q1.y + m.m2 * s.q2.y + m.m3 * s.q3.y = 0) :
    sundmanC0 m / Real.sqrt (inertia m s) ≤ potentialU m s := by
  rcases hcf with ⟨h12, h13, h23⟩
  have ⟨b12, b13, b23⟩ := pair_distSq_le_MI m s hcx hcy
  have hM := m.M_pos
  have hI : 0 < inertia m s := by
    have h12p : 0 < m.m1 * m.m2 * distSq s.q1 s.q2 := by
      have := m.hm1; have := m.hm2; positivity
    nlinarith
  have hMI : 0 < m.M * inertia m s := by positivity
  have p12 := pair_potential_ge m.hm1 m.hm2 h12 hMI b12
  have p13 := pair_potential_ge m.hm1 m.hm3 h13 hMI b13
  have p23 := pair_potential_ge m.hm2 m.hm3 h23 hMI b23
  have hsqrtMI : Real.sqrt (m.M * inertia m s) = Real.sqrt m.M * Real.sqrt (inertia m s) :=
    Real.sqrt_mul (le_of_lt hM) (inertia m s)
  rw [hsqrtMI] at p12 p13 p23
  unfold sundmanC0 potentialU dist2
  rw [div_div]
  have hsum :
      (Real.sqrt ((m.m1 * m.m2) ^ 3) + Real.sqrt ((m.m1 * m.m3) ^ 3) +
          Real.sqrt ((m.m2 * m.m3) ^ 3)) / (Real.sqrt m.M * Real.sqrt (inertia m s)) =
      Real.sqrt ((m.m1 * m.m2) ^ 3) / (Real.sqrt m.M * Real.sqrt (inertia m s)) +
        Real.sqrt ((m.m1 * m.m3) ^ 3) / (Real.sqrt m.M * Real.sqrt (inertia m s)) +
        Real.sqrt ((m.m2 * m.m3) ^ 3) / (Real.sqrt m.M * Real.sqrt (inertia m s)) := by ring
  rw [hsum]
  exact add_le_add (add_le_add p12 p13) p23

/-- Binary-clearance upper bound on the potential: if `r_{ij} ≥ ρ √I`, then `U ≤ K / √I`. -/
theorem potentialU_le_K_div_sqrt_I (m : Masses) (s : State3) {rho : ℝ}
    (hrho : 0 < rho) (hI : 0 < inertia m s)
    (h12 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q1 s.q2)
    (h13 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q1 s.q3)
    (h23 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q2 s.q3) :
    potentialU m s ≤ (pairMassSum m / rho) / Real.sqrt (inertia m s) := by
  have hsI : 0 < Real.sqrt (inertia m s) := Real.sqrt_pos.mpr hI
  have hden : 0 < rho * Real.sqrt (inertia m s) := by positivity
  have u12 : m.m1 * m.m2 / dist2 s.q1 s.q2 ≤ m.m1 * m.m2 / (rho * Real.sqrt (inertia m s)) :=
    div_le_div_of_nonneg_left (by have := m.hm1; have := m.hm2; positivity) hden h12
  have u13 : m.m1 * m.m3 / dist2 s.q1 s.q3 ≤ m.m1 * m.m3 / (rho * Real.sqrt (inertia m s)) :=
    div_le_div_of_nonneg_left (by have := m.hm1; have := m.hm3; positivity) hden h13
  have u23 : m.m2 * m.m3 / dist2 s.q2 s.q3 ≤ m.m2 * m.m3 / (rho * Real.sqrt (inertia m s)) :=
    div_le_div_of_nonneg_left (by have := m.hm2; have := m.hm3; positivity) hden h23
  unfold potentialU pairMassSum
  rw [div_div]
  have hsum :
      (m.m1 * m.m2 + m.m1 * m.m3 + m.m2 * m.m3) / (rho * Real.sqrt (inertia m s)) =
      m.m1 * m.m2 / (rho * Real.sqrt (inertia m s)) +
        m.m1 * m.m3 / (rho * Real.sqrt (inertia m s)) +
        m.m2 * m.m3 / (rho * Real.sqrt (inertia m s)) := by ring
  rw [hsum]
  exact add_le_add (add_le_add u12 u13) u23

/-- Sundman's no-triple-collision theorem matching `thm:sundman-no-triple-collision`. -/
theorem thm_sundman_no_triple_collision (m : Masses) (s : State3) {rho : ℝ}
    (hrho : 0 < rho) (hcf : CollisionFree s)
    (hcx : m.m1 * s.q1.x + m.m2 * s.q2.x + m.m3 * s.q3.x = 0)
    (hcy : m.m1 * s.q1.y + m.m2 * s.q2.y + m.m3 * s.q3.y = 0)
    (hL : angMom s ≠ 0)
    (h12 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q1 s.q2)
    (h13 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q1 s.q3)
    (h23 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q2 s.q3) :
    let K := pairMassSum m / rho
    let I := inertia m s
    let H := hamiltonianH m s
    let L := angMom s
    L ^ 2 ≤ 2 * H * I + 2 * K * Real.sqrt I ∧
      (H ≤ 0 → (L ^ 2 / (2 * K)) ^ 2 ≤ I ∧ 0 < (L ^ 2 / (2 * K)) ^ 2) ∧
      (0 < H → (-K + Real.sqrt (K ^ 2 + 2 * H * L ^ 2)) / (2 * H) ≤ Real.sqrt I ∧
        0 < (-K + Real.sqrt (K ^ 2 + 2 * H * L ^ 2)) / (2 * H)) ∧
      sundmanC0 m / Real.sqrt I ≤ potentialU m s := by
  have hI : 0 < inertia m s := by
    have ⟨b12, _, _⟩ := pair_distSq_le_MI m s hcx hcy
    have h12p : 0 < m.m1 * m.m2 * distSq s.q1 s.q2 := by
      have := m.hm1; have := m.hm2; have := hcf.1; positivity
    have hM := m.M_pos
    nlinarith
  have hsI : 0 < Real.sqrt (inertia m s) := Real.sqrt_pos.mpr hI
  have hK : 0 < pairMassSum m / rho := div_pos (pairMassSum_pos m) hrho
  have hL2 : 0 < angMom s ^ 2 := sq_pos_of_ne_zero hL
  have hUle := potentialU_le_K_div_sqrt_I m s hrho hI h12 h13 h23
  have hsund := sundman_inequality_le m s
  have hmain : angMom s ^ 2 ≤
      2 * hamiltonianH m s * inertia m s + 2 * (pairMassSum m / rho) * Real.sqrt (inertia m s) := by
    have hsq : Real.sqrt (inertia m s) * Real.sqrt (inertia m s) = inertia m s :=
      Real.mul_self_sqrt (le_of_lt hI)
    have hIeq : inertia m s * ((pairMassSum m / rho) / Real.sqrt (inertia m s)) =
        (pairMassSum m / rho) * Real.sqrt (inertia m s) := by
      field_simp [ne_of_gt hsI]
      rw [Real.sq_sqrt (le_of_lt hI)]
      ring
    have hTU : kineticE m s = hamiltonianH m s + potentialU m s := by
      unfold hamiltonianH; ring
    have hbd : 2 * inertia m s * kineticE m s ≤
        2 * hamiltonianH m s * inertia m s +
          2 * (pairMassSum m / rho) * Real.sqrt (inertia m s) := by
      rw [hTU]
      nlinarith [hUle, hIeq, hI]
    nlinarith [hsund, hbd, sq_nonneg (2 * virialG s)]
  refine ⟨hmain, ?_, ?_, potentialU_ge_c0_div_sqrt_I m s hcf hcx hcy⟩
  · intro hH
    have hlin : angMom s ^ 2 ≤ 2 * (pairMassSum m / rho) * Real.sqrt (inertia m s) := by
      nlinarith [hmain, hH, hI]
    have hrt : angMom s ^ 2 / (2 * (pairMassSum m / rho)) ≤ Real.sqrt (inertia m s) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hfpos : 0 < angMom s ^ 2 / (2 * (pairMassSum m / rho)) := by positivity
    constructor
    · calc (angMom s ^ 2 / (2 * (pairMassSum m / rho))) ^ 2
          ≤ Real.sqrt (inertia m s) ^ 2 := by nlinarith
        _ = inertia m s := Real.sq_sqrt (le_of_lt hI)
    · positivity
  · intro hH
    set K := pairMassSum m / rho
    set H := hamiltonianH m s
    set L := angMom s
    set r := Real.sqrt (inertia m s)
    have hquad : 0 ≤ 2 * H * r ^ 2 + 2 * K * r - L ^ 2 := by
      have hsq : r ^ 2 = inertia m s := Real.sq_sqrt (le_of_lt hI)
      nlinarith [hmain, hsq]
    have hcomp : K ^ 2 + 2 * H * L ^ 2 ≤ (2 * H * r + K) ^ 2 := by
      nlinarith [hquad, hH]
    have hsqrt_le : Real.sqrt (K ^ 2 + 2 * H * L ^ 2) ≤ 2 * H * r + K := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, hcomp⟩
    have hpos_num : 0 < -K + Real.sqrt (K ^ 2 + 2 * H * L ^ 2) := by
      have hlt : K ^ 2 < K ^ 2 + 2 * H * L ^ 2 := by nlinarith [hH, hL2]
      have hsk : K < Real.sqrt (K ^ 2 + 2 * H * L ^ 2) := by
        calc K = Real.sqrt (K ^ 2) := (Real.sqrt_sq (le_of_lt hK)).symm
          _ < Real.sqrt (K ^ 2 + 2 * H * L ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
      linarith
    constructor
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [hsqrt_le]
    · exact div_pos hpos_num (by positivity)

/-- Sundman's (1912) unconditional auxiliary function:
`F(t) = ((I')^2 / 4 + L^2) / √I - 2 H √I`. -/
noncomputable def sundmanF (m : Masses) (s : State3) : ℝ :=
  ((2 * virialG s) ^ 2 / 4 + angMom s ^ 2) / Real.sqrt (inertia m s) -
    2 * hamiltonianH m s * Real.sqrt (inertia m s)

/-- Unconditional Sundman (1912) differential identity: along every collision-free planar
three-body solution with `I > 0`,
`F'(t) = (I' / (2 I √I)) * (2 I T - (I')^2 / 4 - L^2)`. -/
theorem sundmanF_hasDerivAt {m : Masses} {γ : ℝ → State3} {t : ℝ}
    (hode : IsThreeBodyDeriv m γ t) (hcf : CollisionFree (γ t))
    (hI : 0 < inertia m (γ t)) :
    let I := inertia m (γ t)
    let Ip := 2 * virialG (γ t)
    let L := angMom (γ t)
    let T := kineticE m (γ t)
    HasDerivAt (fun τ => sundmanF m (γ τ))
      ((Ip / (2 * I * Real.sqrt I)) * (2 * I * T - Ip ^ 2 / 4 - L ^ 2)) t := by
  have ⟨hI', hG', h1, _, _⟩ := thm_lagrange_jacobi hode hcf
  have ⟨_, _, hL', hH'⟩ := thm_conserved_invariants hode hcf
  have hsI_pos : 0 < Real.sqrt (inertia m (γ t)) := Real.sqrt_pos.mpr hI
  have hsI_ne : Real.sqrt (inertia m (γ t)) ≠ 0 := ne_of_gt hsI_pos
  have hI_ne : inertia m (γ t) ≠ 0 := ne_of_gt hI
  have hsq : Real.sqrt (inertia m (γ t)) ^ 2 = inertia m (γ t) := Real.sq_sqrt (le_of_lt hI)
  have hrt : HasDerivAt (fun τ => Real.sqrt (inertia m (γ τ)))
      (2 * virialG (γ t) / (2 * Real.sqrt (inertia m (γ t)))) t := by
    have hs := (Real.hasDerivAt_sqrt hI_ne).comp t hI'
    refine hs.congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun τ => (2 * virialG (γ τ)) ^ 2 / 4 + angMom (γ τ) ^ 2)
      (2 * (2 * virialG (γ t)) * (4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t)) / 4) t := by
    have hpow := (hG'.pow 2).div_const 4
    have hL2 : HasDerivAt (fun τ => angMom (γ τ) ^ 2) 0 t := by
      convert hL'.pow 2 using 1; ring
    convert hpow.add hL2 using 1; ring
  have hterm1 := hnum.div hrt hsI_ne
  have hterm2 := (hH'.const_mul 2).mul hrt
  have hF : HasDerivAt (fun τ => sundmanF m (γ τ))
      (((2 * (2 * virialG (γ t)) * (4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t)) / 4) *
          Real.sqrt (inertia m (γ t)) -
        ((2 * virialG (γ t)) ^ 2 / 4 + angMom (γ t) ^ 2) *
          (2 * virialG (γ t) / (2 * Real.sqrt (inertia m (γ t))))) /
          Real.sqrt (inertia m (γ t)) ^ 2 -
        (2 * 0 * Real.sqrt (inertia m (γ t)) +
          2 * hamiltonianH m (γ t) *
            (2 * virialG (γ t) / (2 * Real.sqrt (inertia m (γ t)))))) t :=
    hterm1.sub hterm2
  refine hF.congr_deriv ?_
  rw [h1, hsq]
  field_simp [hsI_ne, hI_ne]
  linear_combination 8 * virialG (γ t) * (kineticE m (γ t) + hamiltonianH m (γ t)) * hsq

/-- Sign of `F'(t)` on any contracting interval (`I' ≤ 0`): unconditionally nonpositive. -/
theorem sundmanF_deriv_nonpos_of_contracting (m : Masses) (s : State3)
    (hI : 0 < inertia m s) (hcon : 2 * virialG s ≤ 0) :
    ((2 * virialG s) / (2 * inertia m s * Real.sqrt (inertia m s))) *
      (2 * inertia m s * kineticE m s - (2 * virialG s) ^ 2 / 4 - angMom s ^ 2) ≤ 0 := by
  have hsund := sundman_inequality_le m s
  have hfac : 0 ≤ 2 * inertia m s * kineticE m s - (2 * virialG s) ^ 2 / 4 - angMom s ^ 2 := by
    linarith
  have hden : 0 < 2 * inertia m s * Real.sqrt (inertia m s) := by positivity
  have hq : 2 * virialG s / (2 * inertia m s * Real.sqrt (inertia m s)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hcon (le_of_lt hden)
  exact mul_nonpos_of_nonpos_of_nonneg hq hfac

/-- Quadratic growth lemma: if `I''(t) ≥ 4 H` for all `t ≥ 0`, then
`I(t) ≥ I(0) + I'(0) t + 2 H t^2` for every `t ≥ 0`. -/
theorem quadratic_lower_bound_of_second_deriv_ge {I I' : ℝ → ℝ} {H : ℝ}
    (hI : ∀ t, 0 ≤ t → HasDerivAt I (I' t) t)
    (hI' : ∀ t, 0 ≤ t → HasDerivAt I' (4 * H) t ∨
      ∃ a : ℝ, 4 * H ≤ a ∧ HasDerivAt I' a t)
    (t : ℝ) (ht : 0 ≤ t) :
    I 0 + I' 0 * t + 2 * H * t ^ 2 ≤ I t := by
  have hg1 : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun x => I' x - 4 * H * x) (deriv I' τ - 4 * H) τ ∧ 0 ≤ deriv I' τ - 4 * H := by
    intro τ hτ
    have hlin : HasDerivAt (fun x : ℝ => 4 * H * x) (4 * H) τ := by
      simpa using (hasDerivAt_id τ).const_mul (4 * H)
    rcases hI' τ hτ.1 with hd | ⟨a, ha, hda⟩
    · refine ⟨(hd.sub hlin).congr_deriv (by rw [hd.deriv]), ?_⟩
      rw [hd.deriv]; linarith
    · refine ⟨(hda.sub hlin).congr_deriv (by rw [hda.deriv]), ?_⟩
      rw [hda.deriv]; linarith
  have hmono1 : ∀ τ ∈ Set.Icc (0 : ℝ) t, I' 0 + 4 * H * τ ≤ I' τ := by
    intro τ hτ
    have hcont : ContinuousOn (fun x => I' x - 4 * H * x) (Set.Icc 0 τ) :=
      fun x hx => (hg1 x ⟨hx.1, le_trans hx.2 hτ.2⟩).1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun x => I' x - 4 * H * x) (interior (Set.Icc 0 τ)) := by
      rw [interior_Icc]
      intro x hx
      have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hτ.2⟩
      exact (hg1 x hx').1.differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) hcont hdiff fun x hx => by
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hτ.2⟩
      rw [(hg1 x hx').1.deriv]
      exact (hg1 x hx').2
    have h0le := hm (Set.left_mem_Icc.mpr hτ.1) (Set.right_mem_Icc.mpr hτ.1) hτ.1
    linarith
  let g : ℝ → ℝ := fun x => I x - (I 0 + I' 0 * x + 2 * H * x ^ 2)
  have hg_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (I' τ - I' 0 - 4 * H * τ) τ := by
    intro τ hτ
    have hc := hasDerivAt_const τ (I 0)
    have hx := (hasDerivAt_id τ).const_mul (I' 0)
    have hx2 := ((hasDerivAt_id τ).pow 2).const_mul (2 * H)
    have hlin : HasDerivAt (fun x => I 0 + I' 0 * x + 2 * H * x ^ 2) (I' 0 + 4 * H * τ) τ :=
      ((hc.add hx).add hx2).congr_deriv (by simp; ring)
    exact ((hI τ hτ.1).sub hlin).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := by
    rw [interior_Icc]
    intro x hx
    exact (hg_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
  have hg_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg_cont hg_diff fun x hx => by
    rw [interior_Icc] at hx
    have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    rw [(hg_deriv x hx').deriv]
    linarith [hmono1 x hx']
  have hle := hg_mono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [g] at hle
  linarith

/-- Positive-energy dispersion theorem matching `thm:positive-energy-dispersion`. -/
theorem thm_positive_energy_dispersion {m : Masses} {γ : ℝ → State3}
    (hode : ∀ t, 0 ≤ t → IsThreeBodyDeriv m γ t)
    (hcf : ∀ t, 0 ≤ t → CollisionFree (γ t))
    (hcx : ∀ t, 0 ≤ t → m.m1 * (γ t).q1.x + m.m2 * (γ t).q2.x + m.m3 * (γ t).q3.x = 0)
    (hcy : ∀ t, 0 ≤ t → m.m1 * (γ t).q1.y + m.m2 * (γ t).q2.y + m.m3 * (γ t).q3.y = 0)
    (hH_const : ∀ t, 0 ≤ t → hamiltonianH m (γ t) = hamiltonianH m (γ 0))
    (hH_nn : 0 ≤ hamiltonianH m (γ 0)) :
    (∀ t, 0 ≤ t →
        2 * sundmanC0 m / Real.sqrt (inertia m (γ t)) ≤
          4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t) ∧
        0 < 4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t)) ∧
      (∀ t, 0 ≤ t →
        inertia m (γ 0) + 2 * virialG (γ 0) * t + 2 * hamiltonianH m (γ 0) * t ^ 2 ≤
          inertia m (γ t)) := by
  constructor
  · intro t ht
    have hU := potentialU_ge_c0_div_sqrt_I m (γ t) (hcf t ht) (hcx t ht) (hcy t ht)
    have hI : 0 < inertia m (γ t) := by
      have ⟨b12, _, _⟩ := pair_distSq_le_MI m (γ t) (hcx t ht) (hcy t ht)
      have h12p : 0 < m.m1 * m.m2 * distSq (γ t).q1 (γ t).q2 := by
        have := m.hm1; have := m.hm2; have := (hcf t ht).1; positivity
      have hM := m.M_pos
      nlinarith
    have hH : 0 ≤ hamiltonianH m (γ t) := by rw [hH_const t ht]; exact hH_nn
    have hc0 : 0 < sundmanC0 m := sundmanC0_pos m
    have hsI : 0 < Real.sqrt (inertia m (γ t)) := Real.sqrt_pos.mpr hI
    have hbd : 2 * sundmanC0 m / Real.sqrt (inertia m (γ t)) ≤
        4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t) := by
      have : 2 * (sundmanC0 m / Real.sqrt (inertia m (γ t))) =
          2 * sundmanC0 m / Real.sqrt (inertia m (γ t)) := by ring
      linarith
    exact ⟨hbd, lt_of_lt_of_le (by positivity) hbd⟩
  · intro t ht
    exact quadratic_lower_bound_of_second_deriv_ge
      (I := fun τ => inertia m (γ τ))
      (I' := fun τ => 2 * virialG (γ τ))
      (H := hamiltonianH m (γ 0))
      (fun τ hτ => (thm_lagrange_jacobi (hode τ hτ) (hcf τ hτ)).1)
      (fun τ hτ => Or.inr ⟨4 * hamiltonianH m (γ τ) + 2 * potentialU m (γ τ),
        by
          have hUpos : 0 ≤ potentialU m (γ τ) := by
            unfold potentialU dist2; have := m.hm1; have := m.hm2; have := m.hm3; positivity
          rw [hH_const τ hτ]; linarith,
        (thm_lagrange_jacobi (hode τ hτ) (hcf τ hτ)).2.1⟩)
      t ht

end

end BotgeOrbitalLean
