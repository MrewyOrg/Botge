/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.Params

/-!
# Jacobi reduction, conserved integrals, and the Lagrange-Jacobi identity

Formalizes the planar Newtonian three-body equations (`G = 1`):
* linear momentum, angular momentum, and energy conservation along differentiable trajectories;
* center-of-mass Jacobi coordinate reduction (`I`, `2T`, `L`) and Lagrange's pairwise formula;
* Euler homogeneity of the Newtonian potential and the Lagrange-Jacobi virial identity
  `I'' = 4H + 2U = 2T + 2H = 4T - 2U`.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Three-body masses with strict positivity. -/
structure Masses where
  /-- Mass of body 1. -/
  m1 : ℝ
  /-- Mass of body 2. -/
  m2 : ℝ
  /-- Mass of body 3. -/
  m3 : ℝ
  /-- Strict positivity of mass 1. -/
  hm1 : 0 < m1
  /-- Strict positivity of mass 2. -/
  hm2 : 0 < m2
  /-- Strict positivity of mass 3. -/
  hm3 : 0 < m3

/-- Total mass `m1 + m2 + m3`. -/
def Masses.M (m : Masses) : ℝ := m.m1 + m.m2 + m.m3

theorem Masses.M_pos (m : Masses) : 0 < m.M := by
  unfold Masses.M; linarith [m.hm1, m.hm2, m.hm3]

/-- Instantaneous planar three-body phase state. -/
structure State3 where
  /-- Position of body 1. -/
  q1 : Vec2 ℝ
  /-- Position of body 2. -/
  q2 : Vec2 ℝ
  /-- Position of body 3. -/
  q3 : Vec2 ℝ
  /-- Momentum of body 1. -/
  p1 : Vec2 ℝ
  /-- Momentum of body 2. -/
  p2 : Vec2 ℝ
  /-- Momentum of body 3. -/
  p3 : Vec2 ℝ

/-- Pairwise Euclidean distance `||b - a||`. -/
noncomputable def dist2 (a b : Vec2 ℝ) : ℝ :=
  Real.sqrt ((b.x - a.x) ^ 2 + (b.y - a.y) ^ 2)

/-- Pairwise squared Euclidean distance `||b - a||^2`. -/
def distSq (a b : Vec2 ℝ) : ℝ :=
  (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2

theorem distSq_nonneg (a b : Vec2 ℝ) : 0 ≤ distSq a b := by
  unfold distSq; positivity

theorem dist2_sq (a b : Vec2 ℝ) : dist2 a b ^ 2 = distSq a b :=
  Real.sq_sqrt (distSq_nonneg a b)

/-- Collision-free configuration predicate. -/
def CollisionFree (s : State3) : Prop :=
  0 < distSq s.q1 s.q2 ∧ 0 < distSq s.q1 s.q3 ∧ 0 < distSq s.q2 s.q3

/-- Total linear momentum x-component. -/
def linMomX (s : State3) : ℝ := s.p1.x + s.p2.x + s.p3.x

/-- Total linear momentum y-component. -/
def linMomY (s : State3) : ℝ := s.p1.y + s.p2.y + s.p3.y

/-- Scalar total angular momentum. -/
def angMom (s : State3) : ℝ :=
  s.q1.cross s.p1 + s.q2.cross s.p2 + s.q3.cross s.p3

/-- Polar moment of inertia `I = sum m_i ||q_i||^2`. -/
def inertia (m : Masses) (s : State3) : ℝ :=
  m.m1 * s.q1.normSq + m.m2 * s.q2.normSq + m.m3 * s.q3.normSq

/-- Virial quantity `G_v = sum q_i . p_i` (`I' = 2 G_v`). -/
def virialG (s : State3) : ℝ :=
  s.q1.dot s.p1 + s.q2.dot s.p2 + s.q3.dot s.p3

/-- Kinetic energy `T = sum ||p_i||^2 / (2 m_i)`. -/
noncomputable def kineticE (m : Masses) (s : State3) : ℝ :=
  s.p1.normSq / (2 * m.m1) + s.p2.normSq / (2 * m.m2) + s.p3.normSq / (2 * m.m3)

/-- Newtonian force potential `U = sum_{i<j} m_i m_j / r_{ij}`. -/
noncomputable def potentialU (m : Masses) (s : State3) : ℝ :=
  m.m1 * m.m2 / dist2 s.q1 s.q2 +
    m.m1 * m.m3 / dist2 s.q1 s.q3 +
    m.m2 * m.m3 / dist2 s.q2 s.q3

/-- Total Hamiltonian energy `H = T - U`. -/
noncomputable def hamiltonianH (m : Masses) (s : State3) : ℝ :=
  kineticE m s - potentialU m s

/-- Pairwise central force coefficient `m_i m_j / r_{ij}^3`. -/
noncomputable def pairCoeff (mi mj : ℝ) (a b : Vec2 ℝ) : ℝ :=
  mi * mj / (dist2 a b ^ 3)

/-- Gravitational force exerted on body 1 by bodies 2 and 3. -/
noncomputable def force1 (m : Masses) (s : State3) : Vec2 ℝ :=
  let c12 := pairCoeff m.m1 m.m2 s.q1 s.q2
  let c13 := pairCoeff m.m1 m.m3 s.q1 s.q3
  ⟨c12 * (s.q2.x - s.q1.x) + c13 * (s.q3.x - s.q1.x),
    c12 * (s.q2.y - s.q1.y) + c13 * (s.q3.y - s.q1.y)⟩

/-- Gravitational force exerted on body 2 by bodies 1 and 3. -/
noncomputable def force2 (m : Masses) (s : State3) : Vec2 ℝ :=
  let c12 := pairCoeff m.m1 m.m2 s.q1 s.q2
  let c23 := pairCoeff m.m2 m.m3 s.q2 s.q3
  ⟨c12 * (s.q1.x - s.q2.x) + c23 * (s.q3.x - s.q2.x),
    c12 * (s.q1.y - s.q2.y) + c23 * (s.q3.y - s.q2.y)⟩

/-- Gravitational force exerted on body 3 by bodies 1 and 2. -/
noncomputable def force3 (m : Masses) (s : State3) : Vec2 ℝ :=
  let c13 := pairCoeff m.m1 m.m3 s.q1 s.q3
  let c23 := pairCoeff m.m2 m.m3 s.q2 s.q3
  ⟨c13 * (s.q1.x - s.q3.x) + c23 * (s.q2.x - s.q3.x),
    c13 * (s.q1.y - s.q3.y) + c23 * (s.q2.y - s.q3.y)⟩

/-- Newton's third law: total internal gravitational force vanishes identically. -/
theorem total_force_zero (m : Masses) (s : State3) :
    (force1 m s).x + (force2 m s).x + (force3 m s).x = 0 ∧
      (force1 m s).y + (force2 m s).y + (force3 m s).y = 0 := by
  unfold force1 force2 force3
  exact ⟨by ring, by ring⟩

/-- Total internal gravitational torque vanishes identically for any central pairwise law. -/
theorem total_torque_zero (m : Masses) (s : State3) :
    s.q1.cross (force1 m s) + s.q2.cross (force2 m s) + s.q3.cross (force3 m s) = 0 := by
  unfold force1 force2 force3 Vec2.cross
  ring

/-- Central-force version of total force vanishing for arbitrary pair coefficients. -/
theorem central_force_sum_zero (c12 c13 c23 : ℝ) (q1 q2 q3 : Vec2 ℝ) :
    (c12 * (q2.x - q1.x) + c13 * (q3.x - q1.x)) +
      (c12 * (q1.x - q2.x) + c23 * (q3.x - q2.x)) +
      (c13 * (q1.x - q3.x) + c23 * (q2.x - q3.x)) = 0 ∧
    (c12 * (q2.y - q1.y) + c13 * (q3.y - q1.y)) +
      (c12 * (q1.y - q2.y) + c23 * (q3.y - q2.y)) +
      (c13 * (q1.y - q3.y) + c23 * (q2.y - q3.y)) = 0 :=
  ⟨by ring, by ring⟩

/-- Central-force version of total torque vanishing for arbitrary pair coefficients. -/
theorem central_torque_zero (c12 c13 c23 : ℝ) (q1 q2 q3 : Vec2 ℝ) :
    (q1.x * (c12 * (q2.y - q1.y) + c13 * (q3.y - q1.y)) -
        q1.y * (c12 * (q2.x - q1.x) + c13 * (q3.x - q1.x))) +
      (q2.x * (c12 * (q1.y - q2.y) + c23 * (q3.y - q2.y)) -
        q2.y * (c12 * (q1.x - q2.x) + c23 * (q3.x - q2.x))) +
      (q3.x * (c13 * (q1.y - q3.y) + c23 * (q2.y - q3.y)) -
        q3.y * (c13 * (q1.x - q3.x) + c23 * (q2.x - q3.x))) = 0 := by
  ring

/-- Euler homogeneity of the Newtonian potential: `sum q_i . F_i = -U`. -/
theorem euler_homogeneity_U (m : Masses) (s : State3) (hcf : CollisionFree s) :
    s.q1.dot (force1 m s) + s.q2.dot (force2 m s) + s.q3.dot (force3 m s) =
      -potentialU m s := by
  rcases hcf with ⟨h12, h13, h23⟩
  have hr12 : 0 < dist2 s.q1 s.q2 := Real.sqrt_pos.mpr h12
  have hr13 : 0 < dist2 s.q1 s.q3 := Real.sqrt_pos.mpr h13
  have hr23 : 0 < dist2 s.q2 s.q3 := Real.sqrt_pos.mpr h23
  have hsq12 : (s.q2.x - s.q1.x) ^ 2 + (s.q2.y - s.q1.y) ^ 2 = dist2 s.q1 s.q2 ^ 2 :=
    (dist2_sq s.q1 s.q2).symm
  have hsq13 : (s.q3.x - s.q1.x) ^ 2 + (s.q3.y - s.q1.y) ^ 2 = dist2 s.q1 s.q3 ^ 2 :=
    (dist2_sq s.q1 s.q3).symm
  have hsq23 : (s.q3.x - s.q2.x) ^ 2 + (s.q3.y - s.q2.y) ^ 2 = dist2 s.q2 s.q3 ^ 2 :=
    (dist2_sq s.q2 s.q3).symm
  unfold Vec2.dot force1 force2 force3 pairCoeff potentialU
  have hgroup :
      (s.q1.x * (m.m1 * m.m2 / dist2 s.q1 s.q2 ^ 3 * (s.q2.x - s.q1.x) +
          m.m1 * m.m3 / dist2 s.q1 s.q3 ^ 3 * (s.q3.x - s.q1.x)) +
        s.q1.y * (m.m1 * m.m2 / dist2 s.q1 s.q2 ^ 3 * (s.q2.y - s.q1.y) +
          m.m1 * m.m3 / dist2 s.q1 s.q3 ^ 3 * (s.q3.y - s.q1.y))) +
      (s.q2.x * (m.m1 * m.m2 / dist2 s.q1 s.q2 ^ 3 * (s.q1.x - s.q2.x) +
          m.m2 * m.m3 / dist2 s.q2 s.q3 ^ 3 * (s.q3.x - s.q2.x)) +
        s.q2.y * (m.m1 * m.m2 / dist2 s.q1 s.q2 ^ 3 * (s.q1.y - s.q2.y) +
          m.m2 * m.m3 / dist2 s.q2 s.q3 ^ 3 * (s.q3.y - s.q2.y))) +
      (s.q3.x * (m.m1 * m.m3 / dist2 s.q1 s.q3 ^ 3 * (s.q1.x - s.q3.x) +
          m.m2 * m.m3 / dist2 s.q2 s.q3 ^ 3 * (s.q2.x - s.q3.x)) +
        s.q3.y * (m.m1 * m.m3 / dist2 s.q1 s.q3 ^ 3 * (s.q1.y - s.q3.y) +
          m.m2 * m.m3 / dist2 s.q2 s.q3 ^ 3 * (s.q2.y - s.q3.y))) =
      -(m.m1 * m.m2 / dist2 s.q1 s.q2 ^ 3) *
          ((s.q2.x - s.q1.x) ^ 2 + (s.q2.y - s.q1.y) ^ 2) -
        (m.m1 * m.m3 / dist2 s.q1 s.q3 ^ 3) *
          ((s.q3.x - s.q1.x) ^ 2 + (s.q3.y - s.q1.y) ^ 2) -
        (m.m2 * m.m3 / dist2 s.q2 s.q3 ^ 3) *
          ((s.q3.x - s.q2.x) ^ 2 + (s.q3.y - s.q2.y) ^ 2) := by ring
  rw [hgroup, hsq12, hsq13, hsq23]
  field_simp [ne_of_gt hr12, ne_of_gt hr13, ne_of_gt hr23]
  ring

/-- Instantaneous power-work identity: `sum (p_i / m_i) . F_i` equals `dU/dt`. -/
theorem pair_inv_dist_hasDerivAt {a b : ℝ → Vec2 ℝ} {da db : Vec2 ℝ} {t : ℝ}
    (hax : HasDerivAt (fun τ => (a τ).x) da.x t)
    (hay : HasDerivAt (fun τ => (a τ).y) da.y t)
    (hbx : HasDerivAt (fun τ => (b τ).x) db.x t)
    (hby : HasDerivAt (fun τ => (b τ).y) db.y t)
    (hpos : 0 < distSq (a t) (b t)) :
    HasDerivAt (fun τ => 1 / dist2 (a τ) (b τ))
      (-(((b t).x - (a t).x) * (db.x - da.x) + ((b t).y - (a t).y) * (db.y - da.y)) /
        dist2 (a t) (b t) ^ 3) t := by
  have hdx : HasDerivAt (fun τ => (b τ).x - (a τ).x) (db.x - da.x) t := hbx.sub hax
  have hdy : HasDerivAt (fun τ => (b τ).y - (a τ).y) (db.y - da.y) t := hby.sub hay
  have hsq : HasDerivAt (fun τ => distSq (a τ) (b τ))
      (2 * ((b t).x - (a t).x) * (db.x - da.x) +
        2 * ((b t).y - (a t).y) * (db.y - da.y)) t := by
    unfold distSq
    have hx2 := hdx.pow 2
    have hy2 := hdy.pow 2
    convert hx2.add hy2 using 1
    ring
  have hrt : HasDerivAt (fun τ => dist2 (a τ) (b τ))
      ((2 * ((b t).x - (a t).x) * (db.x - da.x) +
        2 * ((b t).y - (a t).y) * (db.y - da.y)) / (2 * dist2 (a t) (b t))) t := by
    unfold dist2
    have hs := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp t hsq
    unfold distSq at hs
    refine hs.congr_deriv ?_
    ring
  have hrpos : 0 < dist2 (a t) (b t) := Real.sqrt_pos.mpr hpos
  have hinv := hrt.inv (ne_of_gt hrpos)
  have heq : (fun τ => 1 / dist2 (a τ) (b τ)) = fun τ => (dist2 (a τ) (b τ))⁻¹ := by
    ext τ; simp [one_div]
  rw [heq]
  convert hinv using 1
  field_simp [ne_of_gt hrpos]

/-- Planar three-body ODE predicate at time `t`. -/
structure IsThreeBodyDeriv (m : Masses) (γ : ℝ → State3) (t : ℝ) : Prop where
  /-- Derivative of `q1.x`. -/
  dq1x : HasDerivAt (fun τ => (γ τ).q1.x) ((γ t).p1.x / m.m1) t
  /-- Derivative of `q1.y`. -/
  dq1y : HasDerivAt (fun τ => (γ τ).q1.y) ((γ t).p1.y / m.m1) t
  /-- Derivative of `q2.x`. -/
  dq2x : HasDerivAt (fun τ => (γ τ).q2.x) ((γ t).p2.x / m.m2) t
  /-- Derivative of `q2.y`. -/
  dq2y : HasDerivAt (fun τ => (γ τ).q2.y) ((γ t).p2.y / m.m2) t
  /-- Derivative of `q3.x`. -/
  dq3x : HasDerivAt (fun τ => (γ τ).q3.x) ((γ t).p3.x / m.m3) t
  /-- Derivative of `q3.y`. -/
  dq3y : HasDerivAt (fun τ => (γ τ).q3.y) ((γ t).p3.y / m.m3) t
  /-- Derivative of `p1.x`. -/
  dp1x : HasDerivAt (fun τ => (γ τ).p1.x) (force1 m (γ t)).x t
  /-- Derivative of `p1.y`. -/
  dp1y : HasDerivAt (fun τ => (γ τ).p1.y) (force1 m (γ t)).y t
  /-- Derivative of `p2.x`. -/
  dp2x : HasDerivAt (fun τ => (γ τ).p2.x) (force2 m (γ t)).x t
  /-- Derivative of `p2.y`. -/
  dp2y : HasDerivAt (fun τ => (γ τ).p2.y) (force2 m (γ t)).y t
  /-- Derivative of `p3.x`. -/
  dp3x : HasDerivAt (fun τ => (γ τ).p3.x) (force3 m (γ t)).x t
  /-- Derivative of `p3.y`. -/
  dp3y : HasDerivAt (fun τ => (γ τ).p3.y) (force3 m (γ t)).y t

/-- Conservation of linear momentum, angular momentum, and total Hamiltonian energy. -/
theorem thm_conserved_invariants {m : Masses} {γ : ℝ → State3} {t : ℝ}
    (hode : IsThreeBodyDeriv m γ t) (hcf : CollisionFree (γ t)) :
    HasDerivAt (fun τ => linMomX (γ τ)) 0 t ∧
      HasDerivAt (fun τ => linMomY (γ τ)) 0 t ∧
      HasDerivAt (fun τ => angMom (γ τ)) 0 t ∧
      HasDerivAt (fun τ => hamiltonianH m (γ τ)) 0 t := by
  have ⟨hfx, hfy⟩ := total_force_zero m (γ t)
  have htorq := total_torque_zero m (γ t)
  have hPx : HasDerivAt (fun τ => linMomX (γ τ)) 0 t := by
    unfold linMomX
    convert (hode.dp1x.add hode.dp2x).add hode.dp3x using 1
    linarith
  have hPy : HasDerivAt (fun τ => linMomY (γ τ)) 0 t := by
    unfold linMomY
    convert (hode.dp1y.add hode.dp2y).add hode.dp3y using 1
    linarith
  have hL : HasDerivAt (fun τ => angMom (γ τ)) 0 t := by
    unfold angMom Vec2.cross
    have h1 := (hode.dq1x.mul hode.dp1y).sub (hode.dq1y.mul hode.dp1x)
    have h2 := (hode.dq2x.mul hode.dp2y).sub (hode.dq2y.mul hode.dp2x)
    have h3 := (hode.dq3x.mul hode.dp3y).sub (hode.dq3y.mul hode.dp3x)
    convert (h1.add h2).add h3 using 1
    unfold Vec2.cross at htorq
    have hm1 : (γ t).p1.x / m.m1 * (γ t).p1.y - (γ t).p1.y / m.m1 * (γ t).p1.x = 0 := by ring
    have hm2 : (γ t).p2.x / m.m2 * (γ t).p2.y - (γ t).p2.y / m.m2 * (γ t).p2.x = 0 := by ring
    have hm3 : (γ t).p3.x / m.m3 * (γ t).p3.y - (γ t).p3.y / m.m3 * (γ t).p3.x = 0 := by ring
    linarith
  have hT : HasDerivAt (fun τ => kineticE m (γ τ))
      (((γ t).p1.x / m.m1) * (force1 m (γ t)).x + ((γ t).p1.y / m.m1) * (force1 m (γ t)).y +
       ((γ t).p2.x / m.m2) * (force2 m (γ t)).x + ((γ t).p2.y / m.m2) * (force2 m (γ t)).y +
       ((γ t).p3.x / m.m3) * (force3 m (γ t)).x + ((γ t).p3.y / m.m3) * (force3 m (γ t)).y) t := by
    have h1 := ((hode.dp1x.mul hode.dp1x).add (hode.dp1y.mul hode.dp1y)).div_const (2 * m.m1)
    have h2 := ((hode.dp2x.mul hode.dp2x).add (hode.dp2y.mul hode.dp2y)).div_const (2 * m.m2)
    have h3 := ((hode.dp3x.mul hode.dp3x).add (hode.dp3y.mul hode.dp3y)).div_const (2 * m.m3)
    have heq : (fun τ => kineticE m (γ τ)) = fun τ =>
        ((γ τ).p1.x * (γ τ).p1.x + (γ τ).p1.y * (γ τ).p1.y) / (2 * m.m1) +
        ((γ τ).p2.x * (γ τ).p2.x + (γ τ).p2.y * (γ τ).p2.y) / (2 * m.m2) +
        ((γ τ).p3.x * (γ τ).p3.x + (γ τ).p3.y * (γ τ).p3.y) / (2 * m.m3) := rfl
    rw [heq]
    convert (h1.add h2).add h3 using 1
    field_simp [ne_of_gt m.hm1, ne_of_gt m.hm2, ne_of_gt m.hm3]
    ring
  rcases hcf with ⟨h12, h13, h23⟩
  have hu12 := (pair_inv_dist_hasDerivAt (a := fun τ => (γ τ).q1) (b := fun τ => (γ τ).q2)
    (da := ⟨(γ t).p1.x / m.m1, (γ t).p1.y / m.m1⟩) (db := ⟨(γ t).p2.x / m.m2, (γ t).p2.y / m.m2⟩)
    hode.dq1x hode.dq1y hode.dq2x hode.dq2y h12).const_mul (m.m1 * m.m2)
  have hu13 := (pair_inv_dist_hasDerivAt (a := fun τ => (γ τ).q1) (b := fun τ => (γ τ).q3)
    (da := ⟨(γ t).p1.x / m.m1, (γ t).p1.y / m.m1⟩) (db := ⟨(γ t).p3.x / m.m3, (γ t).p3.y / m.m3⟩)
    hode.dq1x hode.dq1y hode.dq3x hode.dq3y h13).const_mul (m.m1 * m.m3)
  have hu23 := (pair_inv_dist_hasDerivAt (a := fun τ => (γ τ).q2) (b := fun τ => (γ τ).q3)
    (da := ⟨(γ t).p2.x / m.m2, (γ t).p2.y / m.m2⟩) (db := ⟨(γ t).p3.x / m.m3, (γ t).p3.y / m.m3⟩)
    hode.dq2x hode.dq2y hode.dq3x hode.dq3y h23).const_mul (m.m2 * m.m3)
  have hU : HasDerivAt (fun τ => potentialU m (γ τ))
      (((γ t).p1.x / m.m1) * (force1 m (γ t)).x + ((γ t).p1.y / m.m1) * (force1 m (γ t)).y +
       ((γ t).p2.x / m.m2) * (force2 m (γ t)).x + ((γ t).p2.y / m.m2) * (force2 m (γ t)).y +
       ((γ t).p3.x / m.m3) * (force3 m (γ t)).x + ((γ t).p3.y / m.m3) * (force3 m (γ t)).y) t := by
    have hUeq : (fun τ => potentialU m (γ τ)) = fun τ =>
        m.m1 * m.m2 * (1 / dist2 (γ τ).q1 (γ τ).q2) +
        m.m1 * m.m3 * (1 / dist2 (γ τ).q1 (γ τ).q3) +
        m.m2 * m.m3 * (1 / dist2 (γ τ).q2 (γ τ).q3) := by
      ext τ; unfold potentialU; ring
    rw [hUeq]
    convert (hu12.add hu13).add hu23 using 1
    unfold force1 force2 force3 pairCoeff
    ring
  have hH : HasDerivAt (fun τ => hamiltonianH m (γ τ)) 0 t := by
    unfold hamiltonianH
    convert hT.sub hU using 1
    ring
  exact ⟨hPx, hPy, hL, hH⟩

/-- Center-of-mass Jacobi reduced mass `μ1 = m1 m2 / (m1 + m2)`. -/
noncomputable def mu1 (m : Masses) : ℝ := m.m1 * m.m2 / (m.m1 + m.m2)

/-- Center-of-mass Jacobi reduced mass `μ2 = m3 (m1 + m2) / M`. -/
noncomputable def mu2 (m : Masses) : ℝ := m.m3 * (m.m1 + m.m2) / m.M

theorem mu1_pos (m : Masses) : 0 < mu1 m := by
  unfold mu1; have := m.hm1; have := m.hm2; positivity

theorem mu2_pos (m : Masses) : 0 < mu2 m := by
  unfold mu2; have := m.hm1; have := m.hm2; have := m.hm3; have := m.M_pos; positivity

/-- First mass-weighted Jacobi vector `u = √μ1 (q2 - q1)`. -/
noncomputable def jacobiU (m : Masses) (s : State3) : Vec2 ℝ :=
  let c := Real.sqrt (mu1 m)
  ⟨c * (s.q2.x - s.q1.x), c * (s.q2.y - s.q1.y)⟩

/-- Second mass-weighted Jacobi vector `v = √μ2 (q3 - (m1 q1 + m2 q2)/(m1 + m2))`. -/
noncomputable def jacobiV (m : Masses) (s : State3) : Vec2 ℝ :=
  let c := Real.sqrt (mu2 m)
  let m12 := m.m1 + m.m2
  ⟨c * (s.q3.x - (m.m1 * s.q1.x + m.m2 * s.q2.x) / m12),
    c * (s.q3.y - (m.m1 * s.q1.y + m.m2 * s.q2.y) / m12)⟩

/-- Conjugate Jacobi momentum `p_u = (m1 p2 - m2 p1) / √(m1 m2 (m1 + m2))`. -/
noncomputable def jacobiPu (m : Masses) (s : State3) : Vec2 ℝ :=
  let c := Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2))
  ⟨(m.m1 * s.p2.x - m.m2 * s.p1.x) / c, (m.m1 * s.p2.y - m.m2 * s.p1.y) / c⟩

/-- Conjugate Jacobi momentum `p_v = ((m1 + m2) p3 - m3 (p1 + p2)) / √(m3 (m1 + m2) M)`. -/
noncomputable def jacobiPv (m : Masses) (s : State3) : Vec2 ℝ :=
  let m12 := m.m1 + m.m2
  let c := Real.sqrt (m.m3 * m12 * m.M)
  ⟨(m12 * s.p3.x - m.m3 * (s.p1.x + s.p2.x)) / c,
    (m12 * s.p3.y - m.m3 * (s.p1.y + s.p2.y)) / c⟩

/-- Lagrange's pairwise identity for the polar moment of inertia in the COM frame. -/
theorem lagrange_inertia_pairwise (m : Masses) (s : State3)
    (hcx : m.m1 * s.q1.x + m.m2 * s.q2.x + m.m3 * s.q3.x = 0)
    (hcy : m.m1 * s.q1.y + m.m2 * s.q2.y + m.m3 * s.q3.y = 0) :
    inertia m s = (m.m1 * m.m2 * distSq s.q1 s.q2 +
        m.m1 * m.m3 * distSq s.q1 s.q3 +
        m.m2 * m.m3 * distSq s.q2 s.q3) / m.M := by
  have hM : m.M ≠ 0 := ne_of_gt m.M_pos
  unfold inertia distSq Vec2.normSq
  field_simp [hM]
  have hsub : m.M * (m.m1 * (s.q1.x * s.q1.x + s.q1.y * s.q1.y) +
        m.m2 * (s.q2.x * s.q2.x + s.q2.y * s.q2.y) +
        m.m3 * (s.q3.x * s.q3.x + s.q3.y * s.q3.y)) -
      (m.m1 * m.m2 * ((s.q2.x - s.q1.x) ^ 2 + (s.q2.y - s.q1.y) ^ 2) +
        m.m1 * m.m3 * ((s.q3.x - s.q1.x) ^ 2 + (s.q3.y - s.q1.y) ^ 2) +
        m.m2 * m.m3 * ((s.q3.x - s.q2.x) ^ 2 + (s.q3.y - s.q2.y) ^ 2)) =
      (m.m1 * s.q1.x + m.m2 * s.q2.x + m.m3 * s.q3.x) ^ 2 +
      (m.m1 * s.q1.y + m.m2 * s.q2.y + m.m3 * s.q3.y) ^ 2 := by
    unfold Masses.M; ring
  rw [hcx, hcy] at hsub
  linarith

/-- Full center-of-mass Jacobi coordinate reduction theorem. -/
theorem thm_jacobi_reduction (m : Masses) (s : State3)
    (hcx : m.m1 * s.q1.x + m.m2 * s.q2.x + m.m3 * s.q3.x = 0)
    (hcy : m.m1 * s.q1.y + m.m2 * s.q2.y + m.m3 * s.q3.y = 0)
    (hpx : linMomX s = 0) (hpy : linMomY s = 0) :
    (jacobiU m s).normSq + (jacobiV m s).normSq = inertia m s ∧
      (jacobiPu m s).normSq + (jacobiPv m s).normSq = 2 * kineticE m s ∧
      (jacobiU m s).cross (jacobiPu m s) + (jacobiV m s).cross (jacobiPv m s) = angMom s ∧
      inertia m s = (m.m1 * m.m2 * distSq s.q1 s.q2 +
          m.m1 * m.m3 * distSq s.q1 s.q3 +
          m.m2 * m.m3 * distSq s.q2 s.q3) / m.M := by
  have hm1 := m.hm1
  have hm2 := m.hm2
  have hm3 := m.hm3
  have hm12 : 0 < m.m1 + m.m2 := by linarith
  have hM : 0 < m.M := m.M_pos
  have hI : (jacobiU m s).normSq + (jacobiV m s).normSq = inertia m s := by
    unfold jacobiU jacobiV inertia Vec2.normSq
    have hu : Real.sqrt (mu1 m) ^ 2 = mu1 m := Real.sq_sqrt (le_of_lt (mu1_pos m))
    have hv : Real.sqrt (mu2 m) ^ 2 = mu2 m := Real.sq_sqrt (le_of_lt (mu2_pos m))
    have hfactor :
        Real.sqrt (mu1 m) * (s.q2.x - s.q1.x) * (Real.sqrt (mu1 m) * (s.q2.x - s.q1.x)) +
        Real.sqrt (mu1 m) * (s.q2.y - s.q1.y) * (Real.sqrt (mu1 m) * (s.q2.y - s.q1.y)) +
        (Real.sqrt (mu2 m) * (s.q3.x - (m.m1 * s.q1.x + m.m2 * s.q2.x) / (m.m1 + m.m2)) *
          (Real.sqrt (mu2 m) * (s.q3.x - (m.m1 * s.q1.x + m.m2 * s.q2.x) / (m.m1 + m.m2))) +
         Real.sqrt (mu2 m) * (s.q3.y - (m.m1 * s.q1.y + m.m2 * s.q2.y) / (m.m1 + m.m2)) *
          (Real.sqrt (mu2 m) * (s.q3.y - (m.m1 * s.q1.y + m.m2 * s.q2.y) / (m.m1 + m.m2)))) =
        Real.sqrt (mu1 m) ^ 2 * ((s.q2.x - s.q1.x) ^ 2 + (s.q2.y - s.q1.y) ^ 2) +
        Real.sqrt (mu2 m) ^ 2 *
          ((s.q3.x - (m.m1 * s.q1.x + m.m2 * s.q2.x) / (m.m1 + m.m2)) ^ 2 +
           (s.q3.y - (m.m1 * s.q1.y + m.m2 * s.q2.y) / (m.m1 + m.m2)) ^ 2) := by ring
    rw [hfactor, hu, hv]
    unfold mu1 mu2
    field_simp [ne_of_gt hm12, ne_of_gt hM]
    have hq3x : s.q3.x = -(m.m1 * s.q1.x + m.m2 * s.q2.x) / m.m3 := by
      field_simp [ne_of_gt hm3]; linarith
    have hq3y : s.q3.y = -(m.m1 * s.q1.y + m.m2 * s.q2.y) / m.m3 := by
      field_simp [ne_of_gt hm3]; linarith
    rw [hq3x, hq3y]
    unfold Masses.M
    field_simp [ne_of_gt hm3]
    ring
  have hT : (jacobiPu m s).normSq + (jacobiPv m s).normSq = 2 * kineticE m s := by
    unfold jacobiPu jacobiPv kineticE Vec2.normSq
    have hdu : Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2)) ^ 2 = m.m1 * m.m2 * (m.m1 + m.m2) :=
      Real.sq_sqrt (by positivity)
    have hdv : Real.sqrt (m.m3 * (m.m1 + m.m2) * m.M) ^ 2 = m.m3 * (m.m1 + m.m2) * m.M :=
      Real.sq_sqrt (by positivity)
    have hdv' : Real.sqrt ((m.m1 + m.m2) * m.m3 * m.M) ^ 2 = (m.m1 + m.m2) * m.m3 * m.M :=
      Real.sq_sqrt (by positivity)
    have hcu : 0 < Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2)) := Real.sqrt_pos.mpr (by positivity)
    have hcv : 0 < Real.sqrt (m.m3 * (m.m1 + m.m2) * m.M) := Real.sqrt_pos.mpr (by positivity)
    have hp3x : s.p3.x = -(s.p1.x + s.p2.x) := by unfold linMomX at hpx; linarith
    have hp3y : s.p3.y = -(s.p1.y + s.p2.y) := by unfold linMomY at hpy; linarith
    rw [hp3x, hp3y]
    field_simp [ne_of_gt hcu, ne_of_gt hcv, ne_of_gt hm1, ne_of_gt hm2, ne_of_gt hm3]
    rw [hdu, hdv']
    unfold Masses.M
    ring
  have hL : (jacobiU m s).cross (jacobiPu m s) + (jacobiV m s).cross (jacobiPv m s) =
      angMom s := by
    have hsu : Real.sqrt (mu1 m) / Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2)) =
        1 / (m.m1 + m.m2) := by
      have hd : 0 < m.m1 * m.m2 * (m.m1 + m.m2) := by positivity
      have hsq : Real.sqrt (mu1 m) * (m.m1 + m.m2) = Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2)) := by
        calc Real.sqrt (mu1 m) * (m.m1 + m.m2)
            = Real.sqrt (mu1 m) * Real.sqrt ((m.m1 + m.m2) ^ 2) := by
              rw [Real.sqrt_sq (le_of_lt hm12)]
          _ = Real.sqrt (mu1 m * (m.m1 + m.m2) ^ 2) :=
              (Real.sqrt_mul (le_of_lt (mu1_pos m)) _).symm
          _ = Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2)) := by
              congr 1; unfold mu1; field_simp [ne_of_gt hm12]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hd), ne_of_gt hm12]
      linarith
    have hsv : Real.sqrt (mu2 m) / Real.sqrt (m.m3 * (m.m1 + m.m2) * m.M) = 1 / m.M := by
      have hd : 0 < m.m3 * (m.m1 + m.m2) * m.M := by positivity
      have hsq : Real.sqrt (mu2 m) * m.M = Real.sqrt (m.m3 * (m.m1 + m.m2) * m.M) := by
        calc Real.sqrt (mu2 m) * m.M
            = Real.sqrt (mu2 m) * Real.sqrt (m.M ^ 2) := by
              rw [Real.sqrt_sq (le_of_lt hM)]
          _ = Real.sqrt (mu2 m * m.M ^ 2) :=
              (Real.sqrt_mul (le_of_lt (mu2_pos m)) _).symm
          _ = Real.sqrt (m.m3 * (m.m1 + m.m2) * m.M) := by
              congr 1; unfold mu2; field_simp [ne_of_gt hM]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hd), ne_of_gt hM]
      linarith
    unfold jacobiU jacobiV jacobiPu jacobiPv angMom Vec2.cross
    have hrew :
        Real.sqrt (mu1 m) * (s.q2.x - s.q1.x) *
            ((m.m1 * s.p2.y - m.m2 * s.p1.y) / Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2))) -
          Real.sqrt (mu1 m) * (s.q2.y - s.q1.y) *
            ((m.m1 * s.p2.x - m.m2 * s.p1.x) / Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2))) +
        (Real.sqrt (mu2 m) * (s.q3.x - (m.m1 * s.q1.x + m.m2 * s.q2.x) / (m.m1 + m.m2)) *
            (((m.m1 + m.m2) * s.p3.y - m.m3 * (s.p1.y + s.p2.y)) /
              Real.sqrt (m.m3 * (m.m1 + m.m2) * m.M)) -
          Real.sqrt (mu2 m) * (s.q3.y - (m.m1 * s.q1.y + m.m2 * s.q2.y) / (m.m1 + m.m2)) *
            (((m.m1 + m.m2) * s.p3.x - m.m3 * (s.p1.x + s.p2.x)) /
              Real.sqrt (m.m3 * (m.m1 + m.m2) * m.M))) =
        (Real.sqrt (mu1 m) / Real.sqrt (m.m1 * m.m2 * (m.m1 + m.m2))) *
          ((s.q2.x - s.q1.x) * (m.m1 * s.p2.y - m.m2 * s.p1.y) -
           (s.q2.y - s.q1.y) * (m.m1 * s.p2.x - m.m2 * s.p1.x)) +
        (Real.sqrt (mu2 m) / Real.sqrt (m.m3 * (m.m1 + m.m2) * m.M)) *
          ((s.q3.x - (m.m1 * s.q1.x + m.m2 * s.q2.x) / (m.m1 + m.m2)) *
              ((m.m1 + m.m2) * s.p3.y - m.m3 * (s.p1.y + s.p2.y)) -
           (s.q3.y - (m.m1 * s.q1.y + m.m2 * s.q2.y) / (m.m1 + m.m2)) *
              ((m.m1 + m.m2) * s.p3.x - m.m3 * (s.p1.x + s.p2.x))) := by ring
    rw [hrew, hsu, hsv]
    have hp3x : s.p3.x = -(s.p1.x + s.p2.x) := by unfold linMomX at hpx; linarith
    have hp3y : s.p3.y = -(s.p1.y + s.p2.y) := by unfold linMomY at hpy; linarith
    rw [hp3x, hp3y]
    have hq3x : m.m3 * s.q3.x = -(m.m1 * s.q1.x + m.m2 * s.q2.x) := by linarith
    have hq3y : m.m3 * s.q3.y = -(m.m1 * s.q1.y + m.m2 * s.q2.y) := by linarith
    field_simp [ne_of_gt hm12, ne_of_gt hM]
    unfold Masses.M
    linear_combination 0 * hcx
  exact ⟨hI, hT, hL, lagrange_inertia_pairwise m s hcx hcy⟩

/-- Lagrange-Jacobi virial identity: `I' = 2 G_v` and `G_v' = 2T - U = 2H + U`
(so `I'' = 4H + 2U = 2T + 2H = 4T - 2U`). -/
theorem thm_lagrange_jacobi {m : Masses} {γ : ℝ → State3} {t : ℝ}
    (hode : IsThreeBodyDeriv m γ t) (hcf : CollisionFree (γ t)) :
    HasDerivAt (fun τ => inertia m (γ τ)) (2 * virialG (γ t)) t ∧
      HasDerivAt (fun τ => 2 * virialG (γ τ)) (4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t))
        t ∧
      4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t) =
        2 * kineticE m (γ t) + 2 * hamiltonianH m (γ t) ∧
      2 * kineticE m (γ t) + 2 * hamiltonianH m (γ t) =
        4 * kineticE m (γ t) - 2 * potentialU m (γ t) ∧
      (γ t).q1.dot (force1 m (γ t)) + (γ t).q2.dot (force2 m (γ t)) +
        (γ t).q3.dot (force3 m (γ t)) = -potentialU m (γ t) := by
  have heul := euler_homogeneity_U m (γ t) hcf
  have hI' : HasDerivAt (fun τ => inertia m (γ τ)) (2 * virialG (γ t)) t := by
    have h1 := ((hode.dq1x.mul hode.dq1x).add (hode.dq1y.mul hode.dq1y)).const_mul m.m1
    have h2 := ((hode.dq2x.mul hode.dq2x).add (hode.dq2y.mul hode.dq2y)).const_mul m.m2
    have h3 := ((hode.dq3x.mul hode.dq3x).add (hode.dq3y.mul hode.dq3y)).const_mul m.m3
    have heq : (fun τ => inertia m (γ τ)) = fun τ =>
        m.m1 * ((γ τ).q1.x * (γ τ).q1.x + (γ τ).q1.y * (γ τ).q1.y) +
        m.m2 * ((γ τ).q2.x * (γ τ).q2.x + (γ τ).q2.y * (γ τ).q2.y) +
        m.m3 * ((γ τ).q3.x * (γ τ).q3.x + (γ τ).q3.y * (γ τ).q3.y) := rfl
    rw [heq]
    convert (h1.add h2).add h3 using 1
    unfold virialG Vec2.dot
    field_simp [ne_of_gt m.hm1, ne_of_gt m.hm2, ne_of_gt m.hm3]
    ring
  have hG' : HasDerivAt (fun τ => 2 * virialG (γ τ))
      (4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t)) t := by
    unfold virialG Vec2.dot
    have h1 := (hode.dq1x.mul hode.dp1x).add (hode.dq1y.mul hode.dp1y)
    have h2 := (hode.dq2x.mul hode.dp2x).add (hode.dq2y.mul hode.dp2y)
    have h3 := (hode.dq3x.mul hode.dp3x).add (hode.dq3y.mul hode.dp3y)
    convert ((h1.add h2).add h3).const_mul 2 using 1
    unfold Vec2.dot at heul
    unfold hamiltonianH kineticE Vec2.normSq
    have hkin :
        ((γ t).p1.x / m.m1) * (γ t).p1.x + ((γ t).p1.y / m.m1) * (γ t).p1.y +
        (((γ t).p2.x / m.m2) * (γ t).p2.x + ((γ t).p2.y / m.m2) * (γ t).p2.y) +
        (((γ t).p3.x / m.m3) * (γ t).p3.x + ((γ t).p3.y / m.m3) * (γ t).p3.y) =
        2 * (((γ t).p1.x * (γ t).p1.x + (γ t).p1.y * (γ t).p1.y) / (2 * m.m1) +
             ((γ t).p2.x * (γ t).p2.x + (γ t).p2.y * (γ t).p2.y) / (2 * m.m2) +
             ((γ t).p3.x * (γ t).p3.x + (γ t).p3.y * (γ t).p3.y) / (2 * m.m3)) := by ring
    linarith
  have h1 : 4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t) =
      2 * kineticE m (γ t) + 2 * hamiltonianH m (γ t) := by
    unfold hamiltonianH; ring
  have h2 : 2 * kineticE m (γ t) + 2 * hamiltonianH m (γ t) =
      4 * kineticE m (γ t) - 2 * potentialU m (γ t) := by
    unfold hamiltonianH; ring
  exact ⟨hI', hG', h1, h2, heul⟩

end

end BotgeOrbitalLean
