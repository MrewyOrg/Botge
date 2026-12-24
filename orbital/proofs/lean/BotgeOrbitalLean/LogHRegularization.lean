/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.JacobiInvariants

/-!
# Mikkola-Tanikawa logarithmic Hamiltonian (LogH) regularization

Formalizes the separable logarithmic Hamiltonian
`Λ(q, p) = A(p) - B(q) = log(T(p) - E0) - log U(q)`
on the domain `T(p) > E0`, `U(q) > 0`:
* exact separability into a momentum-only term `A(p)` and a position-only term `B(q)`;
* invariance of the zero level set `Λ(q, p) = 0 ↔ H(q, p) = E0`;
* exact orbital equivalence to unsoftened Newtonian gravity with time transformation
  `dt / ds = 1 / U(q) = 1 / (T(p) - E0)`;
* conservation of `Λ` along every LogH trajectory.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Momentum-only logarithmic kinetic term `A(p) = log(T(p) - E0)`. -/
noncomputable def logHA (m : Masses) (E0 : ℝ) (s : State3) : ℝ :=
  Real.log (kineticE m s - E0)

/-- Position-only logarithmic potential term `B(q) = log U(q)`. -/
noncomputable def logHB (m : Masses) (s : State3) : ℝ :=
  Real.log (potentialU m s)

/-- Separable Mikkola-Tanikawa logarithmic Hamiltonian `Λ = A(p) - B(q)`. -/
noncomputable def logH (m : Masses) (E0 : ℝ) (s : State3) : ℝ :=
  logHA m E0 s - logHB m s

/-- Zero level set characterization: on `T > E0, U > 0`, `Λ = 0 ↔ H = E0`. -/
theorem logH_eq_zero_iff (m : Masses) (E0 : ℝ) (s : State3)
    (hT : 0 < kineticE m s - E0) (hU : 0 < potentialU m s) :
    logH m E0 s = 0 ↔ hamiltonianH m s = E0 := by
  unfold logH logHA logHB hamiltonianH
  constructor
  · intro h
    have heq : Real.log (kineticE m s - E0) = Real.log (potentialU m s) := by linarith
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hT) (Set.mem_Ioi.mpr hU) heq
    linarith
  · intro h
    have heq : kineticE m s - E0 = potentialU m s := by linarith
    rw [heq]; ring

/-- LogH equations of motion in fictitious time `s` coupled with physical time `t(s)`. -/
structure IsLogHDeriv (m : Masses) (E0 : ℝ) (γ : ℝ → State3) (physT : ℝ → ℝ) (s : ℝ) : Prop where
  /-- Time transformation `dt/ds = 1 / (T - E0)`. -/
  dt : HasDerivAt physT (1 / (kineticE m (γ s) - E0)) s
  /-- Drift `dq1.x / ds`. -/
  dq1x : HasDerivAt (fun τ => (γ τ).q1.x) ((γ s).p1.x / m.m1 / (kineticE m (γ s) - E0)) s
  /-- Drift `dq1.y / ds`. -/
  dq1y : HasDerivAt (fun τ => (γ τ).q1.y) ((γ s).p1.y / m.m1 / (kineticE m (γ s) - E0)) s
  /-- Drift `dq2.x / ds`. -/
  dq2x : HasDerivAt (fun τ => (γ τ).q2.x) ((γ s).p2.x / m.m2 / (kineticE m (γ s) - E0)) s
  /-- Drift `dq2.y / ds`. -/
  dq2y : HasDerivAt (fun τ => (γ τ).q2.y) ((γ s).p2.y / m.m2 / (kineticE m (γ s) - E0)) s
  /-- Drift `dq3.x / ds`. -/
  dq3x : HasDerivAt (fun τ => (γ τ).q3.x) ((γ s).p3.x / m.m3 / (kineticE m (γ s) - E0)) s
  /-- Drift `dq3.y / ds`. -/
  dq3y : HasDerivAt (fun τ => (γ s |> fun _ => (γ τ).q3.y))
    ((γ s).p3.y / m.m3 / (kineticE m (γ s) - E0)) s
  /-- Kick `dp1.x / ds`. -/
  dp1x : HasDerivAt (fun τ => (γ τ).p1.x) ((force1 m (γ s)).x / potentialU m (γ s)) s
  /-- Kick `dp1.y / ds`. -/
  dp1y : HasDerivAt (fun τ => (γ τ).p1.y) ((force1 m (γ s)).y / potentialU m (γ s)) s
  /-- Kick `dp2.x / ds`. -/
  dp2x : HasDerivAt (fun τ => (γ τ).p2.x) ((force2 m (γ s)).x / potentialU m (γ s)) s
  /-- Kick `dp2.y / ds`. -/
  dp2y : HasDerivAt (fun τ => (γ τ).p2.y) ((force2 m (γ s)).y / potentialU m (γ s)) s
  /-- Kick `dp3.x / ds`. -/
  dp3x : HasDerivAt (fun τ => (γ τ).p3.x) ((force3 m (γ s)).x / potentialU m (γ s)) s
  /-- Kick `dp3.y / ds`. -/
  dp3y : HasDerivAt (fun τ => (γ τ).p3.y) ((force3 m (γ s)).y / potentialU m (γ s)) s

/-- Equivalence theorem for the Mikkola-Tanikawa LogH system (`thm:logh-equivalence`):
along `Λ = 0` (`T - E0 = U > 0`), `Λ` is conserved (`dΛ/ds = 0`), linear and angular momenta
are conserved, and dividing every fictitious-time derivative by `dt/ds = 1 / U` recovers the
exact unsoftened Newtonian three-body vector field. -/
theorem thm_logh_equivalence {m : Masses} {E0 : ℝ} {γ : ℝ → State3} {physT : ℝ → ℝ} {s : ℝ}
    (hlog : IsLogHDeriv m E0 γ physT s) (hcf : CollisionFree (γ s))
    (hT : 0 < kineticE m (γ s) - E0) (hU : 0 < potentialU m (γ s))
    (hzero : logH m E0 (γ s) = 0) :
    let dt := 1 / potentialU m (γ s)
    let f1 := force1 m (γ s)
    let f2 := force2 m (γ s)
    let f3 := force3 m (γ s)
    hamiltonianH m (γ s) = E0 ∧
      HasDerivAt physT dt s ∧
      HasDerivAt (fun τ => logH m E0 (γ τ)) 0 s ∧
      HasDerivAt (fun τ => linMomX (γ τ)) 0 s ∧
      HasDerivAt (fun τ => linMomY (γ τ)) 0 s ∧
      HasDerivAt (fun τ => angMom (γ τ)) 0 s ∧
      (((γ s).p1.x / m.m1 / (kineticE m (γ s) - E0)) / dt = (γ s).p1.x / m.m1) ∧
      ((f1.x / potentialU m (γ s)) / dt = f1.x) ∧
      ((f2.x / potentialU m (γ s)) / dt = f2.x) ∧
      ((f3.x / potentialU m (γ s)) / dt = f3.x) := by
  have hH : hamiltonianH m (γ s) = E0 := (logH_eq_zero_iff m E0 (γ s) hT hU).mp hzero
  have hTU : kineticE m (γ s) - E0 = potentialU m (γ s) := by
    unfold hamiltonianH at hH; linarith
  have hUne : potentialU m (γ s) ≠ 0 := ne_of_gt hU
  have hdt : HasDerivAt physT (1 / potentialU m (γ s)) s := by
    simpa [hTU] using hlog.dt
  have ⟨hfx, hfy⟩ := total_force_zero m (γ s)
  have htorq := total_torque_zero m (γ s)
  have hPx : HasDerivAt (fun τ => linMomX (γ τ)) 0 s := by
    unfold linMomX
    convert (hlog.dp1x.add hlog.dp2x).add hlog.dp3x using 1
    rw [show (force1 m (γ s)).x / potentialU m (γ s) +
        (force2 m (γ s)).x / potentialU m (γ s) +
        (force3 m (γ s)).x / potentialU m (γ s) =
        ((force1 m (γ s)).x + (force2 m (γ s)).x + (force3 m (γ s)).x) / potentialU m (γ s) by
      ring, hfx, zero_div]
  have hPy : HasDerivAt (fun τ => linMomY (γ τ)) 0 s := by
    unfold linMomY
    convert (hlog.dp1y.add hlog.dp2y).add hlog.dp3y using 1
    rw [show (force1 m (γ s)).y / potentialU m (γ s) +
        (force2 m (γ s)).y / potentialU m (γ s) +
        (force3 m (γ s)).y / potentialU m (γ s) =
        ((force1 m (γ s)).y + (force2 m (γ s)).y + (force3 m (γ s)).y) / potentialU m (γ s) by
      ring, hfy, zero_div]
  have hL : HasDerivAt (fun τ => angMom (γ τ)) 0 s := by
    unfold angMom Vec2.cross
    have h1 := (hlog.dq1x.mul hlog.dp1y).sub (hlog.dq1y.mul hlog.dp1x)
    have h2 := (hlog.dq2x.mul hlog.dp2y).sub (hlog.dq2y.mul hlog.dp2x)
    have h3 := (hlog.dq3x.mul hlog.dp3y).sub (hlog.dq3y.mul hlog.dp3x)
    have hsum := (h1.add h2).add h3
    refine hsum.congr_deriv ?_
    unfold Vec2.cross at htorq
    rw [hTU]
    field_simp [hUne]
    linear_combination htorq
  set work :=
    ((γ s).p1.x / m.m1) * (force1 m (γ s)).x + ((γ s).p1.y / m.m1) * (force1 m (γ s)).y +
    ((γ s).p2.x / m.m2) * (force2 m (γ s)).x + ((γ s).p2.y / m.m2) * (force2 m (γ s)).y +
    ((γ s).p3.x / m.m3) * (force3 m (γ s)).x + ((γ s).p3.y / m.m3) * (force3 m (γ s)).y
  have hTd : HasDerivAt (fun τ => kineticE m (γ τ) - E0) (work / potentialU m (γ s)) s := by
    have h1 := ((hlog.dp1x.mul hlog.dp1x).add (hlog.dp1y.mul hlog.dp1y)).div_const (2 * m.m1)
    have h2 := ((hlog.dp2x.mul hlog.dp2x).add (hlog.dp2y.mul hlog.dp2y)).div_const (2 * m.m2)
    have h3 := ((hlog.dp3x.mul hlog.dp3x).add (hlog.dp3y.mul hlog.dp3y)).div_const (2 * m.m3)
    have heq : (fun τ => kineticE m (γ τ) - E0) = fun τ =>
        ((γ τ).p1.x * (γ τ).p1.x + (γ τ).p1.y * (γ τ).p1.y) / (2 * m.m1) +
        ((γ τ).p2.x * (γ τ).p2.x + (γ τ).p2.y * (γ τ).p2.y) / (2 * m.m2) +
        ((γ τ).p3.x * (γ τ).p3.x + (γ τ).p3.y * (γ τ).p3.y) / (2 * m.m3) - E0 := rfl
    rw [heq]
    have hsum := ((h1.add h2).add h3).sub_const E0
    exact hsum.congr_deriv (by
      show _ = work / potentialU m (γ s)
      dsimp [work]
      field_simp [ne_of_gt m.hm1, ne_of_gt m.hm2, ne_of_gt m.hm3, hUne]
      ring)
  rcases hcf with ⟨h12, h13, h23⟩
  have hu12 := (pair_inv_dist_hasDerivAt (a := fun τ => (γ τ).q1) (b := fun τ => (γ τ).q2)
    (da := ⟨(γ s).p1.x / m.m1 / (kineticE m (γ s) - E0),
      (γ s).p1.y / m.m1 / (kineticE m (γ s) - E0)⟩)
    (db := ⟨(γ s).p2.x / m.m2 / (kineticE m (γ s) - E0),
      (γ s).p2.y / m.m2 / (kineticE m (γ s) - E0)⟩)
    hlog.dq1x hlog.dq1y hlog.dq2x hlog.dq2y h12).const_mul (m.m1 * m.m2)
  have hu13 := (pair_inv_dist_hasDerivAt (a := fun τ => (γ τ).q1) (b := fun τ => (γ τ).q3)
    (da := ⟨(γ s).p1.x / m.m1 / (kineticE m (γ s) - E0),
      (γ s).p1.y / m.m1 / (kineticE m (γ s) - E0)⟩)
    (db := ⟨(γ s).p3.x / m.m3 / (kineticE m (γ s) - E0),
      (γ s).p3.y / m.m3 / (kineticE m (γ s) - E0)⟩)
    hlog.dq1x hlog.dq1y hlog.dq3x hlog.dq3y h13).const_mul (m.m1 * m.m3)
  have hu23 := (pair_inv_dist_hasDerivAt (a := fun τ => (γ τ).q2) (b := fun τ => (γ τ).q3)
    (da := ⟨(γ s).p2.x / m.m2 / (kineticE m (γ s) - E0),
      (γ s).p2.y / m.m2 / (kineticE m (γ s) - E0)⟩)
    (db := ⟨(γ s).p3.x / m.m3 / (kineticE m (γ s) - E0),
      (γ s).p3.y / m.m3 / (kineticE m (γ s) - E0)⟩)
    hlog.dq2x hlog.dq2y hlog.dq3x hlog.dq3y h23).const_mul (m.m2 * m.m3)
  have hUd : HasDerivAt (fun τ => potentialU m (γ τ)) (work / (kineticE m (γ s) - E0)) s := by
    have hUeq : (fun τ => potentialU m (γ τ)) = fun τ =>
        m.m1 * m.m2 * (1 / dist2 (γ τ).q1 (γ τ).q2) +
        m.m1 * m.m3 * (1 / dist2 (γ τ).q1 (γ τ).q3) +
        m.m2 * m.m3 * (1 / dist2 (γ τ).q2 (γ τ).q3) := by
      ext τ; unfold potentialU; ring
    rw [hUeq]
    convert (hu12.add hu13).add hu23 using 1
    dsimp [work]
    unfold force1 force2 force3 pairCoeff
    field_simp [ne_of_gt hT]
    ring
  have hΛ : HasDerivAt (fun τ => logH m E0 (γ τ)) 0 s := by
    unfold logH logHA logHB
    have hA := hTd.log (ne_of_gt hT)
    have hB := hUd.log hUne
    convert hA.sub hB using 1
    field_simp [ne_of_gt hT, hUne]
    ring
  refine ⟨hH, hdt, hΛ, hPx, hPy, hL, ?_, ?_, ?_, ?_⟩
  · rw [hTU]; field_simp [hUne]
  · field_simp [hUne]
  · field_simp [hUne]
  · field_simp [hUne]

end

end BotgeOrbitalLean
