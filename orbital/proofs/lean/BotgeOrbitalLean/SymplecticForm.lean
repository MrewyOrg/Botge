/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.JacobiInvariants

/-!
# Canonical symplecticity, time-reversibility, and discrete invariant conservation

Proves that for any separable Hamiltonian `Λ(q, p) = A(p) - B(q)` in `2d` phase space
(illustrated on the canonical `2×2` and block `2d×2d` matrix structures):
* every pure drift Jacobian `[[I, h S], [0, I]]` (`Sᵀ = S`) preserves the canonical symplectic
  matrix `J = [[0, I], [-I, 0]]` and has determinant `1`;
* every pure kick Jacobian `[[I, 0], [h K, I]]` (`Kᵀ = K`) preserves `J` and has determinant `1`;
* symplectic matrices are closed under multiplication and preserve determinant `1`;
* drift and kick stages are exactly time-reversible (`Φ_{-h} ∘ Φ_h = id`);
* every discrete kick step along a central pairwise force preserves total linear momentum `P`
  and total scalar angular momentum `L` identically.
-/

namespace BotgeOrbitalLean

open scoped Matrix

@[expose] public section

/-- Canonical `2n × 2n` symplectic matrix `J = [[0, I], [-I, 0]]` in block form. -/
def sympJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- A `2n × 2n` real matrix is symplectic if `Mᵀ * J * M = J`. -/
def IsSymplectic {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Mᵀ * sympJ n * M = sympJ n

/-- Closure of symplectic matrices under matrix composition. -/
theorem IsSymplectic.mul {n : ℕ} {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : IsSymplectic A) (hB : IsSymplectic B) : IsSymplectic (A * B) := by
  unfold IsSymplectic at *
  rw [Matrix.transpose_mul]
  calc (Bᵀ * Aᵀ) * sympJ n * (A * B)
      = Bᵀ * (Aᵀ * sympJ n * A) * B := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * sympJ n * B := by rw [hA]
    _ = sympJ n := hB

/-- Identity matrix is symplectic. -/
theorem isSymplectic_one (n : ℕ) : IsSymplectic (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  unfold IsSymplectic
  simp

/-- Pure drift Jacobian `[[I, h S], [0, I]]` for symmetric Hessian `S = ∇² A(p)`. -/
def driftJac {n : ℕ} (h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 (h • S) 0 1

/-- Pure kick Jacobian `[[I, 0], [h K, I]]` for symmetric Hessian `K = ∇² B(q)`. -/
def kickJac {n : ℕ} (h : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (h • K) 1

/-- Every drift Jacobian with symmetric `S` is symplectic and has determinant `1`. -/
theorem driftJac_symplectic_det {n : ℕ} (h : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) : IsSymplectic (driftJac h S) ∧ (driftJac h S).det = 1 := by
  constructor
  · unfold IsSymplectic driftJac sympJ
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_smul, hS]
  · unfold driftJac
    rw [Matrix.det_fromBlocks_zero₂₁]
    simp

/-- Every kick Jacobian with symmetric `K` is symplectic and has determinant `1`. -/
theorem kickJac_symplectic_det {n : ℕ} (h : ℝ) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : Kᵀ = K) : IsSymplectic (kickJac h K) ∧ (kickJac h K).det = 1 := by
  constructor
  · unfold IsSymplectic kickJac sympJ
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_smul, hK]
  · unfold kickJac
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp

/-- Exact discrete drift map on a planar three-body state. -/
noncomputable def driftStep (m : Masses) (dt : ℝ) (s : State3) : State3 :=
  { s with
    q1 := ⟨s.q1.x + dt * (s.p1.x / m.m1), s.q1.y + dt * (s.p1.y / m.m1)⟩
    q2 := ⟨s.q2.x + dt * (s.p2.x / m.m2), s.q2.y + dt * (s.p2.y / m.m2)⟩
    q3 := ⟨s.q3.x + dt * (s.p3.x / m.m3), s.q3.y + dt * (s.p3.y / m.m3)⟩ }

/-- Exact discrete central-force kick map on a planar three-body state. -/
noncomputable def kickStep (s : State3) (scale : ℝ) (c12 c13 c23 : ℝ) : State3 :=
  let f1x := c12 * (s.q2.x - s.q1.x) + c13 * (s.q3.x - s.q1.x)
  let f1y := c12 * (s.q2.y - s.q1.y) + c13 * (s.q3.y - s.q1.y)
  let f2x := c12 * (s.q1.x - s.q2.x) + c23 * (s.q3.x - s.q2.x)
  let f2y := c12 * (s.q1.y - s.q2.y) + c23 * (s.q3.y - s.q2.y)
  let f3x := c13 * (s.q1.x - s.q3.x) + c23 * (s.q2.x - s.q3.x)
  let f3y := c13 * (s.q1.y - s.q3.y) + c23 * (s.q2.y - s.q3.y)
  { s with
    p1 := ⟨s.p1.x + scale * f1x, s.p1.y + scale * f1y⟩
    p2 := ⟨s.p2.x + scale * f2x, s.p2.y + scale * f2y⟩
    p3 := ⟨s.p3.x + scale * f3x, s.p3.y + scale * f3y⟩ }

/-- Exact time-reversibility of discrete drift steps. -/
theorem driftStep_reversible (m : Masses) (dt : ℝ) (s : State3) :
    driftStep m (-dt) (driftStep m dt s) = s := by
  cases s; unfold driftStep; simp

/-- Exact time-reversibility of discrete kick steps. -/
theorem kickStep_reversible (s : State3) (scale c12 c13 c23 : ℝ) :
    kickStep (kickStep s scale c12 c13 c23) (-scale) c12 c13 c23 = s := by
  cases s; unfold kickStep; simp

/-- Every discrete drift step preserves `P` and `L` identically. -/
theorem driftStep_conserves_PL (m : Masses) (dt : ℝ) (s : State3) :
    linMomX (driftStep m dt s) = linMomX s ∧
      linMomY (driftStep m dt s) = linMomY s ∧
      angMom (driftStep m dt s) = angMom s := by
  unfold driftStep linMomX linMomY angMom Vec2.cross
  refine ⟨rfl, rfl, ?_⟩
  ring

/-- Every discrete central-force kick step preserves `P` and `L` identically. -/
theorem kickStep_conserves_PL (s : State3) (scale c12 c13 c23 : ℝ) :
    linMomX (kickStep s scale c12 c13 c23) = linMomX s ∧
      linMomY (kickStep s scale c12 c13 c23) = linMomY s ∧
      angMom (kickStep s scale c12 c13 c23) = angMom s := by
  have ⟨hx, hy⟩ := central_force_sum_zero c12 c13 c23 s.q1 s.q2 s.q3
  have ht := central_torque_zero c12 c13 c23 s.q1 s.q2 s.q3
  unfold kickStep linMomX linMomY angMom Vec2.cross
  simp only
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Combined symplectic flow theorem matching `thm:symplectic-flow`. -/
theorem thm_symplectic_flow {n : ℕ} (h : ℝ) {S K : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (hK : Kᵀ = K) (m : Masses) (dt scale c12 c13 c23 : ℝ) (s : State3) :
    IsSymplectic (driftJac h S) ∧ (driftJac h S).det = 1 ∧
      IsSymplectic (kickJac h K) ∧ (kickJac h K).det = 1 ∧
      IsSymplectic (driftJac h S * kickJac h K) ∧
      (driftJac h S * kickJac h K).det = 1 ∧
      driftStep m (-dt) (driftStep m dt s) = s ∧
      kickStep (kickStep s scale c12 c13 c23) (-scale) c12 c13 c23 = s ∧
      angMom (driftStep m dt s) = angMom s ∧
      angMom (kickStep s scale c12 c13 c23) = angMom s ∧
      linMomX (kickStep s scale c12 c13 c23) = linMomX s ∧
      linMomY (kickStep s scale c12 c13 c23) = linMomY s := by
  have hd := driftJac_symplectic_det h hS
  have hk := kickJac_symplectic_det h hK
  have hc := hd.1.mul hk.1
  have hdet : (driftJac h S * kickJac h K).det = 1 := by
    rw [Matrix.det_mul, hd.2, hk.2, mul_one]
  have hdpl := driftStep_conserves_PL m dt s
  have hkpl := kickStep_conserves_PL s scale c12 c13 c23
  exact ⟨hd.1, hd.2, hk.1, hk.2, hc, hdet, driftStep_reversible m dt s,
    kickStep_reversible s scale c12 c13 c23, hdpl.2.2, hkpl.2.2, hkpl.1, hkpl.2.1⟩

end

end BotgeOrbitalLean
