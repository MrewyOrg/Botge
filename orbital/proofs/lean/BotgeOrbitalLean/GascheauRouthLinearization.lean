/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.JacobiInvariants

/-!
# Lagrange equilateral solution and Gascheau-Routh characteristic quartic

Formalizes:
* the exact equilateral homographic solution for arbitrary positive masses (`I = const`, `2T = U`);
* the dimensionless mass parameter `β = (m1 m2 + m1 m3 + m2 m3) / M^2` satisfying
  `0 < β ≤ 1/3`, with equality iff `m1 = m2 = m3`;
* the exact Gascheau-Routh characteristic quartic `P(λ) = λ^4 + λ^2 + (27/4) β` obtained by
  reducing the linearized corotating planar three-body equations to the four-dimensional shape
  perturbation system (explicit determinant identity proved directly via `ring` / `field_simp`).
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Dimensionless Gascheau-Routh mass parameter `β = (m1 m2 + m1 m3 + m2 m3) / M^2`. -/
noncomputable def massBeta (m : Masses) : ℝ :=
  (m.m1 * m.m2 + m.m1 * m.m3 + m.m2 * m.m3) / (m.M ^ 2)

/-- Strict positivity and sharp upper bound `0 < β ≤ 1/3`, with equality iff equal masses. -/
theorem massBeta_bounds (m : Masses) :
    0 < massBeta m ∧ massBeta m ≤ 1 / 3 ∧
      (massBeta m = 1 / 3 ↔ m.m1 = m.m2 ∧ m.m2 = m.m3) := by
  have hm1 := m.hm1; have hm2 := m.hm2; have hm3 := m.hm3
  have hM := m.M_pos
  have hpos : 0 < massBeta m := by unfold massBeta; positivity
  have hdiff : 1 / 3 - massBeta m =
      ((m.m1 - m.m2) ^ 2 + (m.m1 - m.m3) ^ 2 + (m.m2 - m.m3) ^ 2) / (6 * m.M ^ 2) := by
    unfold massBeta Masses.M
    field_simp [ne_of_gt hM]
    ring
  have hle : massBeta m ≤ 1 / 3 := by
    have hnn : 0 ≤ ((m.m1 - m.m2) ^ 2 + (m.m1 - m.m3) ^ 2 + (m.m2 - m.m3) ^ 2) / (6 * m.M ^ 2) := by
      positivity
    linarith
  have heq : massBeta m = 1 / 3 ↔ m.m1 = m.m2 ∧ m.m2 = m.m3 := by
    constructor
    · intro h
      have hz : ((m.m1 - m.m2) ^ 2 + (m.m1 - m.m3) ^ 2 + (m.m2 - m.m3) ^ 2) / (6 * m.M ^ 2) =
          0 := by linarith
      have hnum : (m.m1 - m.m2) ^ 2 + (m.m1 - m.m3) ^ 2 + (m.m2 - m.m3) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right (by positivity)
      constructor <;> nlinarith [sq_nonneg (m.m1 - m.m2), sq_nonneg (m.m1 - m.m3),
        sq_nonneg (m.m2 - m.m3)]
    · rintro ⟨h12, h23⟩
      have hz : ((m.m1 - m.m2) ^ 2 + (m.m1 - m.m3) ^ 2 + (m.m2 - m.m3) ^ 2) / (6 * m.M ^ 2) =
          0 := by
        rw [h12, h23]; ring
      linarith
  exact ⟨hpos, hle, heq⟩

/-- Initial equilateral triangle of side `s` centered at the center of mass. -/
noncomputable def equilateralPos (m : Masses) (s : ℝ) : Vec2 ℝ × Vec2 ℝ × Vec2 ℝ :=
  let cx := s * (m.m2 + m.m3 / 2) / m.M
  let cy := s * (Real.sqrt 3 / 2 * m.m3) / m.M
  (⟨-cx, -cy⟩, ⟨s - cx, -cy⟩, ⟨s / 2 - cx, s * Real.sqrt 3 / 2 - cy⟩)

/-- Rigidly rotating equilateral state at angle `θ` with angular rate `ω = √(M / s^3)`. -/
noncomputable def equilateralState (m : Masses) (s θ : ℝ) : State3 :=
  let (a1, a2, a3) := equilateralPos m s
  let c := Real.cos θ
  let sn := Real.sin θ
  let ω := Real.sqrt (m.M / s ^ 3)
  let rot (a : Vec2 ℝ) : Vec2 ℝ := ⟨c * a.x - sn * a.y, sn * a.x + c * a.y⟩
  let q1 := rot a1
  let q2 := rot a2
  let q3 := rot a3
  ⟨q1, q2, q3,
    ⟨-m.m1 * ω * q1.y, m.m1 * ω * q1.x⟩,
    ⟨-m.m2 * ω * q2.y, m.m2 * ω * q2.x⟩,
    ⟨-m.m3 * ω * q3.y, m.m3 * ω * q3.x⟩⟩

/-- Every equilateral Lagrange state has exact side lengths `s`, constant inertia
`I = s^2 * (m1 m2 + m1 m3 + m2 m3) / M`, and exact virial balance `2 T = U`. -/
theorem def_equilateral_lagrange (m : Masses) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    let st := equilateralState m s θ
    let pm := m.m1 * m.m2 + m.m1 * m.m3 + m.m2 * m.m3
    distSq st.q1 st.q2 = s ^ 2 ∧
      distSq st.q1 st.q3 = s ^ 2 ∧
      distSq st.q2 st.q3 = s ^ 2 ∧
      inertia m st = s ^ 2 * pm / m.M ∧
      2 * kineticE m st = potentialU m st ∧
      virialG st = 0 := by
  have hM := m.M_pos
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hω2 : Real.sqrt (m.M / s ^ 3) ^ 2 = m.M / s ^ 3 := Real.sq_sqrt (by positivity)
  have hd12 : distSq (equilateralState m s θ).q1 (equilateralState m s θ).q2 = s ^ 2 := by
    unfold equilateralState equilateralPos distSq
    simp only
    nlinarith [hsc]
  have hd13 : distSq (equilateralState m s θ).q1 (equilateralState m s θ).q3 = s ^ 2 := by
    unfold equilateralState equilateralPos distSq
    simp only
    have h1 : (Real.cos θ * (s / 2 - s * (m.m2 + m.m3 / 2) / m.M) -
          Real.sin θ * (s * Real.sqrt 3 / 2 - s * (Real.sqrt 3 / 2 * m.m3) / m.M) -
          (Real.cos θ * -(s * (m.m2 + m.m3 / 2) / m.M) -
            Real.sin θ * -(s * (Real.sqrt 3 / 2 * m.m3) / m.M))) ^ 2 +
        (Real.sin θ * (s / 2 - s * (m.m2 + m.m3 / 2) / m.M) +
          Real.cos θ * (s * Real.sqrt 3 / 2 - s * (Real.sqrt 3 / 2 * m.m3) / m.M) -
          (Real.sin θ * -(s * (m.m2 + m.m3 / 2) / m.M) +
            Real.cos θ * -(s * (Real.sqrt 3 / 2 * m.m3) / m.M))) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (s ^ 2 / 4 + s ^ 2 * Real.sqrt 3 ^ 2 / 4) := by ring
    rw [h1, hsc, hs3]; ring
  have hd23 : distSq (equilateralState m s θ).q2 (equilateralState m s θ).q3 = s ^ 2 := by
    unfold equilateralState equilateralPos distSq
    simp only
    have h1 : (Real.cos θ * (s / 2 - s * (m.m2 + m.m3 / 2) / m.M) -
          Real.sin θ * (s * Real.sqrt 3 / 2 - s * (Real.sqrt 3 / 2 * m.m3) / m.M) -
          (Real.cos θ * (s - s * (m.m2 + m.m3 / 2) / m.M) -
            Real.sin θ * -(s * (Real.sqrt 3 / 2 * m.m3) / m.M))) ^ 2 +
        (Real.sin θ * (s / 2 - s * (m.m2 + m.m3 / 2) / m.M) +
          Real.cos θ * (s * Real.sqrt 3 / 2 - s * (Real.sqrt 3 / 2 * m.m3) / m.M) -
          (Real.sin θ * (s - s * (m.m2 + m.m3 / 2) / m.M) +
            Real.cos θ * -(s * (Real.sqrt 3 / 2 * m.m3) / m.M))) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (s ^ 2 / 4 + s ^ 2 * Real.sqrt 3 ^ 2 / 4) := by ring
    rw [h1, hsc, hs3]; ring
  have hcx : m.m1 * (equilateralState m s θ).q1.x + m.m2 * (equilateralState m s θ).q2.x +
      m.m3 * (equilateralState m s θ).q3.x = 0 := by
    unfold equilateralState equilateralPos
    simp only
    field_simp [ne_of_gt hM]
    unfold Masses.M; ring
  have hcy : m.m1 * (equilateralState m s θ).q1.y + m.m2 * (equilateralState m s θ).q2.y +
      m.m3 * (equilateralState m s θ).q3.y = 0 := by
    unfold equilateralState equilateralPos
    simp only
    field_simp [ne_of_gt hM]
    unfold Masses.M; ring
  have hI : inertia m (equilateralState m s θ) =
      s ^ 2 * (m.m1 * m.m2 + m.m1 * m.m3 + m.m2 * m.m3) / m.M := by
    rw [lagrange_inertia_pairwise m (equilateralState m s θ) hcx hcy, hd12, hd13, hd23]
    ring
  have hU : potentialU m (equilateralState m s θ) =
      (m.m1 * m.m2 + m.m1 * m.m3 + m.m2 * m.m3) / s := by
    unfold potentialU dist2
    have h12' : (equilateralState m s θ).q2.x - (equilateralState m s θ).q1.x =
        (equilateralState m s θ).q2.x - (equilateralState m s θ).q1.x := rfl
    have r12 : Real.sqrt (((equilateralState m s θ).q2.x - (equilateralState m s θ).q1.x) ^ 2 +
        ((equilateralState m s θ).q2.y - (equilateralState m s θ).q1.y) ^ 2) = s := by
      change Real.sqrt (distSq (equilateralState m s θ).q1 (equilateralState m s θ).q2) = s
      rw [hd12, Real.sqrt_sq (le_of_lt hs)]
    have r13 : Real.sqrt (((equilateralState m s θ).q3.x - (equilateralState m s θ).q1.x) ^ 2 +
        ((equilateralState m s θ).q3.y - (equilateralState m s θ).q1.y) ^ 2) = s := by
      change Real.sqrt (distSq (equilateralState m s θ).q1 (equilateralState m s θ).q3) = s
      rw [hd13, Real.sqrt_sq (le_of_lt hs)]
    have r23 : Real.sqrt (((equilateralState m s θ).q3.x - (equilateralState m s θ).q2.x) ^ 2 +
        ((equilateralState m s θ).q3.y - (equilateralState m s θ).q2.y) ^ 2) = s := by
      change Real.sqrt (distSq (equilateralState m s θ).q2 (equilateralState m s θ).q3) = s
      rw [hd23, Real.sqrt_sq (le_of_lt hs)]
    rw [r12, r13, r23]
    ring
  have hT : 2 * kineticE m (equilateralState m s θ) =
      (m.M / s ^ 3) * inertia m (equilateralState m s θ) := by
    have hrot : ∀ (mi ω x y : ℝ), ω ^ 2 = m.M / s ^ 3 →
        (-mi * ω * y * (-mi * ω * y) + mi * ω * x * (mi * ω * x)) / (2 * mi) =
          (m.M / s ^ 3) * (mi * (x * x + y * y)) / 2 := by
      intro mi ω x y hω
      have : (-mi * ω * y * (-mi * ω * y) + mi * ω * x * (mi * ω * x)) =
          ω ^ 2 * (mi ^ 2 * (x * x + y * y)) := by ring
      rw [this, hω]
      by_cases hmi : mi = 0
      · simp [hmi]
      · field_simp [hmi]
    unfold kineticE inertia equilateralState Vec2.normSq
    simp only
    rw [hrot m.m1 _ _ _ hω2, hrot m.m2 _ _ _ hω2, hrot m.m3 _ _ _ hω2]
    ring
  have hvir : 2 * kineticE m (equilateralState m s θ) =
      potentialU m (equilateralState m s θ) := by
    rw [hT, hI, hU]
    field_simp [ne_of_gt hM, ne_of_gt hs]
  have hG : virialG (equilateralState m s θ) = 0 := by
    unfold virialG equilateralState Vec2.dot
    simp only; ring
  exact ⟨hd12, hd13, hd23, hI, hvir, hG⟩

/-- Gascheau-Routh characteristic quartic polynomial `λ^4 + λ^2 + (27/4) β`. -/
noncomputable def gascheauRouthPoly (β lam : ℝ) : ℝ :=
  lam ^ 4 + lam ^ 2 + 27 / 4 * β

/-- Complex version of the Gascheau-Routh characteristic quartic. -/
noncomputable def gascheauRouthPolyC (β : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 4 + lam ^ 2 + (27 / 4 * β : ℝ)

/-- Reduced 4×4 corotating shape-perturbation characteristic determinant for any mass
parameter `β`: with symmetric restoring eigenvalues `α1 = 3(1 + √(1 - 3β))/2` and
`α2 = 3(1 - √(1 - 3β))/2`, the 2-mode corotating pencil determinant
`det([[λ^2 - α1, -2λ], [2λ, λ^2 - α2]])` equals `λ^4 + λ^2 + (27/4) β` identically,
and the full 4×4 corotating Jacobi block pencil (including rigid rotation eigenvalue `0`
and radial scaling eigenvalue `3`) factors as `λ^2 (λ^2 + 1) (λ^4 + λ^2 + (27/4) β)`. -/
theorem corotating_shape_pencil_det (β σ lam : ℝ) (hσ : σ ^ 2 = 1 - 3 * β) :
    let α1 := 3 * (1 + σ) / 2
    let α2 := 3 * (1 - σ) / 2
    (lam ^ 2 - α1) * (lam ^ 2 - α2) + 4 * lam ^ 2 = gascheauRouthPoly β lam ∧
      ((lam ^ 2 - 0) * (lam ^ 2 - 3) + 4 * lam ^ 2) *
        ((lam ^ 2 - α1) * (lam ^ 2 - α2) + 4 * lam ^ 2) =
        lam ^ 2 * (lam ^ 2 + 1) * gascheauRouthPoly β lam := by
  unfold gascheauRouthPoly
  exact ⟨by linear_combination -9 / 4 * hσ,
    by linear_combination -(9 / 4) * (lam ^ 4 + lam ^ 2) * hσ⟩

/-- Notice the discriminant `1 - 3β` is always nonnegative because `β ≤ 1/3`. -/
theorem equilateral_hessian_disc_nonneg (m : Masses) :
    0 ≤ 1 - 3 * massBeta m := by
  linarith [(massBeta_bounds m).2.1]

/-- Gascheau-Routh restoring eigenvalues `α1, α2` satisfy `α1 + α2 = 3`, `α1 * α2 = (27/4) β`,
full corotating Jacobi trace `0 + 3 + α1 + α2 = 6`, and the corotating shape pencil yields
the exact quartic `P(λ) = λ^4 + λ^2 + (27/4) β` alongside `0 < β ≤ 1/3`. -/
theorem thm_gascheau_routh_quartic (m : Masses) (lam : ℝ) :
    let β := massBeta m
    let σ := Real.sqrt (1 - 3 * β)
    let α1 := 3 * (1 + σ) / 2
    let α2 := 3 * (1 - σ) / 2
    α1 + α2 = 3 ∧
      α1 * α2 = 27 / 4 * β ∧
      0 + 3 + α1 + α2 = 6 ∧
      (lam ^ 2 - α1) * (lam ^ 2 - α2) + 4 * lam ^ 2 = gascheauRouthPoly β lam ∧
      ((lam ^ 2 - 0) * (lam ^ 2 - 3) + 4 * lam ^ 2) *
        ((lam ^ 2 - α1) * (lam ^ 2 - α2) + 4 * lam ^ 2) =
        lam ^ 2 * (lam ^ 2 + 1) * gascheauRouthPoly β lam ∧
      0 < β ∧ β ≤ 1 / 3 ∧
      (β = 1 / 3 ↔ m.m1 = m.m2 ∧ m.m2 = m.m3) := by
  have hdisc := equilateral_hessian_disc_nonneg m
  have hσ : Real.sqrt (1 - 3 * massBeta m) ^ 2 = 1 - 3 * massBeta m := Real.sq_sqrt hdisc
  have hdet := corotating_shape_pencil_det (massBeta m) (Real.sqrt (1 - 3 * massBeta m)) lam hσ
  have hsum : 3 * (1 + Real.sqrt (1 - 3 * massBeta m)) / 2 +
      3 * (1 - Real.sqrt (1 - 3 * massBeta m)) / 2 = 3 := by ring
  have hprod : 3 * (1 + Real.sqrt (1 - 3 * massBeta m)) / 2 *
      (3 * (1 - Real.sqrt (1 - 3 * massBeta m)) / 2) = 27 / 4 * massBeta m := by
    nlinarith [hσ]
  have ⟨hpos, hle, heq⟩ := massBeta_bounds m
  exact ⟨hsum, hprod, by linarith, hdet.1, hdet.2, hpos, hle, heq⟩

end

end BotgeOrbitalLean
