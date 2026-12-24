/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.JacobiInvariants

/-!
# Montgomery's shape sphere and Saari's kinetic decomposition

Formalizes the Hopf projection from mass-weighted planar Jacobi coordinates `(u, v)` to the
unit shape sphere `S^2`:
* `s1^2 + s2^2 + s3^2 = 1` whenever `I = ||u||^2 + ||v||^2 > 0`;
* collinear syzygy equator `s3 = 0 ↔ u × v = 0`;
* equilateral poles `s3 = ±1` iff `||u|| = ||v||` and `u ⊥ v`;
* exact Saari orthogonal kinetic energy split `2 T = (I')^2 / (4 I) + L^2 / I + (I / 4) ||s'||^2`;
* exact equal-mass binary collision poles at 120° intervals on the equator.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- First Hopf coordinate `s1 = (||u||^2 - ||v||^2) / I`. -/
noncomputable def shapeS1 (u v : Vec2 ℝ) : ℝ :=
  (u.normSq - v.normSq) / (u.normSq + v.normSq)

/-- Second Hopf coordinate `s2 = 2 (u . v) / I`. -/
noncomputable def shapeS2 (u v : Vec2 ℝ) : ℝ :=
  2 * (u.dot v) / (u.normSq + v.normSq)

/-- Third Hopf coordinate `s3 = 2 (u × v) / I`. -/
noncomputable def shapeS3 (u v : Vec2 ℝ) : ℝ :=
  2 * (u.cross v) / (u.normSq + v.normSq)

/-- The Hopf map lands identically on the unit sphere `S^2`. -/
theorem shape_on_sphere (u v : Vec2 ℝ) (hI : 0 < u.normSq + v.normSq) :
    shapeS1 u v ^ 2 + shapeS2 u v ^ 2 + shapeS3 u v ^ 2 = 1 := by
  unfold shapeS1 shapeS2 shapeS3 Vec2.normSq Vec2.dot Vec2.cross
  have hne : u.x * u.x + u.y * u.y + (v.x * v.x + v.y * v.y) ≠ 0 := ne_of_gt hI
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hne)]
  ring

/-- Collinear syzygy equator characterization: `s3 = 0 ↔ u × v = 0`. -/
theorem shape_equator_iff_collinear (u v : Vec2 ℝ) (hI : 0 < u.normSq + v.normSq) :
    shapeS3 u v = 0 ↔ u.cross v = 0 := by
  unfold shapeS3
  have hne : u.normSq + v.normSq ≠ 0 := ne_of_gt hI
  rw [div_eq_zero_iff]
  constructor
  · intro h; linarith [h.resolve_right hne]
  · intro h; exact Or.inl (by linarith)

/-- Equilateral poles `s3 = ±1` occur iff `s1 = 0 ∧ s2 = 0` (`||u|| = ||v||` and `u ⊥ v`). -/
theorem shape_poles_iff_equilateral (u v : Vec2 ℝ) (hI : 0 < u.normSq + v.normSq) :
    shapeS3 u v ^ 2 = 1 ↔ u.normSq = v.normSq ∧ u.dot v = 0 := by
  have hs := shape_on_sphere u v hI
  have hne : u.normSq + v.normSq ≠ 0 := ne_of_gt hI
  constructor
  · intro h
    have hz : shapeS1 u v ^ 2 + shapeS2 u v ^ 2 = 0 := by linarith
    have hs1 : shapeS1 u v = 0 := by nlinarith [sq_nonneg (shapeS1 u v), sq_nonneg (shapeS2 u v)]
    have hs2 : shapeS2 u v = 0 := by nlinarith [sq_nonneg (shapeS1 u v), sq_nonneg (shapeS2 u v)]
    unfold shapeS1 at hs1
    unfold shapeS2 at hs2
    have h1 := (div_eq_zero_iff.mp hs1).resolve_right hne
    have h2 := (div_eq_zero_iff.mp hs2).resolve_right hne
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hn, hd⟩
    have hs1 : shapeS1 u v = 0 := by unfold shapeS1; rw [hn]; simp
    have hs2 : shapeS2 u v = 0 := by unfold shapeS2; rw [hd]; simp
    rw [hs1, hs2] at hs
    linarith

/-- Exact algebraic Saari kinetic energy decomposition in Jacobi coordinates:
for any tangent vector `(du, dv)` at `(u, v)` with `I = ||u||^2 + ||v||^2 > 0`,
`||du||^2 + ||dv||^2 = (I')^2 / (4 I) + L^2 / I + (I / 4) ||s'||^2`. -/
theorem saari_decomposition (u v du dv : Vec2 ℝ) (hI : 0 < u.normSq + v.normSq) :
    let I := u.normSq + v.normSq
    let Idot := 2 * (u.dot du + v.dot dv)
    let L := u.cross du + v.cross dv
    let ds1 := (2 * (u.dot du - v.dot dv) * I - (u.normSq - v.normSq) * Idot) / I ^ 2
    let ds2 := (2 * (du.dot v + u.dot dv) * I - 2 * (u.dot v) * Idot) / I ^ 2
    let ds3 := (2 * (du.cross v + u.cross dv) * I - 2 * (u.cross v) * Idot) / I ^ 2
    du.normSq + dv.normSq =
      Idot ^ 2 / (4 * I) + L ^ 2 / I + I * (ds1 ^ 2 + ds2 ^ 2 + ds3 ^ 2) / 4 := by
  unfold Vec2.normSq Vec2.dot Vec2.cross
  have hne : u.x * u.x + u.y * u.y + (v.x * v.x + v.y * v.y) ≠ 0 := ne_of_gt hI
  rw [show u.x * u.x + u.y * u.y + (v.x * v.x + v.y * v.y) =
      u.x ^ 2 + u.y ^ 2 + v.x ^ 2 + v.y ^ 2 by ring] at hne ⊢
  field_simp [hne]
  ring

/-- Equal-mass binary collision poles lie on the equator `s3 = 0` at 120° spacing:
`(-1, 0, 0)`, `(1/2, √3/2, 0)`, and `(1/2, -√3/2, 0)`. -/
theorem equal_mass_collision_poles :
    let m : Masses := ⟨1, 1, 1, by norm_num, by norm_num, by norm_num⟩
    let c12 : State3 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    let c13 : State3 := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    let c23 : State3 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    (shapeS1 (jacobiU m c12) (jacobiV m c12) = -1 ∧
      shapeS2 (jacobiU m c12) (jacobiV m c12) = 0 ∧
      shapeS3 (jacobiU m c12) (jacobiV m c12) = 0) ∧
    (shapeS1 (jacobiU m c13) (jacobiV m c13) = 1 / 2 ∧
      shapeS2 (jacobiU m c13) (jacobiV m c13) = -Real.sqrt 3 / 2 ∧
      shapeS3 (jacobiU m c13) (jacobiV m c13) = 0) ∧
    (shapeS1 (jacobiU m c23) (jacobiV m c23) = 1 / 2 ∧
      shapeS2 (jacobiU m c23) (jacobiV m c23) = Real.sqrt 3 / 2 ∧
      shapeS3 (jacobiU m c23) (jacobiV m c23) = 0) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm12 : Real.sqrt (mu1 ⟨1, 1, 1, by norm_num, by norm_num, by norm_num⟩) =
      Real.sqrt (1 / 2) := by
    unfold mu1; norm_num
  have hm23 : Real.sqrt (mu2 ⟨1, 1, 1, by norm_num, by norm_num, by norm_num⟩) =
      Real.sqrt (2 / 3) := by
    unfold mu2 Masses.M; norm_num
  have hp1 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hp2 : Real.sqrt (2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hprod : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (2 / 3 : ℝ) = Real.sqrt 3 / 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have h1 : (1 / 2 : ℝ) * (2 / 3) = 1 / 3 := by norm_num
    rw [h1]
    have h2 : (1 / 3 : ℝ) = (Real.sqrt 3 / 3) ^ 2 := by
      field_simp; linarith [hs3]
    rw [h2, Real.sqrt_sq (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · unfold shapeS1 shapeS2 shapeS3 jacobiU jacobiV Vec2.normSq Vec2.dot Vec2.cross
    rw [hm12, hm23]
    norm_num [hp2]
  · unfold shapeS1 shapeS2 shapeS3 jacobiU jacobiV Vec2.normSq Vec2.dot Vec2.cross
    rw [hm12, hm23]
    have hA : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 := by
      nlinarith [hp1]
    have hB : Real.sqrt (2 / 3 : ℝ) * -(1 / 2) * (Real.sqrt (2 / 3 : ℝ) * -(1 / 2)) = 1 / 6 := by
      nlinarith [hp2]
    have hC : Real.sqrt (1 / 2 : ℝ) * (Real.sqrt (2 / 3 : ℝ) * -(1 / 2)) =
        -Real.sqrt 3 / 6 := by
      nlinarith [hprod]
    simp only [sub_zero, mul_zero, add_zero, zero_add, zero_sub, mul_one]
    have hM12 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [hM12]
    refine ⟨?_, ?_, ?_⟩
    · rw [hA, hB]; norm_num
    · rw [hA, hB, hC]; norm_num; ring
    · ring
  · unfold shapeS1 shapeS2 shapeS3 jacobiU jacobiV Vec2.normSq Vec2.dot Vec2.cross
    rw [hm12, hm23]
    have hA : Real.sqrt (1 / 2 : ℝ) * -1 * (Real.sqrt (1 / 2 : ℝ) * -1) = 1 / 2 := by
      nlinarith [hp1]
    have hB : Real.sqrt (2 / 3 : ℝ) * -(1 / 2) * (Real.sqrt (2 / 3 : ℝ) * -(1 / 2)) = 1 / 6 := by
      nlinarith [hp2]
    have hC : Real.sqrt (1 / 2 : ℝ) * -1 * (Real.sqrt (2 / 3 : ℝ) * -(1 / 2)) =
        Real.sqrt 3 / 6 := by
      nlinarith [hprod]
    simp only [sub_zero, mul_zero, add_zero, zero_sub, mul_one]
    have hM12 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [hM12]
    refine ⟨?_, ?_, ?_⟩
    · rw [hA, hB]; norm_num
    · rw [hA, hB, hC]; ring
    · ring

/-- Combined shape-sphere and Saari theorem matching `thm:shape-sphere-saari`. -/
theorem thm_shape_sphere_saari (u v du dv : Vec2 ℝ) (hI : 0 < u.normSq + v.normSq) :
    shapeS1 u v ^ 2 + shapeS2 u v ^ 2 + shapeS3 u v ^ 2 = 1 ∧
      (shapeS3 u v = 0 ↔ u.cross v = 0) ∧
      (shapeS3 u v ^ 2 = 1 ↔ u.normSq = v.normSq ∧ u.dot v = 0) ∧
      (let I := u.normSq + v.normSq
       let Idot := 2 * (u.dot du + v.dot dv)
       let L := u.cross du + v.cross dv
       let ds1 := (2 * (u.dot du - v.dot dv) * I - (u.normSq - v.normSq) * Idot) / I ^ 2
       let ds2 := (2 * (du.dot v + u.dot dv) * I - 2 * (u.dot v) * Idot) / I ^ 2
       let ds3 := (2 * (du.cross v + u.cross dv) * I - 2 * (u.cross v) * Idot) / I ^ 2
       du.normSq + dv.normSq =
         Idot ^ 2 / (4 * I) + L ^ 2 / I + I * (ds1 ^ 2 + ds2 ^ 2 + ds3 ^ 2) / 4) :=
  ⟨shape_on_sphere u v hI, shape_equator_iff_collinear u v hI,
    shape_poles_iff_equilateral u v hI, saari_decomposition u v du dv hI⟩

end

end BotgeOrbitalLean
