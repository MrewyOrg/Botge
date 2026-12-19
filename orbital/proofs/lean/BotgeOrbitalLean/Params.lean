/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Orbital parameters and certified scenario initial data

Exact rational masses, center-of-mass positions, momenta, and integration constants for the three
deterministic chaotic planar three-body scenarios: `classic`, `pythagorean`, and
`unstable-lagrange`.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Gravitational constant `G = 1` in normalized orbital units. -/
def gravG : ℚ := 1

/-- Number of bodies in the planar three-body system. -/
def numBodies : ℕ := 3

/-- Maximum total emote tokens (3 base bodies plus up to 3 zero-width overlays). -/
def maxTokens : ℕ := 6

/-- A planar vector over a scalar type. -/
@[ext]
structure Vec2 (α : Type) where
  /-- Horizontal component. -/
  x : α
  /-- Vertical component. -/
  y : α
  deriving DecidableEq, Repr

/-- Dot product of two planar vectors. -/
def Vec2.dot {α : Type} [Add α] [Mul α] (a b : Vec2 α) : α :=
  a.x * b.x + a.y * b.y

/-- Scalar 2D cross product `a.x * b.y - a.y * b.x`. -/
def Vec2.cross {α : Type} [Sub α] [Mul α] (a b : Vec2 α) : α :=
  a.x * b.y - a.y * b.x

/-- Squared Euclidean norm of a planar vector. -/
def Vec2.normSq {α : Type} [Add α] [Mul α] (a : Vec2 α) : α :=
  a.x * a.x + a.y * a.y

/-- Vector subtraction. -/
def Vec2.sub {α : Type} [Sub α] (a b : Vec2 α) : Vec2 α :=
  ⟨a.x - b.x, a.y - b.y⟩

/-- Exact rational state of one planar three-body scenario. -/
structure ScenarioSpec where
  /-- Short identifier matching the API and specification. -/
  name : String
  /-- Mass of body 1 (`> 0`). -/
  m1 : ℚ
  /-- Mass of body 2 (`> 0`). -/
  m2 : ℚ
  /-- Mass of body 3 (`> 0`). -/
  m3 : ℚ
  /-- Initial position of body 1. -/
  q1 : Vec2 ℚ
  /-- Initial position of body 2. -/
  q2 : Vec2 ℚ
  /-- Initial position of body 3. -/
  q3 : Vec2 ℚ
  /-- Initial momentum of body 1. -/
  p1 : Vec2 ℚ
  /-- Initial momentum of body 2. -/
  p2 : Vec2 ℚ
  /-- Initial momentum of body 3. -/
  p3 : Vec2 ℚ
  /-- Fictitious-time LogH step size `ds`. -/
  ds : ℚ
  /-- Physical-time simulation horizon `T`. -/
  horizon : ℚ
  /-- Binary clearance ratio `rho` used in the certified Sundman floor. -/
  rho : ℚ
  deriving DecidableEq, Repr

/-- Total mass `m1 + m2 + m3`. -/
def ScenarioSpec.totalMass (s : ScenarioSpec) : ℚ := s.m1 + s.m2 + s.m3

/-- Total linear momentum x-component. -/
def ScenarioSpec.px (s : ScenarioSpec) : ℚ := s.p1.x + s.p2.x + s.p3.x

/-- Total linear momentum y-component. -/
def ScenarioSpec.py (s : ScenarioSpec) : ℚ := s.p1.y + s.p2.y + s.p3.y

/-- First mass moment x-component. -/
def ScenarioSpec.comX (s : ScenarioSpec) : ℚ := s.m1 * s.q1.x + s.m2 * s.q2.x + s.m3 * s.q3.x

/-- First mass moment y-component. -/
def ScenarioSpec.comY (s : ScenarioSpec) : ℚ := s.m1 * s.q1.y + s.m2 * s.q2.y + s.m3 * s.q3.y

/-- Scalar total angular momentum. -/
def ScenarioSpec.angMom (s : ScenarioSpec) : ℚ :=
  s.q1.cross s.p1 + s.q2.cross s.p2 + s.q3.cross s.p3

/-- Kinetic energy `sum ||p_i||^2 / (2 m_i)`. -/
def ScenarioSpec.kinetic (s : ScenarioSpec) : ℚ :=
  s.p1.normSq / (2 * s.m1) + s.p2.normSq / (2 * s.m2) + s.p3.normSq / (2 * s.m3)

/-- Polar moment of inertia `sum m_i ||q_i||^2`. -/
def ScenarioSpec.inertia (s : ScenarioSpec) : ℚ :=
  s.m1 * s.q1.normSq + s.m2 * s.q2.normSq + s.m3 * s.q3.normSq

/-- Time derivative of polar moment of inertia `2 sum q_i . p_i`. -/
def ScenarioSpec.inertiaDot (s : ScenarioSpec) : ℚ :=
  2 * (s.q1.dot s.p1 + s.q2.dot s.p2 + s.q3.dot s.p3)

/-- Squared pairwise distance `||q_j - q_i||^2`. -/
def ScenarioSpec.r12Sq (s : ScenarioSpec) : ℚ := (s.q2.sub s.q1).normSq

/-- Squared pairwise distance `||q_3 - q_1||^2`. -/
def ScenarioSpec.r13Sq (s : ScenarioSpec) : ℚ := (s.q3.sub s.q1).normSq

/-- Squared pairwise distance `||q_3 - q_2||^2`. -/
def ScenarioSpec.r23Sq (s : ScenarioSpec) : ℚ := (s.q3.sub s.q2).normSq

/-- Mass-pair sum `m1 m2 + m1 m3 + m2 m3`. -/
def ScenarioSpec.pairMassSum (s : ScenarioSpec) : ℚ :=
  s.m1 * s.m2 + s.m1 * s.m3 + s.m2 * s.m3

/-- Gascheau-Routh dimensionless mass parameter `beta`. -/
def ScenarioSpec.beta (s : ScenarioSpec) : ℚ :=
  s.pairMassSum / (s.totalMass * s.totalMass)

/-- Certified `classic` equal-mass asymmetric chaotic scenario (`L0 = -21/100`). -/
def classicSpec : ScenarioSpec where
  name := "classic"
  m1 := 1
  m2 := 1
  m3 := 1
  q1 := ⟨-1, 0⟩
  q2 := ⟨3 / 5, -4 / 5⟩
  q3 := ⟨2 / 5, 4 / 5⟩
  p1 := ⟨1 / 4, -1 / 4⟩
  p2 := ⟨-1 / 2, 1 / 5⟩
  p3 := ⟨1 / 4, 1 / 20⟩
  ds := 3 / 1000
  horizon := 14
  rho := 1 / 200

/-- Certified `pythagorean` Burrau 3-4-5 scenario (`L0 = 0`, exact `H0 = -769/60`). -/
def pythagoreanSpec : ScenarioSpec where
  name := "pythagorean"
  m1 := 3
  m2 := 4
  m3 := 5
  q1 := ⟨1, 3⟩
  q2 := ⟨-2, -1⟩
  q3 := ⟨1, -1⟩
  p1 := ⟨0, 0⟩
  p2 := ⟨0, 0⟩
  p3 := ⟨0, 0⟩
  ds := 1 / 100
  horizon := 14
  rho := 1 / 200

/-- Certified `unstable-lagrange` perturbed equal-mass equilateral scenario. -/
def unstableLagrangeSpec : ScenarioSpec where
  name := "unstable-lagrange"
  m1 := 1
  m2 := 1
  m3 := 1
  q1 := ⟨1, 0⟩
  q2 := ⟨-1 / 2, 97 / 112⟩
  q3 := ⟨-1 / 2, -97 / 112⟩
  p1 := ⟨1 / 25, 19 / 25⟩
  p2 := ⟨-1899 / 2800, -19 / 50⟩
  p3 := ⟨1787 / 2800, -19 / 50⟩
  ds := 2 / 250
  horizon := 14
  rho := 1 / 200

/-- The ordered list of all three certified scenarios. -/
def allScenarios : List ScenarioSpec :=
  [classicSpec, pythagoreanSpec, unstableLagrangeSpec]

theorem allScenarios_length : allScenarios.length = 3 := rfl

theorem classic_centered :
    classicSpec.comX = 0 ∧ classicSpec.comY = 0 ∧
      classicSpec.px = 0 ∧ classicSpec.py = 0 := by
  unfold classicSpec ScenarioSpec.comX ScenarioSpec.comY ScenarioSpec.px ScenarioSpec.py
  norm_num

theorem classic_invariants :
    classicSpec.totalMass = 3 ∧
      classicSpec.angMom = -21 / 100 ∧
      classicSpec.kinetic = 6 / 25 ∧
      classicSpec.inertia = 14 / 5 ∧
      classicSpec.inertiaDot = -57 / 50 ∧
      classicSpec.r12Sq = 16 / 5 ∧
      classicSpec.r13Sq = 13 / 5 ∧
      classicSpec.r23Sq = 13 / 5 ∧
      classicSpec.beta = 1 / 3 := by
  unfold classicSpec ScenarioSpec.totalMass ScenarioSpec.angMom ScenarioSpec.kinetic
    ScenarioSpec.inertia ScenarioSpec.inertiaDot ScenarioSpec.r12Sq ScenarioSpec.r13Sq
    ScenarioSpec.r23Sq ScenarioSpec.beta ScenarioSpec.pairMassSum
    Vec2.cross Vec2.dot Vec2.normSq Vec2.sub
  simp only [ScenarioSpec.totalMass]
  norm_num

theorem classic_sundman_initial :
    classicSpec.angMom ^ 2 + classicSpec.inertiaDot ^ 2 / 4 ≤
      2 * classicSpec.inertia * classicSpec.kinetic := by
  have ⟨_, hL, hT, hI, hId, _, _, _, _⟩ := classic_invariants
  rw [hL, hT, hI, hId]
  norm_num

theorem pythagorean_centered :
    pythagoreanSpec.comX = 0 ∧ pythagoreanSpec.comY = 0 ∧
      pythagoreanSpec.px = 0 ∧ pythagoreanSpec.py = 0 := by
  unfold pythagoreanSpec ScenarioSpec.comX ScenarioSpec.comY ScenarioSpec.px ScenarioSpec.py
  norm_num

theorem pythagorean_invariants :
    pythagoreanSpec.totalMass = 12 ∧
      pythagoreanSpec.angMom = 0 ∧
      pythagoreanSpec.kinetic = 0 ∧
      pythagoreanSpec.inertia = 60 ∧
      pythagoreanSpec.inertiaDot = 0 ∧
      pythagoreanSpec.r12Sq = 25 ∧
      pythagoreanSpec.r13Sq = 16 ∧
      pythagoreanSpec.r23Sq = 9 := by
  unfold pythagoreanSpec ScenarioSpec.totalMass ScenarioSpec.angMom ScenarioSpec.kinetic
    ScenarioSpec.inertia ScenarioSpec.inertiaDot ScenarioSpec.r12Sq ScenarioSpec.r13Sq
    ScenarioSpec.r23Sq Vec2.cross Vec2.dot Vec2.normSq Vec2.sub
  norm_num

/-- Exact rational force potential of the Burrau 3-4-5 triangle (`U0 = 769/60`). -/
def pythagoreanU0 : ℚ :=
  pythagoreanSpec.m1 * pythagoreanSpec.m2 / 5 +
    pythagoreanSpec.m1 * pythagoreanSpec.m3 / 4 +
    pythagoreanSpec.m2 * pythagoreanSpec.m3 / 3

/-- Exact rational energy of the Burrau 3-4-5 triangle (`H0 = -769/60`). -/
def pythagoreanH0 : ℚ := pythagoreanSpec.kinetic - pythagoreanU0

theorem pythagorean_exact_energy :
    pythagoreanU0 = 769 / 60 ∧ pythagoreanH0 = -769 / 60 := by
  constructor
  · unfold pythagoreanU0 pythagoreanSpec; norm_num
  · unfold pythagoreanH0 pythagoreanU0 pythagoreanSpec ScenarioSpec.kinetic Vec2.normSq; norm_num

theorem unstableLagrange_centered :
    unstableLagrangeSpec.comX = 0 ∧ unstableLagrangeSpec.comY = 0 ∧
      unstableLagrangeSpec.px = 0 ∧ unstableLagrangeSpec.py = 0 := by
  unfold unstableLagrangeSpec ScenarioSpec.comX ScenarioSpec.comY ScenarioSpec.px ScenarioSpec.py
  norm_num

theorem unstableLagrange_invariants :
    unstableLagrangeSpec.totalMass = 3 ∧
      unstableLagrangeSpec.angMom = 357523 / 156800 ∧
      unstableLagrangeSpec.kinetic = 1360469 / 1568000 ∧
      unstableLagrangeSpec.inertia = 18817 / 6272 ∧
      unstableLagrangeSpec.inertiaDot = 3 / 25 ∧
      unstableLagrangeSpec.r12Sq = 37633 / 12544 ∧
      unstableLagrangeSpec.r13Sq = 37633 / 12544 ∧
      unstableLagrangeSpec.r23Sq = 9409 / 3136 ∧
      unstableLagrangeSpec.beta = 1 / 3 := by
  unfold unstableLagrangeSpec ScenarioSpec.totalMass ScenarioSpec.angMom ScenarioSpec.kinetic
    ScenarioSpec.inertia ScenarioSpec.inertiaDot ScenarioSpec.r12Sq ScenarioSpec.r13Sq
    ScenarioSpec.r23Sq ScenarioSpec.beta ScenarioSpec.pairMassSum
    Vec2.cross Vec2.dot Vec2.normSq Vec2.sub
  simp only [ScenarioSpec.totalMass]
  norm_num

theorem unstableLagrange_sundman_initial :
    unstableLagrangeSpec.angMom ^ 2 + unstableLagrangeSpec.inertiaDot ^ 2 / 4 ≤
      2 * unstableLagrangeSpec.inertia * unstableLagrangeSpec.kinetic := by
  have ⟨_, hL, hT, hI, hId, _, _, _, _⟩ := unstableLagrange_invariants
  rw [hL, hT, hI, hId]
  norm_num

/-- Certified layout/scenario summary backing `def:three-body-system`. -/
def scenariosValid : Prop :=
  allScenarios.length = 3 ∧
    (classicSpec.m1 > 0 ∧ classicSpec.m2 > 0 ∧ classicSpec.m3 > 0) ∧
    (pythagoreanSpec.m1 > 0 ∧ pythagoreanSpec.m2 > 0 ∧ pythagoreanSpec.m3 > 0) ∧
    (unstableLagrangeSpec.m1 > 0 ∧ unstableLagrangeSpec.m2 > 0 ∧ unstableLagrangeSpec.m3 > 0) ∧
    (classicSpec.r12Sq > 0 ∧ classicSpec.r13Sq > 0 ∧ classicSpec.r23Sq > 0) ∧
    (pythagoreanSpec.r12Sq > 0 ∧ pythagoreanSpec.r13Sq > 0 ∧ pythagoreanSpec.r23Sq > 0) ∧
    (unstableLagrangeSpec.r12Sq > 0 ∧ unstableLagrangeSpec.r13Sq > 0 ∧
      unstableLagrangeSpec.r23Sq > 0) ∧
    (classicSpec.comX = 0 ∧ classicSpec.comY = 0 ∧
      classicSpec.px = 0 ∧ classicSpec.py = 0) ∧
    (pythagoreanSpec.comX = 0 ∧ pythagoreanSpec.comY = 0 ∧
      pythagoreanSpec.px = 0 ∧ pythagoreanSpec.py = 0) ∧
    (unstableLagrangeSpec.comX = 0 ∧ unstableLagrangeSpec.comY = 0 ∧
      unstableLagrangeSpec.px = 0 ∧ unstableLagrangeSpec.py = 0)

theorem scenarios_valid : scenariosValid := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, classic_centered, pythagorean_centered,
    unstableLagrange_centered⟩
  · unfold classicSpec; norm_num
  · unfold pythagoreanSpec; norm_num
  · unfold unstableLagrangeSpec; norm_num
  · have ⟨_, _, _, _, _, h1, h2, h3, _⟩ := classic_invariants
    rw [h1, h2, h3]; norm_num
  · have ⟨_, _, _, _, _, h1, h2, h3⟩ := pythagorean_invariants
    rw [h1, h2, h3]; norm_num
  · have ⟨_, _, _, _, _, h1, h2, h3, _⟩ := unstableLagrange_invariants
    rw [h1, h2, h3]; norm_num

/-- Certified Sundman floor `(L^2 / (2 K))^2` for `K = pairMassSum / rho`. -/
def ScenarioSpec.sundmanFloor (s : ScenarioSpec) : ℚ :=
  let K := s.pairMassSum / s.rho
  (s.angMom ^ 2 / (2 * K)) ^ 2

theorem classic_sundman_floor_pos : 0 < classicSpec.sundmanFloor := by
  unfold ScenarioSpec.sundmanFloor ScenarioSpec.pairMassSum ScenarioSpec.angMom
    classicSpec Vec2.cross
  norm_num

theorem unstableLagrange_sundman_floor_pos : 0 < unstableLagrangeSpec.sundmanFloor := by
  unfold ScenarioSpec.sundmanFloor ScenarioSpec.pairMassSum ScenarioSpec.angMom
    unstableLagrangeSpec Vec2.cross
  norm_num

theorem classic_rho_init_valid :
    classicSpec.rho ^ 2 * classicSpec.inertia ≤ classicSpec.r12Sq ∧
      classicSpec.rho ^ 2 * classicSpec.inertia ≤ classicSpec.r13Sq ∧
      classicSpec.rho ^ 2 * classicSpec.inertia ≤ classicSpec.r23Sq := by
  have ⟨_, _, _, hI, _, h12, h13, h23, _⟩ := classic_invariants
  have hr : classicSpec.rho = 1 / 200 := rfl
  rw [hr, hI, h12, h13, h23]
  norm_num

theorem pythagorean_rho_init_valid :
    pythagoreanSpec.rho ^ 2 * pythagoreanSpec.inertia ≤ pythagoreanSpec.r12Sq ∧
      pythagoreanSpec.rho ^ 2 * pythagoreanSpec.inertia ≤ pythagoreanSpec.r13Sq ∧
      pythagoreanSpec.rho ^ 2 * pythagoreanSpec.inertia ≤ pythagoreanSpec.r23Sq := by
  have ⟨_, _, _, hI, _, h12, h13, h23⟩ := pythagorean_invariants
  have hr : pythagoreanSpec.rho = 1 / 200 := rfl
  rw [hr, hI, h12, h13, h23]
  norm_num

theorem unstableLagrange_rho_init_valid :
    unstableLagrangeSpec.rho ^ 2 * unstableLagrangeSpec.inertia ≤ unstableLagrangeSpec.r12Sq ∧
      unstableLagrangeSpec.rho ^ 2 * unstableLagrangeSpec.inertia ≤
        unstableLagrangeSpec.r13Sq ∧
      unstableLagrangeSpec.rho ^ 2 * unstableLagrangeSpec.inertia ≤
        unstableLagrangeSpec.r23Sq := by
  have ⟨_, _, _, hI, _, h12, h13, h23, _⟩ := unstableLagrange_invariants
  have hr : unstableLagrangeSpec.rho = 1 / 200 := rfl
  rw [hr, hI, h12, h13, h23]
  norm_num

end

end BotgeOrbitalLean
