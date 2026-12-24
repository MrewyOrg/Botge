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
# Sundman's inequality and similarity equality characterization

Proves the sharp planar three-body Sundman inequality:
`L^2 + (I')^2 / 4 ≤ 2 I T`,
using the exact complex Lagrange identity
`I (2T) - (G^2 + L^2) = ∑_{i<j} |m_i z_i w_j - m_j z_j w_i|^2 / (m_i m_j)`
with `z_i = x_i + i y_i` and `w_i = p_{ix} + i p_{iy}`, plus the full similarity velocity field
characterization of equality.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Exact complex Lagrange-Sundman deficit identity:
`2 I T - (L^2 + G_v^2) = ∑_{i<j} |m_i z_i w_j - m_j z_j w_i|^2 / (m_i m_j)`. -/
theorem sundman_deficit_identity (m : Masses) (s : State3) :
    2 * inertia m s * kineticE m s - (angMom s ^ 2 + virialG s ^ 2) =
      ((m.m1 * (s.q1.x * s.p2.x - s.q1.y * s.p2.y) -
          m.m2 * (s.q2.x * s.p1.x - s.q2.y * s.p1.y)) ^ 2 +
       (m.m1 * (s.q1.x * s.p2.y + s.q1.y * s.p2.x) -
          m.m2 * (s.q2.x * s.p1.y + s.q2.y * s.p1.x)) ^ 2) / (m.m1 * m.m2) +
      ((m.m1 * (s.q1.x * s.p3.x - s.q1.y * s.p3.y) -
          m.m3 * (s.q3.x * s.p1.x - s.q3.y * s.p1.y)) ^ 2 +
       (m.m1 * (s.q1.x * s.p3.y + s.q1.y * s.p3.x) -
          m.m3 * (s.q3.x * s.p1.y + s.q3.y * s.p1.x)) ^ 2) / (m.m1 * m.m3) +
      ((m.m2 * (s.q2.x * s.p3.x - s.q2.y * s.p3.y) -
          m.m3 * (s.q3.x * s.p2.x - s.q3.y * s.p2.y)) ^ 2 +
       (m.m2 * (s.q2.x * s.p3.y + s.q2.y * s.p3.x) -
          m.m3 * (s.q3.x * s.p2.y + s.q3.y * s.p2.x)) ^ 2) / (m.m2 * m.m3) := by
  unfold inertia kineticE angMom virialG Vec2.normSq Vec2.cross Vec2.dot
  field_simp [ne_of_gt m.hm1, ne_of_gt m.hm2, ne_of_gt m.hm3]
  ring

/-- Sharp Sundman inequality: `L^2 + (I')^2 / 4 ≤ 2 I T`, where `I' = 2 virialG s`. -/
theorem sundman_inequality_le (m : Masses) (s : State3) :
    angMom s ^ 2 + (2 * virialG s) ^ 2 / 4 ≤ 2 * inertia m s * kineticE m s := by
  have hm1 := m.hm1
  have hm2 := m.hm2
  have hm3 := m.hm3
  have hdef := sundman_deficit_identity m s
  have hnn : 0 ≤ 2 * inertia m s * kineticE m s - (angMom s ^ 2 + virialG s ^ 2) := by
    rw [hdef]; positivity
  linarith

/-- Similarity velocity field condition: for all bodies `i`, `p_i / m_i = a * q_i + b * J q_i`
(equivalently `w_i = m_i (a + i b) z_i`). -/
def IsSimilarityField (m : Masses) (s : State3) (a b : ℝ) : Prop :=
  s.p1.x = m.m1 * (a * s.q1.x - b * s.q1.y) ∧
    s.p1.y = m.m1 * (a * s.q1.y + b * s.q1.x) ∧
    s.p2.x = m.m2 * (a * s.q2.x - b * s.q2.y) ∧
    s.p2.y = m.m2 * (a * s.q2.y + b * s.q2.x) ∧
    s.p3.x = m.m3 * (a * s.q3.x - b * s.q3.y) ∧
    s.p3.y = m.m3 * (a * s.q3.y + b * s.q3.x)

/-- If the velocities form a similarity field, Sundman's inequality is an exact equality. -/
theorem sundman_eq_of_similarity {m : Masses} {s : State3} {a b : ℝ}
    (hsim : IsSimilarityField m s a b) :
    angMom s ^ 2 + (2 * virialG s) ^ 2 / 4 = 2 * inertia m s * kineticE m s := by
  rcases hsim with ⟨h1x, h1y, h2x, h2y, h3x, h3y⟩
  have hdef := sundman_deficit_identity m s
  rw [h1x, h1y, h2x, h2y, h3x, h3y] at hdef
  have hzero :
      ((m.m1 * (s.q1.x * (m.m2 * (a * s.q2.x - b * s.q2.y)) -
          s.q1.y * (m.m2 * (a * s.q2.y + b * s.q2.x))) -
        m.m2 * (s.q2.x * (m.m1 * (a * s.q1.x - b * s.q1.y)) -
          s.q2.y * (m.m1 * (a * s.q1.y + b * s.q1.x)))) ^ 2 +
       (m.m1 * (s.q1.x * (m.m2 * (a * s.q2.y + b * s.q2.x)) +
          s.q1.y * (m.m2 * (a * s.q2.x - b * s.q2.y))) -
        m.m2 * (s.q2.x * (m.m1 * (a * s.q1.y + b * s.q1.x)) +
          s.q2.y * (m.m1 * (a * s.q1.x - b * s.q1.y)))) ^ 2) / (m.m1 * m.m2) +
      ((m.m1 * (s.q1.x * (m.m3 * (a * s.q3.x - b * s.q3.y)) -
          s.q1.y * (m.m3 * (a * s.q3.y + b * s.q3.x))) -
        m.m3 * (s.q3.x * (m.m1 * (a * s.q1.x - b * s.q1.y)) -
          s.q3.y * (m.m1 * (a * s.q1.y + b * s.q1.x)))) ^ 2 +
       (m.m1 * (s.q1.x * (m.m3 * (a * s.q3.y + b * s.q3.x)) +
          s.q1.y * (m.m3 * (a * s.q3.x - b * s.q3.y))) -
        m.m3 * (s.q3.x * (m.m1 * (a * s.q1.y + b * s.q1.x)) +
          s.q3.y * (m.m1 * (a * s.q1.x - b * s.q1.y)))) ^ 2) / (m.m1 * m.m3) +
      ((m.m2 * (s.q2.x * (m.m3 * (a * s.q3.x - b * s.q3.y)) -
          s.q2.y * (m.m3 * (a * s.q3.y + b * s.q3.x))) -
        m.m3 * (s.q3.x * (m.m2 * (a * s.q2.x - b * s.q2.y)) -
          s.q3.y * (m.m2 * (a * s.q2.y + b * s.q2.x)))) ^ 2 +
       (m.m2 * (s.q2.x * (m.m3 * (a * s.q3.y + b * s.q3.x)) +
          s.q2.y * (m.m3 * (a * s.q3.x - b * s.q3.y))) -
        m.m3 * (s.q3.x * (m.m2 * (a * s.q2.y + b * s.q2.x)) +
          s.q3.y * (m.m2 * (a * s.q2.x - b * s.q2.y)))) ^ 2) / (m.m2 * m.m3) = 0 := by
    ring
  rw [hzero] at hdef
  have hback : 2 * inertia m s * kineticE m s - (angMom s ^ 2 + virialG s ^ 2) = 0 := by
    simpa [h1x, h1y, h2x, h2y, h3x, h3y] using hdef
  linarith

/-- Helper: self-similarity ratio for a nonzero reference body. -/
private theorem sim_self {m qx qy px py : ℝ}
    (hm : 0 < m) (hq : 0 < qx * qx + qy * qy) :
    px = m * (((qx * px + qy * py) / (m * (qx * qx + qy * qy))) * qx -
        ((qx * py - qy * px) / (m * (qx * qx + qy * qy))) * qy) ∧
      py = m * (((qx * px + qy * py) / (m * (qx * qx + qy * qy))) * qy +
        ((qx * py - qy * px) / (m * (qx * qx + qy * qy))) * qx) := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have hqne : qx * qx + qy * qy ≠ 0 := ne_of_gt hq
  have hden : qx ^ 2 + qy ^ 2 ≠ 0 := by linarith
  exact ⟨by field_simp [hmne, hqne, hden]; ring,
    by field_simp [hmne, hqne, hden]; ring⟩

/-- From `m z w_i - m_i z_i w = 0` (the raw complex determinant), derive the conjugate pair
equations expected by `sim_component`. -/
private theorem pair_to_conj_eqs {m qx qy px py mi qix qiy pix piy : ℝ}
    (hm : 0 < m) (hq : 0 < qx * qx + qy * qy)
    (h1 : m * (qx * piy + qy * pix) - mi * (qix * py + qiy * px) = 0)
    (h2 : m * (qx * pix - qy * piy) - mi * (qix * px - qiy * py) = 0) :
    pix = mi * (((qx * px + qy * py) / (m * (qx * qx + qy * qy))) * qix -
        ((qx * py - qy * px) / (m * (qx * qx + qy * qy))) * qiy) ∧
      piy = mi * (((qx * px + qy * py) / (m * (qx * qx + qy * qy))) * qiy +
        ((qx * py - qy * px) / (m * (qx * qx + qy * qy))) * qix) := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have hqne : qx * qx + qy * qy ≠ 0 := ne_of_gt hq
  have hden : qx ^ 2 + qy ^ 2 ≠ 0 := by linarith
  constructor
  · field_simp [hmne, hqne, hden]
    linear_combination qx * h2 + qy * h1
  · field_simp [hmne, hqne, hden]
    linear_combination qx * h1 - qy * h2

private theorem zero_pair_of_sum_div {a b d : ℝ} (hd : 0 < d)
    (hsum : (a ^ 2 + b ^ 2) / d = 0) : a = 0 ∧ b = 0 := by
  have hz : a ^ 2 + b ^ 2 = 0 := (div_eq_zero_iff.mp hsum).resolve_right (ne_of_gt hd)
  exact ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- Full equality characterization of Sundman's inequality when `I > 0`. -/
theorem sundman_eq_iff_similarity {m : Masses} {s : State3} (hI : 0 < inertia m s) :
    angMom s ^ 2 + (2 * virialG s) ^ 2 / 4 = 2 * inertia m s * kineticE m s ↔
      ∃ a b : ℝ, IsSimilarityField m s a b := by
  constructor
  · intro heq
    have hdef := sundman_deficit_identity m s
    have hm1 := m.hm1; have hm2 := m.hm2; have hm3 := m.hm3
    set a12 := m.m1 * (s.q1.x * s.p2.x - s.q1.y * s.p2.y) -
      m.m2 * (s.q2.x * s.p1.x - s.q2.y * s.p1.y)
    set b12 := m.m1 * (s.q1.x * s.p2.y + s.q1.y * s.p2.x) -
      m.m2 * (s.q2.x * s.p1.y + s.q2.y * s.p1.x)
    set a13 := m.m1 * (s.q1.x * s.p3.x - s.q1.y * s.p3.y) -
      m.m3 * (s.q3.x * s.p1.x - s.q3.y * s.p1.y)
    set b13 := m.m1 * (s.q1.x * s.p3.y + s.q1.y * s.p3.x) -
      m.m3 * (s.q3.x * s.p1.y + s.q3.y * s.p1.x)
    set a23 := m.m2 * (s.q2.x * s.p3.x - s.q2.y * s.p3.y) -
      m.m3 * (s.q3.x * s.p2.x - s.q3.y * s.p2.y)
    set b23 := m.m2 * (s.q2.x * s.p3.y + s.q2.y * s.p3.x) -
      m.m3 * (s.q3.x * s.p2.y + s.q3.y * s.p2.x)
    have hsum : (a12 ^ 2 + b12 ^ 2) / (m.m1 * m.m2) +
        (a13 ^ 2 + b13 ^ 2) / (m.m1 * m.m3) +
        (a23 ^ 2 + b23 ^ 2) / (m.m2 * m.m3) = 0 := by linarith
    have n12 : 0 ≤ (a12 ^ 2 + b12 ^ 2) / (m.m1 * m.m2) := by positivity
    have n13 : 0 ≤ (a13 ^ 2 + b13 ^ 2) / (m.m1 * m.m3) := by positivity
    have n23 : 0 ≤ (a23 ^ 2 + b23 ^ 2) / (m.m2 * m.m3) := by positivity
    have ⟨ha12, hb12⟩ := zero_pair_of_sum_div (a := a12) (b := b12)
      (show 0 < m.m1 * m.m2 by positivity) (by linarith)
    have ⟨ha13, hb13⟩ := zero_pair_of_sum_div (a := a13) (b := b13)
      (show 0 < m.m1 * m.m3 by positivity) (by linarith)
    have ⟨ha23, hb23⟩ := zero_pair_of_sum_div (a := a23) (b := b23)
      (show 0 < m.m2 * m.m3 by positivity) (by linarith)
    by_cases h1 : 0 < s.q1.x * s.q1.x + s.q1.y * s.q1.y
    · refine ⟨(s.q1.x * s.p1.x + s.q1.y * s.p1.y) / (m.m1 * (s.q1.x * s.q1.x + s.q1.y * s.q1.y)),
        (s.q1.x * s.p1.y - s.q1.y * s.p1.x) / (m.m1 * (s.q1.x * s.q1.x + s.q1.y * s.q1.y)), ?_⟩
      have s1 := sim_self (px := s.p1.x) (py := s.p1.y) hm1 h1
      have s2 := pair_to_conj_eqs hm1 h1 hb12 ha12
      have s3 := pair_to_conj_eqs hm1 h1 hb13 ha13
      exact ⟨s1.1, s1.2, s2.1, s2.2, s3.1, s3.2⟩
    · by_cases h2 : 0 < s.q2.x * s.q2.x + s.q2.y * s.q2.y
      · refine ⟨(s.q2.x * s.p2.x + s.q2.y * s.p2.y) /
            (m.m2 * (s.q2.x * s.q2.x + s.q2.y * s.q2.y)),
          (s.q2.x * s.p2.y - s.q2.y * s.p2.x) /
            (m.m2 * (s.q2.x * s.q2.x + s.q2.y * s.q2.y)), ?_⟩
        have s1 := pair_to_conj_eqs (px := s.p2.x) (py := s.p2.y) hm2 h2
          (mi := m.m1) (qix := s.q1.x) (qiy := s.q1.y) (pix := s.p1.x) (piy := s.p1.y)
          (by dsimp [b12] at hb12; linarith [hb12]) (by dsimp [a12] at ha12; linarith [ha12])
        have s2 := sim_self (px := s.p2.x) (py := s.p2.y) hm2 h2
        have s3 := pair_to_conj_eqs hm2 h2 hb23 ha23
        exact ⟨s1.1, s1.2, s2.1, s2.2, s3.1, s3.2⟩
      · have h3 : 0 < s.q3.x * s.q3.x + s.q3.y * s.q3.y := by
          unfold inertia Vec2.normSq at hI
          have hq1z : s.q1.x * s.q1.x + s.q1.y * s.q1.y = 0 := by
            linarith [mul_self_nonneg s.q1.x, mul_self_nonneg s.q1.y]
          have hq2z : s.q2.x * s.q2.x + s.q2.y * s.q2.y = 0 := by
            linarith [mul_self_nonneg s.q2.x, mul_self_nonneg s.q2.y]
          rw [hq1z, hq2z] at hI
          by_contra hc
          have hq3z : s.q3.x * s.q3.x + s.q3.y * s.q3.y = 0 := by
            linarith [mul_self_nonneg s.q3.x, mul_self_nonneg s.q3.y]
          rw [hq3z] at hI; linarith
        refine ⟨(s.q3.x * s.p3.x + s.q3.y * s.p3.y) /
            (m.m3 * (s.q3.x * s.q3.x + s.q3.y * s.q3.y)),
          (s.q3.x * s.p3.y - s.q3.y * s.p3.x) /
            (m.m3 * (s.q3.x * s.q3.x + s.q3.y * s.q3.y)), ?_⟩
        have s1 := pair_to_conj_eqs (px := s.p3.x) (py := s.p3.y) hm3 h3
          (mi := m.m1) (qix := s.q1.x) (qiy := s.q1.y) (pix := s.p1.x) (piy := s.p1.y)
          (by dsimp [b13] at hb13; linarith [hb13]) (by dsimp [a13] at ha13; linarith [ha13])
        have s2 := pair_to_conj_eqs (px := s.p3.x) (py := s.p3.y) hm3 h3
          (mi := m.m2) (qix := s.q2.x) (qiy := s.q2.y) (pix := s.p2.x) (piy := s.p2.y)
          (by dsimp [b23] at hb23; linarith [hb23]) (by dsimp [a23] at ha23; linarith [ha23])
        have s3 := sim_self (px := s.p3.x) (py := s.p3.y) hm3 h3
        exact ⟨s1.1, s1.2, s2.1, s2.2, s3.1, s3.2⟩
  · rintro ⟨a, b, hsim⟩
    exact sundman_eq_of_similarity hsim

/-- Combined Sundman theorem statement matching `thm:sundman-inequality`. -/
theorem thm_sundman_inequality (m : Masses) (s : State3) :
    angMom s ^ 2 + (2 * virialG s) ^ 2 / 4 ≤ 2 * inertia m s * kineticE m s ∧
      (0 < inertia m s →
        (angMom s ^ 2 + (2 * virialG s) ^ 2 / 4 = 2 * inertia m s * kineticE m s ↔
          ∃ a b : ℝ, IsSimilarityField m s a b)) :=
  ⟨sundman_inequality_le m s, sundman_eq_iff_similarity⟩

end

end BotgeOrbitalLean
