/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeRoboticsLean.Dynamics
public import Mathlib.Tactic

/-!
# Pitch Lyapunov derivative

Under PD plus gravity compensation, `V̇ = -q̇ᵀ K_d q̇`.
-/

namespace BotgeRoboticsLean

@[expose] public section

/-- Spring energy of the two pitch errors. -/
noncomputable def potential (e1 e2 : ℝ) : ℝ :=
  (1 / 2) * (kp1 * e1 ^ 2 + kp2 * e2 ^ 2)

/-- Kinetic energy of the pitch inertia plus the proportional spring energy. -/
noncomputable def lyapunovV (q2 v1 v2 e1 e2 : ℝ) : ℝ :=
  (1 / 2) * (pitchM11 q2 * v1 ^ 2 + 2 * pitchM12 q2 * v1 * v2 + pitchM22 * v2 ^ 2) +
    (1 / 2) * (kp1 * e1 ^ 2 + kp2 * e2 ^ 2)

theorem thm_lyapunov_stability (q2 v1 v2 e1 e2 : ℝ) :
    0 ≤ lyapunovV q2 v1 v2 e1 e2 ∧
      (lyapunovV q2 v1 v2 e1 e2 = 0 ↔ v1 = 0 ∧ v2 = 0 ∧ e1 = 0 ∧ e2 = 0) ∧
      v1 * (-(kp1 * e1 + kd1 * v1)) + v2 * (-(kp2 * e2 + kd2 * v2)) +
          (kp1 * e1 * v1 + kp2 * e2 * v2) =
        -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) ∧
      -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) ≤ 0 := by
  have hM22 : (0 : ℝ) < pitchM22 := by
    unfold pitchM22 beta
    norm_num
  have hdet_ge : (27 / 10000 : ℝ) ≤ pitchDet q2 := (thm_inertia_spd q2).1
  have hdet : (0 : ℝ) < pitchDet q2 := lt_of_lt_of_le (by norm_num) hdet_ge
  have hkp1 : (0 : ℝ) < kp1 := by
    unfold kp1
    norm_num
  have hkp2 : (0 : ℝ) < kp2 := by
    unfold kp2
    norm_num
  have hkd1 : (0 : ℝ) ≤ kd1 := by
    unfold kd1
    norm_num
  have hkd2 : (0 : ℝ) ≤ kd2 := by
    unfold kd2
    norm_num
  set quad :=
    pitchM22 * (v2 + (pitchM12 q2 / pitchM22) * v1) ^ 2 +
      (pitchDet q2 / pitchM22) * v1 ^ 2 with hquad_def
  have hform :
      pitchM11 q2 * v1 ^ 2 + 2 * pitchM12 q2 * v1 * v2 + pitchM22 * v2 ^ 2 = quad := by
    rw [hquad_def]
    unfold pitchDet
    field_simp [hM22.ne']
    ring
  have hquad_nonneg : 0 ≤ quad := by
    rw [hquad_def]
    exact add_nonneg (mul_nonneg hM22.le (sq_nonneg _))
      (mul_nonneg (div_nonneg hdet.le hM22.le) (sq_nonneg _))
  have hspring_nonneg : 0 ≤ kp1 * e1 ^ 2 + kp2 * e2 ^ 2 := by
    nlinarith [sq_nonneg e1, sq_nonneg e2, hkp1.le, hkp2.le]
  have hV :
      lyapunovV q2 v1 v2 e1 e2 =
        (1 / 2) * quad + (1 / 2) * (kp1 * e1 ^ 2 + kp2 * e2 ^ 2) := by
    unfold lyapunovV
    rw [hform]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hV]
    exact add_nonneg (mul_nonneg hhalf.le hquad_nonneg) (mul_nonneg hhalf.le hspring_nonneg)
  · constructor
    · intro hzero
      have hsum :=
        (add_eq_zero_iff_of_nonneg (mul_nonneg hhalf.le hquad_nonneg)
          (mul_nonneg hhalf.le hspring_nonneg)).mp (by rw [← hV]; exact hzero)
      have hquad0 : quad = 0 := by nlinarith [hsum.1, hhalf]
      have hspring0 : kp1 * e1 ^ 2 + kp2 * e2 ^ 2 = 0 := by nlinarith [hsum.2, hhalf]
      have hparts :=
        (add_eq_zero_iff_of_nonneg (mul_nonneg hM22.le (sq_nonneg _))
          (mul_nonneg (div_nonneg hdet.le hM22.le) (sq_nonneg _))).mp
          (by rw [← hquad_def]; exact hquad0)
      have hv1sq : v1 ^ 2 = 0 := by
        have hcoef : (0 : ℝ) < pitchDet q2 / pitchM22 := div_pos hdet hM22
        have hmul := hparts.2
        rcases mul_eq_zero.mp hmul with hcoef0 | hv1
        · exact absurd hcoef0 hcoef.ne'
        · exact hv1
      have hv1 : v1 = 0 := sq_eq_zero_iff.mp hv1sq
      have hv2 : v2 = 0 := by
        have hfirst := hparts.1
        rw [hv1] at hfirst
        simp only [mul_zero, add_zero] at hfirst
        rcases mul_eq_zero.mp hfirst with hM | hv2sq
        · exact absurd hM hM22.ne'
        · exact sq_eq_zero_iff.mp hv2sq
      have hspring_parts :=
        (add_eq_zero_iff_of_nonneg (mul_nonneg hkp1.le (sq_nonneg e1))
          (mul_nonneg hkp2.le (sq_nonneg e2))).mp hspring0
      have he1 : e1 = 0 := by
        rcases mul_eq_zero.mp hspring_parts.1 with hkp | he
        · exact absurd hkp hkp1.ne'
        · exact sq_eq_zero_iff.mp he
      have he2 : e2 = 0 := by
        rcases mul_eq_zero.mp hspring_parts.2 with hkp | he
        · exact absurd hkp hkp2.ne'
        · exact sq_eq_zero_iff.mp he
      exact ⟨hv1, hv2, he1, he2⟩
    · intro h
      rcases h with ⟨hv1, hv2, he1, he2⟩
      simp [lyapunovV, hv1, hv2, he1, he2]
  · unfold kp1 kp2 kd1 kd2
    ring
  · nlinarith [sq_nonneg v1, sq_nonneg v2, hkd1, hkd2]

end

end BotgeRoboticsLean
