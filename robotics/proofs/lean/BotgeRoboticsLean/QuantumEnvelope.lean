/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeRoboticsLean.Clearance
public import BotgeRoboticsLean.Layout
public import BotgeRoboticsLean.Lyapunov
public import Mathlib.Tactic

/-!
# Certified nudged envelope and topological pick-order invariance

Proves that bounded horizontal column displacements `|dx| ≤ 1/100`, bounded pitch velocity
impulses `|v₁|, |v₂| ≤ 1/2` at regulation entry, and arbitrary topological pick permutations
preserve separation, annular reachability, rim clearance, and Lyapunov passivity.
-/

namespace BotgeRoboticsLean

@[expose] public section

/-- A stage point lies inside the certified horizontal box admitting `±1/100` nudges. -/
def inNudgeBox (p : ℚ × ℚ × ℚ) : Prop :=
  |p.1| ≤ 39 / 200 ∧ (-486 / 1000 : ℚ) ≤ p.2.1 ∧ p.2.1 ≤ -42 / 100 ∧ p.2.2 = placeZ

instance (p : ℚ × ℚ × ℚ) : Decidable (inNudgeBox p) := by
  unfold inNudgeBox
  infer_instance

/-- Every point of the nudge box remains inside the real reachable annulus under any
`|dx| ≤ maxColumnNudge` at both `placeZ` and `clearZ`. -/
theorem nudge_box_in_annulus {x y dx : ℝ}
    (hx : |x| ≤ 39 / 200)
    (hylo : -486 / 1000 ≤ y)
    (hyhi : y ≤ -42 / 100)
    (hdx : |dx| ≤ (maxColumnNudge : ℝ)) :
    (reachMin : ℝ) ^ 2 ≤ (x + dx) ^ 2 + y ^ 2 ∧
      ((rhoMin : ℝ) ^ 2 ≤ (x + dx) ^ 2 + y ^ 2 + ((placeZ : ℝ) - zTildeShift) ^ 2 ∧
        (x + dx) ^ 2 + y ^ 2 + ((placeZ : ℝ) - zTildeShift) ^ 2 ≤ (rhoMax : ℝ) ^ 2) ∧
      ((rhoMin : ℝ) ^ 2 ≤ (x + dx) ^ 2 + y ^ 2 + ((clearZ : ℝ) - zTildeShift) ^ 2 ∧
        (x + dx) ^ 2 + y ^ 2 + ((clearZ : ℝ) - zTildeShift) ^ 2 ≤ (rhoMax : ℝ) ^ 2) := by
  have hx' := abs_le.mp hx
  have hdx' := abs_le.mp (by simpa [maxColumnNudge] using hdx : |dx| ≤ (1 / 100 : ℝ))
  have hxd_lo : (-41 / 200 : ℝ) ≤ x + dx := by linarith
  have hxd_hi : x + dx ≤ (41 / 200 : ℝ) := by linarith
  have hxd_sq : (x + dx) ^ 2 ≤ (41 / 200 : ℝ) ^ 2 := by nlinarith
  have hy_sq_lo : (42 / 100 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
  have hy_sq_hi : y ^ 2 ≤ (486 / 1000 : ℝ) ^ 2 := by nlinarith
  have hreach : (reachMin : ℝ) = 9 / 50 := by unfold reachMin; norm_num
  have hrhomin : (rhoMin : ℝ) = 1 / 5 := by unfold rhoMin; norm_num
  have hrhomax : (rhoMax : ℝ) = 4 / 5 := by unfold rhoMax; norm_num
  have hplace : (placeZ : ℝ) = 7 / 100 := by unfold placeZ; norm_num
  have hclear : (clearZ : ℝ) = 9 / 25 := by unfold clearZ; norm_num
  have hshift : (zTildeShift : ℝ) = 7 / 50 := by unfold zTildeShift; norm_num
  rw [hreach, hrhomin, hrhomax, hplace, hclear, hshift]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (x + dx)]

/-- All thirty overlay patterns place every stage tile inside `inNudgeBox`. -/
theorem patterns_in_nudge_box :
    ∀ pat ∈ patterns, ∀ p ∈ computeLayout pat, inNudgeBox p := by
  intro pat hpat
  rw [patterns_explicit] at hpat
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpat
  rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    simp [inNudgeBox, computeLayout, assign, numCols, colSpacing, stageY, layerStepY, placeZ]
    norm_num

/-- Bounded pitch velocity impulse kinetic-energy ceiling under PD + gravity regulation. -/
theorem park_kick_energy_bound (q2 v1 v2 : ℝ)
    (hv1 : |v1| ≤ (maxParkKick : ℝ)) (hv2 : |v2| ≤ (maxParkKick : ℝ)) :
    lyapunovV q2 v1 v2 0 0 ≤ (139 / 1600 : ℝ) ∧
      -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) ≤ 0 := by
  have hv1' := abs_le.mp (by simpa [maxParkKick] using hv1 : |v1| ≤ (1 / 2 : ℝ))
  have hv2' := abs_le.mp (by simpa [maxParkKick] using hv2 : |v2| ≤ (1 / 2 : ℝ))
  have hM22 : (0 : ℝ) < pitchM22 := by unfold pitchM22 beta; norm_num
  have hdet_ge : (27 / 10000 : ℝ) ≤ pitchDet q2 := (thm_inertia_spd q2).1
  have htr_le : pitchTrace q2 ≤ (139 / 400 : ℝ) := (thm_inertia_spd q2).2
  have hM11_pos : (0 : ℝ) < pitchM11 q2 := by
    have : pitchM11 q2 * pitchM22 = pitchDet q2 + (pitchM12 q2) ^ 2 := by
      unfold pitchDet; ring
    nlinarith [sq_nonneg (pitchM12 q2)]
  have hopp : 0 ≤ pitchM11 q2 * v2 ^ 2 - 2 * pitchM12 q2 * v1 * v2 + pitchM22 * v1 ^ 2 := by
    have hid :
        pitchM22 * (pitchM11 q2 * v2 ^ 2 - 2 * pitchM12 q2 * v1 * v2 + pitchM22 * v1 ^ 2) =
          (pitchM22 * v1 - pitchM12 q2 * v2) ^ 2 + pitchDet q2 * v2 ^ 2 := by
      unfold pitchDet; ring
    nlinarith [sq_nonneg (pitchM22 * v1 - pitchM12 q2 * v2), sq_nonneg v2]
  have hquad_le :
      pitchM11 q2 * v1 ^ 2 + 2 * pitchM12 q2 * v1 * v2 + pitchM22 * v2 ^ 2 ≤
        pitchTrace q2 * (v1 ^ 2 + v2 ^ 2) := by
    unfold pitchTrace
    linarith
  have hvsq : v1 ^ 2 + v2 ^ 2 ≤ (1 / 2 : ℝ) := by nlinarith
  have htr_nonneg : 0 ≤ pitchTrace q2 := by unfold pitchTrace; linarith
  have hkd1 : (0 : ℝ) ≤ kd1 := by unfold kd1; norm_num
  have hkd2 : (0 : ℝ) ≤ kd2 := by unfold kd2; norm_num
  refine ⟨?_, by nlinarith [sq_nonneg v1, sq_nonneg v2]⟩
  unfold lyapunovV
  nlinarith

/-- Certified envelope theorem for horizontal column nudges and bounded park impulses. -/
theorem thm_nudged_envelope :
    colSpacing - 2 * maxColumnNudge > tileW ∧
      (∀ pat ∈ patterns, ∀ p ∈ computeLayout pat,
        ∀ dx : ℝ, |dx| ≤ (maxColumnNudge : ℝ) →
          (reachMin : ℝ) ^ 2 ≤ ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 ∧
            ((rhoMin : ℝ) ^ 2 ≤
                ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 + ((placeZ : ℝ) - zTildeShift) ^ 2 ∧
              ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 + ((placeZ : ℝ) - zTildeShift) ^ 2 ≤
                (rhoMax : ℝ) ^ 2) ∧
            ((rhoMin : ℝ) ^ 2 ≤
                ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 + ((clearZ : ℝ) - zTildeShift) ^ 2 ∧
              ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 + ((clearZ : ℝ) - zTildeShift) ^ 2 ≤
                (rhoMax : ℝ) ^ 2)) ∧
      (∀ q2 v1 v2 : ℝ, |v1| ≤ (maxParkKick : ℝ) → |v2| ≤ (maxParkKick : ℝ) →
        lyapunovV q2 v1 v2 0 0 ≤ (139 / 1600 : ℝ) ∧
          -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) ≤ 0) := by
  refine ⟨nudge_col_gap, ?_, fun q2 v1 v2 hv1 hv2 => park_kick_energy_bound q2 v1 v2 hv1 hv2⟩
  intro pat hpat p hp dx hdx
  have hbox := patterns_in_nudge_box pat hpat p hp
  have hx : |(p.1 : ℝ)| ≤ 39 / 200 := by
    have hq := abs_le.mp hbox.1
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := (Rat.cast_le (K := ℝ)).mpr hq.1
      push_cast at this
      exact this
    · have := (Rat.cast_le (K := ℝ)).mpr hq.2
      push_cast at this
      exact this
  have hylo : (-486 / 1000 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast hbox.2.1
  have hyhi : (p.2.1 : ℝ) ≤ (-42 / 100 : ℝ) := by exact_mod_cast hbox.2.2.1
  exact nudge_box_in_annulus hx hylo hyhi hdx

/-- Any permutation of a pattern's stage slots preserves annular reach and rim clearance. -/
theorem thm_legal_pick_orders :
    (∀ pat ∈ patterns, ∀ perm : List (ℚ × ℚ × ℚ), perm.Perm (computeLayout pat) →
      (∀ p ∈ perm, inAnnulus p) ∧
        ∀ i ∈ ([0, 1, 2, 3] : List ℕ),
          inAnnulus (bagPoint i placeZ) ∧ inAnnulus (bagPoint i clearZ)) ∧
      clearZ - tileH / 2 - bagRimZ = rimClearanceMin := by
  refine ⟨?_, thm_lipschitz_clearance.1⟩
  intro pat hpat perm hperm
  have hreach := thm_workspace_reachability pat hpat
  refine ⟨fun p hp => hreach.1 p (hperm.subset hp), hreach.2⟩

end

end BotgeRoboticsLean
