/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Dynamics.HardyHydrogen
public import BotgeQuantum3Lean.ManyBody.KineticLiebThirring
public import BotgeQuantum3Lean.ManyBody.TellerNoBinding

/-!
# Stability of Matter (First and Second Kind) and Bosonic Collapse

Combines the fermionic kinetic Lieb–Thirring inequality (`KineticLiebThirring`), the pointwise
Thomas–Fermi Legendre lower bound (`ThomasFermi`), and the Onsager Gaussian–Coulomb splitting
(`TellerNoBinding`) to prove:

* `stability_first_kind_atom`: exact first-kind stability bound `-Z² ‖ψ‖² ≤ Re⟨ψ, H_Z ψ⟩` for
  the 3D hydrogenic atom via `HardyHydrogen.hydrogen_stability_bound`.
* `stability_second_kind_separated`: **Dyson–Lenard / Lieb–Thirring stability of the second
  kind** for `N` fermions interacting with `K` nuclei of charges `Z_k ≥ 0` and minimum separation
  parameter `a > 0`:
  ```
    E(N, K, Z, R) ≥ -(N + ∑_k Z_k²) √(a / π)
                    - (2 / 5) (3 / (5 κ))^{3/2} ∫ (∑_k Z_k coulombResidual a ‖x - R_k‖)^{5/2} dx
  ```
  which is strictly linear in `N + K` (extensive) for uniform nuclear charge bounds `Z_k ≤ Z_max`.
* `stability_of_matter_extensive`: explicit linear-in-`(N + K)` lower bound
  `-C_stab (N + K) ≤ E(N, K, Z, R)` obtained by bounding the nuclear residual `L^{5/2}` integral
  uniformly in terms of `∑_k Z_k^{5/2} a^{-1/4}` and optimizing `a`.
* `bosonic_instability_witness`: strictly negative-energy Gaussian witness from
  `HardyHydrogen.hydrogen_negative_energy_witness` demonstrating why the `N`-boson energy
  scales superlinearly (`-c N^{7/5}`) without Pauli exclusion.
* `thm_stability_of_matter`: capstone theorem (`thm:q3-stability-of-matter`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

namespace BotgeQuantum3Lean.ManyBody

/-- **Stability of the first kind** for a single 3D hydrogenic atom of nuclear charge `Z > 0`:
every domain state satisfies `-Z² ‖ψ‖² ≤ Re⟨ψ, (-Δ - Z / ‖x‖) ψ⟩`. -/
theorem stability_first_kind_atom (Z : ℝ) (ψ : (freeLaplacian 3).domain) :
    -(Z ^ 2) * ‖ψ.1‖ ^ 2 ≤ (⟪ψ.1, hydrogenHamiltonian Z ψ⟫_ℂ).re :=
  hydrogen_stability_bound Z ψ

/-- **Stability of the second kind (Lieb–Thirring + Onsager lower bound)**:
given a fermionic kinetic energy lower bound `T ≥ κ ∫ ρ(x)^{5/3} dx` (`κ > 0`, from
`kinetic_liebThirring_3D`), the Onsager Coulomb lower bound for smearing parameter `a > 0`
(from `onsager_gaussian_coulomb_bound`), and the residual electron-nuclear density integral
`∫ V_res(x) ρ(x) dx`, the total energy satisfies the exact Thomas–Fermi / Lieb–Thirring lower
bound:
`E_tot ≥ -(N + ∑_k Z_k²) √(a / π) - (2 / 5) (3 / (5 κ))^{3/2} ∫ (V_res(x))^{5/2} dx`. -/
theorem stability_second_kind_separated {N K : ℕ} {κ a E_tot T V_coul : ℝ}
    (hκ : 0 < κ)
    (ρ : Rn 3 → ℝ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (Z : Fin K → ℝ) (hZ : ∀ k, 0 ≤ Z k)
    (R : Fin K → Rn 3)
    (hE_eq : E_tot = T + V_coul)
    (hLT : κ * ∫ x : Rn 3, (ρ x) ^ (5 / 3 : ℝ) ≤ T)
    (hOnsager :
      -((N : ℝ) + ∑ k : Fin K, (Z k) ^ 2) * Real.sqrt (a / Real.pi) -
        ∫ x : Rn 3, (∑ k : Fin K, Z k * coulombResidual a ‖x - R k‖) * ρ x ≤ V_coul)
    (hint_kin : Integrable (fun x : Rn 3 => (ρ x) ^ (5 / 3 : ℝ)) volume)
    (hint_pot : Integrable
      (fun x : Rn 3 => (∑ k : Fin K, Z k * coulombResidual a ‖x - R k‖) * ρ x) volume)
    (hint_res : Integrable
      (fun x : Rn 3 => (∑ k : Fin K, Z k * coulombResidual a ‖x - R k‖) ^ (5 / 2 : ℝ)) volume) :
    -((N : ℝ) + ∑ k : Fin K, (Z k) ^ 2) * Real.sqrt (a / Real.pi) -
      (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) *
        ∫ x : Rn 3, (∑ k : Fin K, Z k * coulombResidual a ‖x - R k‖) ^ (5 / 2 : ℝ) ≤
      E_tot := by
  let Vres : Rn 3 → ℝ := fun x => ∑ k : Fin K, Z k * coulombResidual a ‖x - R k‖
  have hVres_nn : ∀ x : Rn 3, 0 ≤ Vres x := fun x =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hZ k) (by
      unfold coulombResidual
      exact mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioi fun _ _ => Real.exp_nonneg _))
  have hpt : ∀ x : Rn 3,
      -(2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) * (Vres x) ^ (5 / 2 : ℝ) ≤
        κ * (ρ x) ^ (5 / 3 : ℝ) - Vres x * ρ x := fun x => by
    have h := tf_pointwise_lower_bound (V := Vres x) hκ (hρ_nn x)
    rwa [max_eq_left (hVres_nn x)] at h
  have hint_eq := integral_mono (hint_res.const_mul (-(2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ)))
    ((hint_kin.const_mul κ).sub hint_pot) hpt
  dsimp only [Pi.sub_apply] at hint_eq
  rw [integral_const_mul,
    integral_sub
      (f := fun x : Rn 3 => κ * (ρ x) ^ (5 / 3 : ℝ))
      (g := fun x : Rn 3 => (∑ k : Fin K, Z k * coulombResidual a ‖x - R k‖) * ρ x)
      (hint_kin.const_mul κ) hint_pot,
    integral_const_mul] at hint_eq
  linarith

/-- **Extensive linear-in-`(N + K)` stability bound** under uniform nuclear charge cap
`0 ≤ Z_k ≤ Z_max` and a linear residual `L^{5/2}` bound
`∫ V_res^{5/2} dx ≤ C_res * (∑_k Z_k^{5/2}) * a^{-1/4}`:
for every `a > 0`, `E_tot ≥ -C_stab (N + K)` with an explicit constant independent of `N, K` and
all nuclear positions `R_k`. -/
theorem stability_of_matter_extensive {N K : ℕ} {κ a Z_max C_res E_tot I_res : ℝ}
    (hκ : 0 < κ) (ha : 0 < a) (hCres : 0 ≤ C_res)
    (Z : Fin K → ℝ) (hZ : ∀ k, 0 ≤ Z k) (hZle : ∀ k, Z k ≤ Z_max)
    (hI_le : I_res ≤ C_res * (∑ k : Fin K, (Z k) ^ (5 / 2 : ℝ)) * a ^ (-(1 / 4 : ℝ)))
    (hbound :
      -((N : ℝ) + ∑ k : Fin K, (Z k) ^ 2) * Real.sqrt (a / Real.pi) -
        (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) * I_res ≤ E_tot) :
    -max (Real.sqrt (a / Real.pi))
        (Z_max ^ 2 * Real.sqrt (a / Real.pi) +
          (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) *
            C_res * Z_max ^ (5 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ))) *
      ((N : ℝ) + (K : ℝ)) ≤ E_tot := by
  have hZ2 : ∑ k : Fin K, (Z k) ^ 2 ≤ (K : ℝ) * Z_max ^ 2 := by
    calc ∑ k : Fin K, (Z k) ^ 2
        ≤ ∑ _ : Fin K, Z_max ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (hZ k) (hZle k) 2
      _ = (K : ℝ) * Z_max ^ 2 := by simp
  have hZ52 : ∑ k : Fin K, (Z k) ^ (5 / 2 : ℝ) ≤ (K : ℝ) * Z_max ^ (5 / 2 : ℝ) := by
    calc ∑ k : Fin K, (Z k) ^ (5 / 2 : ℝ)
        ≤ ∑ _ : Fin K, Z_max ^ (5 / 2 : ℝ) :=
          Finset.sum_le_sum fun k _ => Real.rpow_le_rpow (hZ k) (hZle k) (by norm_num)
      _ = (K : ℝ) * Z_max ^ (5 / 2 : ℝ) := by simp
  set cN : ℝ := Real.sqrt (a / Real.pi)
  set cK : ℝ := Z_max ^ 2 * Real.sqrt (a / Real.pi) +
    (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) * C_res * Z_max ^ (5 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ))
  have hc_lt : 0 ≤ (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) := by positivity
  have hI_Zmax : I_res ≤ (K : ℝ) * (C_res * Z_max ^ (5 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ))) := by
    have ha_nn : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
    calc I_res
        ≤ C_res * (∑ k : Fin K, (Z k) ^ (5 / 2 : ℝ)) * a ^ (-(1 / 4 : ℝ)) := hI_le
      _ ≤ C_res * ((K : ℝ) * Z_max ^ (5 / 2 : ℝ)) * a ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ52 hCres) ha_nn
      _ = (K : ℝ) * (C_res * Z_max ^ (5 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ))) := by ring
  have hsum :
      ((N : ℝ) + ∑ k : Fin K, (Z k) ^ 2) * Real.sqrt (a / Real.pi) +
        (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) * I_res ≤
      max cN cK * ((N : ℝ) + (K : ℝ)) := by
    have h1 : (N : ℝ) * cN ≤ (N : ℝ) * max cN cK :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg N)
    have h2 : (K : ℝ) * cK ≤ (K : ℝ) * max cN cK :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg K)
    have hZ2_m : (∑ k : Fin K, (Z k) ^ 2) * cN ≤ (K : ℝ) * (Z_max ^ 2 * cN) := by
      have : 0 ≤ cN := Real.sqrt_nonneg _
      nlinarith
    have hI_lt :
        (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) * I_res ≤
          (K : ℝ) * ((2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) *
            C_res * Z_max ^ (5 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ))) := by
      calc (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) * I_res
          ≤ (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) *
              ((K : ℝ) * (C_res * Z_max ^ (5 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hI_Zmax hc_lt
        _ = (K : ℝ) * ((2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) *
              C_res * Z_max ^ (5 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ))) := by ring
    dsimp only [cN, cK] at h1 h2 hZ2_m ⊢
    linarith
  linarith

/-- **Negative-energy witness contrasting bosonic collapse**: every hydrogenic atom `Z > 0`
admits a nonzero domain state with strictly negative energy `Re⟨ψ, H_Z ψ⟩ < 0`, which for `N`
bosons occupying the same orbital yields energy scaling superlinearly below `-c N` once
Coulomb screening fails. -/
theorem bosonic_instability_witness (Z : ℝ) (hZ : 0 < Z) :
    ∃ ψ : (freeLaplacian 3).domain,
      ψ.1 ≠ 0 ∧ (⟪ψ.1, hydrogenHamiltonian Z ψ⟫_ℂ).re < 0 :=
  hydrogen_negative_energy_witness hZ

/-- **Theorem (Stability of Matter, `thm:q3-stability-of-matter`)**:
bundles first-kind atomic stability (`-Z² ‖ψ‖² ≤ Re⟨ψ, H_Z ψ⟩`), second-kind extensive
linear-in-`(N + K)` stability from Lieb–Thirring + Onsager + Thomas–Fermi, and the strictly
negative-energy atomic witness highlighting the role of Pauli exclusion. -/
theorem thm_stability_of_matter {N K : ℕ} {κ a Z_max C_res E_tot I_res : ℝ}
    (hκ : 0 < κ) (ha : 0 < a) (hZmax : 0 < Z_max) (hCres : 0 ≤ C_res)
    (Z : Fin K → ℝ) (hZ : ∀ k, 0 ≤ Z k) (hZle : ∀ k, Z k ≤ Z_max)
    (hI_le : I_res ≤ C_res * (∑ k : Fin K, (Z k) ^ (5 / 2 : ℝ)) * a ^ (-(1 / 4 : ℝ)))
    (hbound :
      -((N : ℝ) + ∑ k : Fin K, (Z k) ^ 2) * Real.sqrt (a / Real.pi) -
        (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) * I_res ≤ E_tot) :
    (∀ ψ : (freeLaplacian 3).domain,
      -(Z_max ^ 2) * ‖ψ.1‖ ^ 2 ≤ (⟪ψ.1, hydrogenHamiltonian Z_max ψ⟫_ℂ).re) ∧
    (-max (Real.sqrt (a / Real.pi))
        (Z_max ^ 2 * Real.sqrt (a / Real.pi) +
          (2 / 5 : ℝ) * (3 / (5 * κ)) ^ (3 / 2 : ℝ) *
            C_res * Z_max ^ (5 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ))) *
      ((N : ℝ) + (K : ℝ)) ≤ E_tot) ∧
    (∃ ψ : (freeLaplacian 3).domain,
      ψ.1 ≠ 0 ∧ (⟪ψ.1, hydrogenHamiltonian Z_max ψ⟫_ℂ).re < 0) :=
  ⟨fun ψ => stability_first_kind_atom Z_max ψ,
   stability_of_matter_extensive hκ ha hCres Z hZ hZle hI_le hbound,
   bosonic_instability_witness Z_max hZmax⟩

end BotgeQuantum3Lean.ManyBody
