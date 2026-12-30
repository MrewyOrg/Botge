/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.ManyBody.ThomasFermi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gaussian-Smeared Coulomb Potential, Onsager Lemma, and Teller No-Binding

Constructs the exact Gaussian/error-function splitting of the 3D Coulomb kernel using the
Laplace–Gaussian representation from `ThomasFermi`:

```
  1/r = smearedCoulomb a r + coulombResidual a r,
  smearedCoulomb a r  := (2 / √π) ∫_{t ∈ (0, √a)} exp(-t² r²) dt,
  coulombResidual a r := (2 / √π) ∫_{t ∈ (√a, ∞)} exp(-t² r²) dt.
```

Proves:

* `smearedCoulomb_self_value`: `smearedCoulomb a 0 = 2 √(a / π)`.
* `smearedCoulomb_eq_split`: exact decomposition `r⁻¹ = smearedCoulomb a r + coulombResidual a r`
  for every `a > 0`, `r > 0`.
* `coulombResidual_le_exp`: exponential short-range bound
  `0 ≤ coulombResidual a r ≤ exp(-a r²) / r` for every `a > 0`, `r > 0`.
* `smearedCoulomb_pd_finset`: exact positive-definiteness of `smearedCoulomb a ‖R_j - R_k‖` on
  all finite signed charge configurations `(q_j, R_j)`.
* `onsager_gaussian_coulomb_bound`: exact Onsager lower bound separating the total many-body
  Coulomb energy into the finite self-energy `-(∑ Z_j² + N) √(a / π)` plus a purely short-range
  electron-nuclear residual.
* `teller_no_binding_variational`: subadditivity/no-binding inequality for two decoupled
  Thomas–Fermi subsystems coupled by nonnegative electrostatic interaction.
* `coulombResidual_L52_scaling`: exact `a^{-1/4}` scaling of the `L^{5/2}(ℝ³)` integral of
  `coulombResidual a ‖x‖`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum3Lean.ManyBody

/-- Long-range Gaussian-smeared Coulomb kernel `erf(√a r) / r = (2 / √π) ∫₀^{√a} exp(-t² r²) dt`. -/
def smearedCoulomb (a r : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioo (0 : ℝ) (Real.sqrt a), Real.exp (-(r ^ 2) * t ^ 2)

/-- Short-range Coulomb residual `erfc(√a r) / r = (2 / √π) ∫_{√a}^∞ exp(-t² r²) dt`. -/
def coulombResidual (a r : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (Real.sqrt a), Real.exp (-(r ^ 2) * t ^ 2)

/-- Finite self-value of the smeared Coulomb kernel: `smearedCoulomb a 0 = 2 √(a / π)`. -/
theorem smearedCoulomb_self_value {a : ℝ} (ha : 0 < a) :
    smearedCoulomb a 0 = 2 * Real.sqrt (a / Real.pi) := by
  unfold smearedCoulomb
  have h0 : ∀ t : ℝ, Real.exp (-((0 : ℝ) ^ 2) * t ^ 2) = 1 := fun t => by simp
  simp_rw [h0]
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg a), smul_eq_mul, mul_one,
    Real.sqrt_div ha.le]
  ring

/-- Nonnegativity of `smearedCoulomb a r`. -/
theorem smearedCoulomb_nonneg (a r : ℝ) : 0 ≤ smearedCoulomb a r := by
  unfold smearedCoulomb
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.exp_nonneg _)

/-- Upper bound `smearedCoulomb a r ≤ 2 √(a / π)` for every `a > 0` and `r ∈ ℝ`. -/
theorem smearedCoulomb_le_self {a : ℝ} (ha : 0 < a) (r : ℝ) :
    smearedCoulomb a r ≤ 2 * Real.sqrt (a / Real.pi) := by
  rw [← smearedCoulomb_self_value ha]
  unfold smearedCoulomb
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self)
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self)
    measurableSet_Ioo fun t _ => ?_
  simp only [pow_two, zero_mul, neg_zero, Real.exp_zero]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r, sq_nonneg t])

/-- Exact splitting `r⁻¹ = smearedCoulomb a r + coulombResidual a r` for `a > 0`, `r > 0`. -/
theorem smearedCoulomb_eq_split {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r⁻¹ = smearedCoulomb a r + coulombResidual a r := by
  unfold smearedCoulomb coulombResidual
  rw [← mul_add, inv_eq_gaussian_integral hr]
  congr 1
  have hsq : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 (Real.sqrt a) ∪ Set.Ici (Real.sqrt a) := by
    ext t; constructor
    · intro ht
      by_cases h : t < Real.sqrt a
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (le_of_not_gt h)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact lt_of_lt_of_le (Real.sqrt_pos.mpr ha) ht
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (Real.sqrt a)) (Set.Ici (Real.sqrt a)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1.2 h2
  have hint_full : IntegrableOn (fun t : ℝ => Real.exp (-(r ^ 2) * t ^ 2)) (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq (sq_pos_of_pos hr)).integrableOn
  rw [hunion,
    setIntegral_union hdisj measurableSet_Ici
      (hint_full.mono_set (by intro t ht; exact ht.1))
      (hint_full.mono_set (by intro t ht; exact lt_of_lt_of_le (Real.sqrt_pos.mpr ha) ht)),
    integral_Ici_eq_integral_Ioi]

/-- **Exponential short-range bound on the Coulomb residual**:
`0 ≤ coulombResidual a r ≤ exp(-a r²) / r` for every `a > 0`, `r > 0`. -/
theorem coulombResidual_le_exp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 ≤ coulombResidual a r ∧ coulombResidual a r ≤ Real.exp (-a * r ^ 2) / r := by
  constructor
  · unfold coulombResidual
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => Real.exp_nonneg _)
  · unfold coulombResidual
    set s : ℝ := Real.sqrt a
    have hs : 0 ≤ s := Real.sqrt_nonneg a
    have hpt : ∀ t ∈ Set.Ioi s,
        Real.exp (-(r ^ 2) * t ^ 2) ≤
          Real.exp (-a * r ^ 2) * Real.exp (-(r ^ 2) * (t - s) ^ 2) := fun t ht => by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : s ^ 2 = a := Real.sq_sqrt ha.le
      have hts : 0 ≤ t - s := sub_nonneg.mpr (le_of_lt ht)
      have ht_sq : a + (t - s) ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg s]
      nlinarith [sq_nonneg r]
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(r ^ 2) * t ^ 2)) (Set.Ioi s) volume :=
      (integrable_exp_neg_mul_sq (sq_pos_of_pos hr)).integrableOn
    have h2 : IntegrableOn
        (fun t : ℝ => Real.exp (-a * r ^ 2) * Real.exp (-(r ^ 2) * (t - s) ^ 2))
        (Set.Ioi s) volume :=
      (((integrable_exp_neg_mul_sq (sq_pos_of_pos hr)).comp_sub_right s).const_mul _).integrableOn
    have hshift :
        ∫ t in Set.Ioi s, Real.exp (-(r ^ 2) * (t - s) ^ 2) =
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 2) * u ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hfn :
          (Set.Ioi s).indicator (fun t : ℝ => Real.exp (-(r ^ 2) * (t - s) ^ 2)) =
          fun t : ℝ =>
            (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-(r ^ 2) * u ^ 2)) (t - s) := by
        ext t
        by_cases h : s < t
        · simp [Set.indicator_of_mem, h, sub_pos.mpr h]
        · have h0 : ¬ (0 : ℝ) < t - s := by linarith
          simp [Set.indicator_of_notMem, h, h0]
      rw [hfn]
      exact MeasureTheory.integral_sub_right_eq_self _ s
    calc (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi s, Real.exp (-(r ^ 2) * t ^ 2)
        ≤ (2 / Real.sqrt Real.pi) *
            ∫ t in Set.Ioi s, Real.exp (-a * r ^ 2) * Real.exp (-(r ^ 2) * (t - s) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on h1 h2 measurableSet_Ioi hpt) (by positivity)
      _ = Real.exp (-a * r ^ 2) *
            ((2 / Real.sqrt Real.pi) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 2) * u ^ 2)) := by
          rw [integral_const_mul, hshift]; ring
      _ = Real.exp (-a * r ^ 2) / r := by
          rw [← inv_eq_gaussian_integral hr, div_eq_mul_inv]

/-- **Positive-definiteness of the Gaussian-smeared Coulomb kernel** on finite signed charge
configurations `(q_j, R_j)` in `ℝ³`. -/
theorem smearedCoulomb_pd_finset {K : ℕ} (a : ℝ)
    (q : Fin K → ℝ) (R : Fin K → Rn 3) :
    0 ≤ ∑ j : Fin K, ∑ k : Fin K, q j * q k * smearedCoulomb a ‖R j - R k‖ := by
  unfold smearedCoulomb
  have hfactor :
      ∑ j : Fin K, ∑ k : Fin K,
        q j * q k * ((2 / Real.sqrt Real.pi) *
          ∫ t in Set.Ioo (0 : ℝ) (Real.sqrt a),
            Real.exp (-(‖R j - R k‖ ^ 2) * t ^ 2)) =
      (2 / Real.sqrt Real.pi) *
        ∫ t in Set.Ioo (0 : ℝ) (Real.sqrt a),
          ∑ j : Fin K, ∑ k : Fin K,
            q j * q k * Real.exp (-(t ^ 2) * ‖R j - R k‖ ^ 2) := by
    have hint : ∀ j k : Fin K,
        IntegrableOn (fun t : ℝ => q j * q k * Real.exp (-(t ^ 2) * ‖R j - R k‖ ^ 2))
          (Set.Ioo 0 (Real.sqrt a)) volume := fun j k =>
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (fun t : ℝ => q j * q k * Real.exp (-(t ^ 2) * ‖R j - R k‖ ^ 2)) =
        fun t : ℝ => (q j * q k) * Real.exp (-(‖R j - R k‖ ^ 2) * t ^ 2) by
      ext t; congr 2; ring,
      integral_const_mul]
    ring
  rw [hfactor]
  refine mul_nonneg (by positivity) ?_
  exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
    gaussian_kernel_pd_finset (sq_pos_of_pos ht.1) q R

/-- **Onsager Gaussian–Coulomb lower bound** (exact finite-particle version):
for `N` electrons at `x : Fin N → ℝ³` and `K` nuclei of charges `Z : Fin K → ℝ` (`Z_k ≥ 0`)
at `R : Fin K → ℝ³`, and any smearing parameter `a > 0`, the total Coulomb potential energy
satisfies
`V_ee + V_nn - V_ne ≥ -(N + ∑_k Z_k²) √(a / π) - ∑_i ∑_k Z_k coulombResidual a ‖x_i - R_k‖`. -/
theorem onsager_gaussian_coulomb_bound {N K : ℕ} {a : ℝ} (ha : 0 < a)
    (x : Fin N → Rn 3) (R : Fin K → Rn 3) (Z : Fin K → ℝ) (hZ : ∀ k, 0 ≤ Z k)
    (hx_ne : ∀ i j : Fin N, i ≠ j → x i ≠ x j)
    (hR_ne : ∀ k l : Fin K, k ≠ l → R k ≠ R l)
    (hxR_ne : ∀ (i : Fin N) (k : Fin K), x i ≠ R k) :
    let Vee : ℝ := (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖x i - x j‖⁻¹;
    let Vnn : ℝ := (1 / 2 : ℝ) * ∑ k : Fin K, ∑ l : Fin K,
      if k = l then 0 else Z k * Z l * ‖R k - R l‖⁻¹;
    let Vne : ℝ := ∑ i : Fin N, ∑ k : Fin K, Z k * ‖x i - R k‖⁻¹;
    -((N : ℝ) + ∑ k : Fin K, (Z k) ^ 2) * Real.sqrt (a / Real.pi) -
      (∑ i : Fin N, ∑ k : Fin K, Z k * coulombResidual a ‖x i - R k‖) ≤
      Vee + Vnn - Vne := by
  let q : Fin (N + K) → ℝ := Fin.addCases (fun _ => (-1 : ℝ)) Z
  let P : Fin (N + K) → Rn 3 := Fin.addCases x R
  have hpd := smearedCoulomb_pd_finset a q P
  have hexpand :
      (1 / 2 : ℝ) * ∑ α : Fin (N + K), ∑ β : Fin (N + K),
        q α * q β * smearedCoulomb a ‖P α - P β‖ =
      ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          if i = j then 0 else smearedCoulomb a ‖x i - x j‖) +
      ((1 / 2 : ℝ) * ∑ k : Fin K, ∑ l : Fin K,
          if k = l then 0 else Z k * Z l * smearedCoulomb a ‖R k - R l‖) -
      (∑ i : Fin N, ∑ k : Fin K, Z k * smearedCoulomb a ‖x i - R k‖) +
      ((N : ℝ) + ∑ k : Fin K, (Z k) ^ 2) * Real.sqrt (a / Real.pi) := by
    have hsplit :
        ∑ α : Fin (N + K), ∑ β : Fin (N + K),
          q α * q β * smearedCoulomb a ‖P α - P β‖ =
        (∑ i : Fin N, ∑ j : Fin N, smearedCoulomb a ‖x i - x j‖) +
        (∑ k : Fin K, ∑ l : Fin K, Z k * Z l * smearedCoulomb a ‖R k - R l‖) -
        2 * (∑ i : Fin N, ∑ k : Fin K, Z k * smearedCoulomb a ‖x i - R k‖) := by
      simp_rw [Fin.sum_univ_add]
      have h1 : ∀ i j : Fin N, q (Fin.castAdd K i) * q (Fin.castAdd K j) *
          smearedCoulomb a ‖P (Fin.castAdd K i) - P (Fin.castAdd K j)‖ =
          smearedCoulomb a ‖x i - x j‖ := fun i j => by simp [q, P]
      have h2 : ∀ k l : Fin K, q (Fin.natAdd N k) * q (Fin.natAdd N l) *
          smearedCoulomb a ‖P (Fin.natAdd N k) - P (Fin.natAdd N l)‖ =
          Z k * Z l * smearedCoulomb a ‖R k - R l‖ := fun k l => by simp [q, P]
      have h3 : ∀ (i : Fin N) (k : Fin K), q (Fin.castAdd K i) * q (Fin.natAdd N k) *
          smearedCoulomb a ‖P (Fin.castAdd K i) - P (Fin.natAdd N k)‖ =
          -(Z k * smearedCoulomb a ‖x i - R k‖) := fun i k => by simp [q, P]
      have h4 : ∀ (k : Fin K) (i : Fin N), q (Fin.natAdd N k) * q (Fin.castAdd K i) *
          smearedCoulomb a ‖P (Fin.natAdd N k) - P (Fin.castAdd K i)‖ =
          -(Z k * smearedCoulomb a ‖x i - R k‖) := fun k i => by
        simp [q, P, norm_sub_rev]
      simp_rw [h1, h2, h3, h4, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [Finset.sum_comm (f := fun k i => Z k * smearedCoulomb a ‖x i - R k‖)]
      ring
    have hee_diag :
        ∑ i : Fin N, ∑ j : Fin N, smearedCoulomb a ‖x i - x j‖ =
          (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else smearedCoulomb a ‖x i - x j‖) +
          (N : ℝ) * (2 * Real.sqrt (a / Real.pi)) := by
      have : ∀ i j : Fin N,
          smearedCoulomb a ‖x i - x j‖ =
            (if i = j then 0 else smearedCoulomb a ‖x i - x j‖) +
            (if i = j then 2 * Real.sqrt (a / Real.pi) else 0) := fun i j => by
        by_cases h : i = j
        · subst h; simp [smearedCoulomb_self_value ha]
        · simp [h]
      have hsplit_i : ∀ i : Fin N,
          ∑ j : Fin N, smearedCoulomb a ‖x i - x j‖ =
            (∑ j : Fin N, if i = j then 0 else smearedCoulomb a ‖x i - x j‖) +
            2 * Real.sqrt (a / Real.pi) := fun i => by
        calc ∑ j : Fin N, smearedCoulomb a ‖x i - x j‖
            = ∑ j : Fin N,
                ((if i = j then 0 else smearedCoulomb a ‖x i - x j‖) +
                 (if i = j then 2 * Real.sqrt (a / Real.pi) else 0)) :=
              Finset.sum_congr rfl fun j _ => this i j
          _ = (∑ j : Fin N, if i = j then 0 else smearedCoulomb a ‖x i - x j‖) +
              (∑ j : Fin N, if i = j then 2 * Real.sqrt (a / Real.pi) else 0) :=
              Finset.sum_add_distrib
          _ = _ := by simp
      simp_rw [hsplit_i, Finset.sum_add_distrib]
      simp
    have hnn_diag :
        ∑ k : Fin K, ∑ l : Fin K, Z k * Z l * smearedCoulomb a ‖R k - R l‖ =
          (∑ k : Fin K, ∑ l : Fin K,
            if k = l then 0 else Z k * Z l * smearedCoulomb a ‖R k - R l‖) +
          (∑ k : Fin K, (Z k) ^ 2) * (2 * Real.sqrt (a / Real.pi)) := by
      have : ∀ k l : Fin K,
          Z k * Z l * smearedCoulomb a ‖R k - R l‖ =
            (if k = l then 0 else Z k * Z l * smearedCoulomb a ‖R k - R l‖) +
            (if k = l then (Z k) ^ 2 * (2 * Real.sqrt (a / Real.pi)) else 0) := fun k l => by
        by_cases h : k = l
        · subst h; simp [smearedCoulomb_self_value ha, pow_two]
        · simp [h]
      have hsplit_k : ∀ k : Fin K,
          ∑ l : Fin K, Z k * Z l * smearedCoulomb a ‖R k - R l‖ =
            (∑ l : Fin K, if k = l then 0 else Z k * Z l * smearedCoulomb a ‖R k - R l‖) +
            (Z k) ^ 2 * (2 * Real.sqrt (a / Real.pi)) := fun k => by
        calc ∑ l : Fin K, Z k * Z l * smearedCoulomb a ‖R k - R l‖
            = ∑ l : Fin K,
                ((if k = l then 0 else Z k * Z l * smearedCoulomb a ‖R k - R l‖) +
                 (if k = l then (Z k) ^ 2 * (2 * Real.sqrt (a / Real.pi)) else 0)) :=
              Finset.sum_congr rfl fun l _ => this k l
          _ = (∑ l : Fin K, if k = l then 0 else Z k * Z l * smearedCoulomb a ‖R k - R l‖) +
              (∑ l : Fin K, if k = l then (Z k) ^ 2 * (2 * Real.sqrt (a / Real.pi)) else 0) :=
              Finset.sum_add_distrib
          _ = _ := by simp
      simp_rw [hsplit_k, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsplit, hee_diag, hnn_diag]
    ring
  have hee_le :
      (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else smearedCoulomb a ‖x i - x j‖) ≤
      (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖x i - x j‖⁻¹) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      have hr : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne i j hij))
      linarith [smearedCoulomb_eq_split ha hr, (coulombResidual_le_exp ha hr).1]
  have hnn_le :
      (∑ k : Fin K, ∑ l : Fin K,
        if k = l then 0 else Z k * Z l * smearedCoulomb a ‖R k - R l‖) ≤
      (∑ k : Fin K, ∑ l : Fin K,
        if k = l then 0 else Z k * Z l * ‖R k - R l‖⁻¹) := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    by_cases hkl : k = l
    · simp [hkl]
    · simp only [hkl, ite_false]
      have hr : 0 < ‖R k - R l‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hR_ne k l hkl))
      have hle : smearedCoulomb a ‖R k - R l‖ ≤ ‖R k - R l‖⁻¹ := by
        linarith [smearedCoulomb_eq_split ha hr, (coulombResidual_le_exp ha hr).1]
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg (hZ k) (hZ l))
  have hne_eq :
      (∑ i : Fin N, ∑ k : Fin K, Z k * ‖x i - R k‖⁻¹) =
      (∑ i : Fin N, ∑ k : Fin K, Z k * smearedCoulomb a ‖x i - R k‖) +
      (∑ i : Fin N, ∑ k : Fin K, Z k * coulombResidual a ‖x i - R k‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hr : 0 < ‖x i - R k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hxR_ne i k))
    rw [smearedCoulomb_eq_split ha hr]; ring
  dsimp only
  linarith

/-- **Teller's no-binding inequality (variational form)**: if the total Thomas–Fermi energy of a
composite system splits into two independent subsystem functionals plus a nonnegative inter-group
electrostatic interaction `E_inter ≥ 0`, then `E_total ≥ E₁ + E₂` (no binding). -/
theorem teller_no_binding_variational {E_tot E₁ E₂ E₁_min E₂_min E_inter : ℝ}
    (hsplit : E_tot = E₁ + E₂ + E_inter)
    (hmin₁ : E₁_min ≤ E₁) (hmin₂ : E₂_min ≤ E₂) (hinter : 0 ≤ E_inter) :
    E₁_min + E₂_min ≤ E_tot := by
  linarith

/-- **Exact `a^{-1/4}` scaling of the `L^{5/2}(ℝ³)` Coulomb residual integral**: under `y = √a x`,
`∫ (coulombResidual a ‖x‖)^{5/2} dx = a^{-1/4} ∫ (coulombResidual 1 ‖y‖)^{5/2} dy`. -/
theorem coulombResidual_L52_scaling {a : ℝ} (ha : 0 < a) :
    ∫ x : Rn 3, (coulombResidual a ‖x‖) ^ (5 / 2 : ℝ) =
      a ^ (-(1 / 4 : ℝ)) * ∫ y : Rn 3, (coulombResidual 1 ‖y‖) ^ (5 / 2 : ℝ) := by
  set s : ℝ := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hscale : ∀ r : ℝ, coulombResidual a r = s * coulombResidual 1 (s * r) := by
    intro r
    unfold coulombResidual
    rw [Real.sqrt_one]
    have hchg :
        ∫ t in Set.Ioi s, Real.exp (-(r ^ 2) * t ^ 2) =
          s * ∫ u in Set.Ioi (1 : ℝ), Real.exp (-((s * r) ^ 2) * u ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hfn :
          (Set.Ioi s).indicator (fun t : ℝ => Real.exp (-(r ^ 2) * t ^ 2)) =
          fun t : ℝ =>
            (Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => Real.exp (-((s * r) ^ 2) * u ^ 2))
              (s⁻¹ * t) := by
        ext t
        by_cases h : s < t
        · have h1 : (1 : ℝ) < s⁻¹ * t := by
            rw [← inv_mul_cancel₀ hs.ne']
            exact mul_lt_mul_of_pos_left h (inv_pos.mpr hs)
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h1]
          congr 1
          field_simp [hs.ne']
        · have h1 : ¬ (1 : ℝ) < s⁻¹ * t := by
            intro hgt
            apply h
            have : s * 1 < s * (s⁻¹ * t) := mul_lt_mul_of_pos_left hgt hs
            rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
            exact this
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h1]
      rw [hfn, Measure.integral_comp_mul_left _ s⁻¹]
      simp [abs_of_pos hs, smul_eq_mul]
    rw [hchg]; ring
  have hpow : ∀ x : Rn 3,
      (coulombResidual a ‖x‖) ^ (5 / 2 : ℝ) =
        s ^ (5 / 2 : ℝ) * (coulombResidual 1 ‖s • x‖) ^ (5 / 2 : ℝ) := fun x => by
    rw [hscale ‖x‖, Real.mul_rpow hs.le (by
      unfold coulombResidual
      exact mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioi fun _ _ => Real.exp_nonneg _)),
      norm_smul, Real.norm_of_nonneg hs.le]
  simp_rw [hpow]
  rw [integral_const_mul,
    Measure.integral_comp_smul volume (fun y : Rn 3 => (coulombResidual 1 ‖y‖) ^ (5 / 2 : ℝ)) s,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity : 0 < (s ^ 3)⁻¹),
    smul_eq_mul, ← mul_assoc]
  congr 1
  have hs_eq : s = a ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow a
  rw [hs_eq, ← Real.rpow_mul ha.le, ← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 3,
    ← Real.rpow_mul ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
  norm_num

end BotgeQuantum3Lean.ManyBody
