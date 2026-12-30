/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.SpectralAsymptotics.BirmanSchwinger

/-!
# Lieb–Thirring Eigenvalue Moment Inequalities in 1D and 3D

Derives explicit Lieb–Thirring inequalities for all moments `γ > 1/2` (including the `γ = 1`
kinetic-energy / stability-of-matter case) from the Birman–Schwinger bounds of
`BirmanSchwinger.lean` via threshold splitting `V ↦ (V - E/2)_+` and the layer-cake identity:

* `posPartSub`: thresholded positive part `(V(x) - τ)_+ = max (V(x) - τ) 0`.
* `layerCake_sum_rpow`: finite layer-cake identity
  `∑ j, μ_j^γ = γ ∫_0^∞ E^{γ - 1} #{j : E ≤ μ_j} dE`.
* `ltConst1D`, `ltConst3D`: explicit closed-form Lieb–Thirring constants with
  `ltConst1D 1 = 4 / 3` and `ltConst3D 1 = 4 / (15 * π)`.
* `liebThirring_1D`, `liebThirring_3D`: general `γ > 1/2` bounds for `-Δ - V`.
* `liebThirring_1D_semiclassical`, `liebThirring_3D_semiclassical`: `ℏ^{-n}` scaling for
  `-ℏ² Δ - V`.
* `thm_birman_schwinger_lieb_thirring`: capstone theorem (`thm:q2-birman-schwinger-lieb-thirring`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

namespace BotgeQuantum2Lean.SpectralAsymptotics

/-! ### Threshold splitting and layer-cake identity -/

/-- Thresholded positive part `(V(x) - τ)_+ = max (V(x) - τ) 0`. -/
def posPartSub {n : ℕ} (V : Rn n → ℝ) (τ : ℝ) (x : Rn n) : ℝ := max (V x - τ) 0

/-- `posPartSub` is everywhere non-negative. -/
theorem posPartSub_nonneg {n : ℕ} (V : Rn n → ℝ) (τ : ℝ) (x : Rn n) :
    0 ≤ posPartSub V τ x := le_max_right _ _

/-- `posPartSub V τ x ≤ V x` when `0 ≤ V x` and `0 ≤ τ`. -/
theorem posPartSub_le_self {n : ℕ} {V : Rn n → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hVnn : ∀ x, 0 ≤ V x) (x : Rn n) : posPartSub V τ x ≤ V x :=
  max_le (by linarith) (hVnn x)

/-- Threshold splitting preserves `AEStronglyMeasurable`. -/
theorem posPartSub_aestronglyMeasurable {n : ℕ} {V : Rn n → ℝ}
    (hVm : AEStronglyMeasurable V volume) (τ : ℝ) :
    AEStronglyMeasurable (posPartSub V τ) volume :=
  (hVm.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const

/-- Threshold splitting preserves `Integrable` when `V ≥ 0` and `τ ≥ 0`. -/
theorem posPartSub_integrable {n : ℕ} {V : Rn n → ℝ}
    (hVm : AEStronglyMeasurable V volume) (hVnn : ∀ x, 0 ≤ V x)
    (hVint : Integrable V volume) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (posPartSub V τ) volume :=
  hVint.mono' (posPartSub_aestronglyMeasurable hVm τ) (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (posPartSub_nonneg V τ x)]
    exact posPartSub_le_self hτ hVnn x)

private theorem re_ofReal_mul_inner_self {n : ℕ} (a : ℝ) (ψ : L2 (Rn n)) :
    ((a : ℂ) * ⟪ψ, ψ⟫_ℂ).re = a * ‖ψ‖ ^ 2 := by
  rw [Complex.re_ofReal_mul]
  exact congrArg (a * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) ψ)

/-- Variational threshold splitting: a subspace where `Re ⟪ψ, (-Δ - V + E) ψ⟫ ≤ 0` also
satisfies `Re ⟪ψ, (-Δ - (V - τ)_+ + (E - τ)) ψ⟫ ≤ 0`. -/
theorem neg_energy_split {n : ℕ} {V : Rn n → ℝ} (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    {E τ : ℝ} (hτ : 0 ≤ τ) (ψ : (freeLaplacian n).domain)
    (hneg : (⟪ψ.1, freeLaplacian n ψ + (E : ℂ) • ψ.1⟫_ℂ).re ≤
      ∫ x : Rn n, V x * ‖ψ.1 x‖ ^ 2) :
    (⟪ψ.1, freeLaplacian n ψ + ((E - τ : ℝ) : ℂ) • ψ.1⟫_ℂ).re ≤
      ∫ x : Rn n, posPartSub V τ x * ‖ψ.1 x‖ ^ 2 := by
  have hψ2 : Integrable (fun x : Rn n => ‖ψ.1 x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ.1)).mp (Lp.memLp ψ.1)
  have hVψ : Integrable (fun x : Rn n => V x * ‖ψ.1 x‖ ^ 2) volume :=
    (hψ2.const_mul M).mono' (hVm.mul (Lp.aestronglyMeasurable ψ.1 |>.norm.pow 2))
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hVnn x) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hVbd x) (sq_nonneg _))
  have hPψ : Integrable (fun x : Rn n => posPartSub V τ x * ‖ψ.1 x‖ ^ 2) volume :=
    (hψ2.const_mul M).mono'
      ((posPartSub_aestronglyMeasurable hVm τ).mul (Lp.aestronglyMeasurable ψ.1 |>.norm.pow 2))
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (posPartSub_nonneg V τ x) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right ((posPartSub_le_self hτ hVnn x).trans (hVbd x))
          (sq_nonneg _))
  have hnorm_eq : ∫ x : Rn n, ‖ψ.1 x‖ ^ 2 = ‖ψ.1‖ ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ.1
    rw [L2.inner_def] at h
    have hc : (fun x : Rn n => ⟪ψ.1 x, ψ.1 x⟫_ℂ) = fun x => ((‖ψ.1 x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hc, integral_complex_ofReal] at h
    have hre := congrArg Complex.re h
    rw [Complex.ofReal_re] at hre
    have hR : ((‖ψ.1‖ : ℂ) ^ 2).re = ‖ψ.1‖ ^ 2 := by
      rw [show ((‖ψ.1‖ : ℂ) ^ 2) = ((‖ψ.1‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    exact hre.trans hR
  have hmono : ∫ x : Rn n, V x * ‖ψ.1 x‖ ^ 2 ≤
      (∫ x : Rn n, posPartSub V τ x * ‖ψ.1 x‖ ^ 2) + τ * ‖ψ.1‖ ^ 2 := by
    rw [← hnorm_eq, ← integral_const_mul, ← integral_add hPψ (hψ2.const_mul τ)]
    exact integral_mono hVψ (hPψ.add (hψ2.const_mul τ)) fun x => by
      dsimp only [Pi.add_apply]
      have hle : V x ≤ posPartSub V τ x + τ := by
        have := le_max_left (V x - τ) 0; unfold posPartSub; linarith
      nlinarith [sq_nonneg ‖ψ.1 x‖]
  have hsplit : (⟪ψ.1, freeLaplacian n ψ + ((E - τ : ℝ) : ℂ) • ψ.1⟫_ℂ).re =
      (⟪ψ.1, freeLaplacian n ψ + (E : ℂ) • ψ.1⟫_ℂ).re - τ * ‖ψ.1‖ ^ 2 := by
    rw [show ((E - τ : ℝ) : ℂ) • ψ.1 = (E : ℂ) • ψ.1 - (τ : ℂ) • ψ.1 by
      push_cast; rw [sub_smul]]
    rw [← add_sub_assoc, inner_sub_right, Complex.sub_re, inner_smul_right,
      re_ofReal_mul_inner_self τ ψ.1]
  linarith

private theorem integrable_sum_of_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Elementary finite layer-cake identity:
`∑ j, (μ j)^γ = γ ∫_0^∞ E^{γ - 1} #{j : E ≤ μ j} dE` for `μ j ≥ 0` and `γ > 0`. -/
theorem layerCake_sum_rpow {N : ℕ} (μ : Fin N → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    {γ : ℝ} (hγ : 0 < γ) :
    ∑ j : Fin N, (μ j) ^ γ =
      γ * ∫ E in Set.Ioi (0 : ℝ),
        E ^ (γ - 1) * ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ) := by
  have hterm : ∀ j : Fin N,
      ∫ E in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc (0 : ℝ) (μ j))
        (fun E => E ^ (γ - 1)) E = (μ j) ^ γ / γ := fun j => by
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self]
    rw [← intervalIntegral.integral_of_le (hμ j)]
    rw [_root_.integral_rpow (Or.inl (by linarith))]
    rw [show γ - 1 + 1 = γ by ring, Real.zero_rpow hγ.ne', sub_zero]
  have hint : ∀ j : Fin N, IntegrableOn
      (Set.indicator (Set.Ioc (0 : ℝ) (μ j)) (fun E => E ^ (γ - 1))) (Set.Ioi 0) volume := fun j =>
    let hI : IntegrableOn (fun E : ℝ => E ^ (γ - 1)) (Set.Ioc 0 (μ j)) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 1)
        (a := 0) (b := μ j)).1
    (integrable_indicator_iff measurableSet_Ioc |>.mpr hI).integrableOn
  have hcongr : ∫ E in Set.Ioi (0 : ℝ),
        E ^ (γ - 1) * ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ) =
      ∫ E in Set.Ioi (0 : ℝ),
        ∑ j : Fin N, Set.indicator (Set.Ioc (0 : ℝ) (μ j)) (fun E => E ^ (γ - 1)) E := by
    refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
    have hE0 : 0 < E := hE
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hle : E ≤ μ j
    · rw [ite_eq_left hle, Nat.cast_one, mul_one,
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hE0, hle⟩)]
    · rw [ite_eq_right hle, Nat.cast_zero, mul_zero,
        Set.indicator_of_notMem (fun (hm : E ∈ Set.Ioc (0 : ℝ) (μ j)) => hle hm.2)]
  have hsum_int : ∀ s : Finset (Fin N),
      ∫ E in Set.Ioi (0 : ℝ),
        ∑ j ∈ s, Set.indicator (Set.Ioc (0 : ℝ) (μ j)) (fun E => E ^ (γ - 1)) E =
      ∑ j ∈ s, ∫ E in Set.Ioi (0 : ℝ),
        Set.indicator (Set.Ioc (0 : ℝ) (μ j)) (fun E => E ^ (γ - 1)) E := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hint a)
          (integrable_sum_of_mem t fun b _ => hint b), ih]
  rw [hcongr, hsum_int Finset.univ]
  simp_rw [hterm, ← Finset.sum_div]
  field_simp [hγ.ne']

/-! ### Explicit Lieb–Thirring constants and pointwise power integrals -/

/-- Explicit 1D Lieb–Thirring constant for moment `γ > 1 / 2`:
`ltConst1D γ = γ * 2^(γ - 1) / ((γ - 1/2) * (γ + 1/2))`. At `γ = 1`, `ltConst1D 1 = 4 / 3`. -/
def ltConst1D (γ : ℝ) : ℝ := γ * (2 : ℝ) ^ (γ - 1) / ((γ - 1 / 2) * (γ + 1 / 2))

/-- Explicit 3D Lieb–Thirring constant for moment `γ > 1 / 2`:
`ltConst3D γ = γ * 2^(γ - 2) / (π * (γ - 1/2) * (γ + 1/2) * (γ + 3/2))`.
At `γ = 1`, `ltConst3D 1 = 4 / (15 * π)`. -/
def ltConst3D (γ : ℝ) : ℝ :=
  γ * (2 : ℝ) ^ (γ - 2) / (Real.pi * (γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2))

/-- Exact value `ltConst1D 1 = 4 / 3`. -/
theorem ltConst1D_one : ltConst1D 1 = 4 / 3 := by
  unfold ltConst1D; norm_num

/-- Exact value `ltConst3D 1 = 4 / (15 * π)`. -/
theorem ltConst3D_one : ltConst3D 1 = 4 / (15 * Real.pi) := by
  unfold ltConst3D
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  ring

private theorem integral_lt1D_kernel {v γ : ℝ} (hv : 0 ≤ v) (hγ : 1 / 2 < γ) :
    ∫ E in Set.Ioi (0 : ℝ), E ^ (γ - 3 / 2) * max (v - E / 2) 0 =
      (2 : ℝ) ^ (γ - 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2)) * v ^ (γ + 1 / 2) := by
  have h1 : (-1 : ℝ) < γ - 3 / 2 := by linarith
  have h2 : (-1 : ℝ) < γ - 1 / 2 := by linarith
  have hsupp : ∀ E ∈ Set.Ioi (0 : ℝ),
      E ^ (γ - 3 / 2) * max (v - E / 2) 0 =
        Set.indicator (Set.Ioc (0 : ℝ) (2 * v))
          (fun E => v * E ^ (γ - 3 / 2) - (1 / 2) * E ^ (γ - 1 / 2)) E := fun E hE => by
    have hE0 : 0 < E := hE
    by_cases hle : E ≤ 2 * v
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hE0, hle⟩), max_eq_left (by linarith)]
      have hpow : E ^ (γ - 3 / 2) * E = E ^ (γ - 1 / 2) := by
        rw [← Real.rpow_add_one hE0.ne']; congr 1; ring
      calc E ^ (γ - 3 / 2) * (v - E / 2)
          = v * E ^ (γ - 3 / 2) - (1 / 2) * (E ^ (γ - 3 / 2) * E) := by ring
        _ = v * E ^ (γ - 3 / 2) - (1 / 2) * E ^ (γ - 1 / 2) := by rw [hpow]
    · rw [Set.indicator_of_notMem (fun (hm : E ∈ Set.Ioc (0 : ℝ) (2 * v)) => hle hm.2),
        max_eq_right (by linarith), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hsupp, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * v)]
  have hi1 : IntervalIntegrable (fun E : ℝ => E ^ (γ - 3 / 2)) volume 0 (2 * v) :=
    intervalIntegral.intervalIntegrable_rpow' h1
  have hi2 : IntervalIntegrable (fun E : ℝ => E ^ (γ - 1 / 2)) volume 0 (2 * v) :=
    intervalIntegral.intervalIntegrable_rpow' h2
  rw [intervalIntegral.integral_sub (hi1.const_mul v) (hi2.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    _root_.integral_rpow (Or.inl h1),
    _root_.integral_rpow (Or.inl h2)]
  have hg1 : γ - 3 / 2 + 1 = γ - 1 / 2 := by ring
  have hg2 : γ - 1 / 2 + 1 = γ + 1 / 2 := by ring
  rw [hg1, hg2, Real.zero_rpow (by linarith : γ - 1 / 2 ≠ 0),
    Real.zero_rpow (by linarith : γ + 1 / 2 ≠ 0), sub_zero, sub_zero,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hv,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hv]
  have hv1 : v * v ^ (γ - 1 / 2) = v ^ (γ + 1 / 2) := by
    by_cases hv0 : v = 0
    · rw [hv0, zero_mul, Real.zero_rpow (by linarith : γ + 1 / 2 ≠ 0)]
    · rw [← Real.rpow_one_add' (lt_of_le_of_ne hv (Ne.symm hv0)).le (by linarith)]
      congr 1; ring
  have h2pow : (2 : ℝ) ^ (γ + 1 / 2) = 2 * (2 : ℝ) ^ (γ - 1 / 2) := by
    rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
    congr 1; ring
  rw [h2pow]
  have h1ne : γ - 1 / 2 ≠ 0 := by linarith
  have h2ne : γ + 1 / 2 ≠ 0 := by linarith
  calc v * ((2 : ℝ) ^ (γ - 1 / 2) * v ^ (γ - 1 / 2) / (γ - 1 / 2)) -
          1 / 2 * (2 * (2 : ℝ) ^ (γ - 1 / 2) * v ^ (γ + 1 / 2) / (γ + 1 / 2))
      = (2 : ℝ) ^ (γ - 1 / 2) * (v * v ^ (γ - 1 / 2)) / (γ - 1 / 2) -
          (2 : ℝ) ^ (γ - 1 / 2) * v ^ (γ + 1 / 2) / (γ + 1 / 2) := by ring
    _ = (2 : ℝ) ^ (γ - 1 / 2) * v ^ (γ + 1 / 2) / (γ - 1 / 2) -
          (2 : ℝ) ^ (γ - 1 / 2) * v ^ (γ + 1 / 2) / (γ + 1 / 2) := by rw [hv1]
    _ = (2 : ℝ) ^ (γ - 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2)) * v ^ (γ + 1 / 2) := by
          have hfact : ∀ (A B : ℝ), A / (γ - 1 / 2) - A / (γ + 1 / 2) =
              A / ((γ - 1 / 2) * (γ + 1 / 2)) := fun A _ => by
            rw [div_sub_div _ _ h1ne h2ne]; congr 1; ring
          calc (2 : ℝ) ^ (γ - 1 / 2) * v ^ (γ + 1 / 2) / (γ - 1 / 2) -
                (2 : ℝ) ^ (γ - 1 / 2) * v ^ (γ + 1 / 2) / (γ + 1 / 2)
              = ((2 : ℝ) ^ (γ - 1 / 2) * v ^ (γ + 1 / 2)) / ((γ - 1 / 2) * (γ + 1 / 2)) :=
                hfact _ 0
            _ = (2 : ℝ) ^ (γ - 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2)) * v ^ (γ + 1 / 2) := by
                ring

private theorem integral_lt3D_kernel {v γ : ℝ} (hv : 0 ≤ v) (hγ : 1 / 2 < γ) :
    ∫ E in Set.Ioi (0 : ℝ), E ^ (γ - 3 / 2) * (max (v - E / 2) 0) ^ 2 =
      (2 : ℝ) ^ (γ + 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) * v ^ (γ + 3 / 2) := by
  have h1 : (-1 : ℝ) < γ - 3 / 2 := by linarith
  have h2 : (-1 : ℝ) < γ - 1 / 2 := by linarith
  have h3 : (-1 : ℝ) < γ + 1 / 2 := by linarith
  have hsupp : ∀ E ∈ Set.Ioi (0 : ℝ),
      E ^ (γ - 3 / 2) * (max (v - E / 2) 0) ^ 2 =
        Set.indicator (Set.Ioc (0 : ℝ) (2 * v))
          (fun E => v ^ 2 * E ^ (γ - 3 / 2) - v * E ^ (γ - 1 / 2) +
            (1 / 4) * E ^ (γ + 1 / 2)) E := fun E hE => by
    have hE0 : 0 < E := hE
    by_cases hle : E ≤ 2 * v
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hE0, hle⟩), max_eq_left (by linarith)]
      have hp1 : E ^ (γ - 3 / 2) * E = E ^ (γ - 1 / 2) := by
        rw [← Real.rpow_add_one hE0.ne']; congr 1; ring
      have hp2 : E ^ (γ - 3 / 2) * E ^ 2 = E ^ (γ + 1 / 2) := by
        rw [sq, ← mul_assoc, hp1, ← Real.rpow_add_one hE0.ne']; congr 1; ring
      calc E ^ (γ - 3 / 2) * (v - E / 2) ^ 2
          = v ^ 2 * E ^ (γ - 3 / 2) - v * (E ^ (γ - 3 / 2) * E) +
              (1 / 4) * (E ^ (γ - 3 / 2) * E ^ 2) := by ring
        _ = v ^ 2 * E ^ (γ - 3 / 2) - v * E ^ (γ - 1 / 2) +
              (1 / 4) * E ^ (γ + 1 / 2) := by rw [hp1, hp2]
    · rw [Set.indicator_of_notMem (fun (hm : E ∈ Set.Ioc (0 : ℝ) (2 * v)) => hle hm.2),
        max_eq_right (by linarith)]; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioi hsupp, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * v)]
  have hi1 : IntervalIntegrable (fun E : ℝ => E ^ (γ - 3 / 2)) volume 0 (2 * v) :=
    intervalIntegral.intervalIntegrable_rpow' h1
  have hi2 : IntervalIntegrable (fun E : ℝ => E ^ (γ - 1 / 2)) volume 0 (2 * v) :=
    intervalIntegral.intervalIntegrable_rpow' h2
  have hi3 : IntervalIntegrable (fun E : ℝ => E ^ (γ + 1 / 2)) volume 0 (2 * v) :=
    intervalIntegral.intervalIntegrable_rpow' h3
  rw [intervalIntegral.integral_add ((hi1.const_mul (v ^ 2)).sub (hi2.const_mul v))
      (hi3.const_mul (1 / 4)),
    intervalIntegral.integral_sub (hi1.const_mul (v ^ 2)) (hi2.const_mul v),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    _root_.integral_rpow (Or.inl h1),
    _root_.integral_rpow (Or.inl h2),
    _root_.integral_rpow (Or.inl h3)]
  have hg1 : γ - 3 / 2 + 1 = γ - 1 / 2 := by ring
  have hg2 : γ - 1 / 2 + 1 = γ + 1 / 2 := by ring
  have hg3 : γ + 1 / 2 + 1 = γ + 3 / 2 := by ring
  rw [hg1, hg2, hg3,
    Real.zero_rpow (by linarith : γ - 1 / 2 ≠ 0),
    Real.zero_rpow (by linarith : γ + 1 / 2 ≠ 0),
    Real.zero_rpow (by linarith : γ + 3 / 2 ≠ 0),
    sub_zero, sub_zero, sub_zero,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hv,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hv,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hv]
  have hv1 : v ^ 2 * v ^ (γ - 1 / 2) = v ^ (γ + 3 / 2) := by
    by_cases hv0 : v = 0
    · rw [hv0]; simp [Real.zero_rpow (by linarith : γ + 3 / 2 ≠ 0)]
    · have hp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      rw [← Real.rpow_natCast v 2, ← Real.rpow_add hp]; congr 1; norm_num; ring
  have hv2 : v * v ^ (γ + 1 / 2) = v ^ (γ + 3 / 2) := by
    by_cases hv0 : v = 0
    · rw [hv0, zero_mul, Real.zero_rpow (by linarith : γ + 3 / 2 ≠ 0)]
    · rw [← Real.rpow_one_add' (lt_of_le_of_ne hv (Ne.symm hv0)).le (by linarith)]
      congr 1; ring
  have h2a : (2 : ℝ) ^ (γ - 1 / 2) = (2 : ℝ) ^ (γ + 1 / 2) / 2 := by
    have : (2 : ℝ) ^ (γ + 1 / 2) = (2 : ℝ) ^ (γ - 1 / 2) * 2 := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    linarith
  have h2b : (2 : ℝ) ^ (γ + 3 / 2) = (2 : ℝ) ^ (γ + 1 / 2) * 2 := by
    rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  rw [h2a, h2b]
  have h1ne : γ - 1 / 2 ≠ 0 := by linarith
  have h2ne : γ + 1 / 2 ≠ 0 := by linarith
  have h3ne : γ + 3 / 2 ≠ 0 := by linarith
  calc v ^ 2 * ((2 : ℝ) ^ (γ + 1 / 2) / 2 * v ^ (γ - 1 / 2) / (γ - 1 / 2)) -
          v * ((2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 1 / 2) / (γ + 1 / 2)) +
          1 / 4 * ((2 : ℝ) ^ (γ + 1 / 2) * 2 * v ^ (γ + 3 / 2) / (γ + 3 / 2))
      = (2 : ℝ) ^ (γ + 1 / 2) * (v ^ 2 * v ^ (γ - 1 / 2)) / (2 * (γ - 1 / 2)) -
          (2 : ℝ) ^ (γ + 1 / 2) * (v * v ^ (γ + 1 / 2)) / (γ + 1 / 2) +
          (2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 3 / 2) / (2 * (γ + 3 / 2)) := by
          have h2g1 : 2 * (γ - 1 / 2) ≠ 0 := by linarith
          have h2g3 : 2 * (γ + 3 / 2) ≠ 0 := by linarith
          have h2g1' : -1 + γ * 2 ≠ 0 := by linarith
          have h2g3' : 3 + γ * 2 ≠ 0 := by linarith
          field_simp [h1ne, h2ne, h3ne, h2g1, h2g3, h2g1', h2g3']; ring
    _ = (2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 3 / 2) / (2 * (γ - 1 / 2)) -
          (2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 3 / 2) / (γ + 1 / 2) +
          (2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 3 / 2) / (2 * (γ + 3 / 2)) := by rw [hv1, hv2]
    _ = (2 : ℝ) ^ (γ + 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) *
          v ^ (γ + 3 / 2) := by
          have hfact : ∀ (A : ℝ),
              A / (2 * (γ - 1 / 2)) - A / (γ + 1 / 2) + A / (2 * (γ + 3 / 2)) =
                A / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) := fun A => by
            have h2g1 : 2 * (γ - 1 / 2) ≠ 0 := by linarith
            have h2g3 : 2 * (γ + 3 / 2) ≠ 0 := by linarith
            rw [div_sub_div _ _ h2g1 h2ne, div_add_div _ _ (mul_ne_zero h2g1 h2ne) h2g3,
              div_eq_div_iff (mul_ne_zero (mul_ne_zero h2g1 h2ne) h2g3)
                (mul_ne_zero (mul_ne_zero h1ne h2ne) h3ne)]
            ring
          calc (2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 3 / 2) / (2 * (γ - 1 / 2)) -
                (2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 3 / 2) / (γ + 1 / 2) +
                (2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 3 / 2) / (2 * (γ + 3 / 2))
              = ((2 : ℝ) ^ (γ + 1 / 2) * v ^ (γ + 3 / 2)) /
                  ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) := hfact _
            _ = (2 : ℝ) ^ (γ + 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) *
                  v ^ (γ + 3 / 2) := by ring

/-! ### 1D and 3D Lieb–Thirring inequalities and semiclassical scaling -/

private theorem integrable_lt_filter {n : ℕ} {V : Rn n → ℝ}
    (hVm : AEStronglyMeasurable V volume) {M : ℝ} (hVnn : ∀ x, 0 ≤ V x)
    (hVint : Integrable V volume) {p : ℝ} (hp : 1 ≤ p)
    (hfun : ∀ x, (V x) ^ p ≤ M ^ (p - 1) * V x) :
    Integrable (fun x : Rn n => (V x) ^ p) volume :=
  (hVint.const_mul (M ^ (p - 1))).mono'
    (by
      have hc : Continuous (fun t : ℝ => t ^ p) := Real.continuous_rpow_const (by linarith)
      exact hc.comp_aestronglyMeasurable hVm)
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hVnn x) p)]; exact hfun x)

private theorem orthonormal_norm_sum_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {k : ℕ} {e : Fin k → H} (he : Orthonormal ℂ e) (c : Fin k → ℂ) :
    ‖∑ j : Fin k, c j • e j‖ ^ 2 = ∑ j : Fin k, ‖c j‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ j : Fin k, c j • e j)
  rw [← h, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right]
  have horth : ∀ i j : Fin k, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, he.1 i]; norm_num
    · rw [ite_eq_right hij]; exact he.2 hij
  simp_rw [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((starRingEnd ℂ) (c j) * c j).re = ‖c j‖ ^ 2
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- **1D Lieb–Thirring inequality** for any moment `γ > 1 / 2`:
given an orthonormal family `u : Fin N → dom(-d²/dx²)` whose quadratic-form matrix satisfies
`Re ⟪ψ, (-d²/dx² - V) ψ⟫ ≤ -∑ |c_j|² μ_j` with `μ_j ≥ 0`,
`∑ μ_j^γ ≤ ltConst1D γ * ∫_ℝ V(x)^{γ + 1/2} dx`. -/
theorem liebThirring_1D (V : Rn 1 → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    (hVint : Integrable V volume) {γ : ℝ} (hγ : 1 / 2 < γ)
    {N : ℕ} (u : Fin N → (freeLaplacian 1).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (μ : Fin N → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hsub : ∀ c : Fin N → ℂ,
      (⟪(∑ j, c j • u j).1, freeLaplacian 1 (∑ j, c j • u j)⟫_ℂ).re +
        ∑ j : Fin N, ‖c j‖ ^ 2 * μ j ≤
      ∫ x : Rn 1, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) :
    ∑ j : Fin N, (μ j) ^ γ ≤ ltConst1D γ * ∫ x : Rn 1, (V x) ^ (γ + 1 / 2) := by
  have hγ0 : 0 < γ := by linarith
  have hpw_bd : ∀ x, (V x) ^ (γ + 1 / 2) ≤ M ^ (γ - 1 / 2) * V x := fun x => by
    by_cases hv : V x = 0
    · rw [hv, Real.zero_rpow (by linarith), mul_zero]
    · have hp : 0 < V x := lt_of_le_of_ne (hVnn x) (Ne.symm hv)
      calc (V x) ^ (γ + 1 / 2)
          = (V x) ^ (γ - 1 / 2) * V x := by
            rw [← Real.rpow_add_one hp.ne']; congr 1; ring
        _ ≤ M ^ (γ - 1 / 2) * V x :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hVnn x) (hVbd x) (by linarith)) (hVnn x)
  have hVp_int : Integrable (fun x : Rn 1 => (V x) ^ (γ + 1 / 2)) volume :=
    integrable_lt_filter (M := M) hVm hVnn hVint (by linarith) fun x => by
      have he : γ + 1 / 2 - 1 = γ - 1 / 2 := by ring
      rw [he]; exact hpw_bd x
  -- Pointwise Birman-Schwinger bound at every E > 0
  have hN_le : ∀ {E : ℝ}, 0 < E →
      ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ) ≤
        (Real.sqrt 2 * Real.sqrt E)⁻¹ * ∫ x : Rn 1, posPartSub V (E / 2) x := fun {E} hE => by
    set S := Finset.univ.filter fun j : Fin N => E ≤ μ j
    let e := S.equivFin
    let uS : Fin S.card → (freeLaplacian 1).domain := fun k => u (e.symm k).1
    have huS : Orthonormal ℂ (fun k => (uS k).1) :=
      ⟨fun k => hu.1 _, fun i j hij => hu.2 fun h => hij (e.symm.injective (Subtype.ext h))⟩
    have hneg : ∀ c : Fin S.card → ℂ,
        (⟪(∑ k, c k • uS k).1,
          freeLaplacian 1 (∑ k, c k • uS k) + ((E / 2 : ℝ) : ℂ) • (∑ k, c k • uS k).1⟫_ℂ).re ≤
        ∫ x : Rn 1, posPartSub V (E / 2) x * ‖(∑ k, c k • uS k).1 x‖ ^ 2 := fun c => by
      let cFull : Fin N → ℂ := fun j => if h : j ∈ S then c (e ⟨j, h⟩) else 0
      have hsum_eq : ∑ j : Fin N, cFull j • u j = ∑ k : Fin S.card, c k • uS k := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_bij (fun (j : Fin N) (hj : j ∈ S) => e ⟨j, hj⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val (e.injective h))
            (fun k _ => ⟨(e.symm k).1, (e.symm k).2, e.apply_symm_apply k⟩)
            (fun j hj => by simp [cFull, hj, uS])
        · intro j _ hj; simp [cFull, hj]
      have hsub_c := hsub cFull
      rw [hsum_eq] at hsub_c
      have hnorm_sum : ‖(∑ k : Fin S.card, c k • uS k).1‖ ^ 2 =
          ∑ k : Fin S.card, ‖c k‖ ^ 2 := by
        have hcoe : (∑ k : Fin S.card, c k • uS k).1 = ∑ k : Fin S.card, c k • (uS k).1 := by
          simp
        rw [hcoe]
        exact orthonormal_norm_sum_sq_eq huS c
      have hE_le : E * ‖(∑ k : Fin S.card, c k • uS k).1‖ ^ 2 ≤
          ∑ j : Fin N, ‖cFull j‖ ^ 2 * μ j := by
        rw [hnorm_sum, Finset.mul_sum]
        calc ∑ k : Fin S.card, E * ‖c k‖ ^ 2
            = ∑ j ∈ S, E * ‖cFull j‖ ^ 2 := by
              refine (Finset.sum_bij (fun (j : Fin N) (hj : j ∈ S) => e ⟨j, hj⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val (e.injective h))
                (fun k _ => ⟨(e.symm k).1, (e.symm k).2, e.apply_symm_apply k⟩)
                (fun j hj => by simp [cFull, hj])).symm
          _ ≤ ∑ j ∈ S, ‖cFull j‖ ^ 2 * μ j := Finset.sum_le_sum fun j hj => by
              have hμj : E ≤ μ j := (Finset.mem_filter.mp hj).2
              nlinarith [sq_nonneg ‖cFull j‖]
          _ ≤ ∑ j : Fin N, ‖cFull j‖ ^ 2 * μ j :=
              Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (sq_nonneg _) (hμ j)
      have hbase : (⟪(∑ k, c k • uS k).1,
            freeLaplacian 1 (∑ k, c k • uS k) + (E : ℂ) • (∑ k, c k • uS k).1⟫_ℂ).re ≤
          ∫ x : Rn 1, V x * ‖(∑ k, c k • uS k).1 x‖ ^ 2 := by
        rw [inner_add_right, Complex.add_re, inner_smul_right,
          re_ofReal_mul_inner_self E (∑ k, c k • uS k).1]
        linarith
      have hsp := neg_energy_split hVm hVnn hVbd (by linarith : 0 ≤ E / 2)
        (∑ k, c k • uS k) hbase
      simpa [show E - E / 2 = E / 2 by ring] using hsp
    have hbs := bsCount_1D_le (E / 2) (by linarith) (posPartSub V (E / 2))
      (posPartSub_aestronglyMeasurable hVm _) hM (posPartSub_nonneg V _)
      (fun x => (posPartSub_le_self (by linarith) hVnn x).trans (hVbd x))
      (posPartSub_integrable hVm hVnn hVint (by linarith)) uS huS hneg
    have hsq : 2 * Real.sqrt (E / 2) = Real.sqrt 2 * Real.sqrt E := by
      rw [Real.sqrt_div (by linarith : 0 ≤ E)]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      linarith [h2]
    exact hbs.trans_eq (by rw [hsq])
  -- Integrate via layer-cake + Tonelli
  rw [layerCake_sum_rpow μ hμ hγ0]
  have htonelli : ∫⁻ E in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (E ^ (γ - 1) * ((Real.sqrt 2 * Real.sqrt E)⁻¹ *
          ∫ x : Rn 1, posPartSub V (E / 2) x)) =
      ENNReal.ofReal ((Real.sqrt 2)⁻¹ *
        ((2 : ℝ) ^ (γ - 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2)) *
          ∫ x : Rn 1, (V x) ^ (γ + 1 / 2))) := by
    have hstep1 : ∀ E ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (E ^ (γ - 1) * ((Real.sqrt 2 * Real.sqrt E)⁻¹ *
            ∫ x : Rn 1, posPartSub V (E / 2) x)) =
          ENNReal.ofReal (Real.sqrt 2)⁻¹ *
            ∫⁻ x : Rn 1, ENNReal.ofReal (E ^ (γ - 3 / 2) * posPartSub V (E / 2) x) := by
      intro E hE; have hE0 : 0 < E := hE
      have hpow : E ^ (γ - 1) * (Real.sqrt E)⁻¹ = E ^ (γ - 3 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hE0.le, ← Real.rpow_add hE0]; congr 1; ring
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((posPartSub_integrable hVm hVnn hVint (by linarith)).const_mul _)
          (Eventually.of_forall fun x => mul_nonneg (Real.rpow_nonneg hE0.le _)
            (posPartSub_nonneg _ _ _)),
        integral_const_mul, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc E ^ (γ - 1) * ((Real.sqrt 2 * Real.sqrt E)⁻¹ * ∫ x, posPartSub V (E / 2) x)
          = (Real.sqrt 2)⁻¹ * ((E ^ (γ - 1) * (Real.sqrt E)⁻¹) *
              ∫ x, posPartSub V (E / 2) x) := by rw [mul_inv]; ring
        _ = (Real.sqrt 2)⁻¹ * (E ^ (γ - 3 / 2) * ∫ x, posPartSub V (E / 2) x) := by rw [hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeas : AEMeasurable (fun p : ℝ × Rn 1 =>
        ENNReal.ofReal (p.1 ^ (γ - 3 / 2) * posPartSub V (p.1 / 2) p.2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hm1 : AEMeasurable (fun p : ℝ × Rn 1 => p.1 ^ (γ - 3 / 2))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        (measurable_fst.pow_const _).aemeasurable
      have hm2 : AEMeasurable (fun p : ℝ × Rn 1 => V p.2)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        hVm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hm3 : AEMeasurable (fun p : ℝ × Rn 1 => max (V p.2 - p.1 / 2) 0)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        (hm2.sub (measurable_fst.div_const 2).aemeasurable).sup aemeasurable_const
      exact (hm1.mul hm3).ennreal_ofReal
    rw [MeasureTheory.lintegral_lintegral_swap hmeas]
    have hinner : ∀ x : Rn 1,
        ∫⁻ E in Set.Ioi (0 : ℝ), ENNReal.ofReal (E ^ (γ - 3 / 2) * posPartSub V (E / 2) x) =
          ENNReal.ofReal ((2 : ℝ) ^ (γ - 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2)) *
            (V x) ^ (γ + 1 / 2)) := fun x => by
      have hintE : IntegrableOn (fun E : ℝ => E ^ (γ - 3 / 2) * posPartSub V (E / 2) x)
          (Set.Ioi 0) volume := by
        have hdom : IntegrableOn (fun E : ℝ =>
            Set.indicator (Set.Ioc (0 : ℝ) (2 * V x)) (fun E => V x * E ^ (γ - 3 / 2)) E)
            (Set.Ioi 0) volume := by
          have hI : IntegrableOn (fun E : ℝ => V x * E ^ (γ - 3 / 2))
              (Set.Ioc 0 (2 * V x)) volume :=
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 3 / 2)
              (a := 0) (b := 2 * V x)).1).const_mul (V x)
          exact (integrable_indicator_iff measurableSet_Ioc |>.mpr hI).integrableOn
        refine hdom.mono' (((measurable_id.pow_const _).mul
            ((measurable_const.sub (measurable_id.div_const 2)).sup measurable_const))
          |>.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
        have hE0 : 0 < E := hE
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hE0.le _) (posPartSub_nonneg _ _ _))]
        by_cases hle : E ≤ 2 * V x
        · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hE0, hle⟩)]
          rw [mul_comm (V x)]
          exact mul_le_mul_of_nonneg_left (posPartSub_le_self (by linarith) hVnn x)
            (Real.rpow_nonneg hE0.le _)
        · rw [Set.indicator_of_notMem (fun (hm : E ∈ Set.Ioc (0 : ℝ) (2 * V x)) => hle hm.2)]
          unfold posPartSub; rw [max_eq_right (by linarith), mul_zero]
      rw [← ofReal_integral_eq_lintegral_ofReal hintE
          (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
            mul_nonneg (Real.rpow_nonneg (le_of_lt hE) _) (posPartSub_nonneg _ _ _))]
      unfold posPartSub; rw [integral_lt1D_kernel (hVnn x) hγ]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (hVp_int.const_mul _)
        (Eventually.of_forall fun x => mul_nonneg (by
          have : 0 < (γ - 1 / 2) * (γ + 1 / 2) := mul_pos (by linarith) (by linarith)
          positivity) (Real.rpow_nonneg (hVnn x) _)),
      integral_const_mul, ← ENNReal.ofReal_mul (by positivity)]
  have hlint_le : ∫⁻ E in Set.Ioi (0 : ℝ), ENNReal.ofReal (E ^ (γ - 1) *
        ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ)) ≤
      ∫⁻ E in Set.Ioi (0 : ℝ), ENNReal.ofReal (E ^ (γ - 1) *
        ((Real.sqrt 2 * Real.sqrt E)⁻¹ * ∫ x : Rn 1, posPartSub V (E / 2) x)) :=
    lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hN_le hE)
        (Real.rpow_nonneg (le_of_lt hE) _)))
  have hlhs_int : IntegrableOn (fun E : ℝ => E ^ (γ - 1) *
      ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ)) (Set.Ioi 0) volume := by
    have hcongr : (fun E : ℝ => E ^ (γ - 1) *
          ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ)) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun E => ∑ j : Fin N, Set.indicator (Set.Ioc (0 : ℝ) (μ j)) (fun E => E ^ (γ - 1)) E := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hle : E ≤ μ j
      · rw [ite_eq_left hle, Nat.cast_one, mul_one,
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hE, hle⟩)]
      · rw [ite_eq_right hle, Nat.cast_zero, mul_zero,
          Set.indicator_of_notMem (fun (hm : E ∈ Set.Ioc (0 : ℝ) (μ j)) => hle hm.2)]
    refine Integrable.congr (integrable_sum_of_mem Finset.univ fun j _ => ?_) hcongr.symm
    have hI : IntegrableOn (fun E : ℝ => E ^ (γ - 1)) (Set.Ioc 0 (μ j)) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 1)
        (a := 0) (b := μ j)).1
    exact (integrable_indicator_iff measurableSet_Ioc |>.mpr hI).integrableOn
  rw [htonelli, ← ofReal_integral_eq_lintegral_ofReal hlhs_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt hE) _) (Nat.cast_nonneg _))] at hlint_le
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by
    have : 0 < (γ - 1 / 2) * (γ + 1 / 2) := mul_pos (by linarith) (by linarith)
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (integral_nonneg fun x => Real.rpow_nonneg (hVnn x) _)))).mp hlint_le
  have hconst : γ * ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ (γ - 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2)))) =
      ltConst1D γ := by
    unfold ltConst1D
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (γ - 1 / 2) = (2 : ℝ) ^ (γ - 1) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    calc γ * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (γ - 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2))))
        = γ * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (γ - 1 / 2)) /
            ((γ - 1 / 2) * (γ + 1 / 2)) := by ring
      _ = γ * (2 : ℝ) ^ (γ - 1) / ((γ - 1 / 2) * (γ + 1 / 2)) := by rw [h2]
  calc γ * ∫ E in Set.Ioi (0 : ℝ),
          E ^ (γ - 1) * ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ)
      ≤ γ * ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ (γ - 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2)) *
          ∫ x : Rn 1, (V x) ^ (γ + 1 / 2))) := mul_le_mul_of_nonneg_left hreal_le hγ0.le
    _ = ltConst1D γ * ∫ x : Rn 1, (V x) ^ (γ + 1 / 2) := by rw [← hconst]; ring

/-- **3D Lieb–Thirring inequality** for any moment `γ > 1 / 2`:
`∑ μ_j^γ ≤ ltConst3D γ * ∫_{ℝ³} V(x)^{γ + 3/2} dx`. -/
theorem liebThirring_3D (V : Rn 3 → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    (hVint : Integrable V volume) {γ : ℝ} (hγ : 1 / 2 < γ)
    {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (μ : Fin N → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hsub : ∀ c : Fin N → ℂ,
      (⟪(∑ j, c j • u j).1, freeLaplacian 3 (∑ j, c j • u j)⟫_ℂ).re +
        ∑ j : Fin N, ‖c j‖ ^ 2 * μ j ≤
      ∫ x : Rn 3, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) :
    ∑ j : Fin N, (μ j) ^ γ ≤ ltConst3D γ * ∫ x : Rn 3, (V x) ^ (γ + 3 / 2) := by
  have hγ0 : 0 < γ := by linarith
  have hpw_bd : ∀ x, (V x) ^ (γ + 3 / 2) ≤ M ^ (γ + 1 / 2) * V x := fun x => by
    by_cases hv : V x = 0
    · rw [hv, Real.zero_rpow (by linarith), mul_zero]
    · have hp : 0 < V x := lt_of_le_of_ne (hVnn x) (Ne.symm hv)
      calc (V x) ^ (γ + 3 / 2)
          = (V x) ^ (γ + 1 / 2) * V x := by
            rw [← Real.rpow_add_one hp.ne']; congr 1; ring
        _ ≤ M ^ (γ + 1 / 2) * V x :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hVnn x) (hVbd x) (by linarith)) (hVnn x)
  have hVp_int : Integrable (fun x : Rn 3 => (V x) ^ (γ + 3 / 2)) volume :=
    integrable_lt_filter (M := M) hVm hVnn hVint (by linarith) (by
      intro x; simpa [show γ + 3 / 2 - 1 = γ + 1 / 2 by ring] using hpw_bd x)
  have hN_le : ∀ {E : ℝ}, 0 < E →
      ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ) ≤
        (4 * Real.pi * Real.sqrt 2 * Real.sqrt E)⁻¹ *
          ∫ x : Rn 3, (posPartSub V (E / 2) x) ^ 2 := fun {E} hE => by
    set S := Finset.univ.filter fun j : Fin N => E ≤ μ j
    let e := S.equivFin
    let uS : Fin S.card → (freeLaplacian 3).domain := fun k => u (e.symm k).1
    have huS : Orthonormal ℂ (fun k => (uS k).1) :=
      ⟨fun k => hu.1 _, fun i j hij => hu.2 fun h => hij (e.symm.injective (Subtype.ext h))⟩
    have hneg : ∀ c : Fin S.card → ℂ,
        (⟪(∑ k, c k • uS k).1,
          freeLaplacian 3 (∑ k, c k • uS k) + ((E / 2 : ℝ) : ℂ) • (∑ k, c k • uS k).1⟫_ℂ).re ≤
        ∫ x : Rn 3, posPartSub V (E / 2) x * ‖(∑ k, c k • uS k).1 x‖ ^ 2 := fun c => by
      let cFull : Fin N → ℂ := fun j => if h : j ∈ S then c (e ⟨j, h⟩) else 0
      have hsum_eq : ∑ j : Fin N, cFull j • u j = ∑ k : Fin S.card, c k • uS k := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_bij (fun (j : Fin N) (hj : j ∈ S) => e ⟨j, hj⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val (e.injective h))
            (fun k _ => ⟨(e.symm k).1, (e.symm k).2, e.apply_symm_apply k⟩)
            (fun j hj => by simp [cFull, hj, uS])
        · intro j _ hj; simp [cFull, hj]
      have hsub_c := hsub cFull
      rw [hsum_eq] at hsub_c
      have hnorm_sum : ‖(∑ k : Fin S.card, c k • uS k).1‖ ^ 2 =
          ∑ k : Fin S.card, ‖c k‖ ^ 2 := by
        have hcoe : (∑ k : Fin S.card, c k • uS k).1 = ∑ k : Fin S.card, c k • (uS k).1 := by
          simp
        rw [hcoe]; exact orthonormal_norm_sum_sq_eq huS c
      have hE_le : E * ‖(∑ k : Fin S.card, c k • uS k).1‖ ^ 2 ≤
          ∑ j : Fin N, ‖cFull j‖ ^ 2 * μ j := by
        rw [hnorm_sum, Finset.mul_sum]
        calc ∑ k : Fin S.card, E * ‖c k‖ ^ 2
            = ∑ j ∈ S, E * ‖cFull j‖ ^ 2 := by
              refine (Finset.sum_bij (fun (j : Fin N) (hj : j ∈ S) => e ⟨j, hj⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val (e.injective h))
                (fun k _ => ⟨(e.symm k).1, (e.symm k).2, e.apply_symm_apply k⟩)
                (fun j hj => by simp [cFull, hj])).symm
          _ ≤ ∑ j ∈ S, ‖cFull j‖ ^ 2 * μ j := Finset.sum_le_sum fun j hj => by
              have hμj : E ≤ μ j := (Finset.mem_filter.mp hj).2
              nlinarith [sq_nonneg ‖cFull j‖]
          _ ≤ ∑ j : Fin N, ‖cFull j‖ ^ 2 * μ j :=
              Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (sq_nonneg _) (hμ j)
      have hbase : (⟪(∑ k, c k • uS k).1,
            freeLaplacian 3 (∑ k, c k • uS k) + (E : ℂ) • (∑ k, c k • uS k).1⟫_ℂ).re ≤
          ∫ x : Rn 3, V x * ‖(∑ k, c k • uS k).1 x‖ ^ 2 := by
        rw [inner_add_right, Complex.add_re, inner_smul_right,
          re_ofReal_mul_inner_self E (∑ k, c k • uS k).1]
        linarith
      have hsp := neg_energy_split hVm hVnn hVbd (by linarith : 0 ≤ E / 2)
        (∑ k, c k • uS k) hbase
      simpa [show E - E / 2 = E / 2 by ring] using hsp
    have hbs := bsCount_3D_le (E / 2) (by linarith) (posPartSub V (E / 2))
      (posPartSub_aestronglyMeasurable hVm _) hM (posPartSub_nonneg V _)
      (fun x => (posPartSub_le_self (by linarith) hVnn x).trans (hVbd x))
      (posPartSub_integrable hVm hVnn hVint (by linarith)) uS huS hneg
    have hsq : 8 * Real.pi * Real.sqrt (E / 2) = 4 * Real.pi * Real.sqrt 2 * Real.sqrt E := by
      rw [Real.sqrt_div (by linarith : 0 ≤ E)]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      nlinarith [h2, Real.pi_pos]
    exact hbs.trans_eq (by rw [hsq])
  rw [layerCake_sum_rpow μ hμ hγ0]
  have htonelli : ∫⁻ E in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (E ^ (γ - 1) * ((4 * Real.pi * Real.sqrt 2 * Real.sqrt E)⁻¹ *
          ∫ x : Rn 3, (posPartSub V (E / 2) x) ^ 2)) =
      ENNReal.ofReal ((4 * Real.pi * Real.sqrt 2)⁻¹ *
        ((2 : ℝ) ^ (γ + 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) *
          ∫ x : Rn 3, (V x) ^ (γ + 3 / 2))) := by
    have hP2_int : ∀ {E : ℝ}, 0 ≤ E →
        Integrable (fun x : Rn 3 => (posPartSub V (E / 2) x) ^ 2) volume := fun {E} hE =>
      ((posPartSub_integrable hVm hVnn hVint (by linarith : 0 ≤ E / 2)).const_mul M).mono'
        ((posPartSub_aestronglyMeasurable hVm (E / 2)).pow 2)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right
            ((posPartSub_le_self (by linarith : 0 ≤ E / 2) hVnn x).trans (hVbd x))
            (posPartSub_nonneg V (E / 2) x))
    have hstep1 : ∀ E ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (E ^ (γ - 1) * ((4 * Real.pi * Real.sqrt 2 * Real.sqrt E)⁻¹ *
            ∫ x : Rn 3, (posPartSub V (E / 2) x) ^ 2)) =
          ENNReal.ofReal (4 * Real.pi * Real.sqrt 2)⁻¹ *
            ∫⁻ x : Rn 3, ENNReal.ofReal (E ^ (γ - 3 / 2) * (posPartSub V (E / 2) x) ^ 2) := by
      intro E hE; have hE0 : 0 < E := hE
      have hpow : E ^ (γ - 1) * (Real.sqrt E)⁻¹ = E ^ (γ - 3 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hE0.le, ← Real.rpow_add hE0]; congr 1; ring
      rw [← ofReal_integral_eq_lintegral_ofReal ((hP2_int hE0.le).const_mul _)
          (Eventually.of_forall fun x => mul_nonneg (Real.rpow_nonneg hE0.le _) (sq_nonneg _)),
        integral_const_mul, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc E ^ (γ - 1) * ((4 * Real.pi * Real.sqrt 2 * Real.sqrt E)⁻¹ *
              ∫ x, (posPartSub V (E / 2) x) ^ 2)
          = (4 * Real.pi * Real.sqrt 2)⁻¹ * ((E ^ (γ - 1) * (Real.sqrt E)⁻¹) *
              ∫ x, (posPartSub V (E / 2) x) ^ 2) := by rw [mul_inv]; ring
        _ = (4 * Real.pi * Real.sqrt 2)⁻¹ * (E ^ (γ - 3 / 2) *
              ∫ x, (posPartSub V (E / 2) x) ^ 2) := by rw [hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeas : AEMeasurable (fun p : ℝ × Rn 3 =>
        ENNReal.ofReal (p.1 ^ (γ - 3 / 2) * (posPartSub V (p.1 / 2) p.2) ^ 2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hm1 : AEMeasurable (fun p : ℝ × Rn 3 => p.1 ^ (γ - 3 / 2))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        (measurable_fst.pow_const _).aemeasurable
      have hm2 : AEMeasurable (fun p : ℝ × Rn 3 => V p.2)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        hVm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hm3 : AEMeasurable (fun p : ℝ × Rn 3 => (max (V p.2 - p.1 / 2) 0) ^ 2)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        ((hm2.sub (measurable_fst.div_const 2).aemeasurable).sup aemeasurable_const).pow_const 2
      exact (hm1.mul hm3).ennreal_ofReal
    rw [MeasureTheory.lintegral_lintegral_swap hmeas]
    have hinner : ∀ x : Rn 3,
        ∫⁻ E in Set.Ioi (0 : ℝ), ENNReal.ofReal (E ^ (γ - 3 / 2) * (posPartSub V (E / 2) x) ^ 2) =
          ENNReal.ofReal ((2 : ℝ) ^ (γ + 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) *
            (V x) ^ (γ + 3 / 2)) := fun x => by
      have hintE : IntegrableOn (fun E : ℝ => E ^ (γ - 3 / 2) * (posPartSub V (E / 2) x) ^ 2)
          (Set.Ioi 0) volume := by
        have hdom : IntegrableOn (fun E : ℝ =>
            Set.indicator (Set.Ioc (0 : ℝ) (2 * V x)) (fun E => V x ^ 2 * E ^ (γ - 3 / 2)) E)
            (Set.Ioi 0) volume := by
          have hI : IntegrableOn (fun E : ℝ => V x ^ 2 * E ^ (γ - 3 / 2))
              (Set.Ioc 0 (2 * V x)) volume :=
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 3 / 2)
              (a := 0) (b := 2 * V x)).1).const_mul (V x ^ 2)
          exact (integrable_indicator_iff measurableSet_Ioc |>.mpr hI).integrableOn
        refine hdom.mono' (((measurable_id.pow_const _).mul
            (((measurable_const.sub (measurable_id.div_const 2)).sup measurable_const).pow_const
              2)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
        have hE0 : 0 < E := hE
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hE0.le _) (sq_nonneg _))]
        by_cases hle : E ≤ 2 * V x
        · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hE0, hle⟩)]
          rw [mul_comm (V x ^ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hE0.le _)
          exact pow_le_pow_left₀ (posPartSub_nonneg _ _ _)
            (posPartSub_le_self (by linarith) hVnn x) 2
        · rw [Set.indicator_of_notMem (fun (hm : E ∈ Set.Ioc (0 : ℝ) (2 * V x)) => hle hm.2)]
          unfold posPartSub; rw [max_eq_right (by linarith)]; norm_num
      rw [← ofReal_integral_eq_lintegral_ofReal hintE
          (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
            mul_nonneg (Real.rpow_nonneg (le_of_lt hE) _) (sq_nonneg _))]
      unfold posPartSub; rw [integral_lt3D_kernel (hVnn x) hγ]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (hVp_int.const_mul _)
        (Eventually.of_forall fun x => mul_nonneg (by
          have : 0 < (γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2) :=
            mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          positivity) (Real.rpow_nonneg (hVnn x) _)),
      integral_const_mul, ← ENNReal.ofReal_mul (by positivity)]
  have hlint_le : ∫⁻ E in Set.Ioi (0 : ℝ), ENNReal.ofReal (E ^ (γ - 1) *
        ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ)) ≤
      ∫⁻ E in Set.Ioi (0 : ℝ), ENNReal.ofReal (E ^ (γ - 1) *
        ((4 * Real.pi * Real.sqrt 2 * Real.sqrt E)⁻¹ *
          ∫ x : Rn 3, (posPartSub V (E / 2) x) ^ 2)) :=
    lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hN_le hE)
        (Real.rpow_nonneg (le_of_lt hE) _)))
  have hlhs_int : IntegrableOn (fun E : ℝ => E ^ (γ - 1) *
      ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ)) (Set.Ioi 0) volume := by
    have hcongr : (fun E : ℝ => E ^ (γ - 1) *
          ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ)) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun E => ∑ j : Fin N, Set.indicator (Set.Ioc (0 : ℝ) (μ j)) (fun E => E ^ (γ - 1)) E := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hle : E ≤ μ j
      · rw [ite_eq_left hle, Nat.cast_one, mul_one,
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hE, hle⟩)]
      · rw [ite_eq_right hle, Nat.cast_zero, mul_zero,
          Set.indicator_of_notMem (fun (hm : E ∈ Set.Ioc (0 : ℝ) (μ j)) => hle hm.2)]
    refine Integrable.congr (integrable_sum_of_mem Finset.univ fun j _ => ?_) hcongr.symm
    have hI : IntegrableOn (fun E : ℝ => E ^ (γ - 1)) (Set.Ioc 0 (μ j)) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 1)
        (a := 0) (b := μ j)).1
    exact (integrable_indicator_iff measurableSet_Ioc |>.mpr hI).integrableOn
  rw [htonelli, ← ofReal_integral_eq_lintegral_ofReal hlhs_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt hE) _) (Nat.cast_nonneg _))] at hlint_le
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by
    have : 0 < (γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (integral_nonneg fun x => Real.rpow_nonneg (hVnn x) _)))).mp hlint_le
  have hconst : γ * ((4 * Real.pi * Real.sqrt 2)⁻¹ *
        ((2 : ℝ) ^ (γ + 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)))) =
      ltConst3D γ := by
    unfold ltConst3D
    have h2 : (2 : ℝ) ^ (γ + 1 / 2) / (4 * Real.sqrt 2) = (2 : ℝ) ^ (γ - 2) := by
      rw [Real.sqrt_eq_rpow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc γ * ((4 * Real.pi * Real.sqrt 2)⁻¹ *
            ((2 : ℝ) ^ (γ + 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2))))
        = γ * ((2 : ℝ) ^ (γ + 1 / 2) / (4 * Real.sqrt 2)) /
            (Real.pi * (γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) := by
          field_simp [hne, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      _ = γ * (2 : ℝ) ^ (γ - 2) /
            (Real.pi * (γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) := by rw [h2]
  calc γ * ∫ E in Set.Ioi (0 : ℝ),
          E ^ (γ - 1) * ((Finset.univ.filter fun j : Fin N => E ≤ μ j).card : ℝ)
      ≤ γ * ((4 * Real.pi * Real.sqrt 2)⁻¹ *
          ((2 : ℝ) ^ (γ + 1 / 2) / ((γ - 1 / 2) * (γ + 1 / 2) * (γ + 3 / 2)) *
            ∫ x : Rn 3, (V x) ^ (γ + 3 / 2))) := mul_le_mul_of_nonneg_left hreal_le hγ0.le
    _ = ltConst3D γ * ∫ x : Rn 3, (V x) ^ (γ + 3 / 2) := by rw [← hconst]; ring

/-- **Semiclassical 1D Lieb–Thirring scaling** for `-ℏ² d²/dx² - V`:
`∑ μ_j^γ ≤ ltConst1D γ * ℏ⁻¹ * ∫_ℝ V(x)^{γ + 1/2} dx`. -/
theorem liebThirring_1D_semiclassical {h : ℝ} (hh : 0 < h)
    (V : Rn 1 → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    (hVint : Integrable V volume) {γ : ℝ} (hγ : 1 / 2 < γ)
    {N : ℕ} (u : Fin N → (freeLaplacian 1).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (μ : Fin N → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hsub : ∀ c : Fin N → ℂ,
      h ^ 2 * (⟪(∑ j, c j • u j).1, freeLaplacian 1 (∑ j, c j • u j)⟫_ℂ).re +
        ∑ j : Fin N, ‖c j‖ ^ 2 * μ j ≤
      ∫ x : Rn 1, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) :
    ∑ j : Fin N, (μ j) ^ γ ≤ ltConst1D γ * h⁻¹ * ∫ x : Rn 1, (V x) ^ (γ + 1 / 2) := by
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hraw := liebThirring_1D (fun x => (h ^ 2)⁻¹ * V x) (hVm.const_mul _)
    (mul_nonneg (inv_nonneg.mpr hh2.le) hM) (fun x => mul_nonneg (inv_nonneg.mpr hh2.le) (hVnn x))
    (fun x => mul_le_mul_of_nonneg_left (hVbd x) (inv_nonneg.mpr hh2.le))
    (hVint.const_mul _) hγ u hu (fun j => (h ^ 2)⁻¹ * μ j)
    (fun j => mul_nonneg (inv_nonneg.mpr hh2.le) (hμ j)) (fun c => by
      have hc := hsub c
      have hrew : ∫ x : Rn 1, (h ^ 2)⁻¹ * V x * ‖(∑ j, c j • u j).1 x‖ ^ 2 =
          (h ^ 2)⁻¹ * ∫ x : Rn 1, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2 := by
        rw [← integral_const_mul]; congr 1 with x; ring
      rw [hrew]
      have hs : ∑ j : Fin N, ‖c j‖ ^ 2 * ((h ^ 2)⁻¹ * μ j) =
          (h ^ 2)⁻¹ * ∑ j : Fin N, ‖c j‖ ^ 2 * μ j := by
        rw [Finset.mul_sum]; congr 1 with j; ring
      rw [hs]
      have hm := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hh2.le)
      field_simp [hh2.ne'] at hm ⊢
      linarith)
  have hlhs : ∑ j : Fin N, ((h ^ 2)⁻¹ * μ j) ^ γ = (h ^ 2)⁻¹ ^ γ * ∑ j : Fin N, (μ j) ^ γ := by
    rw [Finset.mul_sum]; congr 1 with j
    exact Real.mul_rpow (inv_nonneg.mpr hh2.le) (hμ j)
  have hrhs : ∫ x : Rn 1, ((h ^ 2)⁻¹ * V x) ^ (γ + 1 / 2) =
      (h ^ 2)⁻¹ ^ (γ + 1 / 2) * ∫ x : Rn 1, (V x) ^ (γ + 1 / 2) := by
    rw [← integral_const_mul]; congr 1 with x
    exact Real.mul_rpow (inv_nonneg.mpr hh2.le) (hVnn x)
  rw [hlhs, hrhs] at hraw
  have hpos : 0 < (h ^ 2) ^ γ := Real.rpow_pos_of_pos hh2 γ
  have hsc : (h ^ 2) ^ γ * ((h ^ 2)⁻¹ ^ (γ + 1 / 2)) = h⁻¹ := by
    rw [Real.inv_rpow hh2.le, Real.rpow_add hh2, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul, ← Real.rpow_natCast h 2,
      ← Real.rpow_mul hh.le, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hraw hpos.le
  rw [← mul_assoc, Real.inv_rpow hh2.le, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  calc ∑ j : Fin N, (μ j) ^ γ
      ≤ (h ^ 2) ^ γ * (ltConst1D γ * ((h ^ 2)⁻¹ ^ (γ + 1 / 2) *
          ∫ x : Rn 1, (V x) ^ (γ + 1 / 2))) := hmul
    _ = ltConst1D γ * ((h ^ 2) ^ γ * (h ^ 2)⁻¹ ^ (γ + 1 / 2)) *
          ∫ x : Rn 1, (V x) ^ (γ + 1 / 2) := by ring
    _ = ltConst1D γ * h⁻¹ * ∫ x : Rn 1, (V x) ^ (γ + 1 / 2) := by rw [hsc]

/-- **Semiclassical 3D Lieb–Thirring scaling** for `-ℏ² Δ - V`:
`∑ μ_j^γ ≤ ltConst3D γ * ℏ⁻³ * ∫_{ℝ³} V(x)^{γ + 3/2} dx`. -/
theorem liebThirring_3D_semiclassical {h : ℝ} (hh : 0 < h)
    (V : Rn 3 → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    (hVint : Integrable V volume) {γ : ℝ} (hγ : 1 / 2 < γ)
    {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (μ : Fin N → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hsub : ∀ c : Fin N → ℂ,
      h ^ 2 * (⟪(∑ j, c j • u j).1, freeLaplacian 3 (∑ j, c j • u j)⟫_ℂ).re +
        ∑ j : Fin N, ‖c j‖ ^ 2 * μ j ≤
      ∫ x : Rn 3, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) :
    ∑ j : Fin N, (μ j) ^ γ ≤ ltConst3D γ * (h ^ 3)⁻¹ * ∫ x : Rn 3, (V x) ^ (γ + 3 / 2) := by
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hraw := liebThirring_3D (fun x => (h ^ 2)⁻¹ * V x) (hVm.const_mul _)
    (mul_nonneg (inv_nonneg.mpr hh2.le) hM) (fun x => mul_nonneg (inv_nonneg.mpr hh2.le) (hVnn x))
    (fun x => mul_le_mul_of_nonneg_left (hVbd x) (inv_nonneg.mpr hh2.le))
    (hVint.const_mul _) hγ u hu (fun j => (h ^ 2)⁻¹ * μ j)
    (fun j => mul_nonneg (inv_nonneg.mpr hh2.le) (hμ j)) (fun c => by
      have hc := hsub c
      have hrew : ∫ x : Rn 3, (h ^ 2)⁻¹ * V x * ‖(∑ j, c j • u j).1 x‖ ^ 2 =
          (h ^ 2)⁻¹ * ∫ x : Rn 3, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2 := by
        rw [← integral_const_mul]; congr 1 with x; ring
      rw [hrew]
      have hs : ∑ j : Fin N, ‖c j‖ ^ 2 * ((h ^ 2)⁻¹ * μ j) =
          (h ^ 2)⁻¹ * ∑ j : Fin N, ‖c j‖ ^ 2 * μ j := by
        rw [Finset.mul_sum]; congr 1 with j; ring
      rw [hs]
      have hm := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hh2.le)
      field_simp [hh2.ne'] at hm ⊢
      linarith)
  have hlhs : ∑ j : Fin N, ((h ^ 2)⁻¹ * μ j) ^ γ = (h ^ 2)⁻¹ ^ γ * ∑ j : Fin N, (μ j) ^ γ := by
    rw [Finset.mul_sum]; congr 1 with j
    exact Real.mul_rpow (inv_nonneg.mpr hh2.le) (hμ j)
  have hrhs : ∫ x : Rn 3, ((h ^ 2)⁻¹ * V x) ^ (γ + 3 / 2) =
      (h ^ 2)⁻¹ ^ (γ + 3 / 2) * ∫ x : Rn 3, (V x) ^ (γ + 3 / 2) := by
    rw [← integral_const_mul]; congr 1 with x
    exact Real.mul_rpow (inv_nonneg.mpr hh2.le) (hVnn x)
  rw [hlhs, hrhs] at hraw
  have hpos : 0 < (h ^ 2) ^ γ := Real.rpow_pos_of_pos hh2 γ
  have hsc : (h ^ 2) ^ γ * ((h ^ 2)⁻¹ ^ (γ + 3 / 2)) = (h ^ 3)⁻¹ := by
    rw [Real.inv_rpow hh2.le, Real.rpow_add hh2, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul, ← Real.rpow_natCast h 2,
      ← Real.rpow_mul hh.le, show ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hmul := mul_le_mul_of_nonneg_left hraw hpos.le
  rw [← mul_assoc, Real.inv_rpow hh2.le, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  calc ∑ j : Fin N, (μ j) ^ γ
      ≤ (h ^ 2) ^ γ * (ltConst3D γ * ((h ^ 2)⁻¹ ^ (γ + 3 / 2) *
          ∫ x : Rn 3, (V x) ^ (γ + 3 / 2))) := hmul
    _ = ltConst3D γ * ((h ^ 2) ^ γ * (h ^ 2)⁻¹ ^ (γ + 3 / 2)) *
          ∫ x : Rn 3, (V x) ^ (γ + 3 / 2) := by ring
    _ = ltConst3D γ * (h ^ 3)⁻¹ * ∫ x : Rn 3, (V x) ^ (γ + 3 / 2) := by rw [hsc]

/-- **Theorem 4.2 (Birman–Schwinger Principle & Lieb–Thirring Inequalities)**
(`thm:q2-birman-schwinger-lieb-thirring`): bundles the exact 1D and 3D Birman–Schwinger
counting bounds, the explicit `γ = 1` and general `γ > 1/2` Lieb–Thirring inequalities with
`ltConst1D 1 = 4 / 3` and `ltConst3D 1 = 4 / (15 * π)`, and `ℏ^{-n}` semiclassical scaling. -/
theorem thm_birman_schwinger_lieb_thirring :
    ltConst1D 1 = 4 / 3 ∧
    ltConst3D 1 = 4 / (15 * Real.pi) ∧
    (∀ (E : ℝ) (_hE : 0 < E) (V : Rn 1 → ℝ) (_hVm : AEStronglyMeasurable V volume)
      {M : ℝ} (_hM : 0 ≤ M) (_hVnn : ∀ x, 0 ≤ V x) (_hVbd : ∀ x, V x ≤ M)
      (_hVint : Integrable V volume) {N : ℕ} (u : Fin N → (freeLaplacian 1).domain),
      Orthonormal ℂ (fun j => (u j).1) →
      (∀ c : Fin N → ℂ,
        (⟪(∑ j, c j • u j).1,
          freeLaplacian 1 (∑ j, c j • u j) + (E : ℂ) • (∑ j, c j • u j).1⟫_ℂ).re ≤
        ∫ x : Rn 1, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) →
      (N : ℝ) ≤ (2 * Real.sqrt E)⁻¹ * ∫ x : Rn 1, V x) ∧
    (∀ (E : ℝ) (_hE : 0 < E) (V : Rn 3 → ℝ) (_hVm : AEStronglyMeasurable V volume)
      {M : ℝ} (_hM : 0 ≤ M) (_hVnn : ∀ x, 0 ≤ V x) (_hVbd : ∀ x, V x ≤ M)
      (_hVint : Integrable V volume) {N : ℕ} (u : Fin N → (freeLaplacian 3).domain),
      Orthonormal ℂ (fun j => (u j).1) →
      (∀ c : Fin N → ℂ,
        (⟪(∑ j, c j • u j).1,
          freeLaplacian 3 (∑ j, c j • u j) + (E : ℂ) • (∑ j, c j • u j).1⟫_ℂ).re ≤
        ∫ x : Rn 3, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) →
      (N : ℝ) ≤ (8 * Real.pi * Real.sqrt E)⁻¹ * ∫ x : Rn 3, V x ^ 2) ∧
    (∀ (V : Rn 1 → ℝ) (_hVm : AEStronglyMeasurable V volume)
      {M : ℝ} (_hM : 0 ≤ M) (_hVnn : ∀ x, 0 ≤ V x) (_hVbd : ∀ x, V x ≤ M)
      (_hVint : Integrable V volume) {γ : ℝ} (_hγ : 1 / 2 < γ)
      {N : ℕ} (u : Fin N → (freeLaplacian 1).domain),
      Orthonormal ℂ (fun j => (u j).1) →
      ∀ (μ : Fin N → ℝ), (∀ j, 0 ≤ μ j) →
      (∀ c : Fin N → ℂ,
        (⟪(∑ j, c j • u j).1, freeLaplacian 1 (∑ j, c j • u j)⟫_ℂ).re +
          ∑ j : Fin N, ‖c j‖ ^ 2 * μ j ≤
        ∫ x : Rn 1, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) →
      ∑ j : Fin N, (μ j) ^ γ ≤ ltConst1D γ * ∫ x : Rn 1, (V x) ^ (γ + 1 / 2)) ∧
    (∀ (V : Rn 3 → ℝ) (_hVm : AEStronglyMeasurable V volume)
      {M : ℝ} (_hM : 0 ≤ M) (_hVnn : ∀ x, 0 ≤ V x) (_hVbd : ∀ x, V x ≤ M)
      (_hVint : Integrable V volume) {γ : ℝ} (_hγ : 1 / 2 < γ)
      {N : ℕ} (u : Fin N → (freeLaplacian 3).domain),
      Orthonormal ℂ (fun j => (u j).1) →
      ∀ (μ : Fin N → ℝ), (∀ j, 0 ≤ μ j) →
      (∀ c : Fin N → ℂ,
        (⟪(∑ j, c j • u j).1, freeLaplacian 3 (∑ j, c j • u j)⟫_ℂ).re +
          ∑ j : Fin N, ‖c j‖ ^ 2 * μ j ≤
        ∫ x : Rn 3, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) →
      ∑ j : Fin N, (μ j) ^ γ ≤ ltConst3D γ * ∫ x : Rn 3, (V x) ^ (γ + 3 / 2)) :=
  ⟨ltConst1D_one, ltConst3D_one,
   fun E hE V hVm _ hM hVnn hVbd hVint _ u hu hneg =>
     bsCount_1D_le E hE V hVm hM hVnn hVbd hVint u hu hneg,
   fun E hE V hVm _ hM hVnn hVbd hVint _ u hu hneg =>
     bsCount_3D_le E hE V hVm hM hVnn hVbd hVint u hu hneg,
   fun V hVm _ hM hVnn hVbd hVint _ hγ _ u hu μ hμ hsub =>
     liebThirring_1D V hVm hM hVnn hVbd hVint hγ u hu μ hμ hsub,
   fun V hVm _ hM hVnn hVbd hVint _ hγ _ u hu μ hμ hsub =>
     liebThirring_3D V hVm hM hVnn hVbd hVint hγ u hu μ hμ hsub⟩

end BotgeQuantum2Lean.SpectralAsymptotics
