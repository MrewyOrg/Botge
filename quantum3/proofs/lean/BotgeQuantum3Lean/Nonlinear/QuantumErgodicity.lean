/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Nonlinear.ClassicalErgodicity
public import BotgeQuantum2Lean.Core.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quantum Ergodicity, Shnirelman's Theorem, and Quantum Unique Ergodicity

Formalizes the abstract Hilbert-space skeleton of Shnirelman's quantum ergodicity theorem:

* `quantumVariance`: eigenstate expectation variance `|⟪ψ_k, A ψ_k⟫ - c|²`.
* `heisenbergTimeAvg`: finite-time Heisenberg average `T⁻¹ ∫_0^T U(-t) A U(t) ψ dt`.
* `eigenstate_expectation_heisenbergTimeAvg`: invariance of eigenstate expectations under the
  Heisenberg time average.
* `quantumVariance_le_timeAvg_norm_sq`: Cauchy–Schwarz reduction of eigenstate variance to the
  `L²` norm of `heisenbergTimeAvg U A T ψ - c • ψ`.
* `quantum_variance_tendsto_zero`: vanishing Cesàro mean of eigenstate variance from Egorov and
  classical ergodicity inputs.
* `shnirelman_quantum_ergodicity`: existence of a single density-1 subsequence of eigenstates
  equidistributing simultaneously on any countable family of observables.
* `que_implies_quantumVariance_zero`: Quantum Unique Ergodicity implies full Cesàro convergence.
* `thm_quantum_ergodicity`: capstone theorem (`thm:q3-quantum-ergodicity`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.Core

namespace BotgeQuantum3Lean.Nonlinear

universe u

/-! ### Quantum variance and Heisenberg time averages -/

/-- Eigenstate quantum variance `|⟪ψ_k, A ψ_k⟫ - c|²` for an observable `A` and classical
ergodic limit `c`. -/
def quantumVariance {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (ψ : ℕ → ℋ) (A : ℋ →L[ℂ] ℋ) (c : ℂ) (k : ℕ) : ℝ :=
  ‖⟪ψ k, A (ψ k)⟫_ℂ - c‖ ^ 2

/-- Nonnegativity of `quantumVariance`. -/
theorem quantumVariance_nonneg {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (ψ : ℕ → ℋ) (A : ℋ →L[ℂ] ℋ) (c : ℂ) (k : ℕ) :
    0 ≤ quantumVariance ψ A c k :=
  sq_nonneg _

/-- Finite-time Heisenberg average `T⁻¹ ∫_0^T U(-t) (A (U(t) ψ)) dt` applied to a vector `ψ`. -/
def heisenbergTimeAvg {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (U : UnitaryGroup ℋ) (A : ℋ →L[ℂ] ℋ) (T : ℝ) (ψ : ℋ) : ℋ :=
  ((T : ℂ)⁻¹) • ∫ t in (0 : ℝ)..T, U (-t) (A (U t ψ))

/-- Strong continuity of `t ↦ U(-t) (A (U t ψ))` for a bounded observable `A`. -/
theorem continuous_heisenberg_integrand {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : UnitaryGroup ℋ) (A : ℋ →L[ℂ] ℋ) (ψ : ℋ) :
    Continuous fun t : ℝ => U (-t) (A (U t ψ)) := by
  have h1 : Continuous fun t : ℝ => A (U t ψ) := A.continuous.comp (U.continuous_apply ψ)
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (h1.continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp ((U.continuous_apply (A (U t₀ ψ))).comp continuous_neg).continuousAt
      (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht => ?_⟩
  rw [dist_eq_norm]
  have hsplit : U (-t) (A (U t ψ)) - U (-t₀) (A (U t₀ ψ)) =
      U (-t) (A (U t ψ) - A (U t₀ ψ)) + (U (-t) (A (U t₀ ψ)) - U (-t₀) (A (U t₀ ψ))) := by
    rw [map_sub]; abel
  rw [hsplit]
  calc ‖U (-t) (A (U t ψ) - A (U t₀ ψ)) + (U (-t) (A (U t₀ ψ)) - U (-t₀) (A (U t₀ ψ)))‖
      ≤ ‖U (-t) (A (U t ψ) - A (U t₀ ψ))‖ + ‖U (-t) (A (U t₀ ψ)) - U (-t₀) (A (U t₀ ψ))‖ :=
        norm_add_le _ _
    _ = ‖A (U t ψ) - A (U t₀ ψ)‖ + ‖U (-t) (A (U t₀ ψ)) - U (-t₀) (A (U t₀ ψ))‖ := by
        rw [U.norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add
        (by simpa [dist_eq_norm] using hδ₁ (lt_of_lt_of_le ht (min_le_left _ _)))
        (by simpa [dist_eq_norm] using hδ₂ (lt_of_lt_of_le ht (min_le_right _ _)))
    _ = ε := add_halves ε

/-- For an eigenstate `U t ψ = e^{-i E t} ψ`, the Heisenberg time average preserves the expectation
value `⟪ψ, heisenbergTimeAvg U A T ψ⟫ = ⟪ψ, A ψ⟫` whenever `T ≠ 0`. -/
theorem eigenstate_expectation_heisenbergTimeAvg {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : UnitaryGroup ℋ) (A : ℋ →L[ℂ] ℋ)
    {T E : ℝ} (hT : T ≠ 0) {ψ : ℋ}
    (heig : ∀ t : ℝ, U t ψ = Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) • ψ) :
    ⟪ψ, heisenbergTimeAvg U A T ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := by
  unfold heisenbergTimeAvg
  rw [inner_smul_right]
  have hint : IntervalIntegrable (fun t : ℝ => U (-t) (A (U t ψ))) volume 0 T :=
    (continuous_heisenberg_integrand U A ψ).intervalIntegrable 0 T
  let L : ℋ →L[ℝ] ℂ := (innerSL ℂ ψ).restrictScalars ℝ
  have hcomm : ⟪ψ, ∫ t in (0 : ℝ)..T, U (-t) (A (U t ψ))⟫_ℂ =
      ∫ t in (0 : ℝ)..T, ⟪ψ, U (-t) (A (U t ψ))⟫_ℂ := by
    exact (L.intervalIntegral_comp_comm hint).symm
  rw [hcomm]
  have hconst : ∀ t : ℝ, ⟪ψ, U (-t) (A (U t ψ))⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := fun t => by
    have hadj : ⟪ψ, U (-t) (A (U t ψ))⟫_ℂ = ⟪U t ψ, A (U t ψ)⟫_ℂ := by
      calc ⟪ψ, U (-t) (A (U t ψ))⟫_ℂ
          = ⟪U t ψ, U t (U (-t) (A (U t ψ)))⟫_ℂ := (U.inner_map_map t _ _).symm
        _ = ⟪U t ψ, A (U t ψ)⟫_ℂ := by
            rw [← ContinuousLinearMap.comp_apply, U.comp_neg t]
            simp
    rw [hadj, heig t, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    have hunit : starRingEnd ℂ (Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ))) *
        Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.norm_exp]
      simp
    rw [hunit, one_mul]
  simp_rw [hconst]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hT), one_mul]

/-- Cauchy–Schwarz reduction: for a unit eigenstate `ψ` of `U` and any `c : ℂ`,
`quantumVariance` is bounded by `‖heisenbergTimeAvg U A T ψ - c • ψ‖²`. -/
theorem quantumVariance_le_timeAvg_norm_sq {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : UnitaryGroup ℋ) (A : ℋ →L[ℂ] ℋ)
    {T E : ℝ} (hT : T ≠ 0) {ψ : ℋ} (hnorm : ‖ψ‖ = 1)
    (heig : ∀ t : ℝ, U t ψ = Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) • ψ) (c : ℂ) :
    ‖⟪ψ, A ψ⟫_ℂ - c‖ ^ 2 ≤ ‖heisenbergTimeAvg U A T ψ - c • ψ‖ ^ 2 := by
  have heq : ⟪ψ, A ψ⟫_ℂ - c = ⟪ψ, heisenbergTimeAvg U A T ψ - c • ψ⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm,
      eigenstate_expectation_heisenbergTimeAvg U A hT heig]
    simp
  rw [heq]
  have hcs : ‖⟪ψ, heisenbergTimeAvg U A T ψ - c • ψ⟫_ℂ‖ ≤
      ‖ψ‖ * ‖heisenbergTimeAvg U A T ψ - c • ψ‖ := norm_inner_le_norm _ _
  rw [hnorm, one_mul] at hcs
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Quantum variance tends to `0` in Cesàro mean whenever the finite-time Heisenberg averages
concentrate around the classical ergodic limit `c` in mean square. -/
theorem quantum_variance_tendsto_zero {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : UnitaryGroup ℋ)
    (ψ : ℕ → ℋ) (E : ℕ → ℝ) (A : ℋ →L[ℂ] ℋ) (c : ℂ)
    (hnorm : ∀ k, ‖ψ k‖ = 1)
    (heig : ∀ k t, U t (ψ k) = Complex.exp (-Complex.I * (E k : ℂ) * (t : ℂ)) • ψ k)
    (hbound : ∀ ε > 0, ∃ T : ℝ, T ≠ 0 ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (∑ k ∈ Finset.range N, ‖heisenbergTimeAvg U A T (ψ k) - c • ψ k‖ ^ 2) / (N : ℝ) < ε) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, quantumVariance ψ A c k) / (N : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT, N₀, hN₀⟩ := hbound ε hε
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos
    ((Nat.le_max_right _ _).trans hN))
  have hnn : 0 ≤ (∑ k ∈ Finset.range N, quantumVariance ψ A c k) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => quantumVariance_nonneg ψ A c k) hN_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsum_le : ∑ k ∈ Finset.range N, quantumVariance ψ A c k ≤
      ∑ k ∈ Finset.range N, ‖heisenbergTimeAvg U A T (ψ k) - c • ψ k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ =>
      quantumVariance_le_timeAvg_norm_sq U A hT (hnorm k) (heig k) c
  exact (div_le_div_of_nonneg_right hsum_le hN_pos.le).trans_lt
    (hN₀ N ((Nat.le_max_left _ _).trans hN))

/-- Shnirelman's Quantum Ergodicity Theorem (abstract Hilbert-space form): for any countable
family of bounded observables `A m` whose Heisenberg time averages converge in Cesàro mean square
to `c m`, there exists a single natural-density-`1` set `S : Set ℕ` of eigenstates such that
`⟪ψ_k, A_m ψ_k⟫ → c_m` along `S` for every `m : ℕ`. -/
theorem shnirelman_quantum_ergodicity {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : UnitaryGroup ℋ)
    (ψ : ℕ → ℋ) (E : ℕ → ℝ) (A : ℕ → ℋ →L[ℂ] ℋ) (c : ℕ → ℂ)
    (hnorm : ∀ k, ‖ψ k‖ = 1)
    (heig : ∀ k t, U t (ψ k) = Complex.exp (-Complex.I * (E k : ℂ) * (t : ℂ)) • ψ k)
    (hbound : ∀ m, ∀ ε > 0, ∃ T : ℝ, T ≠ 0 ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (∑ k ∈ Finset.range N, ‖heisenbergTimeAvg U (A m) T (ψ k) - c m • ψ k‖ ^ 2) / (N : ℝ) < ε) :
    ∃ S : Set ℕ,
      Tendsto (fun N : ℕ =>
        let _ : DecidablePred (· ∈ S) := Classical.decPred _
        (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
      ∀ m, ∀ ε > 0, ∀ᶠ k in atTop, k ∈ S → ‖⟪ψ k, A m (ψ k)⟫_ℂ - c m‖ < ε := by
  have hvar : ∀ m, Tendsto
      (fun N : ℕ => (∑ k ∈ Finset.range N, quantumVariance ψ (A m) (c m) k) / (N : ℝ))
      atTop (𝓝 0) := fun m =>
    quantum_variance_tendsto_zero U ψ E (A m) (c m) hnorm heig (hbound m)
  obtain ⟨S, hS_dens, hS_conv⟩ := exists_density_one_countable_of_cesaro_zero
    (fun m k => quantumVariance_nonneg ψ (A m) (c m) k) hvar
  refine ⟨S, hS_dens, fun m ε hε => ?_⟩
  filter_upwards [hS_conv m (ε ^ 2) (sq_pos_of_pos hε)] with k hk hkS
  have hsq : ‖⟪ψ k, A m (ψ k)⟫_ℂ - c m‖ ^ 2 < ε ^ 2 := hk hkS
  nlinarith [norm_nonneg (⟪ψ k, A m (ψ k)⟫_ℂ - c m)]

/-- Quantum Unique Ergodicity (QUE) implies vanishing of `quantumVariance` Cesàro averages with
full index set `S = Set.univ` (no exceptional subsequence). -/
theorem que_implies_quantumVariance_zero {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] (ψ : ℕ → ℋ) (A : ℋ →L[ℂ] ℋ) (c : ℂ)
    (hque : Tendsto (fun k : ℕ => ⟪ψ k, A (ψ k)⟫_ℂ) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, quantumVariance ψ A c k) / (N : ℝ))
      atTop (𝓝 0) := by
  have hvar_zero : Tendsto (fun k : ℕ => quantumVariance ψ A c k) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ => ‖⟪ψ k, A (ψ k)⟫_ℂ - c‖) atTop (𝓝 0) := by
      simpa [tendsto_iff_norm_sub_tendsto_zero] using hque
    simpa [quantumVariance] using hsub.pow 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hvar_zero (ε / 2) (half_pos hε)
  let C : ℝ := ∑ k ∈ Finset.range M, quantumVariance ψ A c k
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k _ => quantumVariance_nonneg ψ A c k
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max N₁ (max M 1), fun N hN => ?_⟩
  have hN_ge_M : M ≤ N := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos
    ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hN)))
  have hN_ge_N1 : N₁ ≤ N := (Nat.le_max_left _ _).trans hN
  have hsplit : ∑ k ∈ Finset.range N, quantumVariance ψ A c k =
      C + ∑ k ∈ Finset.Ico M N, quantumVariance ψ A c k := by
    simpa [C] using (Finset.sum_range_add_sum_Ico (quantumVariance ψ A c) hN_ge_M).symm
  have htail : ∑ k ∈ Finset.Ico M N, quantumVariance ψ A c k ≤ (N : ℝ) * (ε / 2) := by
    calc ∑ k ∈ Finset.Ico M N, quantumVariance ψ A c k
        ≤ ∑ _k ∈ Finset.Ico M N, (ε / 2) := Finset.sum_le_sum fun k hk => by
          have h := hM k (Finset.mem_Ico.mp hk).1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (quantumVariance_nonneg ψ A c k)] at h
          exact h.le
      _ = ((N - M : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ ≤ (N : ℝ) * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
          exact_mod_cast Nat.sub_le N M
  have hhead : C / (N : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * C / ε < (N : ℝ) := hN₁.trans_le (by exact_mod_cast hN_ge_N1)
    rw [div_lt_iff₀ hε] at this
    linarith
  have hnn : 0 ≤ (∑ k ∈ Finset.range N, quantumVariance ψ A c k) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => quantumVariance_nonneg ψ A c k) hN_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hsplit, add_div]
  have htail' : (∑ k ∈ Finset.Ico M N, quantumVariance ψ A c k) / (N : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hN_pos]
    linarith
  linarith

/-- Capstone theorem (`thm:q3-quantum-ergodicity`): packages von Neumann's mean ergodic theorem,
irrational rotation ergodicity on `AddCircle 1`, Shnirelman's density-1 quantum ergodicity theorem
for countably many observables, and the QUE specialization. -/
theorem thm_quantum_ergodicity {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : UnitaryGroup ℋ) (V : ℋ ≃ₗᵢ[ℂ] ℋ)
    (ψ : ℕ → ℋ) (E : ℕ → ℝ) (A : ℕ → ℋ →L[ℂ] ℋ) (c : ℕ → ℂ)
    (hnorm : ∀ k, ‖ψ k‖ = 1)
    (heig : ∀ k t, U t (ψ k) = Complex.exp (-Complex.I * (E k : ℂ) * (t : ℂ)) • ψ k)
    (hbound : ∀ m, ∀ ε > 0, ∃ T : ℝ, T ≠ 0 ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (∑ k ∈ Finset.range N, ‖heisenbergTimeAvg U (A m) T (ψ k) - c m • ψ k‖ ^ 2) / (N : ℝ) < ε) :
    (∀ x : ℋ, Tendsto (fun N => cesaroOp V.toLinearIsometry.toContinuousLinearMap N x) atTop
      (𝓝 ((fixedSubspace V).starProjection x))) ∧
    (∀ α : ℝ, Irrational α →
      ∀ f : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))),
      (∀ᵐ x : AddCircle (1 : ℝ) ∂AddCircle.haarAddCircle, f (x + (α : AddCircle (1 : ℝ))) = f x) →
      ∀ n : ℤ, n ≠ 0 → fourierCoeff f n = 0) ∧
    (∃ S : Set ℕ,
      Tendsto (fun N : ℕ =>
        let _ : DecidablePred (· ∈ S) := Classical.decPred _
        (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
      ∀ m, ∀ ε > 0, ∀ᶠ k in atTop, k ∈ S → ‖⟪ψ k, A m (ψ k)⟫_ℂ - c m‖ < ε) ∧
    (∀ m, Tendsto (fun k : ℕ => ⟪ψ k, A m (ψ k)⟫_ℂ) atTop (𝓝 (c m)) →
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, quantumVariance ψ (A m) (c m) k) / (N : ℝ))
        atTop (𝓝 0)) :=
  ⟨mean_ergodic_theorem V,
   fun _ hα f hinv => irrational_rotation_ergodic hα f hinv,
   shnirelman_quantum_ergodicity U ψ E A c hnorm heig hbound,
   fun m hque => que_implies_quantumVariance_zero ψ (A m) (c m) hque⟩

end BotgeQuantum3Lean.Nonlinear
