/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Classical Ergodicity, Mean Ergodic Theorem, and Koopman–von Neumann Lemma

Formalizes the Hilbert-space ergodic theory underlying Shnirelman's quantum ergodicity theorem:

* `cesaroOp`: the Cesàro averaging operator `N⁻¹ ∑_{k=0}^{N-1} U^k` on a complex Hilbert space.
* `mean_ergodic_theorem`: von Neumann's mean ergodic theorem — for any unitary operator
  `U : ℋ ≃ₗᵢ[ℂ] ℋ`, `cesaroOp U N x → P x` in norm, where `P` is the orthogonal projection onto
  the fixed-point subspace `ker (1 - U)`.
* `ergodic_cesaro_L2_tendsto_const`: when the fixed-point subspace is spanned by a unit vector
  `ψ₀`, `cesaroOp U N x → ⟪ψ₀, x⟫ • ψ₀`.
* `irrational_rotation_ergodic`: irrational rotation `x ↦ x + α` on `AddCircle (1 : ℝ)` is
  ergodic with respect to `AddCircle.haarAddCircle` — every `L²`-invariant function has vanishing
  nonzero Fourier coefficients, hence is a.e. constant.
* `cesaro_markov_density`: discrete Markov bound for Cesàro averages.
* `exists_density_one_subseq_of_cesaro_zero`: Koopman–von Neumann density-1 extraction lemma.
* `exists_density_one_countable_of_cesaro_zero`: diagonal density-1 extraction for countably many
  nonnegative sequences with vanishing Cesàro mean.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real ContinuousLinearMap AddCircle

namespace BotgeQuantum3Lean.Nonlinear

universe u

/-! ### Cesàro operator and von Neumann's mean ergodic theorem -/

/-- Discrete Cesàro averaging operator `A_N = N⁻¹ ∑_{k=0}^{N-1} U^k` on a complex Hilbert space. -/
def cesaroOp {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℋ →L[ℂ] ℋ) (N : ℕ) : ℋ →L[ℂ] ℋ :=
  ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, U ^ k

/-- Explicit formula for `cesaroOp` applied to a vector `x`. -/
theorem cesaroOp_apply {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℋ →L[ℂ] ℋ) (N : ℕ) (x : ℋ) :
    cesaroOp U N x = ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, (U ^ k) x := by
  simp [cesaroOp, smul_apply, sum_apply]

/-- For a contraction `‖U‖ ≤ 1`, the Cesàro average has operator norm at most `1`. -/
theorem cesaroOp_norm_le_one {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℋ →L[ℂ] ℋ) (hU : ‖U‖ ≤ 1) (N : ℕ) :
    ‖cesaroOp U N‖ ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; simp [cesaroOp]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hpow : ∀ k : ℕ, ‖U ^ k‖ ≤ 1 := fun k => by
    induction k with
    | zero =>
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simp)
    | succ k ih =>
      calc ‖U ^ (k + 1)‖ = ‖U ^ k * U‖ := by rw [pow_succ]
        _ ≤ ‖U ^ k‖ * ‖U‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ih hU (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, cesaroOp_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ k ∈ Finset.range N, (U ^ k) x‖ ≤ (N : ℝ) * ‖x‖ := by
    calc ‖∑ k ∈ Finset.range N, (U ^ k) x‖
        ≤ ∑ k ∈ Finset.range N, ‖(U ^ k) x‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, ‖x‖ := Finset.sum_le_sum fun k _ =>
          (ContinuousLinearMap.le_opNorm (U ^ k) x).trans (by
            simpa using mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg x))
      _ = (N : ℝ) * ‖x‖ := by simp
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (U ^ k) x‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
    _ = ‖x‖ := inv_mul_cancel_left₀ hN_pos.ne' _

/-- Fixed vectors are preserved by `cesaroOp U N` for every `N ≥ 1`. -/
theorem cesaroOp_fixed {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℋ →L[ℂ] ℋ) {x : ℋ} (hx : U x = x) {N : ℕ} (hN : 0 < N) :
    cesaroOp U N x = x := by
  have hpow : ∀ k : ℕ, (U ^ k) x = x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hx]
  rw [cesaroOp_apply]
  simp_rw [hpow]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ N x, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]

/-- Coboundary telescoping: `cesaroOp U N (y - U y) = N⁻¹ • (y - U^N y)`. -/
theorem cesaroOp_coboundary {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℋ →L[ℂ] ℋ) (y : ℋ) (N : ℕ) :
    cesaroOp U N (y - U y) = ((N : ℂ)⁻¹) • (y - (U ^ N) y) := by
  rw [cesaroOp_apply]
  congr 1
  have hstep : ∀ k : ℕ, (U ^ k) (y - U y) = (U ^ k) y - (U ^ (k + 1)) y := fun k => by
    rw [map_sub, pow_succ, mul_apply_eq_comp]
  simp_rw [hstep]
  simpa using Finset.sum_range_sub' (fun k => (U ^ k) y) N

/-- Fixed-point subspace `ker (1 - U)` of a unitary operator `U : ℋ ≃ₗᵢ[ℂ] ℋ`. -/
def fixedSubspace {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℋ ≃ₗᵢ[ℂ] ℋ) : Submodule ℂ ℋ :=
  LinearMap.ker ((1 : ℋ →L[ℂ] ℋ) - U.toLinearIsometry.toContinuousLinearMap).toLinearMap

/-- Membership characterization for `fixedSubspace U`. -/
theorem mem_fixedSubspace_iff {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℋ ≃ₗᵢ[ℂ] ℋ) (x : ℋ) :
    x ∈ fixedSubspace U ↔ U x = x := by
  change x - U x = 0 ↔ U x = x
  rw [sub_eq_zero, eq_comm]

/-- `fixedSubspace U` is closed in `ℋ`. -/
instance fixedSubspace_isClosed {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℋ ≃ₗᵢ[ℂ] ℋ) : IsClosed (fixedSubspace U : Set ℋ) := by
  have heq : (fixedSubspace U : Set ℋ) = {x : ℋ | U x = x} := by
    ext x; exact mem_fixedSubspace_iff U x
  rw [heq]
  exact isClosed_eq U.continuous continuous_id

/-- Complete instance for `fixedSubspace U` in a Hilbert space. -/
instance fixedSubspace_completeSpace {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : ℋ ≃ₗᵢ[ℂ] ℋ) :
    CompleteSpace (fixedSubspace U) :=
  (fixedSubspace_isClosed U).completeSpace_coe

/-- For a unitary operator `U`, a vector is orthogonal to the coboundaries `range (1 - U)` if and
only if it is fixed by `U`. -/
theorem mem_coboundary_orthogonal_iff {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] (U : ℋ ≃ₗᵢ[ℂ] ℋ) (x : ℋ) :
    x ∈ (LinearMap.range
      ((1 : ℋ →L[ℂ] ℋ) - U.toLinearIsometry.toContinuousLinearMap).toLinearMap)ᗮ ↔
      x ∈ fixedSubspace U := by
  rw [Submodule.mem_orthogonal, mem_fixedSubspace_iff]
  constructor
  · intro h
    have hinner : ∀ z : ℋ, ⟪z, x - U.symm x⟫_ℂ = 0 := fun z => by
      have hz := h (((1 : ℋ →L[ℂ] ℋ) - U.toLinearIsometry.toContinuousLinearMap) z) ⟨z, rfl⟩
      change ⟪z - U z, x⟫_ℂ = 0 at hz
      have hadj : ⟪U z, x⟫_ℂ = ⟪z, U.symm x⟫_ℂ := by
        calc ⟪U z, x⟫_ℂ = ⟪U z, U (U.symm x)⟫_ℂ := by simp
          _ = ⟪z, U.symm x⟫_ℂ := U.inner_map_map z (U.symm x)
      rw [inner_sub_left, hadj, ← inner_sub_right] at hz
      exact hz
    have hx_sub : x - U.symm x = 0 := inner_self_eq_zero.mp (hinner (x - U.symm x))
    have hsymm : U.symm x = x := (sub_eq_zero.mp hx_sub).symm
    calc U x = U (U.symm x) := by rw [hsymm]
      _ = x := U.apply_symm_apply x
  · intro hx u ⟨z, hz⟩
    rw [← hz]
    change ⟪z - U z, x⟫_ℂ = 0
    rw [inner_sub_left]
    have h2 : ⟪U z, x⟫_ℂ = ⟪z, x⟫_ℂ := by
      calc ⟪U z, x⟫_ℂ = ⟪U z, U x⟫_ℂ := by rw [hx]
        _ = ⟪z, x⟫_ℂ := U.inner_map_map z x
    rw [h2, sub_self]

/-- Von Neumann's Mean Ergodic Theorem: for any unitary operator `U : ℋ ≃ₗᵢ[ℂ] ℋ` on a complex
Hilbert space, the Cesàro averages `N⁻¹ ∑_{k=0}^{N-1} U^k x` converge in norm to the orthogonal
projection `starProjection x` onto the fixed-point subspace `ker (1 - U)`. -/
theorem mean_ergodic_theorem {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (U : ℋ ≃ₗᵢ[ℂ] ℋ) (x : ℋ) :
    Tendsto (fun N => cesaroOp U.toLinearIsometry.toContinuousLinearMap N x) atTop
      (𝓝 ((fixedSubspace U).starProjection x)) := by
  let Uc : ℋ →L[ℂ] ℋ := U.toLinearIsometry.toContinuousLinearMap
  have hUc_norm : ‖Uc‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      change ‖U y‖ ≤ 1 * ‖y‖
      rw [U.norm_map, one_mul]
  let P := (fixedSubspace U).starProjection
  let y : ℋ := x - P x
  have hy_orth : y ∈ (fixedSubspace U)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  let C : Submodule ℂ ℋ := LinearMap.range ((1 : ℋ →L[ℂ] ℋ) - Uc).toLinearMap
  have hC_orth : Cᗮ = fixedSubspace U := by
    ext z
    exact mem_coboundary_orthogonal_iff U z
  have hy_mem_cl : y ∈ closure (C : Set ℋ) := by
    by_contra hnot
    have hnot' : y ∉ C.topologicalClosure := hnot
    have : CompleteSpace C.topologicalClosure :=
      C.isClosed_topologicalClosure.completeSpace_coe
    let z : ℋ := y - C.topologicalClosure.starProjection y
    have hz_ne : z ≠ 0 := fun h0 => hnot' (by
      have heq : y = C.topologicalClosure.starProjection y := sub_eq_zero.mp h0
      rw [heq]; exact C.topologicalClosure.starProjection_apply_mem y)
    have hz_orth : z ∈ Cᗮ := fun w hw =>
      (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal y) w
        (C.le_topologicalClosure hw)
    have hz_y : ⟪z, y⟫_ℂ = 0 := by
      have : y ∈ Cᗮᗮ := by rw [hC_orth]; exact hy_orth
      have h0 := (Submodule.mem_orthogonal Cᗮ y).mp this z hz_orth
      simpa [inner_eq_zero_symm] using h0
    have hz_proj : ⟪z, C.topologicalClosure.starProjection y⟫_ℂ = 0 := by
      have h0 := (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal y)
        (C.topologicalClosure.starProjection y)
        (C.topologicalClosure.starProjection_apply_mem y)
      simp [z]
    have hz_self : ⟪z, z⟫_ℂ = 0 := by
      dsimp only [z]
      rw [inner_sub_right, hz_y, hz_proj, sub_self]
    exact hz_ne (inner_self_eq_zero.mp hz_self)
  have h_tendsto_y : Tendsto (fun N => cesaroOp Uc N y) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨w, hwC, hwy⟩ := Metric.mem_closure_iff.mp hy_mem_cl (ε / 2) (half_pos hε)
    obtain ⟨z, hz⟩ := hwC
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖z‖ / (ε / 2))
    let N₁ : ℕ := max N₀ 1
    have hN₁_pos : 0 < N₁ := by omega
    have hN₁_lt : 2 * ‖z‖ / (N₁ : ℝ) < ε / 2 := by
      have hpos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁_pos
      rw [div_lt_iff₀ hpos]
      have h1 : 2 * ‖z‖ / (ε / 2) < (N₁ : ℝ) :=
        hN₀.trans_le (by exact_mod_cast Nat.le_max_left N₀ 1)
      rw [div_lt_iff₀ (half_pos hε)] at h1
      linarith
    refine ⟨N₁, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hsplit : cesaroOp Uc N y = cesaroOp Uc N (y - w) + cesaroOp Uc N w := by
      rw [← map_add, sub_add_cancel]
    have h1 : ‖cesaroOp Uc N (y - w)‖ ≤ ‖y - w‖ :=
      (ContinuousLinearMap.le_opNorm (cesaroOp Uc N) (y - w)).trans (by
        simpa using mul_le_mul_of_nonneg_right (cesaroOp_norm_le_one Uc hUc_norm N)
          (norm_nonneg _))
    have h1' : ‖cesaroOp Uc N (y - w)‖ < ε / 2 :=
      h1.trans_lt (by simpa [dist_eq_norm] using hwy)
    have hpow_norm : ∀ k : ℕ, ‖(Uc ^ k) z‖ = ‖z‖ := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change ‖U ((Uc ^ k) z)‖ = ‖z‖
        rw [U.norm_map, ih]
    have h2 : ‖cesaroOp Uc N w‖ ≤ 2 * ‖z‖ / (N : ℝ) := by
      have hw_eq : w = z - Uc z := by
        change ((1 : ℋ →L[ℂ] ℋ) - Uc) z = w at hz
        exact hz.symm
      rw [hw_eq, cesaroOp_coboundary, norm_smul, norm_inv, Complex.norm_natCast]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁_pos hN)
      calc (N : ℝ)⁻¹ * ‖z - (Uc ^ N) z‖
          ≤ (N : ℝ)⁻¹ * (‖z‖ + ‖(Uc ^ N) z‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hN_pos.le)
        _ = 2 * ‖z‖ / (N : ℝ) := by rw [hpow_norm N]; ring
    have h2' : ‖cesaroOp Uc N w‖ < ε / 2 := by
      refine h2.trans_lt ?_
      have hN₁r : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁_pos
      exact (div_le_div_of_nonneg_left (by positivity) hN₁r (by exact_mod_cast hN)).trans_lt hN₁_lt
    calc ‖cesaroOp Uc N y‖
        = ‖cesaroOp Uc N (y - w) + cesaroOp Uc N w‖ := by rw [hsplit]
      _ ≤ ‖cesaroOp Uc N (y - w)‖ + ‖cesaroOp Uc N w‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1' h2'
      _ = ε := add_halves ε
  have heq : ∀ᶠ N in atTop, cesaroOp Uc N x = P x + cesaroOp Uc N y := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hfx : Uc (P x) = P x := (mem_fixedSubspace_iff U (P x)).mp
      ((fixedSubspace U).starProjection_apply_mem x)
    have hsum : x = P x + y := by simp [y]
    conv_lhs => rw [hsum]
    rw [map_add, cesaroOp_fixed Uc hfx hN]
  have hadd : Tendsto (fun N => P x + cesaroOp Uc N y) atTop (𝓝 (P x + 0)) :=
    tendsto_const_nhds.add h_tendsto_y
  rw [add_zero] at hadd
  exact hadd.congr' (heq.mono fun _ h => h.symm)

/-- When the fixed-point subspace is spanned by a single unit vector `ψ₀`, Cesàro averages converge
in norm to the rank-one projection `⟪ψ₀, x⟫ • ψ₀`. -/
theorem ergodic_cesaro_L2_tendsto_const {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : ℋ ≃ₗᵢ[ℂ] ℋ) (ψ₀ : ℋ)
    (hψ₀ : ‖ψ₀‖ = 1) (herg : fixedSubspace U = Submodule.span ℂ {ψ₀}) (x : ℋ) :
    Tendsto (fun N => cesaroOp U.toLinearIsometry.toContinuousLinearMap N x) atTop
      (𝓝 (⟪ψ₀, x⟫_ℂ • ψ₀)) := by
  have hmean := mean_ergodic_theorem U x
  have hproj : (fixedSubspace U).starProjection x = ⟪ψ₀, x⟫_ℂ • ψ₀ := by
    have hmem : ⟪ψ₀, x⟫_ℂ • ψ₀ ∈ fixedSubspace U := by
      rw [herg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ψ₀))
    have horth : x - ⟪ψ₀, x⟫_ℂ • ψ₀ ∈ (fixedSubspace U)ᗮ := by
      rw [Submodule.mem_orthogonal, herg]
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [inner_smul_left, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hψ₀]
      simp
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw => by
      have := (Submodule.mem_orthogonal _ _).mp horth w hw
      simpa [inner_eq_zero_symm] using this
  rwa [hproj] at hmean

/-! ### Irrational rotation ergodicity on the circle `AddCircle 1` -/

/-- Irrational rotation `x ↦ x + α` on `AddCircle (1 : ℝ)` is ergodic: every `L²` function fixed
by rotation has vanishing nonzero Fourier coefficients, hence is a.e. constant. -/
theorem irrational_rotation_ergodic {α : ℝ} (hα : Irrational α)
    (f : Lp ℂ 2 (haarAddCircle : Measure (AddCircle (1 : ℝ))))
    (hinv : ∀ᵐ x : AddCircle (1 : ℝ) ∂haarAddCircle,
      f (x + (α : AddCircle (1 : ℝ))) = f x) :
    ∀ n : ℤ, n ≠ 0 → fourierCoeff f n = 0 := by
  intro n hn
  have hshift : fourierCoeff f n =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) * fourierCoeff f n := by
    have hdef : ∀ g : AddCircle (1 : ℝ) → ℂ,
        fourierCoeff g n = ∫ x : AddCircle (1 : ℝ), fourier (-n) x • g x ∂haarAddCircle :=
      fun _ => rfl
    rw [hdef]
    conv_lhs =>
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun x : AddCircle (1 : ℝ) => fourier (-n) x • f x) (α : AddCircle (1 : ℝ))]
    have hae : (fun x : AddCircle (1 : ℝ) =>
        fourier (-n) (x + (α : AddCircle (1 : ℝ))) • f (x + (α : AddCircle (1 : ℝ)))) =ᵐ[
          haarAddCircle]
        (fun x : AddCircle (1 : ℝ) =>
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) *
            (fourier (-n) x • f x)) := by
      filter_upwards [hinv] with x hx
      have hadd : fourier (-n) (x + (α : AddCircle (1 : ℝ))) =
          fourier (-n) x * fourier (-n) (α : AddCircle (1 : ℝ)) := by
        induction x using QuotientAddGroup.induction_on with
        | _ r =>
          change fourier (-n) ((r + α : ℝ) : AddCircle (1 : ℝ)) =
            fourier (-n) (r : AddCircle (1 : ℝ)) * fourier (-n) (α : AddCircle (1 : ℝ))
          rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
          congr 1; push_cast; ring
      rw [hx, hadd, smul_eq_mul, smul_eq_mul]
      have hfα : fourier (-n) (α : AddCircle (1 : ℝ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) := by
        rw [fourier_coe_apply]
        congr 1; push_cast; ring
      rw [hfα]; ring
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const_mul]
  have hne : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (-(n : ℂ) * (α : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hk
    have hreal : -(n : ℝ) * α = (k : ℝ) := by
      have := congr_arg Complex.re hmul
      simpa using this
    have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hα_rat : α = (-(k : ℚ) / (n : ℚ) : ℚ) := by
      push_cast
      field_simp [hn_ne]
      linarith
    exact hα ⟨-(k : ℚ) / (n : ℚ), hα_rat.symm⟩
  have hsub : (1 - Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) *
      fourierCoeff f n = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne.symm)

/-! ### Discrete Markov inequality and Koopman–von Neumann lemma -/

/-- Discrete Markov bound for Cesàro averages of a nonnegative sequence. -/
theorem cesaro_markov_density {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 0 < N) :
    ((((Finset.range N).filter fun k => ε ≤ a k).card : ℝ) / (N : ℝ)) ≤
      ((∑ k ∈ Finset.range N, a k) / (N : ℝ)) / ε := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ hε]
  have hsum : ε * (((Finset.range N).filter fun k => ε ≤ a k).card : ℝ) ≤
      ∑ k ∈ (Finset.range N).filter (fun k => ε ≤ a k), a k := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
  have hle : ∑ k ∈ (Finset.range N).filter (fun k => ε ≤ a k), a k ≤
      ∑ k ∈ Finset.range N, a k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ha k
  have htot := hsum.trans hle
  calc ((((Finset.range N).filter fun k => ε ≤ a k).card : ℝ) / (N : ℝ)) * ε
      = (ε * (((Finset.range N).filter fun k => ε ≤ a k).card : ℝ)) / (N : ℝ) := by ring
    _ ≤ (∑ k ∈ Finset.range N, a k) / (N : ℝ) :=
        div_le_div_of_nonneg_right htot hN_pos.le

/-- Koopman–von Neumann lemma: if `a : ℕ → ℝ` is nonnegative and its Cesàro averages tend to `0`,
then there exists a set `S : Set ℕ` of natural density `1` along which `a k → 0`. -/
theorem exists_density_one_subseq_of_cesaro_zero {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hlim : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, a k) / (N : ℝ)) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun N : ℕ =>
        let _ : DecidablePred (· ∈ S) := Classical.decPred _
        (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, k ∈ S → a k < ε := by
  classical
  have hbad_zero : ∀ r : ℕ, Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := fun r => by
    have hε : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    have hrhs : Tendsto
        (fun N : ℕ => ((∑ k ∈ Finset.range N, a k) / (N : ℝ)) / (1 / ((r : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using hlim.div_const (1 / ((r : ℝ) + 1) : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hrhs
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact cesaro_markov_density ha hε hN
  have hchoose : ∀ r : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M,
      (((Finset.range N).filter fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k).card : ℝ) / (N : ℝ) <
        1 / ((r : ℝ) + 1) := fun r => by
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (hbad_zero r)) (1 / ((r : ℝ) + 1)) (by positivity)
    refine ⟨max M 1, by omega, fun N hN => ?_⟩
    have h := hM N ((Nat.le_max_left M 1).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  choose M₀ hM₀_pos hM₀ using hchoose
  -- Choose strictly increasing M r with M r ≥ M₀ r and M r ≥ (r + 1) * M (r - 1).
  let M : ℕ → ℕ := Nat.rec (M₀ 0) fun r prev => max ((r + 2) * prev) (M₀ (r + 1))
  have hM_pos : ∀ r, 0 < M r := fun r => by
    induction r with
    | zero => exact hM₀_pos 0
    | succ r _ => exact lt_of_lt_of_le (hM₀_pos (r + 1)) (Nat.le_max_right _ _)
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun r => by
    have h1 : (r + 2) * M r ≤ M (r + 1) := Nat.le_max_left _ _
    have h2 : M r < (r + 2) * M r := by nlinarith [hM_pos r]
    exact lt_of_lt_of_le h2 h1
  have hM_ge : ∀ r, M₀ r ≤ M r := fun r => by
    cases r with
    | zero => exact le_rfl
    | succ r => exact Nat.le_max_right _ _
  have hM_ratio : ∀ r, (r + 2) * M r ≤ M (r + 1) := fun r => Nat.le_max_left _ _
  let B : Set ℕ := {k | ∃ r : ℕ, M r ≤ k ∧ k < M (r + 1) ∧ (1 : ℝ) / ((r : ℝ) + 1) ≤ a k}
  let S : Set ℕ := Bᶜ
  have hscale : ∀ k ≥ M 0, ∃ s : ℕ, M s ≤ k ∧ k < M (s + 1) := fun k hk => by
    have hex : ∃ t : ℕ, k < M t := by
      obtain ⟨t, ht⟩ := exists_nat_gt k
      exact ⟨t, lt_of_lt_of_le ht (hM_mono.id_le t)⟩
    let t := Nat.find hex
    have ht : k < M t := Nat.find_spec hex
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0] at ht
      omega
    refine ⟨t - 1, ?_, ?_⟩
    · have hnot := Nat.find_min hex (Nat.sub_lt ht_pos Nat.one_pos)
      push Not at hnot; exact hnot
    · rwa [Nat.sub_add_cancel ht_pos]
  let _ : DecidablePred (· ∈ B) := Classical.decPred _
  refine ⟨S, ?_, ?_⟩
  · have hB_zero : Tendsto
        (fun N : ℕ => (((Finset.range N).filter (· ∈ B)).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨R, hR⟩ := exists_nat_gt (3 / δ)
      refine ⟨M (R + 1), fun N hN => ?_⟩
      obtain ⟨r, hMr_le, hN_lt⟩ := hscale N ((hM_mono.monotone (Nat.zero_le (R + 1))).trans hN)
      have hr_gt : R + 1 ≤ r := by
        by_contra hns
        push Not at hns
        have h1 : M (r + 1) ≤ M (R + 1) := hM_mono.monotone (Nat.succ_le_of_lt hns)
        omega
      have hr_pos : 1 ≤ r := by omega
      have hN_pos : 0 < N := lt_of_lt_of_le (hM_pos r) hMr_le
      have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hsub : (Finset.range N).filter (· ∈ B) ⊆
          Finset.range (M (r - 1)) ∪
          (Finset.range (M r)).filter (fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k) ∪
          (Finset.range N).filter (fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k) := by
        intro k hk
        obtain ⟨hkN, s, hMs, hkMs, has⟩ := Finset.mem_filter.mp hk
        have hk_lt : k < N := Finset.mem_range.mp hkN
        have hsr : s ≤ r := by
          by_contra hgt
          push Not at hgt
          exact lt_irrefl k
            (hk_lt.trans_le (hN_lt.le.trans ((hM_mono.monotone (Nat.succ_le_of_lt hgt)).trans hMs)))
        simp only [Finset.mem_union]
        by_cases hcase1 : s + 1 < r
        · left; left
          have hle : s + 1 ≤ r - 1 := by omega
          exact Finset.mem_range.mpr (lt_of_lt_of_le hkMs (hM_mono.monotone hle))
        · by_cases hcase2 : s = r - 1
          · left; right
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
            · have hs1 : s + 1 = r := by omega
              rw [hs1] at hkMs; exact hkMs
            · simpa [hcase2] using has
          · have hsr_eq : s = r := by omega
            right
            refine Finset.mem_filter.mpr ⟨hkN, ?_⟩
            simpa [hsr_eq] using has
      have hcard_nat : ((Finset.range N).filter (· ∈ B)).card ≤
          M (r - 1) +
          ((Finset.range (M r)).filter fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k).card +
          ((Finset.range N).filter fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k).card := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          (Finset.range (M (r - 1)) ∪
            (Finset.range (M r)).filter fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k)
          ((Finset.range N).filter fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k)
        have h3 := Finset.card_union_le
          (Finset.range (M (r - 1)))
          ((Finset.range (M r)).filter fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k)
        rw [Finset.card_range] at h3
        omega
      have hcardR : (((Finset.range N).filter (· ∈ B)).card : ℝ) ≤
          (Nat.cast (M (r - 1)) : ℝ) +
          (((Finset.range (M r)).filter
            fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k).card : ℝ) +
          (((Finset.range N).filter fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k).card : ℝ) := by
        exact_mod_cast hcard_nat
      have hp1 : (Nat.cast (M (r - 1)) : ℝ) / (N : ℝ) ≤ 1 / (r : ℝ) := by
        have hrat : (r + 1) * M (r - 1) ≤ M r := by
          have := hM_ratio (r - 1)
          have hsub1 : r - 1 + 2 = r + 1 := by omega
          have hsub2 : r - 1 + 1 = r := by omega
          simpa [hsub1, hsub2] using this
        have hle : (r : ℝ) * (Nat.cast (M (r - 1)) : ℝ) ≤ (N : ℝ) := by
          have : r * M (r - 1) ≤ N := by nlinarith
          exact_mod_cast this
        rw [div_le_div_iff₀ hN_r (by exact_mod_cast hr_pos : (0 : ℝ) < r)]
        linarith
      have hp2 : (((Finset.range (M r)).filter
          fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k).card : ℝ) / (N : ℝ) < 1 / (r : ℝ) := by
        have hMr_ge : M₀ (r - 1) ≤ M r := (hM_ge (r - 1)).trans (hM_mono.monotone (by omega))
        have hbd := hM₀ (r - 1) (M r) hMr_ge
        have hr_eq : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr_pos
        rw [hr_eq] at hbd
        have hMr_pos : (0 : ℝ) < Nat.cast (M r) := Nat.cast_pos.mpr (hM_pos r)
        have hMr_le_R : (Nat.cast (M r) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMr_le
        have h1 : (((Finset.range (M r)).filter
            fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k).card : ℝ) / (N : ℝ) ≤
            (((Finset.range (M r)).filter
              fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k).card : ℝ) /
              (Nat.cast (M r) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hMr_pos hMr_le_R
        exact h1.trans_lt (by simpa [hr_eq] using hbd)
      have hp3 : (((Finset.range N).filter fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k).card : ℝ) /
          (N : ℝ) < 1 / (r : ℝ) := by
        have hbd := hM₀ r N ((hM_ge r).trans hMr_le)
        refine hbd.trans ?_
        exact one_div_lt_one_div_of_lt (by exact_mod_cast hr_pos : (0 : ℝ) < r) (by linarith)
      have h3r : 3 / (r : ℝ) < δ := by
        have hr_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
        rw [div_lt_iff₀ hr_r]
        have : 3 / δ < (r : ℝ) := hR.trans (by exact_mod_cast (show R < r by omega))
        rw [div_lt_iff₀ hδ] at this
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc (((Finset.range N).filter (· ∈ B)).card : ℝ) / (N : ℝ)
          ≤ ((Nat.cast (M (r - 1)) : ℝ) +
              (((Finset.range (M r)).filter
                fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k).card : ℝ) +
              (((Finset.range N).filter fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k).card : ℝ)) /
              (N : ℝ) := div_le_div_of_nonneg_right hcardR hN_r.le
        _ = (Nat.cast (M (r - 1)) : ℝ) / (N : ℝ) +
              (((Finset.range (M r)).filter
                fun k => (1 : ℝ) / (((r - 1 : ℕ) : ℝ) + 1) ≤ a k).card : ℝ) / (N : ℝ) +
              (((Finset.range N).filter fun k => (1 : ℝ) / ((r : ℝ) + 1) ≤ a k).card : ℝ) /
                (N : ℝ) := by ring
        _ < 1 / (r : ℝ) + 1 / (r : ℝ) + 1 / (r : ℝ) := by linarith
        _ = 3 / (r : ℝ) := by ring
        _ < δ := h3r
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hB_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hcard : ((Finset.range N).filter (· ∈ S)).card +
        ((Finset.range N).filter (· ∈ B)).card = N := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := (· ∈ B))
      rw [Finset.card_range] at h
      simpa [S, add_comm] using h
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    have hcardR : (((Finset.range N).filter (· ∈ S)).card : ℝ) +
        (((Finset.range N).filter (· ∈ B)).card : ℝ) = (N : ℝ) := by exact_mod_cast hcard
    have heq_sub : (((Finset.range N).filter (· ∈ S)).card : ℝ) =
        (N : ℝ) - (((Finset.range N).filter (· ∈ B)).card : ℝ) := by linarith
    dsimp only
    rw [show (@Finset.filter ℕ (· ∈ S) (Classical.decPred (· ∈ S)) (Finset.range N)).card =
        ((Finset.range N).filter (· ∈ S)).card by
        congr 1; ext k; simp]
    field_simp [hN_ne]
    exact heq_sub.symm
  · intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
    have hr_lt : (1 : ℝ) / ((r : ℝ) + 1) < ε := by
      have : 1 / ε < (r : ℝ) + 1 := hr.trans (by linarith)
      rw [div_lt_iff₀ hε] at this
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < r + 1)).mpr (by linarith)
    filter_upwards [Filter.eventually_ge_atTop (M r)] with k hk hkS
    obtain ⟨s, hMs, hkMs⟩ := hscale k ((hM_mono.monotone (Nat.zero_le r)).trans hk)
    have hnot : ¬ ((1 : ℝ) / ((s : ℝ) + 1) ≤ a k) := fun hbad =>
      hkS ⟨s, hMs, hkMs, hbad⟩
    push Not at hnot
    have hrs : r ≤ s := by
      by_contra hns
      push Not at hns
      exact lt_irrefl k (hkMs.trans_le ((hM_mono.monotone (Nat.succ_le_of_lt hns)).trans hk))
    have hsr : (1 : ℝ) / ((s : ℝ) + 1) ≤ 1 / ((r : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hrs 1)
    exact hnot.trans_le (hsr.trans hr_lt.le)

/-- Diagonal Koopman–von Neumann lemma: given countably many nonnegative sequences `a m` whose
Cesàro averages all tend to `0`, there exists a single set `S : Set ℕ` of natural density `1`
along which `a m k → 0` for every `m : ℕ`. -/
theorem exists_density_one_countable_of_cesaro_zero {a : ℕ → ℕ → ℝ}
    (ha : ∀ m k, 0 ≤ a m k)
    (hlim : ∀ m, Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, a m k) / (N : ℝ)) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun N : ℕ =>
        let _ : DecidablePred (· ∈ S) := Classical.decPred _
        (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
      ∀ m, ∀ ε > 0, ∀ᶠ k in atTop, k ∈ S → a m k < ε := by
  let c : ℕ → ℝ := fun k => ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1)) * min (a m k) 1
  have hgeo_shift : Summable fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + 1) :=
    (summable_geometric_two.comp_injective Nat.succ_injective).congr fun m => by norm_num
  have hc_summable : ∀ k, Summable fun m : ℕ => ((2 : ℝ)⁻¹ ^ (m + 1)) * min (a m k) 1 := fun k =>
    Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (le_min (ha m k) zero_le_one))
      (fun m => mul_le_of_le_one_right (by positivity) (min_le_right _ _)) hgeo_shift
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k =>
    tsum_nonneg fun m => mul_nonneg (by positivity) (le_min (ha m k) zero_le_one)
  have hhead_tendsto : ∀ M : ℕ, Tendsto
      (fun N : ℕ =>
        ∑ m ∈ Finset.range M,
          ((2 : ℝ)⁻¹ ^ (m + 1)) * ((∑ k ∈ Finset.range N, a m k) / (N : ℝ)))
      atTop (𝓝 0) := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      have hterm : Tendsto
          (fun N : ℕ => ((2 : ℝ)⁻¹ ^ (M + 1)) * ((∑ k ∈ Finset.range N, a M k) / (N : ℝ)))
          atTop (𝓝 0) := by
        simpa using (hlim M).const_mul ((2 : ℝ)⁻¹ ^ (M + 1))
      have hadd := ih.add hterm
      rw [add_zero] at hadd
      exact hadd.congr fun N => (Finset.sum_range_succ _ M).symm
  have hc_lim : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, c k) / (N : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have htail : (2 : ℝ)⁻¹ ^ M < ε / 2 := by
      have h1 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : 2 / ε < (2 : ℝ) ^ M := hM.trans h1
      have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      rw [inv_pow, inv_lt_comm₀ hpos (half_pos hε)]
      simpa [div_eq_mul_inv] using h2
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hhead_tendsto M) (ε / 2) (half_pos hε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < N :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos ((Nat.le_max_right _ _).trans hN))
    have hc_le : ∀ k, c k ≤
        (∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹ ^ (m + 1)) * a m k) + (2 : ℝ)⁻¹ ^ M := fun k => by
      have hsplit := (hc_summable k).sum_add_tsum_nat_add M
      change ∑' m, _ ≤ _
      rw [← hsplit]
      refine add_le_add ?_ ?_
      · exact Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      · have htsum_geo : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) = 1 := by
          have h1 := summable_geometric_two.sum_add_tsum_nat_add 1
          rw [Finset.sum_range_one, pow_zero, tsum_geometric_two] at h1
          linarith
        have hdom : Summable fun m : ℕ => (2 : ℝ)⁻¹ ^ M * (2 : ℝ)⁻¹ ^ (m + 1) :=
          hgeo_shift.mul_left _
        have hsub_s : Summable fun m : ℕ =>
            ((2 : ℝ)⁻¹ ^ (m + M + 1)) * min (a (m + M) k) 1 :=
          (hc_summable k).comp_injective (add_left_injective M)
        calc ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + M + 1)) * min (a (m + M) k) 1
            ≤ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ M * (2 : ℝ)⁻¹ ^ (m + 1) :=
              hsub_s.tsum_le_tsum (fun m => by
                calc ((2 : ℝ)⁻¹ ^ (m + M + 1)) * min (a (m + M) k) 1
                    ≤ (2 : ℝ)⁻¹ ^ (m + M + 1) :=
                      mul_le_of_le_one_right (by positivity) (min_le_right _ _)
                  _ = (2 : ℝ)⁻¹ ^ M * (2 : ℝ)⁻¹ ^ (m + 1) := by
                      rw [← pow_add]; congr 1; omega) hdom
          _ = (2 : ℝ)⁻¹ ^ M * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) := tsum_mul_left
          _ = (2 : ℝ)⁻¹ ^ M := by rw [htsum_geo, mul_one]
    have hsum_le : (∑ k ∈ Finset.range N, c k) / (N : ℝ) ≤
        (∑ m ∈ Finset.range M,
          ((2 : ℝ)⁻¹ ^ (m + 1)) * ((∑ k ∈ Finset.range N, a m k) / (N : ℝ))) +
        (2 : ℝ)⁻¹ ^ M := by
      have h1 : ∑ k ∈ Finset.range N, c k ≤
          (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹ ^ (m + 1)) * a m k) +
          (N : ℝ) * (2 : ℝ)⁻¹ ^ M := by
        calc ∑ k ∈ Finset.range N, c k
            ≤ ∑ k ∈ Finset.range N,
                ((∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹ ^ (m + 1)) * a m k) + (2 : ℝ)⁻¹ ^ M) :=
              Finset.sum_le_sum fun k _ => hc_le k
          _ = (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹ ^ (m + 1)) * a m k) +
              (N : ℝ) * (2 : ℝ)⁻¹ ^ M := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (∑ k ∈ Finset.range N, c k) / (N : ℝ)
          ≤ ((∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹ ^ (m + 1)) * a m k) +
              (N : ℝ) * (2 : ℝ)⁻¹ ^ M) / (N : ℝ) :=
            div_le_div_of_nonneg_right h1 hN_pos.le
        _ = (∑ m ∈ Finset.range M,
              ((2 : ℝ)⁻¹ ^ (m + 1)) * ((∑ k ∈ Finset.range N, a m k) / (N : ℝ))) +
            (2 : ℝ)⁻¹ ^ M := by
            rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne', Finset.sum_comm, Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc]
    have hhd : ∑ m ∈ Finset.range M,
        ((2 : ℝ)⁻¹ ^ (m + 1)) * ((∑ k ∈ Finset.range N, a m k) / (N : ℝ)) < ε / 2 := by
      have h := hN₀ N ((Nat.le_max_left _ _).trans hN)
      have hnn : 0 ≤ ∑ m ∈ Finset.range M,
          ((2 : ℝ)⁻¹ ^ (m + 1)) * ((∑ k ∈ Finset.range N, a m k) / (N : ℝ)) :=
        Finset.sum_nonneg fun m _ =>
          mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun k _ => ha m k) hN_pos.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      exact h
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => hc_nonneg k) hN_pos.le)]
    exact hsum_le.trans_lt (by linarith)
  obtain ⟨S, hS_dens, hS_conv⟩ := exists_density_one_subseq_of_cesaro_zero hc_nonneg hc_lim
  refine ⟨S, hS_dens, fun m ε hε => ?_⟩
  let δ : ℝ := ((2 : ℝ)⁻¹ ^ (m + 1)) * min ε 1
  have hδ : 0 < δ := by positivity
  filter_upwards [hS_conv δ hδ] with k hk hkS
  have hterm : ((2 : ℝ)⁻¹ ^ (m + 1)) * min (a m k) 1 ≤ c k :=
    (hc_summable k).le_tsum m fun j _ =>
      mul_nonneg (by positivity) (le_min (ha j k) zero_le_one)
  have hlt : ((2 : ℝ)⁻¹ ^ (m + 1)) * min (a m k) 1 < δ := hterm.trans_lt (hk hkS)
  have hmin : min (a m k) 1 < min ε 1 := lt_of_mul_lt_mul_left hlt (by positivity)
  by_cases h1 : a m k < 1
  · rw [min_eq_left h1.le] at hmin
    exact hmin.trans_le (min_le_left _ _)
  · push Not at h1
    rw [min_eq_right h1] at hmin
    exact absurd hmin (not_lt.mpr (min_le_right _ _))

end BotgeQuantum3Lean.Nonlinear
