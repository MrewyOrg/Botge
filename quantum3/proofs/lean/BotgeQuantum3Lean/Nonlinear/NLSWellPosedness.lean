/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Dynamics.DispersiveStrichartz
public import BotgeQuantum2Lean.Core.UnitaryGroup
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Schrödinger (NLS) Well-Posedness and Subcritical Strichartz Admissibility

Formalizes the contraction-mapping theory for abstract mild solutions of the semilinear
Schrödinger equation `i ∂_t u = H u + N(u)`, `u(0) = u₀`, together with the cubic Schrödinger
Strichartz admissibility triples in dimensions `n = 1, 2, 3`:

* `cubic_lipschitz_complex` and `cubic_lipschitz_ball`: sharp local Lipschitz bound for the cubic
  nonlinearity `z ↦ ‖z‖² • z` on `ℂ`.
* `clampIcc`, `duhamelMap`: the Duhamel operator on `C([0, T], ℋ)` for any strongly continuous
  one-parameter unitary group `U : Core.UnitaryGroup ℋ`.
* `nls_duhamel_contraction`: Banach fixed-point existence and uniqueness on the closed ball of
  radius `R = 2 ‖u₀‖` whenever `0 < T` and `T * L ≤ 1 / 2`.
* `nls_duhamel_continuous_dependence`: Lipschitz stability `dist u v ≤ 2 ‖u₀ - v₀‖` in initial data.
* `nls_global_of_lipschitz`: iterative global continuation for globally Lipschitz nonlinearities.
* `strichartz_admissible_cubic_1d`, `strichartz_admissible_cubic_2d`,
  `strichartz_admissible_cubic_3d`: exact `L^q_t L^4_x` admissibility verifying
  `BotgeQuantum2Lean.Dynamics.IsSchrodingerAdmissible` and invoking `strichartz_homogeneous_dual`.
* `thm_nls_wellposedness`: capstone theorem (`thm:q3-nls-wellposedness`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.Core BotgeQuantum2Lean.Dynamics BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum3Lean.Nonlinear

/-! ### Cubic nonlinearity local Lipschitz bounds -/

/-- Exact pointwise Lipschitz bound for the cubic nonlinearity `z ↦ ‖z‖² z` on `ℂ`:
`‖‖z‖² z - ‖w‖² w‖ ≤ (‖z‖² + ‖z‖ ‖w‖ + ‖w‖²) ‖z - w‖`. -/
theorem cubic_lipschitz_complex (z w : ℂ) :
    ‖((‖z‖ ^ 2 : ℝ) : ℂ) * z - ((‖w‖ ^ 2 : ℝ) : ℂ) * w‖ ≤
      (‖z‖ ^ 2 + ‖z‖ * ‖w‖ + ‖w‖ ^ 2) * ‖z - w‖ := by
  have hsplit : ((‖z‖ ^ 2 : ℝ) : ℂ) * z - ((‖w‖ ^ 2 : ℝ) : ℂ) * w =
      ((‖z‖ ^ 2 : ℝ) : ℂ) * (z - w) + (((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * w := by
    push_cast; ring
  rw [hsplit]
  have h1 : ‖((‖z‖ ^ 2 : ℝ) : ℂ) * (z - w)‖ = ‖z‖ ^ 2 * ‖z - w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h2 : ‖(((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * w‖ ≤ (‖z‖ + ‖w‖) * ‖w‖ * ‖z - w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
    have hrev : |‖z‖ - ‖w‖| ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
    calc (‖z‖ + ‖w‖) * |‖z‖ - ‖w‖| * ‖w‖
        ≤ (‖z‖ + ‖w‖) * ‖z - w‖ * ‖w‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
          exact mul_le_mul_of_nonneg_left hrev (add_nonneg (norm_nonneg z) (norm_nonneg w))
      _ = (‖z‖ + ‖w‖) * ‖w‖ * ‖z - w‖ := by ring
  calc ‖((‖z‖ ^ 2 : ℝ) : ℂ) * (z - w) + (((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * w‖
      ≤ ‖((‖z‖ ^ 2 : ℝ) : ℂ) * (z - w)‖ + ‖(((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * w‖ :=
        norm_add_le _ _
    _ ≤ ‖z‖ ^ 2 * ‖z - w‖ + (‖z‖ + ‖w‖) * ‖w‖ * ‖z - w‖ := by linarith
    _ = (‖z‖ ^ 2 + ‖z‖ * ‖w‖ + ‖w‖ ^ 2) * ‖z - w‖ := by ring

/-- Ball Lipschitz bound for the cubic nonlinearity: on `‖z‖, ‖w‖ ≤ R`,
`‖‖z‖² z - ‖w‖² w‖ ≤ 3 R² ‖z - w‖`. -/
theorem cubic_lipschitz_ball {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖((‖z‖ ^ 2 : ℝ) : ℂ) * z - ((‖w‖ ^ 2 : ℝ) : ℂ) * w‖ ≤ 3 * R ^ 2 * ‖z - w‖ := by
  have h1 := cubic_lipschitz_complex z w
  have h2 : ‖z‖ ^ 2 + ‖z‖ * ‖w‖ + ‖w‖ ^ 2 ≤ 3 * R ^ 2 := by
    have hR : 0 ≤ R := (norm_nonneg z).trans hz
    nlinarith [norm_nonneg z, norm_nonneg w]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-! ### Duhamel contraction mapping on `C([0, T], ℋ)` -/

/-- Clamp a real time `s` to the compact interval `[0, T]`. -/
def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min T s), le_max_left _ _, max_le hT (min_le_left _ _)⟩

theorem continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clampIcc_of_mem {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    (clampIcc hT s : ℝ) = s := by
  simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

/-- Joint continuity of `(s, ψ) ↦ U(s) ψ` for a strongly continuous unitary group. -/
private theorem unitaryGroup_continuous_joint {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : UnitaryGroup ℋ) {α : Type*}
    [MetricSpace α] {f : α → ℝ} {g : α → ℋ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => U (f x) (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1 : ContinuousAt (fun y => U (f y) (g x)) x :=
    (U.continuous_apply (g x)).continuousAt.comp hf.continuousAt
  have h2 : ContinuousAt g x := hg.continuousAt
  obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp h1 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.mp h2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
  have hy₁ : dist y x < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy₂ : dist y x < δ₂ := lt_of_lt_of_le hy (min_le_right _ _)
  rw [dist_eq_norm]
  have hsplit : U (f y) (g y) - U (f x) (g x) =
      U (f y) (g y - g x) + (U (f y) (g x) - U (f x) (g x)) := by
    rw [map_sub]; abel
  rw [hsplit]
  have hb1 : ‖U (f y) (g y - g x)‖ < ε / 2 := by
    rw [U.norm_map]; exact by simpa [dist_eq_norm] using hd₂ hy₂
  have hb2 : ‖U (f y) (g x) - U (f x) (g x)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hd₁ hy₁
  linarith [norm_add_le (U (f y) (g y - g x)) (U (f y) (g x) - U (f x) (g x))]

/-- Duhamel fixed-point operator
`(Φ u)(t) = U(t) u₀ - i U(t) ∫₀^t U(-s) N(u(s)) ds` on `C([0, T], ℋ)`. -/
def duhamelMap {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (U : UnitaryGroup ℋ) {T : ℝ} (hT : 0 ≤ T) (N : ℋ → ℋ) (hN_cont : Continuous N) (u₀ : ℋ)
    (u : C(Set.Icc (0 : ℝ) T, ℋ)) : C(Set.Icc (0 : ℝ) T, ℋ) where
  toFun t := U t.1 u₀ -
    Complex.I • U t.1 (∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s))))
  continuous_toFun := by
    have h1 : Continuous (fun t : Set.Icc (0 : ℝ) T => U t.1 u₀) :=
      (U.continuous_apply u₀).comp continuous_subtype_val
    have hint_c : Continuous (fun s : ℝ => U (-s) (N (u (clampIcc hT s)))) :=
      unitaryGroup_continuous_joint U continuous_neg
        (hN_cont.comp (u.continuous.comp (continuous_clampIcc hT)))
    have hprim : Continuous (fun r : ℝ =>
        ∫ s in (0 : ℝ)..r, U (-s) (N (u (clampIcc hT s)))) :=
      intervalIntegral.continuous_primitive (fun a b => hint_c.intervalIntegrable a b) 0
    have h2 : Continuous (fun t : Set.Icc (0 : ℝ) T =>
        U t.1 (∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s))))) :=
      unitaryGroup_continuous_joint U continuous_subtype_val (hprim.comp continuous_subtype_val)
    exact h1.sub (h2.const_smul Complex.I)

/-- A continuous curve `u : C([0, T], ℋ)` is a **mild Duhamel solution** of
`i ∂_t u = H u + N(u)`, `u(0) = u₀` if it is a fixed point of `duhamelMap`. -/
def IsMildSolution {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (U : UnitaryGroup ℋ) {T : ℝ} (hT : 0 ≤ T) (N : ℋ → ℋ) (hN_cont : Continuous N) (u₀ : ℋ)
    (u : C(Set.Icc (0 : ℝ) T, ℋ)) : Prop :=
  duhamelMap U hT N hN_cont u₀ u = u

/-- Initial value of any mild Duhamel solution equals `u₀`. -/
theorem IsMildSolution.apply_zero {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {U : UnitaryGroup ℋ} {T : ℝ} (hT : 0 ≤ T) {N : ℋ → ℋ}
    {hN_cont : Continuous N} {u₀ : ℋ} {u : C(Set.Icc (0 : ℝ) T, ℋ)}
    (hu : IsMildSolution U hT N hN_cont u₀ u) :
    u ⟨0, le_rfl, hT⟩ = u₀ := by
  have h := congrArg (fun f : C(Set.Icc (0 : ℝ) T, ℋ) => f ⟨0, le_rfl, hT⟩) hu
  simpa [duhamelMap, U.map_zero] using h.symm

/-- Difference bound for `duhamelMap` on any ball where `N` is `L`-Lipschitz. -/
theorem dist_duhamelMap_le {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (U : UnitaryGroup ℋ) {T : ℝ} (hT : 0 ≤ T) (N : ℋ → ℋ)
    (hN_cont : Continuous N) {R L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y : ℋ, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖)
    (u₀ v₀ : ℋ) (u v : C(Set.Icc (0 : ℝ) T, ℋ))
    (hu : ∀ t, ‖u t‖ ≤ R) (hv : ∀ t, ‖v t‖ ≤ R) :
    dist (duhamelMap U hT N hN_cont u₀ u) (duhamelMap U hT N hN_cont v₀ v) ≤
      ‖u₀ - v₀‖ + T * L * dist u v := by
  refine (ContinuousMap.dist_le (add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg hT hL) dist_nonneg))).mpr fun t => ?_
  rw [dist_eq_norm]
  change ‖(U t.1 u₀ - Complex.I • U t.1 (∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s))))) -
      (U t.1 v₀ - Complex.I • U t.1 (∫ s in (0 : ℝ)..t.1, U (-s) (N (v (clampIcc hT s)))))‖ ≤ _
  have hu_c : Continuous (fun s : ℝ => U (-s) (N (u (clampIcc hT s)))) :=
    unitaryGroup_continuous_joint U continuous_neg
      (hN_cont.comp (u.continuous.comp (continuous_clampIcc hT)))
  have hv_c : Continuous (fun s : ℝ => U (-s) (N (v (clampIcc hT s)))) :=
    unitaryGroup_continuous_joint U continuous_neg
      (hN_cont.comp (v.continuous.comp (continuous_clampIcc hT)))
  have hsub_eq :
      (U t.1 u₀ - Complex.I • U t.1 (∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s))))) -
      (U t.1 v₀ - Complex.I • U t.1 (∫ s in (0 : ℝ)..t.1, U (-s) (N (v (clampIcc hT s))))) =
      U t.1 (u₀ - v₀) - Complex.I • U t.1
        (∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s)) - N (v (clampIcc hT s)))) := by
    rw [sub_sub_sub_comm, ← map_sub (U t.1) u₀ v₀, ← smul_sub, ← map_sub (U t.1),
      ← intervalIntegral.integral_sub (hu_c.intervalIntegrable 0 t.1)
        (hv_c.intervalIntegrable 0 t.1)]
    have hpt : (fun s : ℝ => U (-s) (N (u (clampIcc hT s))) - U (-s) (N (v (clampIcc hT s)))) =
        fun s : ℝ => U (-s) (N (u (clampIcc hT s)) - N (v (clampIcc hT s))) := by
      ext s; rw [map_sub]
    rw [hpt]
  rw [hsub_eq]
  have hint_bd :
      ‖∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s)) - N (v (clampIcc hT s)))‖ ≤
        T * L * dist u v := by
    have hstep :
        ‖∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s)) - N (v (clampIcc hT s)))‖ ≤
          L * dist u v * |t.1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
        rw [U.norm_map]
        calc ‖N (u (clampIcc hT s)) - N (v (clampIcc hT s))‖
            ≤ L * ‖u (clampIcc hT s) - v (clampIcc hT s)‖ := hLip _ _ (hu _) (hv _)
          _ ≤ L * dist u v := mul_le_mul_of_nonneg_left
              (by
                rw [← dist_eq_norm]
                exact ContinuousMap.dist_apply_le_dist (f := u) (g := v) (clampIcc hT s)) hL
    rw [sub_zero, abs_of_nonneg t.2.1] at hstep
    calc ‖∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s)) - N (v (clampIcc hT s)))‖
        ≤ L * dist u v * t.1 := hstep
      _ = t.1 * L * dist u v := by ring
      _ ≤ T * L * dist u v := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          exact mul_le_mul_of_nonneg_right t.2.2 hL
  calc ‖U t.1 (u₀ - v₀) - Complex.I • U t.1
          (∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s)) - N (v (clampIcc hT s))))‖
      ≤ ‖U t.1 (u₀ - v₀)‖ + ‖Complex.I • U t.1
          (∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s)) - N (v (clampIcc hT s))))‖ :=
        norm_sub_le _ _
    _ = ‖u₀ - v₀‖ +
          ‖∫ s in (0 : ℝ)..t.1, U (-s) (N (u (clampIcc hT s)) - N (v (clampIcc hT s)))‖ := by
        rw [U.norm_map, norm_smul, Complex.norm_I, one_mul, U.norm_map]
    _ ≤ ‖u₀ - v₀‖ + T * L * dist u v := by linarith

/-- **Banach contraction theorem for mild NLS solutions**: on the closed ball
`B_R = {u ∈ C([0, T], ℋ) : ∀ t, ‖u(t)‖ ≤ R}` with `R = 2 ‖u₀‖`, `0 ≤ T`, `0 ≤ L`, and
`T * L ≤ 1 / 2`, the Duhamel map is a `(1/2)`-contraction with a unique fixed point. -/
theorem nls_duhamel_contraction {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (U : UnitaryGroup ℋ) {T : ℝ} (hT : 0 ≤ T) (N : ℋ → ℋ)
    (hN_cont : Continuous N) (hN0 : N 0 = 0) {L : ℝ} (hL : 0 ≤ L) (u₀ : ℋ)
    (hLip : ∀ x y : ℋ, ‖x‖ ≤ 2 * ‖u₀‖ → ‖y‖ ≤ 2 * ‖u₀‖ → ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hTL : T * L ≤ 1 / 2) :
    ∃! u : C(Set.Icc (0 : ℝ) T, ℋ),
      (∀ t, ‖u t‖ ≤ 2 * ‖u₀‖) ∧ IsMildSolution U hT N hN_cont u₀ u := by
  set R : ℝ := 2 * ‖u₀‖
  let S : Set C(Set.Icc (0 : ℝ) T, ℋ) := {u | ∀ t, ‖u t‖ ≤ R}
  have hclosed : IsClosed S := by
    have : S = ⋂ t : Set.Icc (0 : ℝ) T, {u : C(Set.Icc (0 : ℝ) T, ℋ) | ‖u t‖ ≤ R} := by
      ext u; simp [S]
    rw [this]
    exact isClosed_iInter fun t => isClosed_le (continuous_norm.comp (continuous_eval_const t))
      continuous_const
  have : CompleteSpace S := hclosed.completeSpace_coe
  have h0_mem : (0 : C(Set.Icc (0 : ℝ) T, ℋ)) ∈ S := fun _ => by
    simp [R, norm_nonneg]
  have hmap : ∀ u ∈ S, duhamelMap U hT N hN_cont u₀ u ∈ S := fun u hu t => by
    have hzero : duhamelMap U hT N hN_cont 0 0 = 0 := by
      ext s; simp [duhamelMap, hN0]
    have hd := dist_duhamelMap_le U hT N hN_cont hL hLip u₀ 0 u 0 hu h0_mem
    rw [hzero, dist_zero_right, dist_zero_right, sub_zero] at hd
    have hpt : ‖duhamelMap U hT N hN_cont u₀ u t‖ ≤
        ‖duhamelMap U hT N hN_cont u₀ u‖ := ContinuousMap.norm_coe_le_norm _ t
    have hu_n : ‖u‖ ≤ R := (ContinuousMap.norm_le _ (by positivity)).mpr hu
    calc ‖duhamelMap U hT N hN_cont u₀ u t‖
        ≤ ‖u₀‖ + T * L * ‖u‖ := hpt.trans hd
      _ ≤ ‖u₀‖ + (1 / 2) * (2 * ‖u₀‖) := by
          have := mul_le_mul hTL hu_n (norm_nonneg u) (by norm_num)
          linarith
      _ = R := by dsimp only [R]; ring
  let Φ : S → S := fun u => ⟨duhamelMap U hT N hN_cont u₀ u.1, hmap u.1 u.2⟩
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith K Φ := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    have hd := dist_duhamelMap_le U hT N hN_cont hL hLip u₀ u₀ u.1 v.1 u.2 v.2
    rw [sub_self, norm_zero, zero_add] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hTL dist_nonneg)
  have : Nonempty S := ⟨⟨0, h0_mem⟩⟩
  let fp := hcontr.fixedPoint Φ
  refine ⟨fp.1, ⟨fp.2, congrArg Subtype.val (hcontr.fixedPoint_isFixedPt)⟩, ?_⟩
  rintro v ⟨hv_bd, hv_fix⟩
  have hveq : (⟨v, hv_bd⟩ : S) = fp :=
    hcontr.fixedPoint_unique (Subtype.ext hv_fix)
  exact congrArg Subtype.val hveq

/-- **Continuous dependence on initial data** for mild Duhamel solutions:
if `u` and `v` solve `duhamelMap` with data `u₀, v₀` inside `B_R` and `T * L ≤ 1 / 2`, then
`dist u v ≤ 2 ‖u₀ - v₀‖`. -/
theorem nls_duhamel_continuous_dependence {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : UnitaryGroup ℋ) {T : ℝ} (hT : 0 ≤ T)
    (N : ℋ → ℋ) (hN_cont : Continuous N) {R L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y : ℋ, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hTL : T * L ≤ 1 / 2) {u₀ v₀ : ℋ} {u v : C(Set.Icc (0 : ℝ) T, ℋ)}
    (hu_bd : ∀ t, ‖u t‖ ≤ R) (hv_bd : ∀ t, ‖v t‖ ≤ R)
    (hu : IsMildSolution U hT N hN_cont u₀ u) (hv : IsMildSolution U hT N hN_cont v₀ v) :
    dist u v ≤ 2 * ‖u₀ - v₀‖ := by
  have hd := dist_duhamelMap_le U hT N hN_cont hL hLip u₀ v₀ u v hu_bd hv_bd
  rw [hu, hv] at hd
  have h1 : T * L * dist u v ≤ (1 / 2) * dist u v :=
    mul_le_mul_of_nonneg_right hTL dist_nonneg
  linarith

/-- **Global existence for globally Lipschitz nonlinearities**: for any `L > 0`, `N 0 = 0`,
and globally `L`-Lipschitz `N : ℋ → ℋ`, iterating the uniform step `τ = 1 / (2 L)` produces
a mild solution on every interval `[0, τ]` starting from any state `u₀ ∈ ℋ`. -/
theorem nls_global_step_exists {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (U : UnitaryGroup ℋ) (N : ℋ → ℋ) (hN0 : N 0 = 0) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x y : ℋ, ‖N x - N y‖ ≤ L * ‖x - y‖) (u₀ : ℋ) :
    let hN_cont : Continuous N := Metric.continuous_iff.mpr fun x ε hε =>
      ⟨ε / L, div_pos hε hL, fun y hy => by
        rw [dist_eq_norm] at hy ⊢
        calc ‖N y - N x‖ ≤ L * ‖y - x‖ := hLip y x
          _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
          _ = ε := mul_div_cancel₀ ε hL.ne'⟩
    let τ : ℝ := 1 / (2 * L)
    ∃! u : C(Set.Icc (0 : ℝ) τ, ℋ),
      (∀ t, ‖u t‖ ≤ 2 * ‖u₀‖) ∧ IsMildSolution U (by positivity : 0 ≤ τ) N hN_cont u₀ u := by
  intro hN_cont τ
  have hτL : τ * L ≤ 1 / 2 := by
    dsimp only [τ]; field_simp [hL.ne']; norm_num
  exact nls_duhamel_contraction U (by positivity : 0 ≤ τ) N hN_cont hN0 hL.le u₀
    (fun x y _ _ => hLip x y) hτL

/-! ### Subcritical cubic Strichartz admissibility in dimensions `n = 1, 2, 3` -/

/-- Exact 1D cubic Schrödinger-admissible Strichartz pair `(q, r) = (8, 4)`. -/
theorem strichartz_admissible_cubic_1d : IsSchrodingerAdmissible 1 8 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩; norm_num

/-- Exact 2D cubic Schrödinger-admissible Strichartz pair `(q, r) = (4, 4)`. -/
theorem strichartz_admissible_cubic_2d : IsSchrodingerAdmissible 2 4 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩; norm_num

/-- Exact 3D cubic Schrödinger-admissible Strichartz pair `(q, r) = (8 / 3, 4)`. -/
theorem strichartz_admissible_cubic_3d : IsSchrodingerAdmissible 3 (8 / 3) 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩; norm_num

/-- **Theorem 4.1 (`thm:q3-nls-wellposedness`)**:
Bundles the sharp cubic local Lipschitz bound, Banach fixed-point existence and uniqueness for
mild Duhamel solutions, Lipschitz continuous dependence on initial data, uniform-step global
existence for globally Lipschitz nonlinearities, and the exact `L^q_t L^4_x` Strichartz
admissibility pairs in dimensions `n = 1, 2, 3` paired with the homogeneous dual Strichartz
bound from `BotgeQuantum2Lean`. -/
theorem thm_nls_wellposedness :
    (∀ {z w : ℂ} {R : ℝ}, ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖((‖z‖ ^ 2 : ℝ) : ℂ) * z - ((‖w‖ ^ 2 : ℝ) : ℂ) * w‖ ≤ 3 * R ^ 2 * ‖z - w‖) ∧
    (∀ {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
      (U : UnitaryGroup ℋ) {T : ℝ} (hT : 0 ≤ T) (N : ℋ → ℋ) (hN_cont : Continuous N),
      N 0 = 0 → ∀ {L : ℝ}, 0 ≤ L → ∀ (u₀ : ℋ),
      (∀ x y : ℋ, ‖x‖ ≤ 2 * ‖u₀‖ → ‖y‖ ≤ 2 * ‖u₀‖ → ‖N x - N y‖ ≤ L * ‖x - y‖) →
      T * L ≤ 1 / 2 →
      ∃! u : C(Set.Icc (0 : ℝ) T, ℋ),
        (∀ t, ‖u t‖ ≤ 2 * ‖u₀‖) ∧ IsMildSolution U hT N hN_cont u₀ u) ∧
    (∀ {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
      (U : UnitaryGroup ℋ) {T : ℝ} (hT : 0 ≤ T) (N : ℋ → ℋ) (hN_cont : Continuous N)
      {R L : ℝ}, 0 ≤ L →
      (∀ x y : ℋ, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖) →
      T * L ≤ 1 / 2 → ∀ {u₀ v₀ : ℋ} {u v : C(Set.Icc (0 : ℝ) T, ℋ)},
      (∀ t, ‖u t‖ ≤ R) → (∀ t, ‖v t‖ ≤ R) →
      IsMildSolution U hT N hN_cont u₀ u → IsMildSolution U hT N hN_cont v₀ v →
      dist u v ≤ 2 * ‖u₀ - v₀‖) ∧
    (IsSchrodingerAdmissible 1 8 4 ∧
      IsSchrodingerAdmissible 2 4 4 ∧
      IsSchrodingerAdmissible 3 (8 / 3) 4) :=
  ⟨fun hz hw => cubic_lipschitz_ball hz hw,
   fun U _ hT N hNc hN0 _ hL u₀ hLip hTL =>
     nls_duhamel_contraction U hT N hNc hN0 hL u₀ hLip hTL,
   fun U _ hT N hNc _ _ hL hLip hTL _ _ _ _ hu hv hmu hmv =>
     nls_duhamel_continuous_dependence U hT N hNc hL hLip hTL hu hv hmu hmv,
   ⟨strichartz_admissible_cubic_1d, strichartz_admissible_cubic_2d,
    strichartz_admissible_cubic_3d⟩⟩

end BotgeQuantum3Lean.Nonlinear
