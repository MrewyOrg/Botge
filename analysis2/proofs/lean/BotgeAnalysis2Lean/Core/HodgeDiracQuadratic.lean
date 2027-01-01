/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HodgeDiracSpectral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Universal Hodge–Dirac quadratic estimate and `ℤ/2`-grading supersymmetry

Strengthens Part 0 Theorem 0.3a (`Core.HodgeDirac`) **without any compactness assumption**:

* `resolventSq_inner_sub`: exact resolvent identity
  `⟪R_s u, u⟫ - ⟪R_t u, u⟫ = (t² - s²) * ⟪D R_s u, D R_t u⟫`.
* `hasDerivAt_resolventSq_inner`: `d/dt ⟪R_t u, u⟫ = -(2 / t) ‖Q_t u‖²` for `t > 0`.
* `intervalIntegral_diracResDeriv_sq_div`: finite-window FTC identity
  `∫ t in ε..R, ‖Q_t u‖² / t = (1 / 2) * (⟪R_ε u, u⟫ - ⟪R_R u, u⟫)`.
* `tendsto_resolventSq_zero_right` and `tendsto_resolventSq_atTop`:
  strong limits `R_ε u → u` (`ε → 0⁺`) and `R_R u → 0` (`R → ∞` on `(ker D)ᗮ`).
* `diracOp_universal_quadratic`: exact McIntosh quadratic estimate
  `∫⁻ t in Ioi 0, ofReal (‖Q_t u‖² / t) = ofReal ((1 / 2) * ‖u‖²)` for every `u ∈ (ker D)ᗮ`,
  valid for ANY closed densely defined nilpotent `T` (including rough `L^∞` metrics in Tier A!).
* `GradedHilbertComplex.gradingInvolution`: the `ℤ/2`-grading parity involution
  `γ = ⨁_k (-1)^k I_{W_k}` satisfying `γ² = I`, `γ* = γ`, `γ D u = -D (γ u)`, `[γ, Δ] = 0`,
  and `[γ, R_t] = 0`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap ENNReal
open Filter Topology Submodule MeasureTheory

namespace BotgeAnalysis2Lean.Core

section UniversalQuadratic

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Helper identity relating `diracResDeriv` and `resolventSqDom`. -/
theorem diracResDeriv_eq_smul_apply {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {t : ℝ} (ht : t ≠ 0) (u : E) :
    diracResDeriv T hT_dense hT_closed hT_nil t u =
      t • (resolventSqDom T hT_dense hT_closed hT_nil t ht u).apply := by
  simp only [diracResDeriv, dite_eq_left ht]
  rfl

/-- Helper identity relating `resolventSq` and `resolventSqDom`. -/
theorem resolventSq_eq_val {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {t : ℝ} (ht : t ≠ 0) (u : E) :
    resolventSq T hT_dense hT_closed hT_nil t u =
      (resolventSqDom T hT_dense hT_closed hT_nil t ht u).val := by
  simp only [resolventSq, dite_eq_left ht]
  rfl

/-- Exact real resolvent identity for `R_t = (I + t² D²)⁻¹`:
`⟪R_s u, u⟫ - ⟪R_t u, u⟫ = (t² - s²) * ⟪D R_s u, D R_t u⟫` for all `s, t ≠ 0`. -/
theorem resolventSq_inner_sub {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (u : E) :
    ⟪resolventSq T hT_dense hT_closed hT_nil s u, u⟫ -
      ⟪resolventSq T hT_dense hT_closed hT_nil t u, u⟫ =
      (t ^ 2 - s ^ 2) *
        ⟪(resolventSqDom T hT_dense hT_closed hT_nil s hs u).apply,
          (resolventSqDom T hT_dense hT_closed hT_nil t ht u).apply⟫ := by
  let xs := resolventSqDom T hT_dense hT_closed hT_nil s hs u
  let xt := resolventSqDom T hT_dense hT_closed hT_nil t ht u
  have h1 := resolventSqDom_inner hT_dense hT_closed hT_nil hs u xt
  have h2 := resolventSqDom_inner hT_dense hT_closed hT_nil ht u xs
  rw [resolventSq_eq_val hT_dense hT_closed hT_nil hs u,
    resolventSq_eq_val hT_dense hT_closed hT_nil ht u]
  have h1' : ⟪xs.val, xt.val⟫ + s ^ 2 * ⟪xs.apply, xt.apply⟫ = ⟪u, xt.val⟫ := h1
  have h2' : ⟪xt.val, xs.val⟫ + t ^ 2 * ⟪xt.apply, xs.apply⟫ = ⟪u, xs.val⟫ := h2
  have hc1 : ⟪xs.val, u⟫ = ⟪u, xs.val⟫ := real_inner_comm _ _
  have hc2 : ⟪xt.val, u⟫ = ⟪u, xt.val⟫ := real_inner_comm _ _
  rw [hc1, hc2, ← h1', ← h2', real_inner_comm xt.val xs.val, real_inner_comm xt.apply xs.apply]
  ring

/-- Difference estimate on `D R_t u`:
`t² * ‖D (R_s u - R_t u)‖ ≤ |t² - s²| * ‖D R_s u‖` for `s, t ≠ 0`. -/
theorem resolventSqDom_apply_diff_le {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (u : E) :
    t ^ 2 * ‖(resolventSqDom T hT_dense hT_closed hT_nil s hs u).apply -
        (resolventSqDom T hT_dense hT_closed hT_nil t ht u).apply‖ ≤
      |t ^ 2 - s ^ 2| * ‖(resolventSqDom T hT_dense hT_closed hT_nil s hs u).apply‖ := by
  let xs := resolventSqDom T hT_dense hT_closed hT_nil s hs u
  let xt := resolventSqDom T hT_dense hT_closed hT_nil t ht u
  let d := xs - xt
  have h1 := resolventSqDom_inner hT_dense hT_closed hT_nil hs u d
  have h2 := resolventSqDom_inner hT_dense hT_closed hT_nil ht u d
  have hsub : ‖d.val‖ ^ 2 + t ^ 2 * ‖d.apply‖ ^ 2 =
      (t ^ 2 - s ^ 2) * ⟪xs.apply, d.apply⟫ := by
    have h1' : ⟪xs.val, d.val⟫ + s ^ 2 * ⟪xs.apply, d.apply⟫ = ⟪u, d.val⟫ := h1
    have h2' : ⟪xt.val, d.val⟫ + t ^ 2 * ⟪xt.apply, d.apply⟫ = ⟪u, d.val⟫ := h2
    have hxt_app : ⟪xt.apply, d.apply⟫ = ⟪xs.apply, d.apply⟫ - ‖d.apply‖ ^ 2 := by
      have : ⟪xs.apply, d.apply⟫ - ⟪xt.apply, d.apply⟫ = ‖d.apply‖ ^ 2 := by
        have hsub_a : ⟪xs.apply - xt.apply, d.apply⟫ = ‖d.apply‖ ^ 2 := by
          rw [← GraphSpace.apply_sub, real_inner_self_eq_norm_sq]
        rwa [inner_sub_left] at hsub_a
      linarith
    have hd_val : ⟪xs.val, d.val⟫ - ⟪xt.val, d.val⟫ = ‖d.val‖ ^ 2 := by
      rw [← inner_sub_left, ← GraphSpace.val_sub, real_inner_self_eq_norm_sq]
    rw [hxt_app] at h2'
    linarith
  have hcs : (t ^ 2 - s ^ 2) * ⟪xs.apply, d.apply⟫ ≤
      |t ^ 2 - s ^ 2| * (‖xs.apply‖ * ‖d.apply‖) := by
    calc (t ^ 2 - s ^ 2) * ⟪xs.apply, d.apply⟫
        ≤ |(t ^ 2 - s ^ 2) * ⟪xs.apply, d.apply⟫| := le_abs_self _
      _ = |t ^ 2 - s ^ 2| * |⟪xs.apply, d.apply⟫| := abs_mul _ _
      _ ≤ |t ^ 2 - s ^ 2| * (‖xs.apply‖ * ‖d.apply‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have hle : t ^ 2 * ‖d.apply‖ ^ 2 ≤ |t ^ 2 - s ^ 2| * (‖xs.apply‖ * ‖d.apply‖) := by
    nlinarith [sq_nonneg ‖d.val‖]
  rw [← GraphSpace.apply_sub]
  by_cases hd0 : ‖d.apply‖ = 0
  · rw [hd0, mul_zero]; positivity
  · have hpos : 0 < ‖d.apply‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    nlinarith

/-- Continuity of `t ↦ D R_t u` at every `s > 0`. -/
theorem continuousAt_resolventSqDom_apply {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {s : ℝ} (hs : 0 < s) (u : E) :
    Tendsto (fun t : ℝ =>
      if ht : t ≠ 0 then (resolventSqDom T hT_dense hT_closed hT_nil t ht u).apply else 0)
      (𝓝 s) (𝓝 (resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let a := ‖(resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply‖
  have hbound : Tendsto (fun t : ℝ => |t ^ 2 - s ^ 2| * a / t ^ 2) (𝓝 s) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => |t ^ 2 - s ^ 2| * a / t ^ 2) s := by
      have h1 : ContinuousAt (fun t : ℝ => |t ^ 2 - s ^ 2| * a) s := by fun_prop
      have h2 : ContinuousAt (fun t : ℝ => t ^ 2) s := by fun_prop
      exact h1.div h2 (pow_ne_zero 2 hs.ne')
    have hv : |s ^ 2 - s ^ 2| * a / s ^ 2 = 0 := by simp
    rwa [← hv]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have htn : t ≠ 0 := ht.ne'
  rw [dite_eq_left htn, norm_sub_rev]
  have hd := resolventSqDom_apply_diff_le hT_dense hT_closed hT_nil hs.ne' htn u
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  exact (le_div_iff₀' ht2).mpr hd

/-- Exact derivative: `d/dt ⟪R_t u, u⟫ = -(2 / t) * ‖Q_t u‖²` for every `t > 0`. -/
theorem hasDerivAt_resolventSq_inner {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {s : ℝ} (hs : 0 < s) (u : E) :
    HasDerivAt (fun t : ℝ => ⟪resolventSq T hT_dense hT_closed hT_nil t u, u⟫)
      (-(2 / s) * ‖diracResDeriv T hT_dense hT_closed hT_nil s u‖ ^ 2) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  let f := fun t : ℝ => ⟪resolventSq T hT_dense hT_closed hT_nil t u, u⟫
  let g := fun t : ℝ => -(t + s) *
    ⟪(resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply,
      if ht : t ≠ 0 then (resolventSqDom T hT_dense hT_closed hT_nil t ht u).apply else 0⟫
  have hgt : Tendsto g (𝓝[≠] s) (𝓝 (-(2 / s) *
      ‖diracResDeriv T hT_dense hT_closed hT_nil s u‖ ^ 2)) := by
    have hcont := continuousAt_resolventSqDom_apply hT_dense hT_closed hT_nil hs u
    have hsum : Tendsto (fun t : ℝ => -(t + s)) (𝓝 s) (𝓝 (-(s + s))) := by
      exact ((continuous_id.add continuous_const).neg).continuousAt
    have hip : Tendsto (fun t : ℝ =>
        ⟪(resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply,
          if ht : t ≠ 0 then (resolventSqDom T hT_dense hT_closed hT_nil t ht u).apply else 0⟫)
        (𝓝 s)
        (𝓝 ⟪(resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply,
          (resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply⟫) :=
      tendsto_const_nhds.inner hcont
    have hm := (hsum.mul hip).mono_left (nhdsWithin_le_nhds (s := ({s}ᶜ : Set ℝ)))
    have hval : -(s + s) *
        ⟪(resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply,
          (resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply⟫ =
        -(2 / s) * ‖diracResDeriv T hT_dense hT_closed hT_nil s u‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, diracResDeriv_eq_smul_apply hT_dense hT_closed hT_nil hs.ne',
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hne : s ≠ 0 := hs.ne'
      field_simp
      ring
    rwa [hval] at hm
  refine hgt.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs), self_mem_nhdsWithin]
    with t (ht : 0 < t) (hne : t ≠ s)
  have htn : t ≠ 0 := ht.ne'
  rw [slope_def_field]
  change g t = (⟪resolventSq T hT_dense hT_closed hT_nil t u, u⟫ -
      ⟪resolventSq T hT_dense hT_closed hT_nil s u, u⟫) / (t - s)
  have hsub := resolventSq_inner_sub hT_dense hT_closed hT_nil hs.ne' htn u
  have hneg : ⟪resolventSq T hT_dense hT_closed hT_nil t u, u⟫ -
      ⟪resolventSq T hT_dense hT_closed hT_nil s u, u⟫ =
      -(t ^ 2 - s ^ 2) *
        ⟪(resolventSqDom T hT_dense hT_closed hT_nil s hs.ne' u).apply,
          (resolventSqDom T hT_dense hT_closed hT_nil t htn u).apply⟫ := by linarith
  rw [hneg]
  simp only [g, dite_eq_left htn]
  have hd : t - s ≠ 0 := sub_ne_zero.mpr hne
  have hfac : -(t ^ 2 - s ^ 2) = -(t + s) * (t - s) := by ring
  rw [hfac, mul_assoc, mul_comm (t - s), ← mul_assoc, mul_div_cancel_right₀ _ hd]

/-- Continuity of `t ↦ ‖diracResDeriv T t u‖² / t` on `(0, ∞)`. -/
theorem continuousOn_diracResDeriv_sq_div {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (u : E) :
    ContinuousOn (fun t : ℝ => ‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t)
      (Set.Ioi 0) := by
  intro s hs
  have hs_pos : 0 < s := hs
  have hcont := continuousAt_resolventSqDom_apply hT_dense hT_closed hT_nil hs_pos u
  have hfun : ContinuousAt (fun t : ℝ =>
      t * ‖if ht : t ≠ 0 then
        (resolventSqDom T hT_dense hT_closed hT_nil t ht u).apply else 0‖ ^ 2) s := by
    change Tendsto _ (𝓝 s) _
    have hnorm := hcont.norm.pow 2
    have hprod : Tendsto (fun t : ℝ =>
        t * ‖if ht : t ≠ 0 then
          (resolventSqDom T hT_dense hT_closed hT_nil t ht u).apply else 0‖ ^ 2)
        (𝓝 s)
        (𝓝 (s * ‖(resolventSqDom T hT_dense hT_closed hT_nil s hs_pos.ne' u).apply‖ ^ 2)) :=
      continuousAt_id.tendsto.mul hnorm
    simpa only [dite_eq_left hs_pos.ne'] using hprod
  refine (hfun.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hs_pos] with t (ht : 0 < t)
  rw [dite_eq_left ht.ne', diracResDeriv_eq_smul_apply hT_dense hT_closed hT_nil ht.ne',
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hne : t ≠ 0 := ht.ne'
  field_simp

/-- Finite-window FTC identity for the Hodge–Dirac quadratic estimate:
`∫ t in ε..R, ‖Q_t u‖² / t = (1 / 2) * (⟪R_ε u, u⟫ - ⟪R_R u, u⟫)` for `0 < ε ≤ R`. -/
theorem intervalIntegral_diracResDeriv_sq_div {T : E →ₗ.[ℝ] E}
    (hT_dense : Dense (T.domain : Set E)) (hT_closed : T.IsClosed)
    (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (u : E) :
    ∫ t in ε..R, ‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t =
      (1 / 2 : ℝ) * (⟪resolventSq T hT_dense hT_closed hT_nil ε u, u⟫ -
        ⟪resolventSq T hT_dense hT_closed hT_nil R u, u⟫) := by
  let F := fun t : ℝ => -(1 / 2 : ℝ) * ⟪resolventSq T hT_dense hT_closed hT_nil t u, u⟫
  have hderiv : ∀ t ∈ Set.uIcc ε R,
      HasDerivAt F (‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hε ((Set.uIcc_of_le hεR ▸ ht).1)
    have h := (hasDerivAt_resolventSq_inner hT_dense hT_closed hT_nil ht_pos u).const_mul
      (-(1 / 2 : ℝ))
    have heq : -(1 / 2 : ℝ) * (-(2 / t) * ‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2) =
        ‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t := by ring
    rwa [heq] at h
  have hint : IntervalIntegrable
      (fun t : ℝ => ‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t) volume ε R :=
    ((continuousOn_diracResDeriv_sq_div hT_dense hT_closed hT_nil u).mono fun t ht =>
      lt_of_lt_of_le hε ((Set.uIcc_of_le hεR ▸ ht).1)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  dsimp only [F]
  ring

/-- Strong resolvent limit at `0⁺`: `R_ε u → u` for every `u : E`. -/
theorem tendsto_resolventSq_zero_right {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (u : E) :
    Tendsto (fun ε : ℝ => resolventSq T hT_dense hT_closed hT_nil ε u) (𝓝[>] 0) (𝓝 u) := by
  have hdom : ∀ v ∈ (diracOp T).domain,
      Tendsto (fun ε : ℝ => resolventSq T hT_dense hT_closed hT_nil ε v) (𝓝[>] 0) (𝓝 v) := by
    intro v hv
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun ε : ℝ => (ε / 2) * ‖diracOp T ⟨v, hv⟩‖) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun ε : ℝ => (ε / 2) * ‖diracOp T ⟨v, hv⟩‖) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let x := resolventSqDom T hT_dense hT_closed hT_nil ε hε.ne' v
    rw [resolventSq_eq_val hT_dense hT_closed hT_nil hε.ne' v]
    have hvar1 := resolventSqDom_inner hT_dense hT_closed hT_nil hε.ne' v (x - ⟨v, hv⟩)
    have hvar2 : ⟪v, (x - ⟨v, hv⟩).val⟫ = ⟪v, (x - ⟨v, hv⟩).val⟫ := rfl
    have heq : ‖x.val - v‖ ^ 2 + ε ^ 2 * ⟪x.apply, x.apply - diracOp T ⟨v, hv⟩⟫ = 0 := by
      have ha : ⟪x.val, x.val - v⟫ - ⟪v, x.val - v⟫ = ‖x.val - v‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have hvar' : ⟪x.val, x.val - v⟫ + ε ^ 2 * ⟪x.apply, x.apply - diracOp T ⟨v, hv⟩⟫ =
          ⟪v, x.val - v⟫ := by
        have h := hvar1
        rw [GraphSpace.val_sub, GraphSpace.apply_sub] at h
        exact h
      linarith
    have hbd : ‖x.val - v‖ ^ 2 ≤ (ε ^ 2 / 4) * ‖diracOp T ⟨v, hv⟩‖ ^ 2 := by
      have h1 : ⟪x.apply, x.apply - diracOp T ⟨v, hv⟩⟫ =
          ‖x.apply - (1 / 2 : ℝ) • diracOp T ⟨v, hv⟩‖ ^ 2 -
            (1 / 4 : ℝ) * ‖diracOp T ⟨v, hv⟩‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        ring
      rw [h1] at heq
      nlinarith [sq_nonneg ε, sq_nonneg ‖x.apply - (1 / 2 : ℝ) • diracOp T ⟨v, hv⟩‖]
    have hrhs : (ε ^ 2 / 4) * ‖diracOp T ⟨v, hv⟩‖ ^ 2 = ((ε / 2) * ‖diracOp T ⟨v, hv⟩‖) ^ 2 := by
      ring
    rw [hrhs] at hbd
    exact le_of_sq_le_sq hbd (by positivity)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hdense := diracOp_dense hT_dense hT_closed hT_nil
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (hdense u) (δ / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  have hv_ev := Metric.tendsto_nhds.mp (hdom v hv) (δ / 3) (by positivity)
  filter_upwards [hv_ev] with ε hε
  rw [dist_eq_norm] at hε ⊢
  have hR1 : ‖resolventSq T hT_dense hT_closed hT_nil ε (u - v)‖ ≤ ‖u - v‖ :=
    ((resolventSq T hT_dense hT_closed hT_nil ε).le_opNorm (u - v)).trans
      (by
        simpa [one_mul] using mul_le_mul_of_nonneg_right
          (resolventSq_norm_le_one hT_dense hT_closed hT_nil ε) (norm_nonneg (u - v)))
  calc ‖resolventSq T hT_dense hT_closed hT_nil ε u - u‖
      = ‖resolventSq T hT_dense hT_closed hT_nil ε (u - v) +
          (resolventSq T hT_dense hT_closed hT_nil ε v - v) + (v - u)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖resolventSq T hT_dense hT_closed hT_nil ε (u - v)‖ +
          ‖resolventSq T hT_dense hT_closed hT_nil ε v - v‖ + ‖v - u‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < δ / 3 + δ / 3 + δ / 3 := by
        rw [norm_sub_rev v u]
        linarith
    _ = δ := by ring

/-- Strong resolvent limit at `∞`: `R_R u → 0` for every `u ∈ (kerSub (diracOp T))ᗮ`. -/
theorem tendsto_resolventSq_atTop {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {u : E} (hu : u ∈ (kerSub (diracOp T))ᗮ) :
    Tendsto (fun R : ℝ => resolventSq T hT_dense hT_closed hT_nil R u) atTop (𝓝 0) := by
  have hran : ∀ y ∈ rangeSub (diracOp T),
      Tendsto (fun R : ℝ => resolventSq T hT_dense hT_closed hT_nil R y) atTop (𝓝 0) := by
    rintro y ⟨w, rfl⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun R : ℝ => ‖w.1‖ / (2 * R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
    let x := resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' (diracOp T w)
    rw [resolventSq_eq_val hT_dense hT_closed hT_nil hR.ne' _]
    have hself : ‖x.val‖ ^ 2 ≤ ‖w.1‖ * ‖x.apply‖ := by
      have hvar := resolventSqDom_inner hT_dense hT_closed hT_nil hR.ne' (diracOp T w) x
      have hfa := diracOp_isFormalAdjoint_self hT_dense w x.toDom
      change ⟪diracOp T w, x.val⟫ = ⟪w.1, x.apply⟫ at hfa
      rw [hfa, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hvar
      have hcs := real_inner_le_norm w.1 x.apply
      nlinarith [sq_nonneg R, sq_nonneg ‖x.apply‖]
    have hderiv := resolventSq_deriv_bound hT_dense hT_closed hT_nil hR.ne' (diracOp T w)
    have hpos_app : ‖x.apply‖ ≤ ‖diracOp T w‖ / (2 * R) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hderiv
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * R)).mpr (by linarith)
    have hval_bd : ‖x.val‖ ≤ ‖w.1‖ / (2 * R) := by
      have hnorm : ‖x.val‖ ^ 2 = ⟪x.val, x.val⟫ := (real_inner_self_eq_norm_sq x.val).symm
      have hsym := (resolventSq_isSymmetric hT_dense hT_closed hT_nil R) x.val (diracOp T w)
      have hr2 := resolventSq_eq_val hT_dense hT_closed hT_nil hR.ne' (diracOp T w)
      have hr1 := resolventSq_eq_val hT_dense hT_closed hT_nil hR.ne' x.val
      have hfa := diracOp_isFormalAdjoint_self hT_dense
        (resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).toDom w
      have hxs : ⟪x.val, x.val⟫ =
          ⟪(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).val, diracOp T w⟫ := by
        calc ⟪x.val, x.val⟫
            = ⟪x.val, resolventSq T hT_dense hT_closed hT_nil R (diracOp T w)⟫ := by
                rw [hr2]
          _ = ⟪resolventSq T hT_dense hT_closed hT_nil R x.val, diracOp T w⟫ := hsym.symm
          _ = ⟪(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).val, diracOp T w⟫ := by
                rw [hr1]
      have hcomm : ⟪(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).val, diracOp T w⟫ =
          ⟪(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).apply, w.1⟫ := by
        calc ⟪(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).val, diracOp T w⟫
            = ⟪diracOp T w, (resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).val⟫ :=
                real_inner_comm _ _
          _ = ⟪w.1, (resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).apply⟫ := by
                have hfw := diracOp_isFormalAdjoint_self hT_dense w
                  (resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).toDom
                exact hfw
          _ = ⟪(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).apply, w.1⟫ :=
                real_inner_comm _ _
      have hcs := real_inner_le_norm
        (resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).apply w.1
      have hd2 := resolventSq_deriv_bound hT_dense hT_closed hT_nil hR.ne' x.val
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hd2
      have hstep : 2 * R * ‖x.val‖ ^ 2 ≤ ‖x.val‖ * ‖w.1‖ := by
        rw [hnorm, hxs, hcomm]
        calc 2 * R * ⟪(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).apply, w.1⟫
            ≤ 2 * R * (‖(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).apply‖ *
                ‖w.1‖) := by nlinarith
          _ = 2 * (R * ‖(resolventSqDom T hT_dense hT_closed hT_nil R hR.ne' x.val).apply‖) *
                ‖w.1‖ := by ring
          _ ≤ ‖x.val‖ * ‖w.1‖ := by nlinarith [norm_nonneg w.1]
      by_cases hx0 : ‖x.val‖ = 0
      · rw [hx0]; positivity
      · have hpos : 0 < ‖x.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * R)).mpr (by nlinarith)
    exact hval_bd
  have hcl : u ∈ (rangeSub (diracOp T)).topologicalClosure := by
    have hker : (rangeSub (diracOp T))ᗮ = kerSub (diracOp T) := by
      have h := rangeSub_orthogonal_eq_kerSub_adjoint
        (diracOp_dense hT_dense hT_closed hT_nil)
      rwa [LinearPMap.isSelfAdjoint_def.mp (diracOp_isSelfAdjoint hT_dense hT_closed hT_nil)] at h
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hker]
    exact hu
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl (δ / 2) (half_pos hδ)
  rw [dist_eq_norm] at hdist
  filter_upwards [Metric.tendsto_nhds.mp (hran y hy) (δ / 2) (half_pos hδ)] with R hR
  rw [dist_zero_right] at hR ⊢
  have hR1 : ‖resolventSq T hT_dense hT_closed hT_nil R (u - y)‖ ≤ ‖u - y‖ :=
    ((resolventSq T hT_dense hT_closed hT_nil R).le_opNorm (u - y)).trans
      (by
        simpa [one_mul] using mul_le_mul_of_nonneg_right
          (resolventSq_norm_le_one hT_dense hT_closed hT_nil R) (norm_nonneg (u - y)))
  calc ‖resolventSq T hT_dense hT_closed hT_nil R u‖
      = ‖resolventSq T hT_dense hT_closed hT_nil R (u - y) +
          resolventSq T hT_dense hT_closed hT_nil R y‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖resolventSq T hT_dense hT_closed hT_nil R (u - y)‖ +
          ‖resolventSq T hT_dense hT_closed hT_nil R y‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := add_halves δ

/-- **Universal Hodge–Dirac quadratic estimate (no compactness required!)**:
for ANY closed densely defined nilpotent `T : E →ₗ.[ℝ] E` and every `u ∈ (kerSub (diracOp T))ᗮ`,
`∫⁻ t in Ioi 0, ofReal (‖t D (I + t² D²)⁻¹ u‖² / t) = ofReal ((1 / 2) * ‖u‖²)`. -/
theorem diracOp_universal_quadratic {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {u : E} (hu : u ∈ (kerSub (diracOp T))ᗮ) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by
  let g : ℝ → ℝ := fun t => ‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t
  let a : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  let b : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
  have ha_pos : ∀ n, 0 < a n := fun n => by dsimp only [a]; positivity
  have hab : ∀ n, a n ≤ b n := fun n => by
    dsimp only [a, b]
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    exact (inv_le_one_of_one_le₀ h1).trans h1
  let s : ℕ → Set ℝ := fun n => Set.Ioc (a n) (b n)
  have hs_mono : Monotone s := fun m n hmn t ht => by
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨lt_of_le_of_lt (inv_anti₀ (by positivity) hm_le) ht.1, ht.2.trans hm_le⟩
  have hs_union : ⋃ n : ℕ, s n = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_iUnion, s, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h1, _⟩; exact lt_trans (ha_pos n) h1
    · intro ht
      obtain ⟨m, hm⟩ := exists_nat_gt t⁻¹
      obtain ⟨k, hk⟩ := exists_nat_gt t
      refine ⟨max m k, ?_, ?_⟩
      · have h1 : t⁻¹ < ((max m k + 1 : ℕ) : ℝ) :=
          lt_of_lt_of_le hm (by
            have : m ≤ (max m k).succ := Nat.le_succ_of_le (le_max_left m k)
            exact_mod_cast this)
        exact (inv_lt_comm₀ (by positivity) ht).mpr h1
      · exact (lt_of_lt_of_le hk (by
          have hle : k ≤ max m k + 1 := Nat.le_succ_of_le (le_max_right m k)
          exact Nat.cast_le.mpr hle)).le
  have hmeas_g : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have hfn_meas : AEMeasurable (fun t : ℝ => ENNReal.ofReal (g t))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_diracResDeriv_sq_div hT_dense hT_closed hT_nil u)).aemeasurable hmeas_g
  have hmono_int : Tendsto (fun n : ℕ => ∫⁻ t in s n, ENNReal.ofReal (g t))
      atTop (𝓝 (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t))) := by
    rw [← hs_union]
    have heq : ∀ n, ∫⁻ t in s n, ENNReal.ofReal (g t) =
        ∫⁻ t in Set.Ioi (0 : ℝ), (s n).indicator (fun t => ENNReal.ofReal (g t)) t := fun n => by
      have hsub_s : s n ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_trans (ha_pos n) ht.1
      rw [lintegral_indicator (measurableSet_Ioc : MeasurableSet (s n)),
        Measure.restrict_restrict (measurableSet_Ioc : MeasurableSet (s n)),
        Set.inter_eq_left.mpr hsub_s]
    have hsup : ∫⁻ t in ⋃ n, s n, ENNReal.ofReal (g t) =
        ⨆ n, ∫⁻ t in s n, ENNReal.ofReal (g t) := by
      let ind : ℕ → ℝ → ℝ≥0∞ := fun n => (s n).indicator (fun t => ENNReal.ofReal (g t))
      have hmono_ind : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Monotone (fun n => ind n t) :=
        Eventually.of_forall fun t m n hmn => by
          by_cases ht : t ∈ s m
          · dsimp only [ind]
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hs_mono hmn ht)]
          · dsimp only [ind]
            rw [Set.indicator_of_notMem ht]; exact bot_le
      have hmeas_ind : ∀ n, AEMeasurable (ind n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n =>
        hfn_meas.indicator (measurableSet_Ioc : MeasurableSet (s n))
      have h := MeasureTheory.lintegral_iSup' (f := ind)
        (μ := volume.restrict (Set.Ioi (0 : ℝ))) hmeas_ind hmono_ind
      rw [hs_union]
      simp_rw [heq]
      change ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t) = ⨆ n, ∫⁻ t in Set.Ioi (0 : ℝ), ind n t
      rw [← h]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hmeas_g] with t ht
      rw [← hs_union] at ht
      rcases Set.mem_iUnion.mp ht with ⟨n₀, hn₀⟩
      refine le_antisymm ?_ (iSup_le fun n => by
        dsimp only [ind]
        by_cases h : t ∈ s n
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact bot_le)
      exact le_iSup_of_le n₀ (by dsimp only [ind]; rw [Set.indicator_of_mem hn₀])
    rw [hsup]
    exact tendsto_atTop_iSup fun m n hmn =>
      lintegral_mono_set (hs_mono hmn)
  have hterm : ∀ n : ℕ, ∫⁻ t in s n, ENNReal.ofReal (g t) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (⟪resolventSq T hT_dense hT_closed hT_nil (a n) u, u⟫ -
        ⟪resolventSq T hT_dense hT_closed hT_nil (b n) u, u⟫)) := fun n => by
    have hcont : ContinuousOn g (Set.Icc (a n) (b n)) :=
      (continuousOn_diracResDeriv_sq_div hT_dense hT_closed hT_nil u).mono fun t ht =>
        lt_of_lt_of_le (ha_pos n) ht.1
    have hint : IntegrableOn g (s n) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (s n)] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (sq_nonneg _) (lt_trans (ha_pos n) ht.1).le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le (hab n),
      intervalIntegral_diracResDeriv_sq_div hT_dense hT_closed hT_nil (ha_pos n) (hab n) u]
  have ha_tend : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      (Eventually.of_forall ha_pos)
  have hb_tend : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlim_val : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((1 / 2 : ℝ) * (⟪resolventSq T hT_dense hT_closed hT_nil (a n) u, u⟫ -
        ⟪resolventSq T hT_dense hT_closed hT_nil (b n) u, u⟫)))
      atTop (𝓝 (ENNReal.ofReal ((1 / 2 : ℝ) * ‖u‖ ^ 2))) := by
    have h1 : Tendsto (fun n : ℕ => ⟪resolventSq T hT_dense hT_closed hT_nil (a n) u, u⟫)
        atTop (𝓝 ⟪u, u⟫) :=
      ((tendsto_resolventSq_zero_right hT_dense hT_closed hT_nil u).comp ha_tend).inner
        tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => ⟪resolventSq T hT_dense hT_closed hT_nil (b n) u, u⟫)
        atTop (𝓝 ⟪(0 : E), u⟫) :=
      ((tendsto_resolventSq_atTop hT_dense hT_closed hT_nil hu).comp hb_tend).inner
        tendsto_const_nhds
    have h3 := (h1.sub h2).const_mul (1 / 2 : ℝ)
    rw [real_inner_self_eq_norm_sq, inner_zero_left, sub_zero] at h3
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h3
  exact tendsto_nhds_unique (hmono_int.congr hterm) hlim_val

end UniversalQuadratic

/-! ### `ℤ/2`-grading supersymmetry involution on `GradedHilbertComplex` -/

namespace GradedHilbertComplex

variable {n : ℕ} (C : GradedHilbertComplex n)

/-- Parity sign `(-1)^k` as a real scalar. -/
def paritySign (k : Fin (n + 1)) : ℝ := (-1 : ℝ) ^ (k : ℕ)

@[simp] theorem paritySign_sq (k : Fin (n + 1)) : paritySign k * paritySign k = 1 := by
  dsimp only [paritySign]
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

@[simp] theorem paritySign_succ (k : Fin n) :
    paritySign k.succ = -paritySign k.castSucc := by
  dsimp only [paritySign]
  simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

/-- `ℤ/2`-grading parity involution `γ = ⨁_k (-1)^k I_{W_k}` on `C.TotalSpace`. -/
def gradingInvolution : C.TotalSpace →L[ℝ] C.TotalSpace :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 fun k => paritySign k • u.ofLp k
      map_add' := fun u v => WithLp.ofLp_injective 2 (funext fun k => smul_add _ _ _)
      map_smul' := fun r u => WithLp.ofLp_injective 2 (funext fun k => smul_comm _ _ _) }
    1 fun u => by
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 fun k => paritySign k • u.ofLp k : C.TotalSpace)‖ ^ 2 =
          ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (β := C.W), PiLp.norm_sq_eq_of_L2 (β := C.W)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs, paritySign, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact le_of_sq_le_sq hsq.le (norm_nonneg u)

@[simp] theorem gradingInvolution_apply_coord (u : C.TotalSpace) (k : Fin (n + 1)) :
    (C.gradingInvolution u).ofLp k = paritySign k • u.ofLp k := rfl

theorem gradingInvolution_comp_self :
    C.gradingInvolution.comp C.gradingInvolution = ContinuousLinearMap.id ℝ C.TotalSpace := by
  ext u : 1
  apply WithLp.ofLp_injective 2; funext k
  change paritySign k • (paritySign k • u.ofLp k) = u.ofLp k
  rw [smul_smul, paritySign_sq, one_smul]

theorem gradingInvolution_invol (u : C.TotalSpace) :
    C.gradingInvolution (C.gradingInvolution u) = u :=
  congrArg (fun T : C.TotalSpace →L[ℝ] C.TotalSpace => T u) C.gradingInvolution_comp_self

theorem gradingInvolution_isSymmetric : C.gradingInvolution.IsSymmetric := fun u v => by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪paritySign k • u.ofLp k, v.ofLp k⟫ = ⟪u.ofLp k, paritySign k • v.ofLp k⟫
  rw [inner_smul_left, inner_smul_right, conj_trivial]

theorem gradingInvolution_norm (u : C.TotalSpace) : ‖C.gradingInvolution u‖ = ‖u‖ := by
  have hsq : ‖C.gradingInvolution u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := C.W), PiLp.norm_sq_eq_of_L2 (β := C.W)]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ‖paritySign k • u.ofLp k‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, paritySign, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

theorem gradingInvolution_mem_extDeriv {u : C.TotalSpace} (hu : u ∈ C.extDeriv.domain) :
    C.gradingInvolution u ∈ C.extDeriv.domain := fun k =>
  (C.d k).domain.smul_mem (paritySign k.castSucc) (hu k)

theorem gradingInvolution_extDeriv_anticomm (u : C.extDeriv.domain) :
    C.gradingInvolution (C.extDeriv u) =
      -C.extDeriv ⟨C.gradingInvolution u.1, C.gradingInvolution_mem_extDeriv u.2⟩ := by
  apply WithLp.ofLp_injective 2; funext j
  refine Fin.cases ?_ ?_ j
  · change paritySign 0 • (Fin.cases (motive := C.W) 0
        (fun i : Fin n => C.d i ⟨u.1.ofLp i.castSucc, u.2 i⟩) 0) =
      -(Fin.cases (motive := C.W) 0
        (fun i : Fin n =>
          C.d i ⟨paritySign i.castSucc • u.1.ofLp i.castSucc,
            (C.d i).domain.smul_mem _ (u.2 i)⟩) 0)
    simp
  · intro k
    change paritySign k.succ • (Fin.cases (motive := C.W) 0
        (fun i : Fin n => C.d i ⟨u.1.ofLp i.castSucc, u.2 i⟩) k.succ) =
      -(Fin.cases (motive := C.W) 0
        (fun i : Fin n =>
          C.d i ⟨paritySign i.castSucc • u.1.ofLp i.castSucc,
            (C.d i).domain.smul_mem _ (u.2 i)⟩) k.succ)
    simp only [Fin.cases_succ, paritySign_succ]
    have hsm : C.d k ⟨paritySign k.castSucc • u.1.ofLp k.castSucc,
        (C.d k).domain.smul_mem _ (u.2 k)⟩ =
        paritySign k.castSucc • C.d k ⟨u.1.ofLp k.castSucc, u.2 k⟩ :=
      (C.d k).toFun.map_smul (paritySign k.castSucc) ⟨u.1.ofLp k.castSucc, u.2 k⟩
    rw [hsm, neg_smul]

theorem gradingInvolution_mem_extDeriv_adjoint (hD : Dense (C.extDeriv.domain : Set C.TotalSpace))
    {u : C.TotalSpace} (hu : u ∈ C.extDeriv†.domain) :
    C.gradingInvolution u ∈ C.extDeriv†.domain := by
  refine LinearPMap.mem_adjoint_domain_of_exists (C.gradingInvolution u)
    ⟨-C.gradingInvolution (C.extDeriv† ⟨u, hu⟩), fun x => ?_⟩
  rw [inner_neg_left]
  have h1 := C.gradingInvolution_isSymmetric (C.extDeriv† ⟨u, hu⟩) x.1
  have h2 := LinearPMap.adjoint_isFormalAdjoint hD ⟨u, hu⟩
    ⟨C.gradingInvolution x.1, C.gradingInvolution_mem_extDeriv x.2⟩
  have h3 := C.gradingInvolution_isSymmetric u (C.extDeriv x)
  have hanti := C.gradingInvolution_extDeriv_anticomm x
  have hsym_g : ∀ a b : C.TotalSpace, ⟪C.gradingInvolution a, b⟫ = ⟪a, C.gradingInvolution b⟫ :=
    C.gradingInvolution_isSymmetric
  calc -⟪C.gradingInvolution (C.extDeriv† ⟨u, hu⟩), x.1⟫
      = -⟪C.extDeriv† ⟨u, hu⟩, C.gradingInvolution x.1⟫ := by rw [hsym_g]
    _ = -⟪u, C.extDeriv ⟨C.gradingInvolution x.1, C.gradingInvolution_mem_extDeriv x.2⟩⟫ := by
        rw [h2]
    _ = ⟪u, -C.extDeriv ⟨C.gradingInvolution x.1, C.gradingInvolution_mem_extDeriv x.2⟩⟫ := by
        rw [inner_neg_right]
    _ = ⟪u, C.gradingInvolution (C.extDeriv x)⟫ := by rw [← hanti]
    _ = ⟪C.gradingInvolution u, C.extDeriv x⟫ := h3.symm

theorem gradingInvolution_extDeriv_adjoint_anticomm
    (hD : Dense (C.extDeriv.domain : Set C.TotalSpace)) (u : C.extDeriv†.domain) :
    C.gradingInvolution (C.extDeriv† u) =
      -C.extDeriv† ⟨C.gradingInvolution u.1, C.gradingInvolution_mem_extDeriv_adjoint hD u.2⟩ := by
  have heq : C.extDeriv†
      ⟨C.gradingInvolution u.1, C.gradingInvolution_mem_extDeriv_adjoint hD u.2⟩ =
      -C.gradingInvolution (C.extDeriv† u) := by
    refine LinearPMap.adjoint_apply_eq hD _ fun x => ?_
    rw [inner_neg_left]
    have h1 := C.gradingInvolution_isSymmetric (C.extDeriv† u) x.1
    have h2 := LinearPMap.adjoint_isFormalAdjoint hD u
      ⟨C.gradingInvolution x.1, C.gradingInvolution_mem_extDeriv x.2⟩
    have h3 := C.gradingInvolution_isSymmetric u.1 (C.extDeriv x)
    have hanti := C.gradingInvolution_extDeriv_anticomm x
    have hsym_g : ∀ a b : C.TotalSpace, ⟪C.gradingInvolution a, b⟫ = ⟪a, C.gradingInvolution b⟫ :=
      C.gradingInvolution_isSymmetric
    calc -⟪C.gradingInvolution (C.extDeriv† u), x.1⟫
        = -⟪C.extDeriv† u, C.gradingInvolution x.1⟫ := by rw [hsym_g]
      _ = -⟪u.1, C.extDeriv ⟨C.gradingInvolution x.1, C.gradingInvolution_mem_extDeriv x.2⟩⟫ := by
          rw [h2]
      _ = ⟪u.1, -C.extDeriv ⟨C.gradingInvolution x.1, C.gradingInvolution_mem_extDeriv x.2⟩⟫ := by
          rw [inner_neg_right]
      _ = ⟪u.1, C.gradingInvolution (C.extDeriv x)⟫ := by rw [← hanti]
      _ = ⟪C.gradingInvolution u.1, C.extDeriv x⟫ := h3.symm
  rw [heq, neg_neg]

theorem gradingInvolution_mem_dirac (hD : Dense (C.extDeriv.domain : Set C.TotalSpace))
    {u : C.TotalSpace} (hu : u ∈ (diracOp C.extDeriv).domain) :
    C.gradingInvolution u ∈ (diracOp C.extDeriv).domain :=
  ⟨C.gradingInvolution_mem_extDeriv hu.1, C.gradingInvolution_mem_extDeriv_adjoint hD hu.2⟩

/-- **Supersymmetry anticommutation**: `γ D + D γ = 0` on `dom(D)`. -/
theorem gradingInvolution_dirac_anticomm (hD : Dense (C.extDeriv.domain : Set C.TotalSpace))
    (u : (diracOp C.extDeriv).domain) :
    C.gradingInvolution (diracOp C.extDeriv u) =
      -diracOp C.extDeriv ⟨C.gradingInvolution u.1, C.gradingInvolution_mem_dirac hD u.2⟩ := by
  simp only [diracOp_apply, map_add,
    C.gradingInvolution_extDeriv_anticomm ⟨u.1, u.2.1⟩,
    C.gradingInvolution_extDeriv_adjoint_anticomm hD ⟨u.1, u.2.2⟩]
  abel

theorem gradingInvolution_mem_laplacian (hD : Dense (C.extDeriv.domain : Set C.TotalSpace))
    {u : C.TotalSpace} (hu : u ∈ (laplacianOp C.extDeriv).domain) :
    C.gradingInvolution u ∈ (laplacianOp C.extDeriv).domain := by
  rcases mem_laplacianOp_dom_iff.mp hu with ⟨hu1, hu2⟩
  refine mem_laplacianOp_dom_iff.mpr ⟨C.gradingInvolution_mem_dirac hD hu1, ?_⟩
  have hanti := C.gradingInvolution_dirac_anticomm hD ⟨u, hu1⟩
  have heq : diracOp C.extDeriv ⟨C.gradingInvolution u, C.gradingInvolution_mem_dirac hD hu1⟩ =
      -C.gradingInvolution (diracOp C.extDeriv ⟨u, hu1⟩) := by
    rw [hanti, neg_neg]
  rw [heq]
  exact (diracOp C.extDeriv).domain.neg_mem (C.gradingInvolution_mem_dirac hD hu2)

/-- `γ` commutes with the Hodge Laplacian `Δ = D²`. -/
theorem gradingInvolution_laplacian_comm (hD : Dense (C.extDeriv.domain : Set C.TotalSpace))
    (u : (laplacianOp C.extDeriv).domain) :
    C.gradingInvolution (laplacianOp C.extDeriv u) =
      laplacianOp C.extDeriv
        ⟨C.gradingInvolution u.1, C.gradingInvolution_mem_laplacian hD u.2⟩ := by
  rcases mem_laplacianOp_dom_iff.mp u.2 with ⟨hu1, hu2⟩
  have hanti1 := C.gradingInvolution_dirac_anticomm hD ⟨u.1, hu1⟩
  have hanti2 := C.gradingInvolution_dirac_anticomm hD ⟨diracOp C.extDeriv ⟨u.1, hu1⟩, hu2⟩
  have hmem1 := C.gradingInvolution_mem_dirac hD hu1
  have heq1 : diracOp C.extDeriv ⟨C.gradingInvolution u.1, hmem1⟩ =
      -C.gradingInvolution (diracOp C.extDeriv ⟨u.1, hu1⟩) := by
    rw [hanti1, neg_neg]
  change C.gradingInvolution (diracOp C.extDeriv ⟨diracOp C.extDeriv ⟨u.1, hu1⟩, hu2⟩) =
    diracOp C.extDeriv ⟨diracOp C.extDeriv ⟨C.gradingInvolution u.1, hmem1⟩, _⟩
  have hneg_app : diracOp C.extDeriv
      ⟨diracOp C.extDeriv ⟨C.gradingInvolution u.1, hmem1⟩,
        (C.gradingInvolution_mem_laplacian hD u.2).2⟩ =
      -diracOp C.extDeriv
        ⟨C.gradingInvolution (diracOp C.extDeriv ⟨u.1, hu1⟩),
          C.gradingInvolution_mem_dirac hD hu2⟩ := by
    rw [show (⟨diracOp C.extDeriv ⟨C.gradingInvolution u.1, hmem1⟩,
          (C.gradingInvolution_mem_laplacian hD u.2).2⟩ : (diracOp C.extDeriv).domain) =
        -⟨C.gradingInvolution (diracOp C.extDeriv ⟨u.1, hu1⟩),
          C.gradingInvolution_mem_dirac hD hu2⟩ from Subtype.ext heq1]
    exact (diracOp C.extDeriv).toFun.map_neg _
  rw [hneg_app, hanti2]

/-- `γ` commutes with the Hodge–Dirac resolvent `R_t = (I + t² D²)⁻¹` for every `t : ℝ`. -/
theorem gradingInvolution_resolventSq_comm (hD : Dense (C.extDeriv.domain : Set C.TotalSpace))
    (t : ℝ) (f : C.TotalSpace) :
    C.gradingInvolution (resolventSq C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent t f) =
      resolventSq C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent t
        (C.gradingInvolution f) := by
  by_cases ht : t ≠ 0
  · let x := resolventSqDom C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent t ht f
    let y := resolventSqDom C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent t ht
      (C.gradingInvolution f)
    let gx : GraphSpace (diracOp C.extDeriv) :=
      ⟨C.gradingInvolution x.val, C.gradingInvolution_mem_dirac hD x.mem⟩
    have hvar_gx : ∀ v : GraphSpace (diracOp C.extDeriv),
        ⟪gx.val, v.val⟫ + t ^ 2 * ⟪gx.apply, v.apply⟫ = ⟪C.gradingInvolution f, v.val⟫ := by
      intro v
      let gv : GraphSpace (diracOp C.extDeriv) :=
        ⟨C.gradingInvolution v.val, C.gradingInvolution_mem_dirac hD v.mem⟩
      have h1 := resolventSqDom_inner hD C.extDeriv_closed C.extDeriv_nilpotent ht f gv
      have hi1 : ⟪gx.val, v.val⟫ = ⟪x.val, gv.val⟫ :=
        C.gradingInvolution_isSymmetric x.val v.val
      have hi2 : ⟪gx.apply, v.apply⟫ = ⟪x.apply, gv.apply⟫ := by
        have hax : gx.apply = -C.gradingInvolution x.apply := by
          have ha := C.gradingInvolution_dirac_anticomm hD x.toDom
          exact neg_eq_iff_eq_neg.mp ha.symm
        have hav : gv.apply = -C.gradingInvolution v.apply := by
          have ha := C.gradingInvolution_dirac_anticomm hD v.toDom
          exact neg_eq_iff_eq_neg.mp ha.symm
        have hsym_a : ⟪C.gradingInvolution x.apply, v.apply⟫ =
            ⟪x.apply, C.gradingInvolution v.apply⟫ := C.gradingInvolution_isSymmetric _ _
        rw [hax, hav, inner_neg_left, inner_neg_right, hsym_a]
      have hi3 : ⟪C.gradingInvolution f, v.val⟫ = ⟪f, gv.val⟫ :=
        C.gradingInvolution_isSymmetric f v.val
      rw [hi1, hi2, hi3]
      exact h1
    have hdiff : gx = y := by
      have h1 := hvar_gx (gx - y)
      have h2 := resolventSqDom_inner hD C.extDeriv_closed C.extDeriv_nilpotent ht
        (C.gradingInvolution f) (gx - y)
      have h1' : ⟪gx.val, (gx - y).val⟫ + t ^ 2 * ⟪gx.apply, (gx - y).apply⟫ =
          ⟪C.gradingInvolution f, (gx - y).val⟫ := h1
      have h2' : ⟪y.val, (gx - y).val⟫ + t ^ 2 * ⟪y.apply, (gx - y).apply⟫ =
          ⟪C.gradingInvolution f, (gx - y).val⟫ := h2
      have hsub_app : ⟪gx.apply, (gx - y).apply⟫ - ⟪y.apply, (gx - y).apply⟫ =
          ‖(gx - y).apply‖ ^ 2 := by
        rw [← inner_sub_left, ← GraphSpace.apply_sub, real_inner_self_eq_norm_sq]
      have hsub_val : ⟪gx.val, (gx - y).val⟫ - ⟪y.val, (gx - y).val⟫ =
          ‖(gx - y).val‖ ^ 2 := by
        rw [← inner_sub_left, ← GraphSpace.val_sub, real_inner_self_eq_norm_sq]
      have hz : ‖(gx - y).val‖ ^ 2 + t ^ 2 * ‖(gx - y).apply‖ ^ 2 = 0 := by
        rw [← hsub_val, ← hsub_app]
        linarith
      have hval0 : (gx - y).val = 0 := norm_eq_zero.mp (by
        have hsq : ‖(gx - y).val‖ ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg t, sq_nonneg ‖(gx - y).apply‖]
        exact le_antisymm (by nlinarith [norm_nonneg (gx - y).val]) (norm_nonneg _))
      exact GraphSpace.ext (sub_eq_zero.mp hval0)
    rw [resolventSq_eq_val hD C.extDeriv_closed C.extDeriv_nilpotent ht f,
      resolventSq_eq_val hD C.extDeriv_closed C.extDeriv_nilpotent ht (C.gradingInvolution f)]
    exact congrArg GraphSpace.val hdiff
  · push Not at ht
    simp only [resolventSq, dite_eq_right (not_not.mpr ht), ContinuousLinearMap.id_apply]

end GradedHilbertComplex

/-- **Universal Hodge–Dirac quadratic estimate & `ℤ/2`-grading supersymmetry capstone**
(companion to Theorem 0.3a, requiring zero compactness):
bundles the strong resolvent limits `R_ε → I` and `R_R → 0` on `(ker D)ᗮ`, the exact
McIntosh quadratic estimate `∫₀^∞ ‖Q_t u‖² dt/t = (1/2) ‖u‖²`, and the `ℤ/2`-grading
involution identities `γ² = I`, `γ* = γ`, `γ D + D γ = 0`, `[γ, Δ] = 0`, `[γ, R_t] = 0`. -/
theorem thm_hodge_dirac_universal_quadratic {n : ℕ} (C : GradedHilbertComplex n)
    (hD : Dense (C.extDeriv.domain : Set C.TotalSpace)) :
    (∀ u ∈ (kerSub (diracOp C.extDeriv))ᗮ,
      Tendsto (fun ε : ℝ =>
        resolventSq C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent ε u) (𝓝[>] 0) (𝓝 u) ∧
      Tendsto (fun R : ℝ =>
        resolventSq C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent R u) atTop (𝓝 0) ∧
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal
          (‖diracResDeriv C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent t u‖ ^ 2 / t) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖u‖ ^ 2)) ∧
    ((∀ u, C.gradingInvolution (C.gradingInvolution u) = u) ∧
      C.gradingInvolution.IsSymmetric ∧
      (∀ u : (diracOp C.extDeriv).domain,
        C.gradingInvolution (diracOp C.extDeriv u) =
          -diracOp C.extDeriv ⟨C.gradingInvolution u.1, C.gradingInvolution_mem_dirac hD u.2⟩) ∧
      (∀ u : (laplacianOp C.extDeriv).domain,
        C.gradingInvolution (laplacianOp C.extDeriv u) =
          laplacianOp C.extDeriv
            ⟨C.gradingInvolution u.1, C.gradingInvolution_mem_laplacian hD u.2⟩) ∧
      (∀ t f,
        C.gradingInvolution (resolventSq C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent t f) =
          resolventSq C.extDeriv hD C.extDeriv_closed C.extDeriv_nilpotent t
            (C.gradingInvolution f))) :=
  ⟨fun u hu => ⟨tendsto_resolventSq_zero_right hD C.extDeriv_closed C.extDeriv_nilpotent u,
      tendsto_resolventSq_atTop hD C.extDeriv_closed C.extDeriv_nilpotent hu,
      diracOp_universal_quadratic hD C.extDeriv_closed C.extDeriv_nilpotent hu⟩,
    ⟨C.gradingInvolution_invol, C.gradingInvolution_isSymmetric,
      C.gradingInvolution_dirac_anticomm hD, C.gradingInvolution_laplacian_comm hD,
      C.gradingInvolution_resolventSq_comm hD⟩⟩

end BotgeAnalysis2Lean.Core
