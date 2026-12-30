/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Scattering.WaveOperators
public import BotgeQuantum2Lean.Dynamics.FreeSchrodinger
public import BotgeQuantum2Lean.Dynamics.KatoRellich

/-!
# Cook's method and short-range wave operators on `L²(ℝⁿ)`

Establishes the abstract Duhamel difference identity, Cook's integral existence criterion, and
the concrete continuum short-range Møller wave operators `Ω_±(-Δ + V, -Δ)` on `L²(ℝⁿ)` (`n ≥ 3`):

* `duhamel_wave_diff`: for `H = addOp H₀ V` with bounded symmetric `V`,
  `U(-t₂) U₀(t₂) ψ - U(-t₁) U₀(t₁) ψ = i ∫_{t₁}^{t₂} U(-s) V U₀(s) ψ ds`.
* `cook_criterion_pos` / `cook_criterion_neg`: integrability of `‖V (U₀ s ψ)‖` on `[t₀, ∞)` /
  `(-∞, -t₀]` implies existence of `Ω_+(U, U₀) ψ` / `Ω_-(U, U₀) ψ`.
* `mulPotCLM`: bounded multiplication operator by real `V ∈ L^∞(ℝⁿ)` on `L²(ℝⁿ)`.
* `shortRange_disp_L2_bound`: for `V ∈ L²(ℝⁿ) ∩ L^∞(ℝⁿ)` and `f ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`,
  `‖V e^{itΔ} f‖_{L²} ≤ ‖V‖_{L²} (4π|t|)^{-n/2} ‖f‖_{L¹}`.
* `shortRange_wave_operators`: global existence of `Ω_±(-Δ + V, -Δ)` on all of `L²(ℝⁿ)` (`n ≥ 3`).
* `thm_wave_operators_cook`: Lecture 1 capstone (`thm:q3-wave-operators-cook`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal SchwartzMap
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum3Lean.Scattering

open BotgeQuantum2Lean.Core BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

/-! ### Abstract Duhamel difference formula and Cook's criterion -/

section AbstractCook

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded symmetric operator viewed as a `LinearPMap` with domain `⊤`. -/
def clmToPMap (V : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  V.toLinearMap.toPMap ⊤

omit [CompleteSpace H] in
theorem clmToPMap_domain (V : H →L[ℂ] H) : (clmToPMap V).domain = ⊤ := rfl

omit [CompleteSpace H] in
theorem clmToPMap_apply (V : H →L[ℂ] H) (x : (clmToPMap V).domain) : clmToPMap V x = V x.1 := rfl

theorem clmToPMap_isSymmetric {V : H →L[ℂ] H} (hsa : V.adjoint = V) :
    IsSymmetric (clmToPMap V) := by
  refine ⟨dense_univ, fun x y => ?_⟩
  change ⟪V x.1, y.1⟫_ℂ = ⟪x.1, V y.1⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, hsa]

/-- Perturbed self-adjoint Hamiltonian `H₀ + V` for bounded self-adjoint `V` via Kato–Rellich. -/
theorem isSelfAdjoint_addBounded {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : H →L[ℂ] H} (hV : V.adjoint = V) :
    IsSelfAdjoint (addOp H₀ (clmToPMap V) le_top) :=
  kato_rellich hH₀ (clmToPMap_isSymmetric hV) le_top
    (a := 0) (b := ‖V‖) le_rfl zero_lt_one (norm_nonneg V) fun x => by
      simpa [clmToPMap_apply] using ContinuousLinearMap.le_opNorm V x.1

/-- Strong derivative of `s ↦ U(-s) U₀(s) x` for `x ∈ D(H₀)` when `H = H₀ + V`. -/
theorem hasDerivAt_waveOpFamily_addBounded {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : H →L[ℂ] H} (hV : V.adjoint = V) (x : H₀.domain) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ =>
        waveOpFamily (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hV))
          (unitaryGroupOfSelfAdjoint H₀ hH₀) (1 : H →L[ℂ] H) r x.1)
      (Complex.I • (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hV)) (-s)
        (V (unitaryGroupOfSelfAdjoint H₀ hH₀ s x.1))) s := by
  set hH := isSelfAdjoint_addBounded hH₀ hV
  set H₁ := addOp H₀ (clmToPMap V) le_top
  set U := unitaryGroupOfSelfAdjoint H₁ hH
  set U₀ := unitaryGroupOfSelfAdjoint H₀ hH₀
  have hgen0 := generator_unitaryGroupOfSelfAdjoint H₀ hH₀
  have hgen1 := generator_unitaryGroupOfSelfAdjoint H₁ hH
  have hd_unitary : ∀ (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (y : A.domain) (r : ℝ),
      HasDerivAt (fun t : ℝ => unitaryGroupOfSelfAdjoint A hA t y.1)
        (-Complex.I • unitaryGroupOfSelfAdjoint A hA r (A y)) r := by
    intro A hA y r
    have hg := generator_unitaryGroupOfSelfAdjoint A hA
    have hy_g : y.1 ∈ (UnitaryGroup.generator (unitaryGroupOfSelfAdjoint A hA)).domain :=
      hg.symm ▸ y.2
    have ht0 := UnitaryGroup.generator_tendsto (unitaryGroupOfSelfAdjoint A hA) ⟨y.1, hy_g⟩
    rw [linearPMap_apply_eq_of_eq hg hy_g y.2] at ht0
    have hd0 : HasDerivAt (fun t : ℝ => unitaryGroupOfSelfAdjoint A hA t y.1)
        (-Complex.I • A y) 0 := by
      refine hasDerivAt_iff_tendsto_slope_zero.mpr (ht0.congr fun t => ?_)
      simp only [zero_add, UnitaryGroup.map_zero, one_apply_eq_self]
      rw [← Complex.coe_smul, Complex.ofReal_inv]
    have hcomp := ((unitaryGroupOfSelfAdjoint A hA r).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 hd0
    have h1 : HasDerivAt (fun t : ℝ => unitaryGroupOfSelfAdjoint A hA (r + t) y.1)
        (-Complex.I • unitaryGroupOfSelfAdjoint A hA r (A y)) 0 := by
      have hc := hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun t => UnitaryGroup.map_add_apply _ r t y.1)
      simpa [map_smul] using hc
    refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
    simpa [slope_def_module] using hasDerivAt_iff_tendsto_slope_zero.mp h1
  have hx0_s : U₀ s x.1 ∈ H₀.domain := by
    have hxg : x.1 ∈ (UnitaryGroup.generator U₀).domain := hgen0.symm ▸ x.2
    obtain ⟨hm, _⟩ := UnitaryGroup.map_mem_generator_domain U₀ s ⟨x.1, hxg⟩
    exact (SetLike.ext_iff.mp (congrArg LinearPMap.domain hgen0) _).mp hm
  have hx1_s : U₀ s x.1 ∈ H₁.domain := hx0_s
  refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
  have hsplit : ∀ h : ℝ,
      h⁻¹ • (U (-(s + h)) (U₀ (s + h) x.1) - U (-s) (U₀ s x.1)) =
      U (-(s + h)) (h⁻¹ • (U₀ (s + h) x.1 - U₀ s x.1)) +
        h⁻¹ • (U (-(s + h)) (U₀ s x.1) - U (-s) (U₀ s x.1)) := by
    intro h
    change ((h⁻¹ : ℝ) : ℂ) • (U (-(s + h)) (U₀ (s + h) x.1) - U (-s) (U₀ s x.1)) =
      U (-(s + h)) (((h⁻¹ : ℝ) : ℂ) • (U₀ (s + h) x.1 - U₀ s x.1)) +
        ((h⁻¹ : ℝ) : ℂ) • (U (-(s + h)) (U₀ s x.1) - U (-s) (U₀ s x.1))
    rw [map_smul, map_sub, ← smul_add]
    congr 1; abel
  have hd_u0 : Tendsto (fun h : ℝ => h⁻¹ • (U₀ (s + h) x.1 - U₀ s x.1)) (𝓝[≠] 0)
      (𝓝 (-Complex.I • U₀ s (H₀ x))) := by
    simpa [slope_def_module] using hasDerivAt_iff_tendsto_slope_zero.mp (hd_unitary H₀ hH₀ x s)
  have hterm1 : Tendsto (fun h : ℝ => U (-(s + h)) (h⁻¹ • (U₀ (s + h) x.1 - U₀ s x.1))) (𝓝[≠] 0)
      (𝓝 (U (-s) (-Complex.I • U₀ s (H₀ x)))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hc1 := (U.continuous_apply (-Complex.I • U₀ s (H₀ x))).comp
      (continuous_neg.comp ((continuous_const (y := s)).add continuous_id))
    have hc1_t : Tendsto (fun h : ℝ => U (-(s + h)) (-Complex.I • U₀ s (H₀ x))) (𝓝[≠] 0)
        (𝓝 (U (-s) (-Complex.I • U₀ s (H₀ x)))) := by
      have ht0 := (hc1.continuousAt (x := 0)).tendsto
      change Tendsto (fun h : ℝ => U (-(s + h)) (-Complex.I • U₀ s (H₀ x))) (𝓝 0)
        (𝓝 (U (-(s + 0)) (-Complex.I • U₀ s (H₀ x)))) at ht0
      rw [add_zero] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    filter_upwards [(Metric.tendsto_nhds.mp hd_u0) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hc1_t) (ε / 2) (half_pos hε)] with h hh1 hh2
    rw [dist_eq_norm] at hh1 hh2 ⊢
    have hsp : U (-(s + h)) (h⁻¹ • (U₀ (s + h) x.1 - U₀ s x.1)) -
        U (-s) (-Complex.I • U₀ s (H₀ x)) =
        U (-(s + h)) (h⁻¹ • (U₀ (s + h) x.1 - U₀ s x.1) - (-Complex.I • U₀ s (H₀ x))) +
          (U (-(s + h)) (-Complex.I • U₀ s (H₀ x)) - U (-s) (-Complex.I • U₀ s (H₀ x))) := by
      rw [map_sub]; abel
    rw [hsp]
    refine (norm_add_le _ _).trans_lt ?_
    rw [U.norm_map]; linarith
  have hterm2 : Tendsto (fun h : ℝ => h⁻¹ • (U (-(s + h)) (U₀ s x.1) - U (-s) (U₀ s x.1))) (𝓝[≠] 0)
      (𝓝 (Complex.I • U (-s) (H₁ ⟨U₀ s x.1, hx1_s⟩))) := by
    have hd1 := (hd_unitary H₁ hH ⟨U₀ s x.1, hx1_s⟩ (-s)).scomp s (hasDerivAt_neg s)
    have hd2 : HasDerivAt (fun r : ℝ => U (-r) (U₀ s x.1))
        (Complex.I • U (-s) (H₁ ⟨U₀ s x.1, hx1_s⟩)) s := by
      refine hd1.congr_deriv ?_
      change (-1 : ℝ) • (-Complex.I • U (-s) (H₁ ⟨U₀ s x.1, hx1_s⟩)) = _
      simp
    simpa [slope_def_module] using hasDerivAt_iff_tendsto_slope_zero.mp hd2
  have hH0_comm : U₀ s (H₀ x) = H₀ ⟨U₀ s x.1, hx0_s⟩ := by
    have hxg : x.1 ∈ (UnitaryGroup.generator U₀).domain := hgen0.symm ▸ x.2
    obtain ⟨hm, hv⟩ := UnitaryGroup.map_mem_generator_domain U₀ s ⟨x.1, hxg⟩
    rw [← linearPMap_apply_eq_of_eq hgen0 hxg x.2, ← hv,
      linearPMap_apply_eq_of_eq hgen0 hm hx0_s]
  have hlim := (hterm1.add hterm2).congr fun h => (hsplit h).symm
  have hval : U (-s) (-Complex.I • U₀ s (H₀ x)) + Complex.I • U (-s) (H₁ ⟨U₀ s x.1, hx1_s⟩) =
      Complex.I • U (-s) (V (U₀ s x.1)) := by
    rw [hH0_comm, map_smul,
      show H₁ ⟨U₀ s x.1, hx1_s⟩ = H₀ ⟨U₀ s x.1, hx0_s⟩ + V (U₀ s x.1) from rfl,
      map_add, smul_add]
    module
  rw [hval] at hlim
  exact hlim.congr fun h => by simp [waveOpFamily_apply, one_apply_eq_self]

/-- **Duhamel difference identity** for `H = H₀ + V` (bounded self-adjoint `V`):
`W(t₂) x - W(t₁) x = i ∫_{t₁}^{t₂} U(-s) V U₀(s) x ds`. -/
theorem duhamel_wave_diff {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : H →L[ℂ] H} (hV : V.adjoint = V) (x : H₀.domain) (t₁ t₂ : ℝ) :
    waveOpFamily (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hV))
        (unitaryGroupOfSelfAdjoint H₀ hH₀) (1 : H →L[ℂ] H) t₂ x.1 -
      waveOpFamily (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hV))
        (unitaryGroupOfSelfAdjoint H₀ hH₀) (1 : H →L[ℂ] H) t₁ x.1 =
      Complex.I • ∫ s in t₁..t₂,
        unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hV) (-s)
          (V (unitaryGroupOfSelfAdjoint H₀ hH₀ s x.1)) := by
  set hH := isSelfAdjoint_addBounded hH₀ hV
  set U := unitaryGroupOfSelfAdjoint _ hH
  set U₀ := unitaryGroupOfSelfAdjoint H₀ hH₀
  have hcont : Continuous (fun s : ℝ => U (-s) (V (U₀ s x.1))) := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hc1 := (U.continuous_apply (V (U₀ s x.1))).comp continuous_neg
    have hc2 := V.continuous.comp (U₀.continuous_apply x.1)
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp hc1.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.mp hc2.continuousAt (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr => ?_⟩
    rw [dist_eq_norm]
    have hsp : U (-r) (V (U₀ r x.1)) - U (-s) (V (U₀ s x.1)) =
        U (-r) (V (U₀ r x.1) - V (U₀ s x.1)) +
          (U (-r) (V (U₀ s x.1)) - U (-s) (V (U₀ s x.1))) := by
      rw [map_sub]; abel
    rw [hsp]
    refine (norm_add_le _ _).trans_lt ?_
    rw [U.norm_map]
    have h1 := hd₂ (lt_of_lt_of_le hr (min_le_right _ _))
    have h2 := hd₁ (lt_of_lt_of_le hr (min_le_left _ _))
    rw [dist_eq_norm] at h1 h2
    dsimp only [Function.comp_apply] at h1 h2
    linarith
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_waveOpFamily_addBounded hH₀ hV x s)
    ((hcont.const_smul Complex.I).intervalIntegrable t₁ t₂)
  rw [← hi, intervalIntegral.integral_smul]

/-- **Cook's criterion (`t → +∞`)**: if `∫_{t₀}^∞ ‖V (U₀ s x)‖ ds < ∞`, then `Ω_+(H, H₀) x`
exists strongly in `H`. -/
theorem cook_criterion_pos {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : H →L[ℂ] H} (hV : V.adjoint = V) (x : H₀.domain) {t₀ : ℝ}
    (hint : IntegrableOn (fun s : ℝ =>
      ‖V (unitaryGroupOfSelfAdjoint H₀ hH₀ s x.1)‖) (Ici t₀) volume) :
    HasWaveLimitPos (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hV))
      (unitaryGroupOfSelfAdjoint H₀ hH₀) (1 : H →L[ℂ] H) x.1 := by
  set hH := isSelfAdjoint_addBounded hH₀ hV
  set U := unitaryGroupOfSelfAdjoint _ hH
  set U₀ := unitaryGroupOfSelfAdjoint H₀ hH₀
  have hbd : ∀ {t₁ t₂ : ℝ}, t₀ ≤ t₁ → t₁ ≤ t₂ →
      ‖waveOpFamily U U₀ (1 : H →L[ℂ] H) t₂ x.1 - waveOpFamily U U₀ (1 : H →L[ℂ] H) t₁ x.1‖ ≤
        ∫ s in Ici t₁, ‖V (U₀ s x.1)‖ := by
    intro t₁ t₂ ht₁ hle
    rw [duhamel_wave_diff hH₀ hV x t₁ t₂, norm_smul, Complex.norm_I, one_mul]
    calc ‖∫ s in t₁..t₂, U (-s) (V (U₀ s x.1))‖
        ≤ ∫ s in t₁..t₂, ‖U (-s) (V (U₀ s x.1))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ = ∫ s in Ioc t₁ t₂, ‖V (U₀ s x.1)‖ := by
          rw [intervalIntegral.integral_of_le hle]
          congr 1; funext s; exact U.norm_map _ _
      _ ≤ ∫ s in Ici t₁, ‖V (U₀ s x.1)‖ :=
          setIntegral_mono_set (hint.mono_set (Ici_subset_Ici.mpr ht₁))
            (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall fun _ hs => le_of_lt hs.1)
  have htail : Tendsto (fun t : ℝ => ∫ s in Ici t, ‖V (U₀ s x.1)‖) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ => ∫ s in Ici t₀,
        (Ici t).indicator (fun r => ‖V (U₀ r x.1)‖) s) atTop (𝓝 0) := by
      have := tendsto_integral_filter_of_dominated_convergence
        (μ := volume.restrict (Ici t₀))
        (F := fun t s => (Ici t).indicator (fun r => ‖V (U₀ r x.1)‖) s)
        (f := fun _ => (0 : ℝ))
        (bound := fun s => ‖V (U₀ s x.1)‖)
        (Eventually.of_forall fun t =>
          (hint.aestronglyMeasurable.indicator measurableSet_Ici))
        (Eventually.of_forall fun t => Eventually.of_forall fun s => by
          by_cases hs : s ∈ Ici t <;> simp [hs])
        hint
        (Eventually.of_forall fun s =>
          tendsto_const_nhds.congr' (by
            filter_upwards [Filter.Ioi_mem_atTop s] with t ht
            simp [Set.indicator_of_notMem (show s ∉ Ici t from not_le.mpr ht)]))
      simpa using this
    refine hcomp.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
    rw [setIntegral_indicator measurableSet_Ici,
      inter_eq_self_of_subset_right (Ici_subset_Ici.mpr ht)]
  have hcauchy : Cauchy (Filter.map (fun t : ℝ => waveOpFamily U U₀ (1 : H →L[ℂ] H) t x.1) atTop) :=
    by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
      set T : ℝ := max T₁ t₀
      refine ⟨(fun t : ℝ => waveOpFamily U U₀ (1 : H →L[ℂ] H) t x.1) '' Ici T,
        Filter.image_mem_map (Filter.Ici_mem_atTop T), ?_⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [dist_eq_norm]
      have hst : ‖waveOpFamily U U₀ (1 : H →L[ℂ] H) s x.1 -
          waveOpFamily U U₀ (1 : H →L[ℂ] H) t x.1‖ ≤ ∫ r in Ici T, ‖V (U₀ r x.1)‖ := by
        rcases le_total s t with hle | hle
        · rw [norm_sub_rev]
          exact (hbd ((le_max_right T₁ t₀).trans hs) hle).trans
            (setIntegral_mono_set (hint.mono_set (Ici_subset_Ici.mpr (le_max_right T₁ t₀)))
              (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall fun _ hr => hs.trans hr))
        · exact (hbd ((le_max_right T₁ t₀).trans ht) hle).trans
            (setIntegral_mono_set (hint.mono_set (Ici_subset_Ici.mpr (le_max_right T₁ t₀)))
              (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall fun _ hr => ht.trans hr))
      have hT_lt := hT₁ T (le_max_left T₁ t₀)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ici fun _ _ => norm_nonneg _)] at hT_lt
      linarith
  exact CompleteSpace.complete hcauchy

/-- **Cook's criterion (`t → -∞`)**: if `∫_{-∞}^{-t₀} ‖V (U₀ s x)‖ ds < ∞`, then `Ω_-(H, H₀) x`
exists strongly in `H`. -/
theorem cook_criterion_neg {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : H →L[ℂ] H} (hV : V.adjoint = V) (x : H₀.domain) {t₀ : ℝ}
    (hint : IntegrableOn (fun s : ℝ =>
      ‖V (unitaryGroupOfSelfAdjoint H₀ hH₀ s x.1)‖) (Iic (-t₀)) volume) :
    HasWaveLimitNeg (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hV))
      (unitaryGroupOfSelfAdjoint H₀ hH₀) (1 : H →L[ℂ] H) x.1 := by
  set hH := isSelfAdjoint_addBounded hH₀ hV
  set U := unitaryGroupOfSelfAdjoint _ hH
  set U₀ := unitaryGroupOfSelfAdjoint H₀ hH₀
  have hbd : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ ≤ -t₀ →
      ‖waveOpFamily U U₀ (1 : H →L[ℂ] H) t₂ x.1 - waveOpFamily U U₀ (1 : H →L[ℂ] H) t₁ x.1‖ ≤
        ∫ s in Iic t₂, ‖V (U₀ s x.1)‖ := by
    intro t₁ t₂ hle ht₂
    rw [duhamel_wave_diff hH₀ hV x t₁ t₂, norm_smul, Complex.norm_I, one_mul]
    calc ‖∫ s in t₁..t₂, U (-s) (V (U₀ s x.1))‖
        ≤ ∫ s in t₁..t₂, ‖U (-s) (V (U₀ s x.1))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ = ∫ s in Ioc t₁ t₂, ‖V (U₀ s x.1)‖ := by
          rw [intervalIntegral.integral_of_le hle]
          congr 1; funext s; exact U.norm_map _ _
      _ ≤ ∫ s in Iic t₂, ‖V (U₀ s x.1)‖ :=
          setIntegral_mono_set (hint.mono_set (Iic_subset_Iic.mpr ht₂))
            (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall fun _ hs => hs.2)
  have htail : Tendsto (fun t : ℝ => ∫ s in Iic t, ‖V (U₀ s x.1)‖) atBot (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ => ∫ s in Iic (-t₀),
        (Iic t).indicator (fun r => ‖V (U₀ r x.1)‖) s) atBot (𝓝 0) := by
      have := tendsto_integral_filter_of_dominated_convergence
        (μ := volume.restrict (Iic (-t₀)))
        (F := fun t s => (Iic t).indicator (fun r => ‖V (U₀ r x.1)‖) s)
        (f := fun _ => (0 : ℝ))
        (bound := fun s => ‖V (U₀ s x.1)‖)
        (Eventually.of_forall fun t =>
          hint.aestronglyMeasurable.indicator measurableSet_Iic)
        (Eventually.of_forall fun t => Eventually.of_forall fun s => by
          by_cases hs : s ∈ Iic t <;> simp [hs])
        hint
        (Eventually.of_forall fun s =>
          tendsto_const_nhds.congr' (by
            filter_upwards [Filter.Iio_mem_atBot s] with t ht
            simp [Set.indicator_of_notMem (show s ∉ Iic t from not_le.mpr ht)]))
      simpa using this
    refine hcomp.congr' ?_
    filter_upwards [Filter.Iic_mem_atBot (-t₀)] with t ht
    rw [setIntegral_indicator measurableSet_Iic,
      inter_eq_self_of_subset_right (Iic_subset_Iic.mpr ht)]
  have hcauchy : Cauchy (Filter.map (fun t : ℝ => waveOpFamily U U₀ (1 : H →L[ℂ] H) t x.1) atBot) :=
    by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      obtain ⟨T₁, hT₁⟩ := Filter.eventually_atBot.mp
        ((Metric.tendsto_nhds.mp htail) (ε / 2) (half_pos hε))
      set T : ℝ := min T₁ (-t₀)
      refine ⟨(fun t : ℝ => waveOpFamily U U₀ (1 : H →L[ℂ] H) t x.1) '' Iic T,
        Filter.image_mem_map (Filter.Iic_mem_atBot T), ?_⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [dist_eq_norm]
      have hst : ‖waveOpFamily U U₀ (1 : H →L[ℂ] H) s x.1 -
          waveOpFamily U U₀ (1 : H →L[ℂ] H) t x.1‖ ≤ ∫ r in Iic T, ‖V (U₀ r x.1)‖ := by
        rcases le_total s t with hle | hle
        · rw [norm_sub_rev]
          exact (hbd hle (ht.trans (min_le_right T₁ (-t₀)))).trans
            (setIntegral_mono_set (hint.mono_set (Iic_subset_Iic.mpr (min_le_right T₁ (-t₀))))
              (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall fun _ hr => hr.trans ht))
        · exact (hbd hle (hs.trans (min_le_right T₁ (-t₀)))).trans
            (setIntegral_mono_set (hint.mono_set (Iic_subset_Iic.mpr (min_le_right T₁ (-t₀))))
              (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall fun _ hr => hr.trans hs))
      have hT_lt := hT₁ T (min_le_left T₁ (-t₀))
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Iic fun _ _ => norm_nonneg _)] at hT_lt
      linarith
  exact CompleteSpace.complete hcauchy

end AbstractCook

/-! ### Continuum short-range potentials on `L²(ℝⁿ)` (`n ≥ 3`) -/

section ShortRange

/-- Bounded self-adjoint multiplication operator `(mulPotCLM V ψ)(x) = V(x) ψ(x)` on `L²(ℝⁿ)`. -/
def mulPotCLM {n : ℕ} (V : Rn n → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVbd : ∀ᵐ x ∂volume, |V x| ≤ M) :
    L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let hmem : ∀ ψ : L2 (Rn n), MemLp (fun x => (V x : ℂ) * ψ x) 2 volume := fun ψ => by
    refine (Lp.memLp ψ).of_le_mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hVm
      |>.mul (Lp.aestronglyMeasurable ψ)) (c := M) ?_
    filter_upwards [hVbd] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let L : L2 (Rn n) →ₗ[ℂ] L2 (Rn n) :=
    { toFun := fun ψ => (hmem ψ).toLp (fun x => (V x : ℂ) * ψ x)
      map_add' := fun φ ψ => L2_ext_ae (by
        filter_upwards [(hmem (φ + ψ)).coeFn_toLp, (hmem φ).coeFn_toLp, (hmem ψ).coeFn_toLp,
          Lp.coeFn_add ((hmem φ).toLp _) ((hmem ψ).toLp _), Lp.coeFn_add φ ψ]
          with x h1 h2 h3 h4 h5
        simp only [h1, h4, Pi.add_apply, h2, h3, h5, mul_add])
      map_smul' := fun c ψ => L2_ext_ae (by
        filter_upwards [(hmem (c • ψ)).coeFn_toLp, (hmem ψ).coeFn_toLp,
          Lp.coeFn_smul c ((hmem ψ).toLp _), Lp.coeFn_smul c ψ] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4, smul_eq_mul]; ring) }
  L.mkContinuous M fun ψ => by
    have hsq : ‖(hmem ψ).toLp (fun x => (V x : ℂ) * ψ x)‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := by
      rw [L2_norm_sq_eq_integral, mul_pow, L2_norm_sq_eq_integral, ← integral_const_mul]
      refine integral_mono_ae ((hmem ψ).integrable_norm_pow (by norm_num) |>.congr (by
          filter_upwards [(hmem ψ).coeFn_toLp] with x hx; rw [hx]))
        (((Lp.memLp ψ).integrable_norm_pow (by norm_num)).const_mul (M ^ 2)) ?_
      filter_upwards [(hmem ψ).coeFn_toLp, hVbd] with x hx hb
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _)
    change ‖(hmem ψ).toLp (fun x => (V x : ℂ) * ψ x)‖ ≤ M * ‖ψ‖
    nlinarith [norm_nonneg ((hmem ψ).toLp (fun x => (V x : ℂ) * ψ x)),
      mul_nonneg hM (norm_nonneg ψ)]

theorem mulPotCLM_coeFn {n : ℕ} (V : Rn n → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVbd : ∀ᵐ x ∂volume, |V x| ≤ M) (ψ : L2 (Rn n)) :
    (mulPotCLM V hVm hM hVbd ψ : Rn n → ℂ) =ᵐ[volume] fun x => (V x : ℂ) * ψ x := by
  have hmem : MemLp (fun x => (V x : ℂ) * ψ x) 2 volume := by
    refine (Lp.memLp ψ).of_le_mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hVm
      |>.mul (Lp.aestronglyMeasurable ψ)) (c := M) ?_
    filter_upwards [hVbd] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact hmem.coeFn_toLp

theorem mulPotCLM_adjoint {n : ℕ} (V : Rn n → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVbd : ∀ᵐ x ∂volume, |V x| ≤ M) :
    (mulPotCLM V hVm hM hVbd).adjoint = mulPotCLM V hVm hM hVbd := by
  ext ψ : 1; refine ext_inner_left ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2_inner_eq_integral_mul, L2_inner_eq_integral_mul]
  refine integral_congr_ae ?_
  filter_upwards [mulPotCLM_coeFn V hVm hM hVbd φ, mulPotCLM_coeFn V hVm hM hVbd ψ] with x h1 h2
  rw [h1, h2, star_mul, Complex.star_def, Complex.conj_ofReal]; ring

/-- Dispersive `L²` decay for `V ∈ L²(ℝⁿ) ∩ L^∞(ℝⁿ)` applied to `freeSchrodinger n t f`
(`f ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`). -/
theorem shortRange_disp_L2_bound {n : ℕ} (V : Rn n → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVbd : ∀ᵐ x ∂volume, |V x| ≤ M)
    (hVL2 : Integrable (fun x : Rn n => (V x) ^ 2) volume)
    {t : ℝ} (ht : t ≠ 0) (f : L2 (Rn n)) (hf : Integrable (f : Rn n → ℂ) volume) :
    ‖mulPotCLM V hVm hM hVbd (freeSchrodinger n t f)‖ ≤
      Real.sqrt (∫ x : Rn n, (V x) ^ 2) *
        (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖ := by
  set C : ℝ := (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖
  have hC : 0 ≤ C := by positivity
  have hsq : ‖mulPotCLM V hVm hM hVbd (freeSchrodinger n t f)‖ ^ 2 ≤
      (Real.sqrt (∫ x : Rn n, (V x) ^ 2) * C) ^ 2 := by
    rw [L2_norm_sq_eq_integral, mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← integral_mul_const]
    have hV2_int : Integrable (fun x : Rn n =>
        ‖mulPotCLM V hVm hM hVbd (freeSchrodinger n t f) x‖ ^ 2) volume :=
      (Lp.memLp _).integrable_norm_pow (by norm_num)
    refine integral_mono_ae hV2_int (hVL2.mul_const (C ^ 2)) ?_
    filter_upwards [mulPotCLM_coeFn V hVm hM hVbd (freeSchrodinger n t f),
      freeSchrodinger_disp_L1_Linf n ht f hf] with x hx hd
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _)
  have hnn : 0 ≤ Real.sqrt (∫ x : Rn n, (V x) ^ 2) * C := mul_nonneg (Real.sqrt_nonneg _) hC
  nlinarith [norm_nonneg (mulPotCLM V hVm hM hVbd (freeSchrodinger n t f))]

/-- **Short-range Møller wave operators on `L²(ℝⁿ)` (`n ≥ 3`)**: for any real potential
`V ∈ L²(ℝⁿ) ∩ L^∞(ℝⁿ)`, both `Ω_±(-Δ + V, -Δ)` exist globally on all of `L²(ℝⁿ)`. -/
theorem shortRange_wave_operators {n : ℕ} (hn : 3 ≤ n)
    (V : Rn n → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVbd : ∀ᵐ x ∂volume, |V x| ≤ M)
    (hVL2 : Integrable (fun x : Rn n => (V x) ^ 2) volume) :
    let _Vop := mulPotCLM V hVm hM hVbd
    let hH := isSelfAdjoint_addBounded (freeLaplacian_isSelfAdjoint n)
      (mulPotCLM_adjoint V hVm hM hVbd)
    let U := unitaryGroupOfSelfAdjoint _ hH
    let U₀ := freeSchrodingerGroup n
    (∀ ψ : L2 (Rn n), HasWaveLimitPos U U₀ (1 : L2 (Rn n) →L[ℂ] L2 (Rn n)) ψ) ∧
    (∀ ψ : L2 (Rn n), HasWaveLimitNeg U U₀ (1 : L2 (Rn n) →L[ℂ] L2 (Rn n)) ψ) := by
  intro Vop hH U U₀
  have hU₀_eq : U₀ = unitaryGroupOfSelfAdjoint (freeLaplacian n) (freeLaplacian_isSelfAdjoint n) :=
    unitaryGroup_eq_of_generator_eq (generator_unitaryGroupOfSelfAdjoint
      (freeLaplacian n) (freeLaplacian_isSelfAdjoint n)).symm
  let S : Set (L2 (Rn n)) :=
    {ψ | ψ ∈ (freeLaplacian n).domain ∧ Integrable (ψ : Rn n → ℂ) volume}
  have hS_dense : Dense S := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro ψ
    have hschw_sub : Set.range (SchwartzMap.toLpCLM ℂ (E := Rn n) ℂ 2 volume) ⊆ S := by
      rintro _ ⟨φ, rfl⟩
      exact ⟨schwartz_mem_freeLaplacian_domain n φ,
        (φ.integrable : Integrable (φ : Rn n → ℂ) volume).congr
          (SchwartzMap.coeFn_toLp φ 2 volume).symm⟩
    have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := Rn n) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    exact closure_mono hschw_sub (hdense ψ)
  have hpow_int : IntegrableOn (fun t : ℝ => t ^ (-(n : ℝ) / 2)) (Ici 1) volume := by
    have hlt : -(n : ℝ) / 2 < -1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).congr_set_ae Ioi_ae_eq_Ici.symm
  have hpos_S : ∀ ψ ∈ S, HasWaveLimitPos U U₀ 1 ψ := by
    rintro ψ ⟨hdom, hf⟩
    rw [hU₀_eq]
    refine cook_criterion_pos (freeLaplacian_isSelfAdjoint n)
      (mulPotCLM_adjoint V hVm hM hVbd) ⟨ψ, hdom⟩ (t₀ := 1) ?_
    set K : ℝ := Real.sqrt (∫ x : Rn n, (V x) ^ 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ y : Rn n, ‖ψ y‖
    have hdom_fn : IntegrableOn (fun t : ℝ => K * t ^ (-(n : ℝ) / 2)) (Ici 1) volume :=
      hpow_int.const_mul K
    have hcont : Continuous (fun t : ℝ => ‖Vop (unitaryGroupOfSelfAdjoint
        (freeLaplacian n) (freeLaplacian_isSelfAdjoint n) t ψ)‖) :=
      (Vop.continuous.comp ((unitaryGroupOfSelfAdjoint
        (freeLaplacian n) (freeLaplacian_isSelfAdjoint n)).continuous_apply ψ)).norm
    refine hdom_fn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [Real.norm_of_nonneg (norm_nonneg _), ← hU₀_eq]
    have hbd := shortRange_disp_L2_bound V hVm hM hVbd hVL2 ht_pos.ne' ψ hf
    have hfac : (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) =
        (4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
      rw [abs_of_pos ht_pos, Real.mul_rpow (by positivity) ht_pos.le]
    calc ‖Vop (freeSchrodinger n t ψ)‖
        ≤ Real.sqrt (∫ x : Rn n, (V x) ^ 2) *
            ((4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) *
            ∫ y : Rn n, ‖ψ y‖ := by rwa [hfac] at hbd
      _ = K * t ^ (-(n : ℝ) / 2) := by dsimp only [K]; ring
  have hneg_S : ∀ ψ ∈ S, HasWaveLimitNeg U U₀ 1 ψ := by
    rintro ψ ⟨hdom, hf⟩
    rw [hU₀_eq]
    refine cook_criterion_neg (freeLaplacian_isSelfAdjoint n)
      (mulPotCLM_adjoint V hVm hM hVbd) ⟨ψ, hdom⟩ (t₀ := 1) ?_
    set K : ℝ := Real.sqrt (∫ x : Rn n, (V x) ^ 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ y : Rn n, ‖ψ y‖
    have hpow_neg : IntegrableOn (fun t : ℝ => (-t) ^ (-(n : ℝ) / 2)) (Iic (-1)) volume := by
      have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
        Measure.measurePreserving_neg volume
      have := MeasurePreserving.integrable_comp_emb
        (hmp.restrict_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding (Ici 1))
        (Homeomorph.neg ℝ).measurableEmbedding (g := fun t : ℝ => t ^ (-(n : ℝ) / 2))
      have h1 : IntegrableOn ((fun t : ℝ => t ^ (-(n : ℝ) / 2)) ∘ Neg.neg) (Neg.neg ⁻¹' Ici 1)
          volume := this.mpr hpow_int
      exact h1.congr_set_ae (by
        have heq : (Neg.neg ⁻¹' Ici (1 : ℝ)) = Iic (-1) := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
          exact ⟨fun h => by linarith, fun h => by linarith⟩
        rw [heq])
    have hdom_fn : IntegrableOn (fun t : ℝ => K * (-t) ^ (-(n : ℝ) / 2)) (Iic (-1)) volume :=
      hpow_neg.const_mul K
    have hcont : Continuous (fun t : ℝ => ‖Vop (unitaryGroupOfSelfAdjoint
        (freeLaplacian n) (freeLaplacian_isSelfAdjoint n) t ψ)‖) :=
      (Vop.continuous.comp ((unitaryGroupOfSelfAdjoint
        (freeLaplacian n) (freeLaplacian_isSelfAdjoint n)).continuous_apply ψ)).norm
    refine hdom_fn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have ht_neg : t < 0 := lt_of_le_of_lt ht (by norm_num)
    rw [Real.norm_of_nonneg (norm_nonneg _), ← hU₀_eq]
    have hbd := shortRange_disp_L2_bound V hVm hM hVbd hVL2 ht_neg.ne ψ hf
    have hfac : (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) =
        (4 * Real.pi) ^ (-(n : ℝ) / 2) * (-t) ^ (-(n : ℝ) / 2) := by
      rw [abs_of_neg ht_neg, Real.mul_rpow (by positivity) (neg_pos.mpr ht_neg).le]
    calc ‖Vop (freeSchrodinger n t ψ)‖
        ≤ Real.sqrt (∫ x : Rn n, (V x) ^ 2) *
            ((4 * Real.pi) ^ (-(n : ℝ) / 2) * (-t) ^ (-(n : ℝ) / 2)) *
            ∫ y : Rn n, ‖ψ y‖ := by rwa [hfac] at hbd
      _ = K * (-t) ^ (-(n : ℝ) / 2) := by dsimp only [K]; ring
  exact ⟨hasWaveLimitPos_all_of_dense hS_dense hpos_S,
    hasWaveLimitNeg_all_of_dense hS_dense hneg_S⟩

/-- **Theorem 1.1 (`thm:q3-wave-operators-cook`)**: bundles Møller wave operator isometry,
unitary intertwining, orthogonality to bound states, abstract Cook's criterion, and global
existence of short-range wave operators `Ω_±(-Δ + V, -Δ)` on `L²(ℝⁿ)` (`n ≥ 3`). -/
theorem thm_wave_operators_cook :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) {V : H →L[ℂ] H} (hV : V.adjoint = V)
      (x : H₀.domain) {t₀ : ℝ},
      IntegrableOn (fun s : ℝ => ‖V (unitaryGroupOfSelfAdjoint H₀ hH₀ s x.1)‖) (Ici t₀) volume →
      let U := unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hV)
      let U₀ := unitaryGroupOfSelfAdjoint H₀ hH₀
      HasWaveLimitPos U U₀ 1 x.1 ∧
        ‖waveLimitPos U U₀ 1 x.1‖ = ‖x.1‖ ∧
        (∀ s : ℝ, waveLimitPos U U₀ 1 (U₀ s x.1) = U s (waveLimitPos U U₀ 1 x.1)) ∧
        (x.1 ∈ continuousSubspace H₀ →
          waveLimitPos U U₀ 1 x.1 ∈ continuousSubspace (addOp H₀ (clmToPMap V) le_top))) ∧
    (∀ {n : ℕ}, 3 ≤ n → ∀ (V : Rn n → ℝ) (hVm : AEStronglyMeasurable V volume)
      {M : ℝ} (hM : 0 ≤ M) (hVbd : ∀ᵐ x ∂volume, |V x| ≤ M),
      Integrable (fun x : Rn n => (V x) ^ 2) volume →
      let _Vop := mulPotCLM V hVm hM hVbd
      let hH := isSelfAdjoint_addBounded (freeLaplacian_isSelfAdjoint n)
        (mulPotCLM_adjoint V hVm hM hVbd)
      let U := unitaryGroupOfSelfAdjoint _ hH
      let U₀ := freeSchrodingerGroup n
      (∀ ψ : L2 (Rn n), HasWaveLimitPos U U₀ 1 ψ) ∧
      (∀ ψ : L2 (Rn n), HasWaveLimitNeg U U₀ 1 ψ)) :=
  ⟨fun {H} _ _ _ {H₀} hH₀ {V} hV x _ hint => by
      have hw := cook_criterion_pos hH₀ hV x hint
      exact ⟨hw, norm_waveLimitPos_id hw,
        fun s => (intertwining_waveLimitPos s hw).2,
        fun hc => waveLimitPos_mem_continuousSubspace
          (isSelfAdjoint_addBounded hH₀ hV) hH₀ hc hw⟩,
   fun {_} hn V hVm {_} hM hVbd hVL2 => shortRange_wave_operators hn V hVm hM hVbd hVL2⟩

end ShortRange

end BotgeQuantum3Lean.Scattering
