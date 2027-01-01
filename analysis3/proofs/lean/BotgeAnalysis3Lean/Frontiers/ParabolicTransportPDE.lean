/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.ParabolicTransportPDECore

/-!
# Semilinear Parabolic PDEs, Instant Smoothing, and Theorem 5.4

Completes **Theorem 5.4** (`thm:book-parabolic-transport`) of Analysis Book Three:

1. `gronwall_integral_le`: integral Grönwall inequality from Mathlib's differential Grönwall lemma.
2. `IsParabolicMildSolution`: mild solution `u ∈ C([0, T], RealBesovSpace n s p q)` of
   `∂_t u = Δ u + F(u)` for `1 ≤ p ≤ ∞`, `1 ≤ q < ∞`, `0 < s`, `n / p < s`, `F ∈ C^∞(ℝ, ℝ)`,
   `F 0 = 0`.
3. `parabolic_local_wellposed`: contraction mapping on `B_R` (`R = 2 ‖u₀‖ + 1`) + global Grönwall
   uniqueness on any interval `[0, T']`.
4. `parabolic_linfty_continuation`: a priori exponential Besov bound from an `L^∞` bound + gluing
   continuation past `T`.
5. `parabolic_instant_smoothing`: inductive `k ↦ k + 1` Besov bootstrap via `γ = 1 < 2` Duhamel
   gain, concluding `u(t) ∈ C^∞(𝕋ⁿ)` for every `t ∈ (0, T]`.
6. `thm_parabolic_transport_pde`: unified capstone theorem covering (1) heat semigroup Besov/TL
   smoothing and continuity, (2) semilinear parabolic well-posedness / continuation / smoothing,
   and (3) rough-velocity transport (`r > 1`, `1 - r < s < r`) energy bound / Grönwall / uniqueness.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Integral Grönwall inequality and continuity helpers -/

section GronwallHelpers

/-- Integral Grönwall inequality: if `φ ≥ 0` is continuous on `[0, T]` and
`φ t ≤ a + K ∫_0^t φ τ dτ` (`K ≥ 0`, `a ≥ 0`), then `φ t ≤ a * exp (K * t)` on `[0, T]`. -/
theorem gronwall_integral_le {T a K : ℝ} (_ha : 0 ≤ a) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc 0 T)) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hineq : ∀ t ∈ Icc 0 T, φ t ≤ a + K * ∫ τ in (0 : ℝ)..t, φ τ) :
    ∀ t ∈ Icc 0 T, φ t ≤ a * Real.exp (K * t) := by
  let I : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, φ τ
  have hI_int : ∀ t ∈ Icc 0 T, IntervalIntegrable φ volume 0 t := fun t ht =>
    (hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hI_cont : ContinuousOn I (Icc 0 T) := fun t₀ ht₀ => by
    by_cases hT0 : T = 0
    · subst hT0; rw [Icc_self]
      have ht0 : t₀ = 0 := le_antisymm ht₀.2 ht₀.1
      subst ht0; exact continuousWithinAt_singleton
    · have hT : 0 < T := lt_of_le_of_ne (ht₀.1.trans ht₀.2) (Ne.symm hT0)
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / (max M 0 + 1), by positivity, fun t ht hdist => ?_⟩
      have hd : |I t - I t₀| ≤ max M 0 * |t - t₀| := by
        have hsub : I t - I t₀ = ∫ τ in t₀..t, φ τ := by
          have hmem : ∀ x ∈ uIcc t₀ t, x ∈ Icc 0 T := fun x hx => by
            rw [Set.mem_uIcc] at hx
            rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact ⟨by linarith [ht₀.1, ht.1], by linarith [ht₀.2, ht.2]⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hI_int t₀ ht₀) ((hcont.mono hmem).intervalIntegrable)
          dsimp only [I]; linarith
        rw [Real.dist_eq] at hdist
        rw [hsub]
        rcases le_total t₀ t with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          calc |∫ τ in t₀..t, φ τ| ≤ ∫ τ in t₀..t, ‖φ τ‖ := by
                rw [← Real.norm_eq_abs]
                exact intervalIntegral.norm_integral_le_integral_norm hle
            _ ≤ ∫ _ in t₀..t, max M 0 :=
                intervalIntegral.integral_mono_on hle
                  ((hcont.mono (Icc_subset_Icc ht₀.1 ht.2)).norm.intervalIntegrable_of_Icc hle)
                  intervalIntegrable_const fun τ hτ =>
                  (hM ⟨τ, ⟨ht₀.1.trans hτ.1, hτ.2.trans ht.2⟩, rfl⟩).trans (le_max_left _ _)
            _ = max M 0 * (t - t₀) := by simp [intervalIntegral.integral_const, mul_comm]
        · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos (sub_nonpos.mpr hle),
            neg_sub]
          calc |∫ τ in t..t₀, φ τ| ≤ ∫ τ in t..t₀, ‖φ τ‖ := by
                rw [← Real.norm_eq_abs]
                exact intervalIntegral.norm_integral_le_integral_norm hle
            _ ≤ ∫ _ in t..t₀, max M 0 :=
                intervalIntegral.integral_mono_on hle
                  ((hcont.mono (Icc_subset_Icc ht.1 ht₀.2)).norm.intervalIntegrable_of_Icc hle)
                  intervalIntegrable_const fun τ hτ =>
                  (hM ⟨τ, ⟨ht.1.trans hτ.1, hτ.2.trans ht₀.2⟩, rfl⟩).trans (le_max_left _ _)
            _ = max M 0 * (t₀ - t) := by simp [intervalIntegral.integral_const, mul_comm]
      rw [Real.dist_eq] at hdist ⊢
      calc |I t - I t₀| ≤ max M 0 * |t - t₀| := hd
        _ ≤ (max M 0 + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (max M 0 + 1) * (ε / (max M 0 + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := by field_simp
  have hI_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt I (φ t) (Ici t) t := fun t ht => by
    have hmeas_nhds : StronglyMeasurableAtFilter φ (𝓝[>] t) volume :=
      ⟨Ico 0 T, mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2,
          fun x ⟨hx1, hx2⟩ => ⟨le_trans ht.1 (le_of_lt hx2), hx1⟩⟩,
        (hcont.mono Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico⟩
    have hc_within : ContinuousWithinAt φ (Ioi t) t := by
      have hsub : ∀ᶠ x in 𝓝[>] t, x ∈ Icc 0 T :=
        mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2,
          fun x ⟨hx1, hx2⟩ => ⟨le_trans ht.1 (le_of_lt hx2), le_of_lt hx1⟩⟩
      exact (hcont.continuousWithinAt ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin hsub
    exact intervalIntegral.integral_hasDerivWithinAt_right (hI_int t ⟨ht.1, ht.2.le⟩)
      hmeas_nhds hc_within
  have hgr : ∀ t ∈ Icc 0 T, I t ≤ gronwallBound 0 K a t := fun t ht => by
    have h := le_gronwallBound_of_liminf_deriv_right_le (δ := 0) (K := K) (ε := a) hI_cont
      (fun x hx r hr => (hI_deriv x hx).liminf_right_slope_le hr)
      (by simp [I]) (fun x hx => by linarith [hineq x ⟨hx.1, hx.2.le⟩]) t ht
    simpa only [sub_zero] using h
  intro t ht
  have hIt := hgr t ht
  have hrel : a + K * gronwallBound 0 K a t = a * Real.exp (K * t) := by
    by_cases hK0 : K = 0
    · subst hK0; simp [gronwallBound_K0]
    · unfold gronwallBound; rw [ite_eq_right hK0]; field_simp [hK0]; ring
  exact (hineq t ht).trans ((add_le_add_right (mul_le_mul_of_nonneg_left hIt hK) a).trans_eq hrel)

/-- Extension of `u : C([a, b], E)` by `0` outside `[a, b]`. -/
def extIcc {E : Type*} [TopologicalSpace E] [Zero E] {a b : ℝ}
    (u : C(Icc a b, E)) (τ : ℝ) : E :=
  if h : τ ∈ Icc a b then u ⟨τ, h⟩ else 0

theorem continuousOn_extIcc {E : Type*} [TopologicalSpace E] [Zero E] {a b : ℝ}
    (u : C(Icc a b, E)) : ContinuousOn (extIcc u) (Icc a b) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (u.continuous.congr fun t => by
      change u t = extIcc u t.1; dsimp only [extIcc]; rw [dite_eq_left t.2])

theorem norm_extIcc_le {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    (u : C(Icc a b, E)) {τ : ℝ} (hτ : τ ∈ Icc a b) : ‖extIcc u τ‖ ≤ ‖u‖ := by
  simp only [extIcc, dite_eq_left hτ]
  exact ContinuousMap.norm_coe_le_norm u ⟨τ, hτ⟩

theorem continuousOn_realBesovComp {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    {a b : ℝ} {u : ℝ → RealBesovSpace n s p q} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun τ => realBesovComp hs hgt hF hF0 (u τ)) (Icc a b) := by
  obtain ⟨L, hL_mono, hL0, hL⟩ := moser_realBesov_lipschitz (n := n) (p := p) (q := q) hs hgt hF hF0
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hu.norm).bddAbove
  set R0 : ℝ := max R 0
  have hbd : ∀ τ ∈ Icc a b, ‖u τ‖ ≤ R0 := fun τ hτ => (hR ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  intro τ₀ hτ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hL1 : 0 < L R0 + 1 := by linarith [hL0 R0]
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.mp (hu τ₀ hτ₀)
    (ε / (L R0 + 1)) (div_pos hε hL1)
  refine ⟨δ, hδ, fun τ hτ hdist => ?_⟩
  have h1 := hL (u τ) (u τ₀)
  have hm : max ‖u τ‖ ‖u τ₀‖ ≤ R0 := max_le (hbd τ hτ) (hbd τ₀ hτ₀)
  rw [dist_eq_norm]
  calc ‖realBesovComp hs hgt hF hF0 (u τ) - realBesovComp hs hgt hF hF0 (u τ₀)‖
      ≤ L R0 * ‖u τ - u τ₀‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (hL_mono hm) (norm_nonneg _))
    _ ≤ (L R0 + 1) * ‖u τ - u τ₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L R0 + 1) * (ε / (L R0 + 1)) := by
        have := hδu hτ hdist; rw [dist_eq_norm] at this
        exact mul_lt_mul_of_pos_left this hL1
    _ = ε := mul_div_cancel₀ ε hL1.ne'

theorem continuousOn_duhamelSelfIntegral {n : ℕ} {T s : ℝ} (hT : 0 ≤ T)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg_bd : ∀ τ ∈ Icc 0 T, ‖g τ‖ ≤ M) :
    ContinuousOn (fun t : ℝ => duhamelSelfIntegral t s p q g) (Icc 0 T) := by
  have h := (besovCastS (add_zero s) p q).continuous.comp_continuousOn
    (continuousOn_duhamelIntegral hT le_rfl (by norm_num : (0 : ℝ) < 2) p q hM hg_cont hg_bd)
  refine h.congr fun t ht => BesovSpace.ext ?_
  change (duhamelSelfIntegral t s p q g).toDist =
    (besovCastS (add_zero s) p q (duhamelIntegral t s 0 le_rfl p q g)).toDist
  rw [besovCastS_toDist]
  exact (duhamelIntegral_zero_eq_self ht.1 p q hM
    (hg_cont.mono (Icc_subset_Icc_right ht.2))
    (fun τ hτ => hg_bd τ ⟨hτ.1, hτ.2.trans ht.2⟩)).symm

end GronwallHelpers

/-! ### 2. Mild solutions, local well-posedness, global uniqueness, and `L^∞` continuation -/

section SemilinearParabolic

/-- Mild solution `u ∈ C([0, T], RealBesovSpace n s p q)` of `∂_t u = Δ u + F(u)`, `u(0) = u₀`. -/
def IsParabolicMildSolution {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    (u₀ : RealBesovSpace n s p q) {T : ℝ} (u : C(Icc (0 : ℝ) T, RealBesovSpace n s p q)) : Prop :=
  ∀ t : Icc (0 : ℝ) T,
    u t = heatOpRealSelfCLM t.1 t.2.1 s p q u₀ +
      duhamelSelfIntegralReal t.2.1 p q
        (fun τ => realBesovComp hs hgt hF hF0 (extIcc u τ))
        (continuousOn_realBesovComp hs hgt hF hF0
          ((continuousOn_extIcc u).mono (Icc_subset_Icc_right t.2.2)))

/-- Real Duhamel map `Φ(u)(t) = e^{tΔ} u₀ + ∫_0^t e^{(t-τ)Δ} F(u(τ)) dτ`
on `C([0, T], B^s_{p,q})`. -/
def parabolicDuhamelMap {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqt : q ≠ ⊤) (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    (u₀ : RealBesovSpace n s p q) {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, RealBesovSpace n s p q)) :
    C(Icc (0 : ℝ) T, RealBesovSpace n s p q) :=
  let g : ℝ → RealBesovSpace n s p q := fun τ => realBesovComp hs hgt hF hF0 (extIcc u τ)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    continuousOn_realBesovComp hs hgt hF hF0 (continuousOn_extIcc u)
  have h1_cont : ContinuousOn (fun t : ℝ =>
      if ht : 0 ≤ t then heatOpRealSelfCLM t ht s p q u₀ else u₀) (Icc 0 T) := fun t₀ ht₀ => by
    by_cases h0 : t₀ = 0
    · subst h0
      have h0eq : (if ht : 0 ≤ (0 : ℝ) then heatOpRealSelfCLM 0 ht s p q u₀ else u₀) = u₀ := by
        simp only [dite_eq_left le_rfl]
        exact Subtype.ext (BesovSpace.ext (by
          simp [heatOpRealSelfCLM, heatOpBesovSelfCLM, heatOp_zero]))
      rw [ContinuousWithinAt, h0eq]
      exact (tendsto_heatOpRealSelfCLM_zero s p q hqt u₀).mono_left
        (nhdsWithin_mono 0 (show Icc (0 : ℝ) T ⊆ Ici 0 from fun x hx => hx.1))
    · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm h0)
      have hc := (continuousOn_heatOpBesovCLM (n := n) s le_rfl p q).clm_apply
        (continuousOn_const (c := u₀.1))
      have hioi_mem : Ioi (0 : ℝ) ∈ 𝓝 t₀ := Ioi_mem_nhds ht0_pos
      have hsub : ContinuousWithinAt
          (fun t : ℝ => besovCastS (add_zero s) p q
            ((if ht : 0 < t then heatOpBesovCLM t ht s le_rfl p q else 0) u₀.1))
          (Icc 0 T) t₀ :=
        ((besovCastS (add_zero s) p q).continuous.continuousAt.comp
          ((hc t₀ ht0_pos).continuousAt hioi_mem)).continuousWithinAt
      have hev : (fun t : ℝ =>
            (if ht : 0 ≤ t then heatOpRealSelfCLM t ht s p q u₀ else u₀).1) =ᶠ[𝓝[Icc 0 T] t₀]
          fun t : ℝ => besovCastS (add_zero s) p q
            ((if ht : 0 < t then heatOpBesovCLM t ht s le_rfl p q else 0) u₀.1) := by
        filter_upwards [nhdsWithin_le_nhds hioi_mem] with x hx
        have hx' : 0 < x := hx
        simp only [dite_eq_left hx'.le, dite_eq_left hx']
        exact BesovSpace.ext (by rw [besovCastS_toDist]; rfl)
      exact tendsto_subtype_rng.mpr (hsub.congr_of_eventuallyEq hev (by
        simp only [dite_eq_left ht₀.1, dite_eq_left ht0_pos]
        exact BesovSpace.ext (by rw [besovCastS_toDist]; rfl)))
  have h2_cont : ContinuousOn (fun t : ℝ => duhamelSelfIntegral t s p q (fun τ => (g τ).1))
      (Icc 0 T) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg_cont.norm).bddAbove
    exact continuousOn_duhamelSelfIntegral hT p q (le_max_right M 0)
      (continuous_subtype_val.comp_continuousOn hg_cont)
      (fun τ hτ => (hM ⟨τ, hτ, rfl⟩).trans (le_max_left _ _))
  ⟨fun t => heatOpRealSelfCLM t.1 t.2.1 s p q u₀ +
      duhamelSelfIntegralReal t.2.1 p q g (hg_cont.mono (Icc_subset_Icc_right t.2.2)),
    ((h1_cont.comp_continuous continuous_subtype_val fun t => t.2).congr fun t => by
      simp [dite_eq_left t.2.1]).add
    (Continuous.subtype_mk (h2_cont.comp_continuous continuous_subtype_val fun t => t.2) _)⟩

/-- **Global uniqueness** of mild solutions on any interval `[0, T]` via integral Grönwall. -/
theorem parabolic_mild_unique {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    (u₀ : RealBesovSpace n s p q) {T : ℝ}
    {u v : C(Icc (0 : ℝ) T, RealBesovSpace n s p q)}
    (hu : IsParabolicMildSolution hs hgt hF hF0 u₀ u)
    (hv : IsParabolicMildSolution hs hgt hF hF0 u₀ v) : u = v := by
  obtain ⟨L, hL_mono, hL0, hL⟩ := moser_realBesov_lipschitz (n := n) (p := p) (q := q) hs hgt hF hF0
  set R : ℝ := max ‖u‖ ‖v‖
  let φ : ℝ → ℝ := fun t => ‖extIcc u t - extIcc v t‖
  have hcont : ContinuousOn φ (Icc 0 T) :=
    ((continuousOn_extIcc u).sub (continuousOn_extIcc v)).norm
  have hineq : ∀ t ∈ Icc 0 T, φ t ≤ 0 + L R * ∫ τ in (0 : ℝ)..t, φ τ := fun t ht => by
    let gu : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc u τ)).1
    let gv : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc v τ)).1
    let gd : ℝ → BesovSpace n s p q :=
      fun r => (realBesovComp hs hgt hF hF0 (extIcc u r) -
        realBesovComp hs hgt hF hF0 (extIcc v r)).1
    have hgu := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc u).mono (Icc_subset_Icc_right ht.2))
    have hgv := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc v).mono (Icc_subset_Icc_right ht.2))
    have hgu' : ContinuousOn gu (Icc 0 t) := continuous_subtype_val.comp_continuousOn hgu
    have hgv' : ContinuousOn gv (Icc 0 t) := continuous_subtype_val.comp_continuousOn hgv
    have hgd' : ContinuousOn gd (Icc 0 t) :=
      continuous_subtype_val.comp_continuousOn (hgu.sub hgv)
    obtain ⟨Mu, hMu⟩ := (isCompact_Icc.image_of_continuousOn hgu.norm).bddAbove
    obtain ⟨Mv, hMv⟩ := (isCompact_Icc.image_of_continuousOn hgv.norm).bddAbove
    obtain ⟨Md, hMd⟩ := (isCompact_Icc.image_of_continuousOn (hgu.sub hgv).norm).bddAbove
    have hdiff : (extIcc u t - extIcc v t).1 =
        ∫ τ in (0 : ℝ)..t, duhamelSelfIntegrand t s p q gd τ := by
      simp only [extIcc, dite_eq_left ht]
      have h1 := congrArg Subtype.val (hu ⟨t, ht⟩)
      have h2 := congrArg Subtype.val (hv ⟨t, ht⟩)
      change (u ⟨t, ht⟩).1 - (v ⟨t, ht⟩).1 = _
      rw [h1, h2]
      simp only [Submodule.coe_add, add_sub_add_left_eq_sub]
      change duhamelSelfIntegral t s p q gu - duhamelSelfIntegral t s p q gv = _
      unfold duhamelSelfIntegral
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_duhamelSelfIntegrand ht.1 le_rfl p q hgu'
          (fun τ hτ => hMu ⟨τ, hτ, rfl⟩))
        (intervalIntegrable_duhamelSelfIntegrand ht.1 le_rfl p q hgv'
          (fun τ hτ => hMv ⟨τ, hτ, rfl⟩))]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      unfold duhamelSelfIntegrand; split_ifs <;> simp [gu, gv, gd, map_sub]
    have hint := intervalIntegrable_duhamelSelfIntegrand ht.1 le_rfl p q hgd'
      (fun τ hτ => hMd ⟨τ, hτ, rfl⟩)
    rw [zero_add]
    calc φ t = ‖(extIcc u t - extIcc v t).1‖ := rfl
      _ = ‖∫ τ in (0 : ℝ)..t, duhamelSelfIntegrand t s p q gd τ‖ := by rw [hdiff]
      _ ≤ ∫ τ in (0 : ℝ)..t, ‖duhamelSelfIntegrand t s p q gd τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ τ in (0 : ℝ)..t, L R * φ τ := by
          refine intervalIntegral.integral_mono_on ht.1 hint.norm
            ((hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1 |>.const_mul _)
            fun τ hτ => ?_
          have hnn : 0 ≤ t - τ := by linarith [hτ.2]
          simp only [duhamelSelfIntegrand, dite_eq_left hnn]
          have h1 := (ContinuousLinearMap.le_opNorm
              (heatOpBesovSelfCLM (t - τ) hnn s p q) (gd τ)).trans
            (mul_le_mul_of_nonneg_right (norm_heatOpBesovSelfCLM_le (t - τ) hnn s p q)
              (norm_nonneg _))
          rw [one_mul] at h1
          have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
          have hm : max ‖extIcc u τ‖ ‖extIcc v τ‖ ≤ R :=
            max_le ((norm_extIcc_le u hτT).trans (le_max_left _ _))
              ((norm_extIcc_le v hτT).trans (le_max_right _ _))
          exact h1.trans ((hL _ _).trans
            (mul_le_mul_of_nonneg_right (hL_mono hm) (norm_nonneg _)))
      _ = L R * ∫ τ in (0 : ℝ)..t, φ τ := intervalIntegral.integral_const_mul _ _
  have hgr := gronwall_integral_le le_rfl (hL0 R) hcont (fun _ _ => norm_nonneg _) hineq
  refine ContinuousMap.ext fun t => ?_
  have h0 := hgr t.1 t.2
  rw [zero_mul] at h0
  have hnorm0 : ‖u t - v t‖ = 0 := by
    have hφ0 : φ t.1 = 0 := le_antisymm h0 (norm_nonneg _)
    dsimp only [φ, extIcc] at hφ0
    rw [dite_eq_left t.2, dite_eq_left t.2] at hφ0
    exact hφ0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Local well-posedness** of `∂_t u = Δ u + F(u)` on `[0, T]` (`1 ≤ p ≤ ∞, 1 ≤ q < ∞, 0 < s,
n / p < s`) with global uniqueness. -/
theorem parabolic_local_wellposed {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqt : q ≠ ⊤) (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    (u₀ : RealBesovSpace n s p q) :
    ∃ (T : ℝ) (_ : 0 < T) (u : C(Icc (0 : ℝ) T, RealBesovSpace n s p q)),
      IsParabolicMildSolution hs hgt hF hF0 u₀ u ∧
      ∀ v : C(Icc (0 : ℝ) T, RealBesovSpace n s p q),
        IsParabolicMildSolution hs hgt hF hF0 u₀ v → v = u := by
  obtain ⟨C, hC_mono, hC0, hC⟩ := moser_realBesov_tame (n := n) (p := p) (q := q) hs hgt hF hF0
  obtain ⟨L, hL_mono, hL0, hL⟩ := moser_realBesov_lipschitz (n := n) (p := p) (q := q) hs hgt hF hF0
  set Ce : ℝ := ‖realBesovToCont s p q hgt‖
  set R : ℝ := 2 * ‖u₀‖ + 1
  have hR_pos : 0 < R := by have := norm_nonneg u₀; linarith
  set T : ℝ := 1 / (2 * (C (Ce * R) + L R + 1))
  have hden_pos : 0 < C (Ce * R) + L R + 1 := by
    have := hC0 (Ce * R); have := hL0 R; linarith
  have hT_pos : 0 < T := by positivity
  have hTC : T * C (Ce * R) ≤ 1 / 2 := by
    dsimp [T]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith [hL0 R]
  have hTL : T * L R ≤ 1 / 2 := by
    dsimp [T]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith [hC0 (Ce * R)]
  let B : Set (C(Icc (0 : ℝ) T, RealBesovSpace n s p q)) := { u | ‖u‖ ≤ R }
  have hB_closed : IsClosed B := isClosed_le continuous_norm continuous_const
  have : CompleteSpace B := hB_closed.completeSpace_coe
  let Φ := parabolicDuhamelMap hs hqt hgt hF hF0 u₀ hT_pos.le
  have hmaps : ∀ u ∈ B, Φ u ∈ B := fun u hu => by
    change ‖Φ u‖ ≤ R
    rw [ContinuousMap.norm_le _ hR_pos.le]
    intro t
    have hgu := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc u).mono (Icc_subset_Icc_right t.2.2))
    have hbd_g : ∀ τ ∈ Icc 0 t.1,
        ‖(realBesovComp hs hgt hF hF0 (extIcc u τ)).1‖ ≤ C (Ce * R) * R := fun τ hτ => by
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans t.2.2⟩
      have hun : ‖extIcc u τ‖ ≤ R := (norm_extIcc_le u hτT).trans hu
      have hlinf : ‖realBesovToCont s p q hgt (extIcc u τ)‖ ≤ Ce * R :=
        ((realBesovToCont s p q hgt).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hun (norm_nonneg _))
      exact (hC _).trans (mul_le_mul (hC_mono hlinf) hun (norm_nonneg _) (hC0 _))
    have h1 : ‖heatOpRealSelfCLM t.1 t.2.1 s p q u₀‖ ≤ ‖u₀‖ := by
      have := (ContinuousLinearMap.le_opNorm (heatOpRealSelfCLM t.1 t.2.1 s p q) u₀).trans
        (mul_le_mul_of_nonneg_right (norm_heatOpRealSelfCLM_le t.1 t.2.1 s p q) (norm_nonneg _))
      linarith
    have h2 : ‖duhamelSelfIntegralReal t.2.1 p q
        (fun τ => realBesovComp hs hgt hF hF0 (extIcc u τ)) hgu‖ ≤ T * (C (Ce * R) * R) := by
      have hI := norm_duhamelSelfIntegral_le t.2.1 p q
        (continuous_subtype_val.comp_continuousOn hgu) hbd_g
      exact hI.trans (mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg (hC0 _) hR_pos.le))
    calc ‖Φ u t‖ ≤ ‖heatOpRealSelfCLM t.1 t.2.1 s p q u₀‖ +
            ‖duhamelSelfIntegralReal t.2.1 p q
              (fun τ => realBesovComp hs hgt hF hF0 (extIcc u τ)) hgu‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + T * (C (Ce * R) * R) := add_le_add h1 h2
      _ ≤ ‖u₀‖ + (1 / 2) * R := by
          have : T * (C (Ce * R) * R) = (T * C (Ce * R)) * R := by ring
          rw [this]; linarith [mul_le_mul_of_nonneg_right hTC hR_pos.le]
      _ ≤ R := by dsimp [R]; linarith
  have hlip : ∀ u ∈ B, ∀ v ∈ B, ‖Φ u - Φ v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := fun u hu v hv => by
    rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))]
    intro t
    let gu : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc u τ)).1
    let gv : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc v τ)).1
    let gd : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc u τ) -
        realBesovComp hs hgt hF hF0 (extIcc v τ)).1
    have hgu := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc u).mono (Icc_subset_Icc_right t.2.2))
    have hgv := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc v).mono (Icc_subset_Icc_right t.2.2))
    have hgu' : ContinuousOn gu (Icc 0 t.1) := continuous_subtype_val.comp_continuousOn hgu
    have hgv' : ContinuousOn gv (Icc 0 t.1) := continuous_subtype_val.comp_continuousOn hgv
    have hgd' : ContinuousOn gd (Icc 0 t.1) :=
      continuous_subtype_val.comp_continuousOn (hgu.sub hgv)
    obtain ⟨Mu, hMu⟩ := (isCompact_Icc.image_of_continuousOn hgu.norm).bddAbove
    obtain ⟨Mv, hMv⟩ := (isCompact_Icc.image_of_continuousOn hgv.norm).bddAbove
    have hdiff_eq : (Φ u t - Φ v t).1 = duhamelSelfIntegral t.1 s p q gd := by
      change (heatOpRealSelfCLM t.1 t.2.1 s p q u₀).1 + duhamelSelfIntegral t.1 s p q gu -
        ((heatOpRealSelfCLM t.1 t.2.1 s p q u₀).1 + duhamelSelfIntegral t.1 s p q gv) = _
      rw [add_sub_add_left_eq_sub]
      unfold duhamelSelfIntegral
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_duhamelSelfIntegrand t.2.1 le_rfl p q hgu'
          (fun τ hτ => hMu ⟨τ, hτ, rfl⟩))
        (intervalIntegrable_duhamelSelfIntegrand t.2.1 le_rfl p q hgv'
          (fun τ hτ => hMv ⟨τ, hτ, rfl⟩))]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      unfold duhamelSelfIntegrand; split_ifs <;> simp [gu, gv, gd, map_sub]
    have hbd_d : ∀ τ ∈ Icc 0 t.1, ‖gd τ‖ ≤ L R * ‖u - v‖ := fun τ hτ => by
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans t.2.2⟩
      have hm : max ‖extIcc u τ‖ ‖extIcc v τ‖ ≤ R :=
        max_le ((norm_extIcc_le u hτT).trans hu) ((norm_extIcc_le v hτT).trans hv)
      have hd : ‖extIcc u τ - extIcc v τ‖ ≤ ‖u - v‖ := by
        simp only [extIcc, dite_eq_left hτT]
        exact ContinuousMap.norm_coe_le_norm (u - v) ⟨τ, hτT⟩
      exact (hL _ _).trans (mul_le_mul (hL_mono hm) hd (norm_nonneg _) (hL0 R))
    calc ‖Φ u t - Φ v t‖ = ‖(Φ u t - Φ v t).1‖ := rfl
      _ ≤ t.1 * (L R * ‖u - v‖) := by
          rw [hdiff_eq]
          exact norm_duhamelSelfIntegral_le t.2.1 p q hgd' hbd_d
      _ ≤ (T * L R) * ‖u - v‖ := by
          have := mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg (hL0 R) (norm_nonneg (u - v)))
          linarith
      _ ≤ (1 / 2) * ‖u - v‖ := mul_le_mul_of_nonneg_right hTL (norm_nonneg _)
  let ΦB : B → B := fun u => ⟨Φ u.1, hmaps u.1 u.2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) ΦB :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => by
      simpa [ΦB, Subtype.dist_eq, dist_eq_norm] using hlip u.1 u.2 v.1 v.2⟩
  obtain ⟨⟨u, huB⟩, hfix, _⟩ := hcontr.exists_fixedPoint ⟨0, by
    change ‖(0 : C(Icc (0 : ℝ) T, RealBesovSpace n s p q))‖ ≤ R; simp [hR_pos.le]⟩
    (edist_ne_top _ _)
  have hu_sol : IsParabolicMildSolution hs hgt hF hF0 u₀ u := fun t => by
    have := congrArg (fun x : B => x.1 t) hfix.symm
    exact this
  exact ⟨T, hT_pos, u, hu_sol, fun v hv => parabolic_mild_unique hs hgt hF hF0 u₀ hv hu_sol⟩

/-- **A priori `L^∞` continuation criterion**: if `‖u(t)‖_{L^∞} ≤ M` on `[0, T]`, then
`‖u(t)‖_{B^s_{p,q}} ≤ ‖u₀‖ exp(C(M) t)` and `u` extends to a mild solution on `[0, T + δ]`. -/
theorem parabolic_linfty_continuation {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqt : q ≠ ⊤) (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    (u₀ : RealBesovSpace n s p q) {T M : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, RealBesovSpace n s p q))
    (hu : IsParabolicMildSolution hs hgt hF hF0 u₀ u)
    (hlinf : ∀ t : Icc (0 : ℝ) T, ‖realBesovToCont s p q hgt (u t)‖ ≤ M) :
    (∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ t : Icc (0 : ℝ) T, ‖u t‖ ≤ ‖u₀‖ * Real.exp (C M * t.1)) ∧
    ∃ (δ : ℝ) (_ : 0 < δ) (uExt : C(Icc (0 : ℝ) (T + δ), RealBesovSpace n s p q)),
      IsParabolicMildSolution hs hgt hF hF0 u₀ uExt ∧
      ∀ t : Icc (0 : ℝ) T, uExt ⟨t.1, ⟨t.2.1, by linarith [t.2.2]⟩⟩ = u t := by
  obtain ⟨C, hC_mono, hC0, hC⟩ := moser_realBesov_tame (n := n) (p := p) (q := q) hs hgt hF hF0
  have hapriori : ∀ t : Icc (0 : ℝ) T, ‖u t‖ ≤ ‖u₀‖ * Real.exp (C M * t.1) := by
    let φ : ℝ → ℝ := fun t => ‖extIcc u t‖
    have hcont : ContinuousOn φ (Icc 0 T) := (continuousOn_extIcc u).norm
    have hineq : ∀ t ∈ Icc 0 T, φ t ≤ ‖u₀‖ + C M * ∫ τ in (0 : ℝ)..t, φ τ := fun t ht => by
      let gu : ℝ → BesovSpace n s p q :=
        fun r => (realBesovComp hs hgt hF hF0 (extIcc u r)).1
      have hgu := continuousOn_realBesovComp hs hgt hF hF0
        ((continuousOn_extIcc u).mono (Icc_subset_Icc_right ht.2))
      have hgu' : ContinuousOn gu (Icc 0 t) := continuous_subtype_val.comp_continuousOn hgu
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc.image_of_continuousOn hgu.norm).bddAbove
      have hint := intervalIntegrable_duhamelSelfIntegrand ht.1 le_rfl p q hgu'
        (fun τ hτ => hMg ⟨τ, hτ, rfl⟩)
      have hsol := hu ⟨t, ht⟩
      simp only [φ, extIcc, dite_eq_left ht]
      rw [hsol]
      have h1 : ‖heatOpRealSelfCLM t ht.1 s p q u₀‖ ≤ ‖u₀‖ := by
        have := (ContinuousLinearMap.le_opNorm (heatOpRealSelfCLM t ht.1 s p q) u₀).trans
          (mul_le_mul_of_nonneg_right (norm_heatOpRealSelfCLM_le t ht.1 s p q) (norm_nonneg _))
        linarith
      have h2 : ‖duhamelSelfIntegralReal ht.1 p q
            (fun τ => realBesovComp hs hgt hF hF0 (extIcc u τ)) hgu‖ ≤
          C M * ∫ τ in (0 : ℝ)..t, ‖extIcc u τ‖ := by
        calc ‖∫ τ in (0 : ℝ)..t, duhamelSelfIntegrand t s p q gu τ‖
            ≤ ∫ τ in (0 : ℝ)..t, ‖duhamelSelfIntegrand t s p q gu τ‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ τ in (0 : ℝ)..t, C M * ‖extIcc u τ‖ := by
              refine intervalIntegral.integral_mono_on ht.1 hint.norm
                ((hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
                  |>.const_mul _) fun τ hτ => ?_
              have hnn : 0 ≤ t - τ := by linarith [hτ.2]
              simp only [duhamelSelfIntegrand, dite_eq_left hnn]
              have h1' := (ContinuousLinearMap.le_opNorm
                  (heatOpBesovSelfCLM (t - τ) hnn s p q) (gu τ)).trans
                (mul_le_mul_of_nonneg_right (norm_heatOpBesovSelfCLM_le (t - τ) hnn s p q)
                  (norm_nonneg _))
              rw [one_mul] at h1'
              have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
              exact h1'.trans ((hC _).trans (mul_le_mul_of_nonneg_right
                (hC_mono (by
                  dsimp only [extIcc]; rw [dite_eq_left hτT]; exact hlinf ⟨τ, hτT⟩))
                (norm_nonneg _)))
          _ = C M * ∫ τ in (0 : ℝ)..t, ‖extIcc u τ‖ := intervalIntegral.integral_const_mul _ _
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    intro t
    have hgr := gronwall_integral_le (norm_nonneg u₀) (hC0 M) hcont
      (fun _ _ => norm_nonneg _) hineq t.1 t.2
    dsimp only [φ, extIcc] at hgr
    rwa [dite_eq_left t.2] at hgr
  refine ⟨⟨C, hC_mono, hC0, hapriori⟩, ?_⟩
  obtain ⟨δ, hδ, w, hw, _⟩ := parabolic_local_wellposed hs hqt hgt hF hF0 (u ⟨T, ⟨hT, le_rfl⟩⟩)
  let uExtFun : Icc (0 : ℝ) (T + δ) → RealBesovSpace n s p q := fun t =>
    if h : t.1 ≤ T then u ⟨t.1, ⟨t.2.1, h⟩⟩
    else w ⟨t.1 - T, ⟨by linarith, by linarith [t.2.2]⟩⟩
  have huExt_cont : Continuous uExtFun := by
    let clampT : Icc (0 : ℝ) (T + δ) → Icc (0 : ℝ) T :=
      fun t => ⟨min t.1 T, ⟨le_min t.2.1 hT, min_le_right _ _⟩⟩
    let clampW : Icc (0 : ℝ) (T + δ) → Icc (0 : ℝ) δ :=
      fun t => ⟨max (t.1 - T) 0, ⟨le_max_right _ _, max_le (by linarith [t.2.2]) hδ.le⟩⟩
    have hclampT : Continuous clampT :=
      (continuous_subtype_val.min continuous_const).subtype_mk _
    have hclampW : Continuous clampW :=
      ((continuous_subtype_val.sub continuous_const).max continuous_const).subtype_mk _
    have hw0 : w ⟨0, ⟨le_rfl, hδ.le⟩⟩ = u ⟨T, ⟨hT, le_rfl⟩⟩ :=
      Subtype.ext (BesovSpace.ext (by
        have h := congrArg (fun x : RealBesovSpace n s p q => x.1.toDist)
          (hw ⟨0, ⟨le_rfl, hδ.le⟩⟩)
        rw [Submodule.coe_add, BesovSpace.add_toDist] at h
        simpa [heatOpRealSelfCLM, heatOpBesovSelfCLM, heatOp_zero,
          duhamelSelfIntegralReal, duhamelSelfIntegral] using h))
    have h1 : ContinuousOn uExtFun {t : Icc (0 : ℝ) (T + δ) | t.1 ≤ T} :=
      (u.continuous.comp hclampT).continuousOn.congr fun t ht => by
        have htT : t.1 ≤ T := ht
        dsimp only [uExtFun, clampT, Function.comp_apply]
        rw [dite_eq_left htT]
        exact congrArg u (Subtype.ext (min_eq_left htT).symm)
    have h2 : ContinuousOn uExtFun {t : Icc (0 : ℝ) (T + δ) | T ≤ t.1} :=
      (w.continuous.comp hclampW).continuousOn.congr fun t ht => by
        have hTt : T ≤ t.1 := ht
        dsimp only [uExtFun, clampW, Function.comp_apply]
        by_cases heq : t.1 = T
        · rw [dite_eq_left heq.le]
          have h1' : (⟨t.1, ⟨t.2.1, heq.le⟩⟩ : Icc 0 T) = ⟨T, ⟨hT, le_rfl⟩⟩ := Subtype.ext heq
          have h2' : (⟨max (t.1 - T) 0, ⟨le_max_right _ _,
              max_le (by linarith [t.2.2]) hδ.le⟩⟩ : Icc 0 δ) = ⟨0, ⟨le_rfl, hδ.le⟩⟩ :=
            Subtype.ext (by change max (t.1 - T) 0 = 0; rw [heq, sub_self, max_self])
          rw [h1', h2', hw0]
        · have hnot : ¬(t.1 ≤ T) := by linarith [lt_of_le_of_ne hTt (Ne.symm heq)]
          rw [dite_eq_right hnot]
          exact congrArg w (Subtype.ext (max_eq_left (sub_nonneg.mpr hTt)).symm)
    rw [continuous_iff_continuousAt]
    intro t
    by_cases hlt : t.1 < T
    · exact (h1.continuousWithinAt hlt.le).continuousAt
        (by
          have hmem : Iic T ∈ 𝓝 t.1 := Iic_mem_nhds hlt
          filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hmem] with x hx
          exact hx)
    · by_cases hgt' : T < t.1
      · exact (h2.continuousWithinAt hgt'.le).continuousAt
          (by
            have hmem : Ici T ∈ 𝓝 t.1 := Ici_mem_nhds hgt'
            filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hmem] with x hx
            exact hx)
      · have heq : t.1 = T := le_antisymm (not_lt.mp hgt') (not_lt.mp hlt)
        rw [ContinuousAt, ← nhdsWithin_univ]
        have huniv : (Set.univ : Set (Icc (0 : ℝ) (T + δ))) =
            {x | x.1 ≤ T} ∪ {x | T ≤ x.1} := by ext x; simp [le_total]
        rw [huniv, nhdsWithin_union, tendsto_sup]
        exact ⟨h1.continuousWithinAt heq.le, h2.continuousWithinAt heq.symm.le⟩
  let uExt : C(Icc (0 : ℝ) (T + δ), RealBesovSpace n s p q) := ⟨uExtFun, huExt_cont⟩
  refine ⟨δ, hδ, uExt, fun t => ?_, fun t => by simp [uExt, uExtFun, t.2.2]⟩
  apply Subtype.ext; apply BesovSpace.ext
  rw [Submodule.coe_add, BesovSpace.add_toDist]
  by_cases htT : t.1 ≤ T
  · have hu_t := congrArg (fun x : RealBesovSpace n s p q => x.1.toDist) (hu ⟨t.1, ⟨t.2.1, htT⟩⟩)
    rw [Submodule.coe_add, BesovSpace.add_toDist] at hu_t
    dsimp only [uExt, uExtFun, ContinuousMap.coe_mk]
    rw [dite_eq_left htT, hu_t]
    congr 1
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    let g1 : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc u τ)).1
    let g2 : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc uExt τ)).1
    have hg1 := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc u).mono (Icc_subset_Icc_right htT))
    have hg2 := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc uExt).mono (Icc_subset_Icc_right t.2.2))
    have hg1' : ContinuousOn g1 (Icc 0 t.1) := continuous_subtype_val.comp_continuousOn hg1
    have hg2' : ContinuousOn g2 (Icc 0 t.1) := continuous_subtype_val.comp_continuousOn hg2
    obtain ⟨M1, hM1⟩ := (isCompact_Icc.image_of_continuousOn hg1.norm).bddAbove
    obtain ⟨M2, hM2⟩ := (isCompact_Icc.image_of_continuousOn hg2.norm).bddAbove
    change PeriodicDist.fourierCoeff n (duhamelSelfIntegral t.1 s p q g1).toDist m =
      PeriodicDist.fourierCoeff n (duhamelSelfIntegral t.1 s p q g2).toDist m
    rw [fourierCoeff_duhamelSelfIntegral t.2.1 p q hg1' (fun τ hτ => hM1 ⟨τ, hτ, rfl⟩) m,
      fourierCoeff_duhamelSelfIntegral t.2.1 p q hg2' (fun τ hτ => hM2 ⟨τ, hτ, rfl⟩) m]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le t.2.1] at hτ
    have hτT : τ ≤ T := hτ.2.trans htT
    have hτ1 : τ ∈ Icc 0 T := ⟨hτ.1, hτT⟩
    have hτ2 : τ ∈ Icc 0 (T + δ) := ⟨hτ.1, by linarith⟩
    dsimp only [g1, g2, extIcc, uExt, uExtFun, ContinuousMap.coe_mk]
    rw [dite_eq_left hτ1, dite_eq_left hτ2, dite_eq_left hτT]
  · push Not at htT
    have hw_t := congrArg (fun x : RealBesovSpace n s p q => x.1.toDist)
      (hw ⟨t.1 - T, ⟨by linarith, by linarith [t.2.2]⟩⟩)
    rw [Submodule.coe_add, BesovSpace.add_toDist] at hw_t
    have hu_T := congrArg (fun x : RealBesovSpace n s p q => x.1.toDist) (hu ⟨T, ⟨hT, le_rfl⟩⟩)
    rw [Submodule.coe_add, BesovSpace.add_toDist] at hu_T
    dsimp only [uExt, uExtFun, ContinuousMap.coe_mk]
    rw [dite_eq_right (not_le.mpr htT), hw_t]
    change heatOp (t.1 - T) _ (u ⟨T, ⟨hT, le_rfl⟩⟩).1.toDist + _ =
      heatOp t.1 t.2.1 u₀.1.toDist + _
    change (u ⟨T, ⟨hT, le_rfl⟩⟩).1.toDist = heatOp T hT u₀.1.toDist + _ at hu_T
    have hh : heatOp (t.1 - T) (sub_nonneg.mpr htT.le) (heatOp T hT u₀.1.toDist) =
        heatOp t.1 t.2.1 u₀.1.toDist := by
      rw [← heatOp_add (sub_nonneg.mpr htT.le) hT]
      exact (PeriodicDist.distFourierEquiv n).injective (by
        ext m; simp [show (t.1 - T) + T = t.1 by ring])
    rw [hu_T, map_add, hh, add_assoc]
    congr 1
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    let gu : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc u τ)).1
    let gw : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc w τ)).1
    let ge : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc uExt τ)).1
    have hg_u := continuousOn_realBesovComp hs hgt hF hF0 (continuousOn_extIcc u)
    have hg_w := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc w).mono (Icc_subset_Icc_right (by linarith [t.2.2] : t.1 - T ≤ δ)))
    have hg_e := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc uExt).mono (Icc_subset_Icc_right t.2.2))
    have hg_u' : ContinuousOn gu (Icc 0 T) := continuous_subtype_val.comp_continuousOn hg_u
    have hg_w' : ContinuousOn gw (Icc 0 (t.1 - T)) := continuous_subtype_val.comp_continuousOn hg_w
    have hg_e' : ContinuousOn ge (Icc 0 t.1) := continuous_subtype_val.comp_continuousOn hg_e
    obtain ⟨Mu, hMu⟩ := (isCompact_Icc.image_of_continuousOn hg_u.norm).bddAbove
    obtain ⟨Mw, hMw⟩ := (isCompact_Icc.image_of_continuousOn hg_w.norm).bddAbove
    obtain ⟨Me, hMe⟩ := (isCompact_Icc.image_of_continuousOn hg_e.norm).bddAbove
    have hf_cont : ContinuousOn (fun τ : ℝ => (heatWeight (t.1 - τ) m : ℂ) *
        PeriodicDist.fourierCoeff n (ge τ).toDist m) (Icc 0 t.1) :=
      (Continuous.continuousOn (by unfold heatWeight; fun_prop)).mul
        ((fourierCoeffBesovCLM s p q m).continuous.comp_continuousOn hg_e')
    change PeriodicDist.fourierCoeff n
        (heatOp (t.1 - T) _ (duhamelSelfIntegral T s p q gu).toDist) m +
      PeriodicDist.fourierCoeff n (duhamelSelfIntegral (t.1 - T) s p q gw).toDist m =
      PeriodicDist.fourierCoeff n (duhamelSelfIntegral t.1 s p q ge).toDist m
    rw [fourierCoeff_heatOp,
      fourierCoeff_duhamelSelfIntegral hT p q hg_u' (fun τ hτ => hMu ⟨τ, hτ, rfl⟩) m,
      fourierCoeff_duhamelSelfIntegral (by linarith) p q hg_w' (fun τ hτ => hMw ⟨τ, hτ, rfl⟩) m,
      fourierCoeff_duhamelSelfIntegral t.2.1 p q hg_e' (fun τ hτ => hMe ⟨τ, hτ, rfl⟩) m,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Icc_subset_Icc_right htT.le)).intervalIntegrable_of_Icc hT)
        ((hf_cont.mono (Icc_subset_Icc_left hT)).intervalIntegrable_of_Icc htT.le)]
    congr 1
    · refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le hT] at hτ
      have hτe : τ ∈ Icc 0 (T + δ) := ⟨hτ.1, by linarith [hτ.2]⟩
      rw [← mul_assoc, ← Complex.ofReal_mul, ← heatWeight_add,
        show (t.1 - T) + (T - τ) = t.1 - τ by ring]
      dsimp only [gu, ge, extIcc, uExt, uExtFun, ContinuousMap.coe_mk]
      rw [dite_eq_left hτ, dite_eq_left hτe, dite_eq_left hτ.2]
    · have hshift := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t.1 - T)
        (f := fun τ => (heatWeight (t.1 - τ) m : ℂ) *
          PeriodicDist.fourierCoeff n (ge τ).toDist m) T
      rw [zero_add, sub_add_cancel] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hmem => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hmem
      have hpos : 0 < τ := hmem.1
      have hτw : τ ∈ Icc 0 δ := ⟨hpos.le, by linarith [hmem.2, t.2.2]⟩
      have hτe : τ + T ∈ Icc 0 (T + δ) := ⟨by linarith, by linarith [hmem.2, t.2.2]⟩
      have hnot : ¬(τ + T ≤ T) := by linarith
      rw [show t.1 - T - τ = t.1 - (τ + T) by ring]
      dsimp only [gw, ge, extIcc, uExt, uExtFun, ContinuousMap.coe_mk]
      rw [dite_eq_left hτw, dite_eq_left hτe, dite_eq_right hnot]
      exact congrArg (fun x => (heatWeight (t.1 - (τ + T)) m : ℂ) *
        PeriodicDist.fourierCoeff n (realBesovComp hs hgt hF hF0 (w x)).1.toDist m)
        (Subtype.ext (add_sub_cancel_right τ T).symm)

end SemilinearParabolic

/-! ### 3. Instant `C^∞(𝕋ⁿ)` smoothing and capstone Theorem 5.4 -/

section InstantSmoothingAndCapstone

private theorem parabolic_bootstrap_step {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    (u₀ : RealBesovSpace n s p q) {T : ℝ}
    (u : C(Icc (0 : ℝ) T, RealBesovSpace n s p q))
    (hu : IsParabolicMildSolution hs hgt hF hF0 u₀ u) :
    ∀ k : ℕ, ∀ δ : ℝ, ∀ (hδ : 0 < δ), δ ≤ T →
      ∃ uk : C(Icc δ T, RealBesovSpace n (s + (k : ℝ)) p q),
        ∀ t : Icc δ T, (uk t).1.toDist = (u ⟨t.1, ⟨by linarith [hδ, t.2.1], t.2.2⟩⟩).1.toDist := by
  intro k
  induction k with
  | zero =>
    intro δ hδ _
    have h0_eq : s + ((0 : ℕ) : ℝ) = s := by simp
    refine ⟨⟨fun t => ⟨besovCastS h0_eq.symm p q (u ⟨t.1, ⟨by linarith [hδ, t.2.1], t.2.2⟩⟩).1,
        by
          change IsRealDist _
          rw [besovCastS_toDist]
          exact (u ⟨t.1, ⟨by linarith [hδ, t.2.1], t.2.2⟩⟩).2⟩,
      Continuous.subtype_mk ((besovCastS h0_eq.symm p q).continuous.comp
        (continuous_subtype_val.comp (u.continuous.comp
          (continuous_subtype_val.subtype_mk fun t : Icc δ T =>
            ⟨by linarith [hδ, t.2.1], t.2.2⟩))))
        (fun t => by
          change IsRealDist (besovCastS h0_eq.symm p q
            (u ⟨t.1, ⟨by linarith [hδ, t.2.1], t.2.2⟩⟩).1).toDist
          rw [besovCastS_toDist]
          exact (u ⟨t.1, ⟨by linarith [hδ, t.2.1], t.2.2⟩⟩).2)⟩,
      fun t => by simp [besovCastS_toDist]⟩
  | succ k ih =>
    intro δ hδ hδT
    obtain ⟨uk, huk⟩ := ih (δ / 2) (half_pos hδ) (by linarith)
    let sk : ℝ := s + (k : ℝ)
    have hsk_pos : 0 < sk := by dsimp [sk]; positivity
    have hsk_gt : (n : ℝ) * p⁻¹.toReal < sk := by dsimp [sk]; linarith
    have heq_s : sk + 1 = s + ((k + 1 : ℕ) : ℝ) := by dsimp [sk]; push_cast; ring
    let gk : ℝ → RealBesovSpace n sk p q := fun τ =>
      realBesovComp hsk_pos hsk_gt hF hF0 (extIcc uk (τ + δ / 2))
    have hgk_cont : ContinuousOn gk (Icc 0 (T - δ / 2)) :=
      continuousOn_realBesovComp hsk_pos hsk_gt hF hF0
        ((continuousOn_extIcc uk).comp (continuous_id.add continuous_const).continuousOn
          fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc.image_of_continuousOn hgk_cont.norm).bddAbove
    have hMg0 : 0 ≤ max Mg 0 := le_max_right _ _
    have hgk_bd : ∀ τ ∈ Icc 0 (T - δ / 2), ‖(gk τ).1‖ ≤ max Mg 0 := fun τ hτ =>
      (hMg ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
    let v1 : ℝ → BesovSpace n (sk + 1) p q := fun t =>
      if h : 0 < t - δ / 2 then
        heatOpBesovCLM (t - δ / 2) h sk zero_le_one p q (uk ⟨δ / 2, ⟨le_rfl, by linarith⟩⟩).1
      else 0
    have hv1_cont : ContinuousOn v1 (Icc δ T) := by
      have hc := (continuousOn_heatOpBesovCLM (n := n) sk zero_le_one p q).comp
        (s := Icc δ T) (continuous_id.sub continuous_const).continuousOn fun t ht =>
          show 0 < t - δ / 2 by linarith [hδ, ht.1]
      exact (hc.clm_apply (continuousOn_const
          (c := (uk ⟨δ / 2, ⟨le_rfl, by linarith⟩⟩).1))).congr fun t ht => by
        have ht_pos : 0 < t - δ / 2 := by linarith [hδ, ht.1]
        simp only [v1, Function.comp_apply, Pi.sub_apply, id_eq, dite_eq_left ht_pos]
    let v2 : ℝ → BesovSpace n (sk + 1) p q := fun t =>
      duhamelIntegral (t - δ / 2) sk 1 zero_le_one p q (fun τ => (gk τ).1)
    have hv2_cont : ContinuousOn v2 (Icc δ T) :=
      (continuousOn_duhamelIntegral (by linarith : 0 ≤ T - δ / 2) zero_le_one (by norm_num) p q
        hMg0 (continuous_subtype_val.comp_continuousOn hgk_cont) hgk_bd).comp
        (continuous_id.sub continuous_const).continuousOn fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hreal : ∀ t : Icc δ T, IsRealDist (v1 t.1 + v2 t.1).toDist := fun t => by
      have hpos : 0 < t.1 - δ / 2 := by linarith [t.2.1]
      refine (realBesovSubmodule n (sk + 1) p q).add_mem ?_ ?_
      · change IsRealDist (v1 t.1).toDist
        simp only [v1, dite_eq_left hpos, heatOpBesovCLM_toDist]
        exact isRealDist_heatOp (t.1 - δ / 2) hpos.le (uk ⟨δ / 2, ⟨le_rfl, by linarith⟩⟩).2
      · change IsRealDist (v2 t.1).toDist
        exact isRealDist_duhamelIntegral hpos.le zero_le_one (by norm_num) p q hMg0
          (continuous_subtype_val.comp_continuousOn
            (hgk_cont.mono (Icc_subset_Icc_right (by linarith [t.2.2]))))
          (fun τ hτ => hgk_bd τ ⟨hτ.1, by linarith [hτ.2, t.2.2]⟩)
          (fun τ _ => (gk τ).2)
    let uk1 : C(Icc δ T, RealBesovSpace n (s + ((k + 1 : ℕ) : ℝ)) p q) :=
      ⟨fun t => ⟨besovCastS heq_s p q (v1 t.1 + v2 t.1),
          by change IsRealDist _; rw [besovCastS_toDist]; exact hreal t⟩,
       Continuous.subtype_mk ((besovCastS heq_s p q).continuous.comp
         ((hv1_cont.add hv2_cont).comp_continuous continuous_subtype_val fun t => t.2))
         (fun t => by
           change IsRealDist (besovCastS heq_s p q (v1 t.1 + v2 t.1)).toDist
           rw [besovCastS_toDist]; exact hreal t)⟩
    refine ⟨uk1, fun t => ?_⟩
    have hpos : 0 < t.1 - δ / 2 := by linarith [t.2.1]
    have ht0_le : δ / 2 ≤ t.1 := by linarith [t.2.1]
    change (besovCastS heq_s p q (v1 t.1 + v2 t.1)).toDist = _
    rw [besovCastS_toDist, BesovSpace.add_toDist]
    simp only [v1, dite_eq_left hpos, heatOpBesovCLM_toDist, v2]
    have huk_d : (uk ⟨δ / 2, ⟨le_rfl, by linarith⟩⟩).1.toDist =
        (u ⟨δ / 2, ⟨by linarith, by linarith⟩⟩).1.toDist :=
      huk ⟨δ / 2, ⟨le_rfl, by linarith⟩⟩
    rw [huk_d]
    have hu_t := congrArg (fun x : RealBesovSpace n s p q => x.1.toDist)
      (hu ⟨t.1, ⟨by linarith [t.2.1], t.2.2⟩⟩)
    rw [Submodule.coe_add, BesovSpace.add_toDist] at hu_t
    have hu_d := congrArg (fun x : RealBesovSpace n s p q => x.1.toDist)
      (hu ⟨δ / 2, ⟨by linarith, by linarith⟩⟩)
    rw [Submodule.coe_add, BesovSpace.add_toDist] at hu_d
    change (u ⟨t.1, ⟨by linarith [t.2.1], t.2.2⟩⟩).1.toDist =
      heatOp t.1 (by linarith [t.2.1]) u₀.1.toDist + _ at hu_t
    change (u ⟨δ / 2, ⟨by linarith, by linarith⟩⟩).1.toDist =
      heatOp (δ / 2) (by linarith) u₀.1.toDist + _ at hu_d
    have hh : heatOp (t.1 - δ / 2) hpos.le (heatOp (δ / 2) (by linarith) u₀.1.toDist) =
        heatOp t.1 (by linarith [t.2.1]) u₀.1.toDist := by
      rw [← heatOp_add hpos.le (by linarith)]
      exact (PeriodicDist.distFourierEquiv n).injective (by
        ext m; simp [show (t.1 - δ / 2) + δ / 2 = t.1 by ring])
    rw [hu_t, hu_d, map_add, hh, add_assoc]
    congr 1
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    let gu : ℝ → BesovSpace n s p q :=
      fun τ => (realBesovComp hs hgt hF hF0 (extIcc u τ)).1
    let gkb : ℝ → BesovSpace n sk p q := fun τ => (gk τ).1
    have hg_u := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc u).mono (Icc_subset_Icc_right t.2.2))
    have hg_d := continuousOn_realBesovComp hs hgt hF hF0
      ((continuousOn_extIcc u).mono (Icc_subset_Icc_right (by linarith : δ / 2 ≤ T)))
    have hg_u' : ContinuousOn gu (Icc 0 t.1) := continuous_subtype_val.comp_continuousOn hg_u
    have hg_d' : ContinuousOn gu (Icc 0 (δ / 2)) := continuous_subtype_val.comp_continuousOn hg_d
    have hgk' : ContinuousOn gkb (Icc 0 (t.1 - δ / 2)) :=
      continuous_subtype_val.comp_continuousOn
        (hgk_cont.mono (Icc_subset_Icc_right (by linarith [t.2.2])))
    obtain ⟨Mu, hMu⟩ := (isCompact_Icc.image_of_continuousOn hg_u.norm).bddAbove
    obtain ⟨Md, hMd⟩ := (isCompact_Icc.image_of_continuousOn hg_d.norm).bddAbove
    have hf_cont : ContinuousOn (fun τ : ℝ => (heatWeight (t.1 - τ) m : ℂ) *
        PeriodicDist.fourierCoeff n (gu τ).toDist m) (Icc 0 t.1) :=
      (Continuous.continuousOn (by unfold heatWeight; fun_prop)).mul
        ((fourierCoeffBesovCLM s p q m).continuous.comp_continuousOn hg_u')
    change PeriodicDist.fourierCoeff n (heatOp (t.1 - δ / 2) _
        (duhamelSelfIntegral (δ / 2) s p q gu).toDist) m +
      PeriodicDist.fourierCoeff n (duhamelIntegral (t.1 - δ / 2) sk 1 zero_le_one p q gkb).toDist m
      = PeriodicDist.fourierCoeff n (duhamelSelfIntegral t.1 s p q gu).toDist m
    rw [fourierCoeff_heatOp,
      fourierCoeff_duhamelSelfIntegral (by linarith) p q hg_d' (fun τ hτ => hMd ⟨τ, hτ, rfl⟩) m,
      fourierCoeff_duhamelIntegral hpos.le zero_le_one (by norm_num) p q hMg0 hgk'
        (fun τ hτ => hgk_bd τ ⟨hτ.1, by linarith [hτ.2, t.2.2]⟩) m,
      fourierCoeff_duhamelSelfIntegral (by linarith) p q hg_u' (fun τ hτ => hMu ⟨τ, hτ, rfl⟩) m,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Icc_subset_Icc_right ht0_le)).intervalIntegrable_of_Icc (by linarith))
        ((hf_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc ht0_le)]
    congr 1
    · refine intervalIntegral.integral_congr fun τ _ => ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, ← heatWeight_add,
        show (t.1 - δ / 2) + (δ / 2 - τ) = t.1 - τ by ring]
    · have hshift := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t.1 - δ / 2)
        (f := fun τ => (heatWeight (t.1 - τ) m : ℂ) *
          PeriodicDist.fourierCoeff n (gu τ).toDist m) (δ / 2)
      rw [zero_add, sub_add_cancel] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le hpos.le] at hτ
      have hτ1 : τ + δ / 2 ∈ Icc (δ / 2) T := ⟨by linarith [hτ.1], by linarith [hτ.2, t.2.2]⟩
      have hτ2 : τ + δ / 2 ∈ Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2, t.2.2]⟩
      rw [show t.1 - δ / 2 - τ = t.1 - (τ + δ / 2) by ring]
      congr 2
      have hdist_eq : (extIcc uk (τ + δ / 2)).1.toDist = (extIcc u (τ + δ / 2)).1.toDist := by
        simp only [extIcc, dite_eq_left hτ1, dite_eq_left hτ2]
        exact huk ⟨τ + δ / 2, hτ1⟩
      -- `compDist` depends only on the `L^∞` class determined by the distribution!
      have hlp_eq : realBesovToLp sk p q hsk_gt (extIcc uk (τ + δ / 2)) =
          realBesovToLp s p q hgt (extIcc u (τ + δ / 2)) := by
        have hC_eq : (⟨fun x => (realBesovToCont sk p q hsk_gt (extIcc uk (τ + δ / 2)) x : ℂ),
            Complex.continuous_ofReal.comp
              (realBesovToCont sk p q hsk_gt (extIcc uk (τ + δ / 2))).continuous⟩ :
            C(Torus n, ℂ)) =
          ⟨fun x => (realBesovToCont s p q hgt (extIcc u (τ + δ / 2)) x : ℂ),
            Complex.continuous_ofReal.comp
              (realBesovToCont s p q hgt (extIcc u (τ + δ / 2))).continuous⟩ := by
          apply continuousToDist_injective n
          rw [realBesovToCont_ofReal_eq, realBesovToCont_ofReal_eq,
            continuousToDist_besovAlgToContinuous, continuousToDist_besovAlgToContinuous, hdist_eq]
        have hcont_eq : realBesovToCont sk p q hsk_gt (extIcc uk (τ + δ / 2)) =
            realBesovToCont s p q hgt (extIcc u (τ + δ / 2)) := by
          ext x
          have hx := congrArg (fun f : C(Torus n, ℂ) => (f x).re) hC_eq
          simpa using hx
        unfold realBesovToLp; rw [hcont_eq]
      refine congrArg (PeriodicDist.fourierCoeff n) ?_
      change compDist _ _ (fun _ => realBesovToLp sk p q hsk_gt (extIcc uk (τ + δ / 2))) =
        compDist _ _ (fun _ => realBesovToLp s p q hgt (extIcc u (τ + δ / 2)))
      rw [hlp_eq]

/-- **Instant `C^∞(𝕋ⁿ)` smoothing**: every mild solution `u ∈ C([0, T], RealBesovSpace n s p q)`
is represented by a `C^∞` periodic function at every positive time `t ∈ (0, T]`. -/
theorem parabolic_instant_smoothing {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    (u₀ : RealBesovSpace n s p q) {T : ℝ}
    (u : C(Icc (0 : ℝ) T, RealBesovSpace n s p q))
    (hu : IsParabolicMildSolution hs hgt hF hF0 u₀ u) :
    ∀ t : Ioc (0 : ℝ) T, ∃ φ : SmoothPeriodic n,
      smoothToDist n φ = (u ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩).1.toDist := by
  intro t
  refine exists_smoothPeriodic_of_forall_memBesov (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) fun r => ?_
  let k : ℕ := Nat.ceil (max (r - s) 0) + 1
  obtain ⟨uk, huk⟩ := parabolic_bootstrap_step hs hgt hF hF0 u₀ u hu k t.1 t.2.1 t.2.2
  have hlt : r < s + (k : ℝ) := by
    have h1 : r - s ≤ (Nat.ceil (max (r - s) 0) : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    have h2 : (k : ℝ) = (Nat.ceil (max (r - s) 0) : ℝ) + 1 := by push_cast [k]; rfl
    linarith
  have hmem_k : MemBesov (s + (k : ℝ)) p q (u ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩).1.toDist := by
    rw [← huk ⟨t.1, ⟨le_rfl, t.2.2⟩⟩]
    exact (uk ⟨t.1, ⟨le_rfl, t.2.2⟩⟩).1.mem
  exact (besovNorm_lt_s hlt p (q₁ := q) (q₂ := q) (Fact.out : 1 ≤ q) (Fact.out : 1 ≤ q) _).trans_lt
    (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hmem_k)

/-- **Theorem 5.4 (`thm:book-parabolic-transport`)**:
1. Heat semigroup Besov smoothing (`1 ≤ p, q ≤ ∞`), Triebel–Lizorkin smoothing
   (`1 < p < ∞, 1 < q ≤ ∞`), operator-norm continuity on `(0, ∞)` (`1 ≤ p, q ≤ ∞`), and strong
   continuity at `0⁺` (`1 ≤ p ≤ ∞, 1 ≤ q < ∞`).
2. Semilinear parabolic PDE `∂_t u = Δ u + F(u)` on `RealBesovSpace n s p q`
   (`1 ≤ p ≤ ∞, 1 ≤ q < ∞, 0 < s, n / p < s, F ∈ C^∞(ℝ, ℝ), F 0 = 0`): local existence and global
   uniqueness, `L^∞` continuation criterion with exponential Besov bound, and instant `C^∞(𝕋ⁿ)`
   smoothing for every `t ∈ (0, T]`.
3. Rough-velocity transport `∂_t u + (v · ∇) u = f` (`r > 1, 1 - r < s < r`, real
   `v : Fin n → MetivierSpace n r`): zero-loss `H^s` energy estimate, Grönwall bound, and
   uniqueness. -/
theorem thm_parabolic_transport_pde (n : ℕ) :
    ((∀ {σ : ℝ}, 0 ≤ σ → ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
        ∀ (t : ℝ) (ht : 0 < t) (u : PeriodicDist n),
          besovNorm (s + σ) p q (heatOp t ht.le u) ≤
            ENNReal.ofReal (C * (1 + t ^ (-σ / 2))) * besovNorm s p q u) ∧
     (∀ {σ : ℝ}, 0 ≤ σ → ∀ {p : ℝ}, 1 < p → ∀ {q : ℝ≥0∞}, 1 < q →
        ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (t : ℝ) (ht : 0 < t) (u : PeriodicDist n),
          triebelLizorkinNorm (s + σ) (ENNReal.ofReal p) q (heatOp t ht.le u) ≤
            ENNReal.ofReal (C * (1 + t ^ (-σ / 2))) *
              triebelLizorkinNorm s (ENNReal.ofReal p) q u) ∧
     (∀ (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
        ContinuousOn (fun t : ℝ =>
          if ht : 0 < t then heatOpBesovCLM (n := n) t ht s hσ p q else 0) (Ioi 0)) ∧
     (∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], q ≠ ⊤ →
        ∀ u : BesovSpace n s p q,
          Tendsto (fun t : ℝ =>
            if ht : 0 ≤ t then heatOpBesovSelfCLM t ht s p q u else u) (𝓝[≥] 0) (𝓝 u))) ∧
    (∀ {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], q ≠ ⊤ →
      ∀ (hgt : (n : ℝ) * p⁻¹.toReal < s) {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0),
        (∀ u₀ : RealBesovSpace n s p q,
          ∃ (T : ℝ) (_ : 0 < T) (u : C(Icc (0 : ℝ) T, RealBesovSpace n s p q)),
            IsParabolicMildSolution hs hgt hF hF0 u₀ u ∧
            (∀ v : C(Icc (0 : ℝ) T, RealBesovSpace n s p q),
              IsParabolicMildSolution hs hgt hF hF0 u₀ v → v = u) ∧
            (∀ t : Ioc (0 : ℝ) T, ∃ φ : SmoothPeriodic n,
              smoothToDist n φ = (u ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩).1.toDist)) ∧
        (∀ (u₀ : RealBesovSpace n s p q) {T M : ℝ}, 0 ≤ T →
          ∀ (u : C(Icc (0 : ℝ) T, RealBesovSpace n s p q)),
          IsParabolicMildSolution hs hgt hF hF0 u₀ u →
          (∀ t : Icc (0 : ℝ) T, ‖realBesovToCont s p q hgt (u t)‖ ≤ M) →
          (∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
            ∀ t : Icc (0 : ℝ) T, ‖u t‖ ≤ ‖u₀‖ * Real.exp (C M * t.1)) ∧
          ∃ (δ : ℝ) (_ : 0 < δ) (uExt : C(Icc (0 : ℝ) (T + δ), RealBesovSpace n s p q)),
            IsParabolicMildSolution hs hgt hF hF0 u₀ uExt ∧
            ∀ t : Icc (0 : ℝ) T, uExt ⟨t.1, ⟨t.2.1, by linarith [t.2.2]⟩⟩ = u t)) ∧
    (∀ {r s : ℝ} (hr : 1 < r) (hs1 : 1 - r < s) (hs2 : s < r)
      {v : Fin n → MetivierSpace n r}, (∀ k : Fin n, IsRealDist (v k).toDist) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ w : VecSobolevHL2 n 1 (max s (s + 1)),
        |(inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) w)
          (transportOpSobolevCLM hr hs1 hs2 v w)).re| ≤
          C * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) w‖ ^ 2) ∧
      (∀ {T : ℝ} {u : ℝ → VecSobolevHL2 n 1 (max s (s + 1))},
        ContinuousOn (fun t => vecSobolevHL2Embed (le_max_left s (s + 1)) (u t)) (Icc 0 T) →
        (∀ t ∈ Ico 0 T,
          HasDerivWithinAt (fun τ => vecSobolevHL2Embed (le_max_left s (s + 1)) (u τ))
            (-transportOpSobolevCLM hr hs1 hs2 v (u t)) (Ici t) t) →
        vecSobolevHL2Embed (le_max_left s (s + 1)) (u 0) = 0 →
        ∀ t ∈ Icc 0 T, vecSobolevHL2Embed (le_max_left s (s + 1)) (u t) = 0)) :=
  ⟨⟨fun hσ => besovNorm_heatOp_le n hσ,
    fun hσ _ hp _ hq => triebelLizorkinNorm_heatOp_le n hσ hp hq,
    fun s _ hσ p q _ _ => continuousOn_heatOpBesovCLM s hσ p q,
    fun s p q _ _ hqt u => tendsto_heatOpBesovSelfCLM_zero s p q hqt u⟩,
   fun hs _ _ _ _ hqt hgt _ hF hF0 =>
     ⟨fun u₀ => by
        obtain ⟨T, hT, u, hu, huniq⟩ := parabolic_local_wellposed hs hqt hgt hF hF0 u₀
        exact ⟨T, hT, u, hu, huniq, parabolic_instant_smoothing hs hgt hF hF0 u₀ u hu⟩,
      fun u₀ _ _ hT u hu hlinf => parabolic_linfty_continuation hs hqt hgt hF hF0 u₀ hT u hu hlinf⟩,
   fun hr hs1 hs2 _ hv =>
     ⟨transportOp_energy_le hr hs1 hs2 hv,
      fun hcont hderiv h0 => transportOp_unique hr hs1 hs2 hv hcont hderiv h0⟩⟩

end InstantSmoothingAndCapstone

end BotgeAnalysis3Lean.Frontiers
