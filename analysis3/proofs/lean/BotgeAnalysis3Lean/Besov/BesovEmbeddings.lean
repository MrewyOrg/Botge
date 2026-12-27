/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.BesovSpace
public import BotgeAnalysis3Lean.LittlewoodPaley.Bernstein
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Sharp Besov Embeddings, Log-Convex Interpolation, and Rellich–Kondrachov Compactness

This module formalizes Theorem 2.2 (`thm:book-besov-embeddings`) of Analysis Book Three on
`𝕋ⁿ = UnitAddTorus (Fin n)` for all `s, s₀, s₁, s₂ : ℝ` and `1 ≤ p, p₁, p₂, q, q₁, q₂ ≤ ∞`:

1. **Scale and Sobolev–Besov embeddings**:
   * `besovEmbedQ`: `B^s_{p, q₁}(𝕋ⁿ) ↪ B^s_{p, q₂}(𝕋ⁿ)` for `q₁ ≤ q₂`.
   * `besovEmbedS`: `B^{s₁}_{p, q₁}(𝕋ⁿ) ↪ B^{s₂}_{p, q₂}(𝕋ⁿ)` for `s₂ < s₁`.
   * `besovEmbedSobolev`: `B^s_{p₁, q}(𝕋ⁿ) ↪ B^{s - n(1/p₁ - 1/p₂)}_{p₂, q}(𝕋ⁿ)` for `p₁ ≤ p₂`,
     proved via Bernstein's ball volume inequality (`Bernstein.bernstein_ball_volume`).
2. **Sharp endpoints**:
   * `besovZeroTopOneToContinuous` and `besovCriticalToContinuous`:
     `B^{n/p}_{p, 1}(𝕋ⁿ) ↪ B^0_{∞, 1}(𝕋ⁿ) ↪ C(𝕋ⁿ) ↪ L^∞(𝕋ⁿ)`.
   * `besovZeroOneToLp` and `lpToBesovZeroTop`:
     `B^0_{p, 1}(𝕋ⁿ) ↪ L^p(𝕋ⁿ) ↪ B^0_{p, ∞}(𝕋ⁿ)`.
3. **Log-convex interpolation**:
   * `besovNorm_interp` and `besovSpace_norm_interp`:
     `‖u‖_{B^s_{p, 1}} ≤ C(s₀, s₁, θ) ‖u‖_{B^{s₀}_{p, ∞}}^{1 - θ} ‖u‖_{B^{s₁}_{p, ∞}}^θ` for
     `s₀ < s₁`, `θ ∈ (0, 1)`, `s = (1 - θ) s₀ + θ s₁`.
4. **Rellich–Kondrachov compactness**:
   * `besovEmbedRellich` and `isCompactOperator_besovEmbedRellich`:
     `B^{s₁}_{p₁, q₁}(𝕋ⁿ) ↪ B^{s₂}_{p₂, q₂}(𝕋ⁿ)` is compact (`IsCompactOperator`) whenever
     `s₂ < s₁ - n * max 0 (1/p₁ - 1/p₂)`, proved via finite-rank truncations `S_N` and
     `DiscreteBesov.besovSeqNorm_tail_le`.
5. **Theorem 2.2**: `BotgeAnalysis3Lean.Besov.thm_besov_embeddings_compactness`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley

namespace BotgeAnalysis3Lean.Besov

/-! ### Continuous-map `L^∞` identity and Fourier support helpers -/

/-- For any continuous function `f : C(Torus n, ℂ)`, its `L^∞(𝕋ⁿ)` seminorm equals its supremum
norm `ENNReal.ofReal ‖f‖`. -/
theorem eLpNorm_top_continuousMap_eq {n : ℕ} (f : C(Torus n, ℂ)) :
    eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) = ENNReal.ofReal ‖f‖ := by
  apply le_antisymm
  · simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞))
      f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm f t)
  · have hpt : ∀ t : Torus n, ‖f t‖ₑ ≤ eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) := by
      intro t
      by_contra hlt
      push Not at hlt
      have hfin : eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) ≠ ∞ :=
        ne_top_of_lt (hlt.trans_le le_top)
      set r : ℝ := (eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n)).toReal
      have hr_lt : r < ‖f t‖ := by
        have hlt' := (ENNReal.toReal_lt_toReal hfin eNorm_lt_top.ne).mpr hlt
        rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hlt'
      let U : Set (Torus n) := {y : Torus n | r < ‖f y‖}
      have hU_open : IsOpen U := isOpen_lt continuous_const f.continuous.norm
      have hU_ne : U.Nonempty := ⟨t, hr_lt⟩
      have hU_pos : 0 < torusMeasure n U := hU_open.measure_pos (torusMeasure n) hU_ne
      have hae : ∀ᵐ y ∂(torusMeasure n),
          ‖f y‖ₑ ≤ eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) := by
        have h := ae_le_eLpNormEssSup (f := (f : Torus n → ℂ)) (μ := torusMeasure n)
        rwa [← eLpNorm_exponent_top f.continuous.aestronglyMeasurable] at h
      have hU_zero : torusMeasure n U = 0 := by
        rw [ae_iff] at hae
        refine measure_mono_null (fun y hy => ?_) hae
        simp only [Set.mem_ofPred_eq, not_le]
        rw [← ENNReal.ofReal_toReal hfin, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hy)).mpr hy
      exact hU_pos.ne' hU_zero
    have hfin : eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) ≠ ∞ :=
      ne_top_of_le_ne_top eNorm_lt_top.ne (by
        simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞)) (μ := torusMeasure n)
          f.continuous.aestronglyMeasurable
          (Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm f t))
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (ContinuousMap.norm_le f ENNReal.toReal_nonneg).mpr fun t => ?_
    have h1 := ENNReal.toReal_mono hfin (hpt t)
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1

/-- For any continuous `f : C(Torus n, ℂ)`, `⨆ t, ‖f t‖ₑ = ENNReal.ofReal ‖f‖`. -/
theorem iSup_eNorm_continuousMap_eq {n : ℕ} (f : C(Torus n, ℂ)) :
    (⨆ t : Torus n, ‖f t‖ₑ) = ENNReal.ofReal ‖f‖ := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm f t)
  · rw [← eLpNorm_top_continuousMap_eq f, eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    exact essSup_le_of_ae_le _ (Eventually.of_forall fun t => le_iSup (fun y => ‖f y‖ₑ) t)

/-- Fourier ball localization of `lpBlockSmooth j u` for every `j ≥ -1`:
`supp (Δ_j u)^ ⊆ {‖m‖ ≤ (8 / 3) * 2^j}` (with `(8 / 3) * 2^j ≥ 4 / 3 ≥ 1`). -/
theorem lpBlockSmooth_fourierCoeff_eq_zero_of_gt {n : ℕ} {j : ℤ} (hj : -1 ≤ j)
    (u : PeriodicDist n) {m : Freq n} (hm : (8 / 3 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc m‖) :
    (lpBlockSmooth j u).fourierCoeff m = 0 := by
  rw [fourierCoeff_lpBlockSmooth]
  have hzero : dyadicBump j (freqToEuc m) = 0 := by
    by_cases hj1 : j = -1
    · subst hj1
      have hge : (4 / 3 : ℝ) ≤ ‖freqToEuc m‖ := by norm_num at hm; linarith
      simpa [dyadicBump] using chi_eq_zero_of_norm_ge hge
    · exact dyadicBump_eq_zero_of_norm_ge (by omega : 0 ≤ j) hm.le
  rw [hzero, Complex.ofReal_zero, zero_mul]

/-- Continuous embedding `C(Torus n, ℂ) →L[ℂ] Lp ℂ p (torusMeasure n)` for `1 ≤ p ≤ ∞`. -/
def continuousToLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(Torus n, ℂ) →L[ℂ] Lp ℂ p (torusMeasure n) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (f.continuous.memLp_of_hasCompactSupport (p := p) (μ := torusMeasure n)
          (HasCompactSupport.of_compactSpace _)).toLp (f : Torus n → ℂ)
      map_add' := fun f g => by
        apply Lp.ext
        have hf := f.continuous.memLp_of_hasCompactSupport (p := p) (μ := torusMeasure n)
          (HasCompactSupport.of_compactSpace _)
        have hg := g.continuous.memLp_of_hasCompactSupport (p := p) (μ := torusMeasure n)
          (HasCompactSupport.of_compactSpace _)
        have hfg := (f + g).continuous.memLp_of_hasCompactSupport (p := p) (μ := torusMeasure n)
          (HasCompactSupport.of_compactSpace _)
        filter_upwards [MemLp.coeFn_toLp hfg, Lp.coeFn_add (hf.toLp _) (hg.toLp _),
          MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with t h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; rfl
      map_smul' := fun c f => by
        apply Lp.ext
        have hf := f.continuous.memLp_of_hasCompactSupport (p := p) (μ := torusMeasure n)
          (HasCompactSupport.of_compactSpace _)
        have hcf := (c • f).continuous.memLp_of_hasCompactSupport (p := p) (μ := torusMeasure n)
          (HasCompactSupport.of_compactSpace _)
        filter_upwards [MemLp.coeFn_toLp hcf, Lp.coeFn_smul c (hf.toLp _),
          MemLp.coeFn_toLp hf] with t h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; rfl }
    1 fun f => by
      have hf := f.continuous.memLp_of_hasCompactSupport (p := p) (μ := torusMeasure n)
        (HasCompactSupport.of_compactSpace _)
      change ‖hf.toLp (f : Torus n → ℂ)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hf)]
      have hle : eLpNorm (f : Torus n → ℂ) p (torusMeasure n) ≤ ENNReal.ofReal ‖f‖ := by
        simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := p) (μ := torusMeasure n)
          f.continuous.aestronglyMeasurable
          (Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm f t)
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (norm_nonneg f)] at htr

theorem continuousToLp_coeFn {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : C(Torus n, ℂ)) :
    (continuousToLp n p f : Torus n → ℂ) =ᵐ[torusMeasure n] f :=
  MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport (p := p) (μ := torusMeasure n)
    (HasCompactSupport.of_compactSpace _))

theorem continuousToLp_top_isometry (n : ℕ) (f : C(Torus n, ℂ)) :
    ‖continuousToLp n (∞ : ℝ≥0∞) f‖ = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (continuousToLp_coeFn f), eLpNorm_top_continuousMap_eq f,
    ENNReal.toReal_ofReal (norm_nonneg f)]

theorem continuousToLp_injective (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (continuousToLp n p) := fun f g h => by
  have hae : (f : Torus n → ℂ) =ᵐ[torusMeasure n] g :=
    (continuousToLp_coeFn f).symm.trans ((congrArg (fun x : Lp ℂ p (torusMeasure n) =>
      (x : Torus n → ℂ)) h) ▸ (continuousToLp_coeFn g))
  have hsub : ((f - g : C(Torus n, ℂ)) : Torus n → ℂ) =ᵐ[torusMeasure n] 0 :=
    hae.mono fun t ht => by simp [ht]
  have hnorm : ‖f - g‖ = 0 := by
    have h1 := eLpNorm_top_continuousMap_eq (f - g)
    rw [eLpNorm_congr_ae hsub, eLpNorm_zero] at h1
    have h2 := congrArg ENNReal.toReal h1.symm
    rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_zero] at h2
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Continuous distribution embedding `C(Torus n, ℂ) →ₗ[ℂ] PeriodicDist n`. -/
def continuousToDist (n : ℕ) : C(Torus n, ℂ) →ₗ[ℂ] PeriodicDist n :=
  (lpToDist n (∞ : ℝ≥0∞)).comp (continuousToLp n (∞ : ℝ≥0∞)).toLinearMap

theorem fourierCoeff_continuousToDist {n : ℕ} (f : C(Torus n, ℂ)) (m : Freq n) :
    PeriodicDist.fourierCoeff n (continuousToDist n f) m = torusFourierCoeff n f m := by
  change PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) (continuousToLp n (∞ : ℝ≥0∞) f)) m = _
  rw [fourierCoeff_lpToDist]
  unfold torusFourierCoeff
  exact integral_congr_ae
    ((continuousToLp_coeFn (p := (∞ : ℝ≥0∞)) f).mono fun t ht => by dsimp only; rw [ht])

theorem continuousToDist_injective (n : ℕ) : Function.Injective (continuousToDist n) :=
  (lpToDist_injective n (∞ : ℝ≥0∞)).comp (continuousToLp_injective n (∞ : ℝ≥0∞))

/-! ### Part (1): Scale and Sobolev–Besov embeddings -/

/-- Monotonicity of `besovNorm` in the secondary exponent `q`:
`1 ≤ q₁ ≤ q₂ ≤ ∞ → besovNorm s p q₂ u ≤ besovNorm s p q₁ u`. -/
theorem besovNorm_mono_q {n : ℕ} (s : ℝ) (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞}
    (hq₁ : 1 ≤ q₁) (h12 : q₁ ≤ q₂) (u : PeriodicDist n) :
    besovNorm s p q₂ u ≤ besovNorm s p q₁ u :=
  besovSeqNorm_mono_q s hq₁ h12 _

/-- Continuous linear embedding `B^s_{p, q₁}(𝕋ⁿ) ↪ B^s_{p, q₂}(𝕋ⁿ)` for `1 ≤ q₁ ≤ q₂ ≤ ∞`. -/
def besovEmbedQ {n : ℕ} (s : ℝ) (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q₁)]
    [Fact (1 ≤ q₂)] (h12 : q₁ ≤ q₂) :
    BesovSpace n s p q₁ →L[ℂ] BesovSpace n s p q₂ :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨u.toDist, (besovNorm_mono_q s p (Fact.out : 1 ≤ q₁) h12 u.toDist).trans_lt u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      change (besovNorm s p q₂ u.toDist).toReal ≤ 1 * (besovNorm s p q₁ u.toDist).toReal
      rw [one_mul]
      exact ENNReal.toReal_mono u.mem.ne (besovNorm_mono_q s p (Fact.out : 1 ≤ q₁) h12 u.toDist)

@[simp] theorem besovEmbedQ_toDist {n : ℕ} (s : ℝ) (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (h12 : q₁ ≤ q₂) (u : BesovSpace n s p q₁) :
    (besovEmbedQ s p h12 u).toDist = u.toDist := rfl

theorem besovEmbedQ_injective {n : ℕ} (s : ℝ) (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (h12 : q₁ ≤ q₂) :
    Function.Injective (besovEmbedQ (n := n) s p h12) :=
  fun _ _ h => BesovSpace.ext (by simpa using congrArg BesovSpace.toDist h)

/-- Strict-regularity scale embedding on `besovNorm`:
`s₂ < s₁ → besovNorm s₂ p q₂ u ≤ besovScaleConst s₁ s₂ * besovNorm s₁ p q₁ u`. -/
theorem besovNorm_lt_s {n : ℕ} {s₁ s₂ : ℝ} (hs : s₂ < s₁) (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (u : PeriodicDist n) :
    besovNorm s₂ p q₂ u ≤ besovScaleConst s₁ s₂ * besovNorm s₁ p q₁ u :=
  besovSeqNorm_lt_s hs hq₁ hq₂ _

/-- Continuous linear embedding `B^{s₁}_{p, q₁}(𝕋ⁿ) ↪ B^{s₂}_{p, q₂}(𝕋ⁿ)` for `s₂ < s₁`. -/
def besovEmbedS {n : ℕ} {s₁ s₂ : ℝ} (hs : s₂ < s₁) (p q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] :
    BesovSpace n s₁ p q₁ →L[ℂ] BesovSpace n s₂ p q₂ :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨u.toDist, (besovNorm_lt_s hs p (Fact.out : 1 ≤ q₁) (Fact.out : 1 ≤ q₂) u.toDist).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (besovScaleConst s₁ s₂).toReal fun u => by
      change (besovNorm s₂ p q₂ u.toDist).toReal ≤
        (besovScaleConst s₁ s₂).toReal * (besovNorm s₁ p q₁ u.toDist).toReal
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (besovNorm_lt_s hs p (Fact.out : 1 ≤ q₁) (Fact.out : 1 ≤ q₂) u.toDist)

@[simp] theorem besovEmbedS_toDist {n : ℕ} {s₁ s₂ : ℝ} (hs : s₂ < s₁) (p q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (u : BesovSpace n s₁ p q₁) :
    (besovEmbedS hs p q₁ q₂ u).toDist = u.toDist := rfl

theorem besovEmbedS_injective {n : ℕ} {s₁ s₂ : ℝ} (hs : s₂ < s₁) (p q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] :
    Function.Injective (besovEmbedS (n := n) hs p q₁ q₂) :=
  fun _ _ h => BesovSpace.ext (by simpa using congrArg BesovSpace.toDist h)

/-- Monotonicity of `besovNorm` in the integrability exponent `p` on the probability space `𝕋ⁿ`:
if `1 ≤ p₂ ≤ p₁ ≤ ∞`, then `besovNorm s p₂ q u ≤ besovNorm s p₁ q u`. -/
theorem besovNorm_mono_p {n : ℕ} (s : ℝ) {p₁ p₂ : ℝ≥0∞} (h21 : p₂ ≤ p₁) (q : ℝ≥0∞)
    (u : PeriodicDist n) :
    besovNorm s p₂ q u ≤ besovNorm s p₁ q u := by
  refine besovSeqNorm_mono fun j _ => ?_
  simpa [measure_univ] using
    eLpNorm_le_eLpNorm_of_exponent_le (f := lpBlockFun j u) (μ := torusMeasure n) h21

/-- Continuous linear embedding `B^s_{p₁, q}(𝕋ⁿ) ↪ B^s_{p₂, q}(𝕋ⁿ)` for `1 ≤ p₂ ≤ p₁ ≤ ∞`
(Hölder on the probability space `𝕋ⁿ`). -/
def besovEmbedHolderP {n : ℕ} (s : ℝ) {p₁ p₂ : ℝ≥0∞} (q : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)] (h21 : p₂ ≤ p₁) :
    BesovSpace n s p₁ q →L[ℂ] BesovSpace n s p₂ q :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (besovNorm_mono_p s h21 q u.toDist).trans_lt u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      change (besovNorm s p₂ q u.toDist).toReal ≤ 1 * (besovNorm s p₁ q u.toDist).toReal
      rw [one_mul]
      exact ENNReal.toReal_mono u.mem.ne (besovNorm_mono_p s h21 q u.toDist)

@[simp] theorem besovEmbedHolderP_toDist {n : ℕ} (s : ℝ) {p₁ p₂ : ℝ≥0∞} (q : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)] (h21 : p₂ ≤ p₁) (u : BesovSpace n s p₁ q) :
    (besovEmbedHolderP s q h21 u).toDist = u.toDist := rfl

/-- Explicit constant in the Sobolev–Besov embedding `B^s_{p₁, q} ↪ B^{s - n(1/p₁ - 1/p₂)}_{p₂, q}`,
depending only on dimension `n`. -/
def besovSobolevConst (n : ℕ) : ℝ :=
  (bernstein_ball_volume n).choose * (8 / 3 : ℝ) ^ n

theorem besovSobolevConst_nonneg (n : ℕ) : 0 ≤ besovSobolevConst n :=
  mul_nonneg (bernstein_ball_volume n).choose_spec.1 (by positivity)

/-- **Sobolev–Besov norm estimate** (`Theorem 2.2 (1)`):
for `1 ≤ p₁ ≤ p₂ ≤ ∞`, `1 ≤ q ≤ ∞`, and `s ∈ ℝ`,
`besovNorm (s - n (1/p₁ - 1/p₂)) p₂ q u ≤
ENNReal.ofReal (besovSobolevConst n) * besovNorm s p₁ q u`. -/
theorem besovNorm_sobolev_le {n : ℕ} (s : ℝ) {p₁ p₂ q : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hq : 1 ≤ q) (u : PeriodicDist n) :
    besovNorm (s - (n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)) p₂ q u ≤
      ENNReal.ofReal (besovSobolevConst n) * besovNorm s p₁ q u := by
  set C₀ := (bernstein_ball_volume n).choose
  have hC₀0 : 0 ≤ C₀ := (bernstein_ball_volume n).choose_spec.1
  set δ : ℝ := (n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)
  have hp1_inv_le : p₁⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp₁
  have hp2_inv_le : p₂⁻¹ ≤ p₁⁻¹ := ENNReal.inv_le_inv.mpr hp₁₂
  have hp1_ne : p₁⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1_inv_le
  have hp2_ne : p₂⁻¹ ≠ ∞ := ne_top_of_le_ne_top hp1_ne hp2_inv_le
  have hdiff_nn : 0 ≤ p₁⁻¹.toReal - p₂⁻¹.toReal :=
    sub_nonneg.mpr ((ENNReal.toReal_le_toReal hp2_ne hp1_ne).mpr hp2_inv_le)
  have hdiff_le1 : p₁⁻¹.toReal - p₂⁻¹.toReal ≤ 1 := by
    have h1 : p₁⁻¹.toReal ≤ 1 := by
      simpa using (ENNReal.toReal_le_toReal hp1_ne ENNReal.one_ne_top).mpr hp1_inv_le
    linarith [ENNReal.toReal_nonneg (a := p₂⁻¹)]
  have hδ_nn : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg n) hdiff_nn
  have hδ_le_n : δ ≤ (n : ℝ) := by
    calc δ = (n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal) := rfl
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiff_le1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := mul_one _
  have hpow83 : (8 / 3 : ℝ) ^ δ ≤ (8 / 3 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (8 / 3 : ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_le_n
  have hpt : ∀ j : ℤ,
      besovWeightedSeq (s - δ) (fun k => eLpNorm (lpBlockFun k u) p₂ (torusMeasure n)) j ≤
        ENNReal.ofReal (besovSobolevConst n) *
          besovWeightedSeq s (fun k => eLpNorm (lpBlockFun k u) p₁ (torusMeasure n)) j := by
    intro j
    by_cases hj : -1 ≤ j
    · set lam : ℝ := (8 / 3 : ℝ) * (2 : ℝ) ^ j
      have hlam1 : 1 ≤ lam := by
        have h2j : (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hj
        norm_num at h2j
        dsimp only [lam]; linarith
      have hblock := (bernstein_ball_volume n).choose_spec.2 hp₁ hp₁₂ hlam1 (lpBlockSmooth j u)
        (fun m hm => lpBlockSmooth_fourierCoeff_eq_zero_of_gt hj u hm)
      have hlam_pow : lam ^ δ = (8 / 3 : ℝ) ^ δ * (2 : ℝ) ^ ((j : ℝ) * δ) := by
        dsimp only [lam]
        rw [Real.mul_rpow (by norm_num) (zpow_pos two_pos j).le,
          ← Real.rpow_intCast 2 j, ← Real.rpow_mul two_pos.le]
      simp only [besovWeightedSeq, dyadicWeight_of_ge hj]
      calc
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s - δ))) *
            eLpNorm (lpBlockFun j u) p₂ (torusMeasure n)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s - δ))) *
                (ENNReal.ofReal (C₀ * lam ^ δ) *
                  eLpNorm (lpBlockFun j u) p₁ (torusMeasure n)) :=
              mul_le_mul' le_rfl hblock
        _ = ENNReal.ofReal (C₀ * (8 / 3 : ℝ) ^ δ) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm (lpBlockFun j u) p₁ (torusMeasure n)) := by
              rw [← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [hlam_pow]
              have hexp : (2 : ℝ) ^ ((j : ℝ) * (s - δ)) * (2 : ℝ) ^ ((j : ℝ) * δ) =
                  (2 : ℝ) ^ ((j : ℝ) * s) := by
                rw [← Real.rpow_add two_pos]; congr 1; ring
              calc (2 : ℝ) ^ ((j : ℝ) * (s - δ)) *
                    (C₀ * ((8 / 3 : ℝ) ^ δ * (2 : ℝ) ^ ((j : ℝ) * δ)))
                  = C₀ * (8 / 3 : ℝ) ^ δ *
                      ((2 : ℝ) ^ ((j : ℝ) * (s - δ)) * (2 : ℝ) ^ ((j : ℝ) * δ)) := by ring
                _ = C₀ * (8 / 3 : ℝ) ^ δ * (2 : ℝ) ^ ((j : ℝ) * s) := by rw [hexp]
        _ ≤ ENNReal.ofReal (besovSobolevConst n) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm (lpBlockFun j u) p₁ (torusMeasure n)) := by
              gcongr
              exact mul_le_mul_of_nonneg_left hpow83 hC₀0
    · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]
  calc
    besovNorm (s - δ) p₂ q u
        = ennrealLpNorm
            (besovWeightedSeq (s - δ) (fun k => eLpNorm (lpBlockFun k u) p₂ (torusMeasure n)))
            q (Measure.count : Measure ℤ) := rfl
    _ ≤ ennrealLpNorm
            (fun j => ENNReal.ofReal (besovSobolevConst n) *
              besovWeightedSeq s (fun k => eLpNorm (lpBlockFun k u) p₁ (torusMeasure n)) j)
            q (Measure.count : Measure ℤ) :=
          ennrealLpNorm_mono_ae (Eventually.of_forall hpt) q
    _ = ENNReal.ofReal (besovSobolevConst n) * besovNorm s p₁ q u :=
          ennrealLpNorm_count_const_mul hq _ _

/-- **Sobolev–Besov continuous linear embedding** (`Theorem 2.2 (1)`):
`B^s_{p₁, q}(𝕋ⁿ) ↪ B^{s - n(1/p₁ - 1/p₂)}_{p₂, q}(𝕋ⁿ)` for `1 ≤ p₁ ≤ p₂ ≤ ∞` and `1 ≤ q ≤ ∞`. -/
def besovEmbedSobolev {n : ℕ} (s : ℝ) {p₁ p₂ q : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)] (hp₁₂ : p₁ ≤ p₂) :
    BesovSpace n s p₁ q →L[ℂ]
      BesovSpace n (s - (n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)) p₂ q :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨u.toDist, (besovNorm_sobolev_le s (Fact.out : 1 ≤ p₁) hp₁₂ (Fact.out : 1 ≤ q)
          u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (besovSobolevConst n) fun u => by
      change (besovNorm _ p₂ q u.toDist).toReal ≤
        besovSobolevConst n * (besovNorm s p₁ q u.toDist).toReal
      have hle := besovNorm_sobolev_le s (Fact.out : 1 ≤ p₁) hp₁₂ (Fact.out : 1 ≤ q) u.toDist
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (besovSobolevConst_nonneg n)] at htr

@[simp] theorem besovEmbedSobolev_toDist {n : ℕ} (s : ℝ) {p₁ p₂ q : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)] (hp₁₂ : p₁ ≤ p₂)
    (u : BesovSpace n s p₁ q) :
    (besovEmbedSobolev s hp₁₂ u).toDist = u.toDist := rfl

theorem besovEmbedSobolev_injective {n : ℕ} (s : ℝ) {p₁ p₂ q : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)] (hp₁₂ : p₁ ≤ p₂) :
    Function.Injective (besovEmbedSobolev (n := n) s (q := q) hp₁₂) :=
  fun _ _ h => BesovSpace.ext (by simpa using congrArg BesovSpace.toDist h)

/-- Isometric reindexing `B^{s₁}_{p, q}(𝕋ⁿ) →L[ℂ] B^{s₂}_{p, q}(𝕋ⁿ)` along `s₁ = s₂`. -/
def besovCastS {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace n s₁ p q →L[ℂ] BesovSpace n s₂ p q :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, h ▸ u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by subst h; simp

@[simp] theorem besovCastS_toDist {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s₁ p q) :
    (besovCastS h p q u).toDist = u.toDist := rfl

/-! ### Part (2): Sharp endpoints `B^{n/p}_{p,1} ↪ C ↪ L^∞` and `B^0_{p,1} ↪ L^p ↪ B^0_{p,∞}` -/

/-- Summability of `k ↦ ‖Δ_{k - 1} u‖_{C(𝕋ⁿ)}` for `u ∈ B^0_{∞, 1}(𝕋ⁿ)`, with sum `≤ ‖u‖`. -/
theorem summable_lpBlock_continuousMap {n : ℕ} (u : BesovSpace n 0 (∞ : ℝ≥0∞) 1) :
    Summable (fun k : ℕ => ‖(lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) ∧
      (∑' k : ℕ, ‖(lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) ≤ ‖u‖ := by
  have hnorm_k : ∀ k : ℕ,
      ENNReal.ofReal ‖(lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖ =
        dyadicWeight 0 ((k : ℤ) - 1) *
          eLpNorm (lpBlockFun ((k : ℤ) - 1) u.toDist) (∞ : ℝ≥0∞) (torusMeasure n) := fun k => by
    rw [dyadicWeight_zero_of_ge (by omega : (-1 : ℤ) ≤ (k : ℤ) - 1), one_mul]
    exact (eLpNorm_top_continuousMap_eq _).symm
  have htsum_enn :
      (∑' k : ℕ, ENNReal.ofReal ‖(lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) ≤
        besovNorm 0 (∞ : ℝ≥0∞) 1 u.toDist := by
    simp_rw [hnorm_k]
    rw [besovNorm, besovSeqNorm_one, tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let e : ℕ → ℤ := fun k => (k : ℤ) - 1
    have hsum_img :
        (∑ a ∈ s, dyadicWeight 0 (e a) *
            eLpNorm (lpBlockFun (e a) u.toDist) (∞ : ℝ≥0∞) (torusMeasure n)) =
          ∑ j ∈ s.image e,
            dyadicWeight 0 j * eLpNorm (lpBlockFun j u.toDist) (∞ : ℝ≥0∞) (torusMeasure n) :=
      (Finset.sum_image (f := fun j =>
          dyadicWeight 0 j * eLpNorm (lpBlockFun j u.toDist) (∞ : ℝ≥0∞) (torusMeasure n))
        fun a _ b _ h => by dsimp only [e] at h; omega).symm
    exact hsum_img.le.trans (sum_le_tsum (s.image e))
  have hfin : (∑' k : ℕ, ENNReal.ofReal ‖(lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) ≠ ∞ :=
    ne_top_of_le_ne_top u.mem.ne htsum_enn
  have hsum : Summable (fun k : ℕ => ‖(lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) :=
    ENNReal.summable_toReal hfin |> fun h => by
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  refine ⟨hsum, ?_⟩
  have hle := ENNReal.toReal_mono u.mem.ne htsum_enn
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _)] at hle
  exact hle

/-- Uniform convergence of `S_J u` to `∑' k, Δ_{k - 1} u` in `C(Torus n, ℂ)` for
`u ∈ B^0_{∞, 1}(𝕋ⁿ)`. -/
theorem hasSum_lpBlock_continuousMap {n : ℕ} (u : BesovSpace n 0 (∞ : ℝ≥0∞) 1) :
    HasSum (fun k : ℕ => (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus)
      (∑' k : ℕ, (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus) :=
  ((summable_lpBlock_continuousMap u).1.of_norm).hasSum

/-- **Sharp endpoint embedding `B^0_{∞, 1}(𝕋ⁿ) ↪ C(𝕋ⁿ)`** (`Theorem 2.2 (2)`):
every `u ∈ B^0_{∞, 1}(𝕋ⁿ)` is represented by the uniformly convergent series
`∑' k, Δ_{k - 1} u ∈ C(Torus n, ℂ)`, with norm `≤ ‖u‖`. -/
def besovZeroTopOneToContinuous (n : ℕ) :
    BesovSpace n 0 (∞ : ℝ≥0∞) 1 →L[ℂ] C(Torus n, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ∑' k : ℕ, (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus
      map_add' := fun u v => by
        have hu := (summable_lpBlock_continuousMap u).1.of_norm
        have hv := (summable_lpBlock_continuousMap v).1.of_norm
        have hterm : ∀ k : ℕ,
            (lpBlockSmooth ((k : ℤ) - 1) (u + v).toDist).onTorus =
              (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus +
                (lpBlockSmooth ((k : ℤ) - 1) v.toDist).onTorus := fun k => by
          rw [BesovSpace.add_toDist, map_add, SmoothPeriodic.onTorus_add]
        simp_rw [hterm]
        exact hu.tsum_add hv
      map_smul' := fun c u => by
        have hterm : ∀ k : ℕ,
            (lpBlockSmooth ((k : ℤ) - 1) (c • u).toDist).onTorus =
              c • (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus := fun k => by
          rw [BesovSpace.smul_toDist, map_smul, SmoothPeriodic.onTorus_smul]
        simp_rw [hterm]
        exact (((summable_lpBlock_continuousMap u).1.of_norm).hasSum.const_smul c).tsum_eq }
    1 fun u => by
      rw [one_mul]
      exact (norm_tsum_le_tsum_norm (summable_lpBlock_continuousMap u).1).trans
        (summable_lpBlock_continuousMap u).2

/-- The continuous representative `besovZeroTopOneToContinuous n u` agrees with `u` in `𝒟'(𝕋ⁿ)`. -/
theorem continuousToDist_besovZeroTopOneToContinuous {n : ℕ} (u : BesovSpace n 0 (∞ : ℝ≥0∞) 1) :
    continuousToDist n (besovZeroTopOneToContinuous n u) = u.toDist := by
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  change PeriodicDist.fourierCoeff n (continuousToDist n (besovZeroTopOneToContinuous n u)) m = _
  rw [fourierCoeff_continuousToDist]
  -- Continuity of `f ↦ torusFourierCoeff n f m` on `C(Torus n, ℂ)`.
  let fcCLM : C(Torus n, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => torusFourierCoeff n f m
        map_add' := fun f g => by
          unfold torusFourierCoeff
          have hcf : Continuous fun t : Torus n => UnitAddTorus.mFourier (-m) t • f t :=
            (UnitAddTorus.mFourier (-m)).continuous.smul f.continuous
          have hcg : Continuous fun t : Torus n => UnitAddTorus.mFourier (-m) t • g t :=
            (UnitAddTorus.mFourier (-m)).continuous.smul g.continuous
          have hf := hcf.integrable_of_hasCompactSupport (μ := torusMeasure n)
            (HasCompactSupport.of_compactSpace _)
          have hg := hcg.integrable_of_hasCompactSupport (μ := torusMeasure n)
            (HasCompactSupport.of_compactSpace _)
          simp only [ContinuousMap.coe_add, Pi.add_apply, smul_add]
          exact integral_add hf hg
        map_smul' := fun c f => by
          unfold torusFourierCoeff
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_comm _ c, RingHom.id_apply]
          exact integral_smul c _ }
      1 fun f => by
        rw [one_mul]
        calc ‖torusFourierCoeff n f m‖
            ≤ ∫ t : Torus n, ‖f t‖ ∂(torusMeasure n) := norm_torusFourierCoeff_le_integral n f m
          _ ≤ ∫ _t : Torus n, ‖f‖ ∂(torusMeasure n) :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                  (integrable_const _) (Eventually.of_forall fun t =>
                    ContinuousMap.norm_coe_le_norm f t)
          _ = ‖f‖ := by simp
  have hsum_m :
      HasSum (fun k : ℕ => (lpBlockSmooth ((k : ℤ) - 1) u.toDist).fourierCoeff m)
        (torusFourierCoeff n (besovZeroTopOneToContinuous n u) m) := by
    have h := (hasSum_lpBlock_continuousMap u).map fcCLM.toAddMonoidHom fcCLM.continuous
    exact h
  have htend_m : Tendsto
      (fun J : ℕ => ∑ k ∈ Finset.range (J + 1),
        (lpBlockSmooth ((k : ℤ) - 1) u.toDist).fourierCoeff m)
      atTop (𝓝 (torusFourierCoeff n (besovZeroTopOneToContinuous n u) m)) :=
    (hsum_m.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hpart : ∀ J : ℕ,
      (∑ k ∈ Finset.range (J + 1), (lpBlockSmooth ((k : ℤ) - 1) u.toDist).fourierCoeff m) =
        (dyadicLowBump (J : ℤ) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u.toDist m := by
    intro J
    simp_rw [fourierCoeff_lpBlockSmooth]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2
    rw [← sum_dyadicBump_Ico J]
    refine Finset.sum_nbij (fun k : ℕ => (k : ℤ) - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro a _ b _ h; dsimp only at h; omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨(j + 1).toNat, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_range]; omega
    · intro _ _; rfl
  simp_rw [hpart] at htend_m
  have hev : ∀ᶠ J : ℕ in atTop,
      (dyadicLowBump (J : ℤ) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u.toDist m =
        PeriodicDist.fourierCoeff n u.toDist m := by
    obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖freqToEuc m‖)
    refine Filter.eventually_atTop.mpr ⟨J₀, fun J hJ => ?_⟩
    have hgt : (4 / 3 : ℝ) * ‖freqToEuc m‖ < (2 : ℝ) ^ J :=
      hJ₀.trans (lt_of_le_of_lt (Nat.cast_le.mpr hJ)
        (by exact_mod_cast (Nat.lt_two_pow_self (n := J))))
    have hnot : ¬((J : ℤ) ≤ -1) := by omega
    have hchi : chi (((2 : ℝ) ^ J)⁻¹ • freqToEuc m) = 1 := by
      refine chi_eq_one_of_norm_le ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg two_pos.le J)),
        inv_mul_le_iff₀ (pow_pos two_pos J)]
      linarith
    simp [dyadicLowBump, hnot, hchi]
  exact tendsto_nhds_unique htend_m (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

theorem besovZeroTopOneToContinuous_injective (n : ℕ) :
    Function.Injective (besovZeroTopOneToContinuous n) := fun u v h => by
  apply BesovSpace.ext
  rw [← continuousToDist_besovZeroTopOneToContinuous u,
    ← continuousToDist_besovZeroTopOneToContinuous v, h]

/-- **Sharp critical embedding `B^{n/p}_{p, 1}(𝕋ⁿ) ↪ C(𝕋ⁿ)`** (`Theorem 2.2 (2)`):
for every `1 ≤ p ≤ ∞`, `B^{n/p}_{p, 1}(𝕋ⁿ)` embeds continuously and injectively into `C(𝕋ⁿ)`. -/
def besovCriticalToContinuous (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BesovSpace n ((n : ℝ) * p⁻¹.toReal) p 1 →L[ℂ] C(Torus n, ℂ) :=
  (besovZeroTopOneToContinuous n).comp
    ((besovCastS (by simp : (n : ℝ) * p⁻¹.toReal -
        (n : ℝ) * (p⁻¹.toReal - (∞ : ℝ≥0∞)⁻¹.toReal) = 0) (∞ : ℝ≥0∞) 1).comp
      (besovEmbedSobolev (n := n) ((n : ℝ) * p⁻¹.toReal) (p₁ := p) (p₂ := ∞) (q := 1) le_top))

theorem continuousToDist_besovCriticalToContinuous {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : BesovSpace n ((n : ℝ) * p⁻¹.toReal) p 1) :
    continuousToDist n (besovCriticalToContinuous n p u) = u.toDist := by
  unfold besovCriticalToContinuous
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [continuousToDist_besovZeroTopOneToContinuous, besovCastS_toDist, besovEmbedSobolev_toDist]

theorem besovCriticalToContinuous_injective (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (besovCriticalToContinuous n p) := fun u v h => by
  apply BesovSpace.ext
  rw [← continuousToDist_besovCriticalToContinuous u,
    ← continuousToDist_besovCriticalToContinuous v, h]

/-- Summability of `k ↦ ‖Δ_{k - 1} u‖_{L^p(𝕋ⁿ)}` for `u ∈ B^0_{p, 1}(𝕋ⁿ)`, with sum `≤ ‖u‖`. -/
theorem summable_lpBlock_Lp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : BesovSpace n 0 p 1) :
    Summable (fun k : ℕ =>
        ‖continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) ∧
      (∑' k : ℕ, ‖continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) ≤ ‖u‖ := by
  have hnorm_k : ∀ k : ℕ,
      ENNReal.ofReal ‖continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖ =
        dyadicWeight 0 ((k : ℤ) - 1) *
          eLpNorm (lpBlockFun ((k : ℤ) - 1) u.toDist) p (torusMeasure n) := fun k => by
    rw [dyadicWeight_zero_of_ge (by omega : (-1 : ℤ) ≤ (k : ℤ) - 1), one_mul, Lp.norm_def,
      eLpNorm_congr_ae (continuousToLp_coeFn _)]
    exact ENNReal.ofReal_toReal
      ((lpBlockFun_continuous _ _).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
  have htsum_enn :
      (∑' k : ℕ, ENNReal.ofReal
          ‖continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) ≤
        besovNorm 0 p 1 u.toDist := by
    simp_rw [hnorm_k]
    rw [besovNorm, besovSeqNorm_one, tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let e : ℕ → ℤ := fun k => (k : ℤ) - 1
    have hsum_img :
        (∑ a ∈ s, dyadicWeight 0 (e a) * eLpNorm (lpBlockFun (e a) u.toDist) p (torusMeasure n)) =
          ∑ j ∈ s.image e,
            dyadicWeight 0 j * eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n) :=
      (Finset.sum_image (f := fun j =>
          dyadicWeight 0 j * eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n))
        fun a _ b _ h => by dsimp only [e] at h; omega).symm
    exact hsum_img.le.trans (sum_le_tsum (s.image e))
  have hfin : (∑' k : ℕ, ENNReal.ofReal
      ‖continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) ≠ ∞ :=
    ne_top_of_le_ne_top u.mem.ne htsum_enn
  have hsum : Summable (fun k : ℕ =>
      ‖continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖) :=
    ENNReal.summable_toReal hfin |> fun h => by
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  refine ⟨hsum, ?_⟩
  have hle := ENNReal.toReal_mono u.mem.ne htsum_enn
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _)] at hle
  exact hle

/-- **Sharp endpoint embedding `B^0_{p, 1}(𝕋ⁿ) ↪ L^p(𝕋ⁿ)`** (`Theorem 2.2 (2)`) for `1 ≤ p ≤ ∞`. -/
def besovZeroOneToLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BesovSpace n 0 p 1 →L[ℂ] Lp ℂ p (torusMeasure n) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ∑' k : ℕ, continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus
      map_add' := fun u v => by
        have hu := (summable_lpBlock_Lp u).1.of_norm
        have hv := (summable_lpBlock_Lp v).1.of_norm
        have hterm : ∀ k : ℕ,
            continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) (u + v).toDist).onTorus =
              continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus +
                continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) v.toDist).onTorus := fun k => by
          rw [BesovSpace.add_toDist, map_add, SmoothPeriodic.onTorus_add, map_add]
        simp_rw [hterm]
        exact hu.tsum_add hv
      map_smul' := fun c u => by
        have hterm : ∀ k : ℕ,
            continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) (c • u).toDist).onTorus =
              c • continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus := fun k => by
          rw [BesovSpace.smul_toDist, map_smul, SmoothPeriodic.onTorus_smul, map_smul]
        simp_rw [hterm]
        exact (((summable_lpBlock_Lp u).1.of_norm).hasSum.const_smul c).tsum_eq }
    1 fun u => by
      rw [one_mul]
      exact (norm_tsum_le_tsum_norm (summable_lpBlock_Lp u).1).trans (summable_lpBlock_Lp u).2

/-- The `L^p` representative `besovZeroOneToLp n p u` agrees with `u` in `𝒟'(𝕋ⁿ)`. -/
theorem lpToDist_besovZeroOneToLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : BesovSpace n 0 p 1) :
    lpToDist n p (besovZeroOneToLp n p u) = u.toDist := by
  have hp : 1 ≤ p := Fact.out
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  change PeriodicDist.fourierCoeff n (lpToDist n p (besovZeroOneToLp n p u)) m = _
  rw [fourierCoeff_lpToDist]
  let fcCLM : Lp ℂ p (torusMeasure n) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => torusFourierCoeff n (f : Torus n → ℂ) m
        map_add' := fun f g => by
          have hf1 := (Lp.memLp f).integrable hp
          have hg1 := (Lp.memLp g).integrable hp
          have hmf : Integrable (fun t => UnitAddTorus.mFourier (-m) t • (f : Torus n → ℂ) t)
              (torusMeasure n) :=
            hf1.bdd_mul (c := 1) (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
              (Eventually.of_forall fun t => le_of_eq (by
                simp [UnitAddTorus.mFourier, fourier_apply]))
          have hmg : Integrable (fun t => UnitAddTorus.mFourier (-m) t • (g : Torus n → ℂ) t)
              (torusMeasure n) :=
            hg1.bdd_mul (c := 1) (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
              (Eventually.of_forall fun t => le_of_eq (by
                simp [UnitAddTorus.mFourier, fourier_apply]))
          unfold torusFourierCoeff
          exact (integral_congr_ae ((Lp.coeFn_add f g).mono fun t ht => by
            simp only [ht, Pi.add_apply, smul_add])).trans (integral_add hmf hmg)
        map_smul' := fun c f => by
          unfold torusFourierCoeff
          exact (integral_congr_ae ((Lp.coeFn_smul c f).mono fun t ht => by
            simp only [ht, Pi.smul_apply, smul_comm _ c])).trans (integral_smul c _) }
      1 fun f => by
        rw [one_mul]
        have hf1 := (Lp.memLp f).integrable hp
        have h1 : ‖torusFourierCoeff n (f : Torus n → ℂ) m‖ ≤
            ∫ t : Torus n, ‖(f : Torus n → ℂ) t‖ ∂(torusMeasure n) :=
          norm_torusFourierCoeff_le_integral n (f : Torus n → ℂ) m
        have hL1 : ENNReal.ofReal (∫ t : Torus n, ‖(f : Torus n → ℂ) t‖ ∂(torusMeasure n)) =
            eLpNorm (f : Torus n → ℂ) 1 (torusMeasure n) := by
          rw [eLpNorm_one_eq_lintegral_eNorm hf1.aestronglyMeasurable,
            integral_norm_eq_lintegral_eNorm hf1.aestronglyMeasurable, ENNReal.ofReal_toReal]
          exact hf1.2.ne
        have hle_p : eLpNorm (f : Torus n → ℂ) 1 (torusMeasure n) ≤
            eLpNorm (f : Torus n → ℂ) p (torusMeasure n) := by
          simpa [measure_univ] using
            eLpNorm_le_eLpNorm_of_exponent_le (f := (f : Torus n → ℂ)) (μ := torusMeasure n) hp
        have htr := ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne (hL1.le.trans hle_p)
        rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), ← Lp.norm_def] at htr
        exact h1.trans htr
  have hsum_m :
      HasSum (fun k : ℕ => (lpBlockSmooth ((k : ℤ) - 1) u.toDist).fourierCoeff m)
        (torusFourierCoeff n (besovZeroOneToLp n p u : Torus n → ℂ) m) := by
    have h := ((summable_lpBlock_Lp u).1.of_norm).hasSum.map fcCLM.toAddMonoidHom fcCLM.continuous
    refine h.congr_fun fun k => ?_
    symm
    change torusFourierCoeff n
      ((continuousToLp n p (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus : Torus n → ℂ)) m = _
    unfold torusFourierCoeff
    exact integral_congr_ae
      ((continuousToLp_coeFn (p := p) (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus).mono
        fun t ht => by dsimp only; rw [ht])
  have htend_m : Tendsto
      (fun J : ℕ => ∑ k ∈ Finset.range (J + 1),
        (lpBlockSmooth ((k : ℤ) - 1) u.toDist).fourierCoeff m)
      atTop (𝓝 (torusFourierCoeff n (besovZeroOneToLp n p u : Torus n → ℂ) m)) :=
    (hsum_m.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hpart : ∀ J : ℕ,
      (∑ k ∈ Finset.range (J + 1), (lpBlockSmooth ((k : ℤ) - 1) u.toDist).fourierCoeff m) =
        (dyadicLowBump (J : ℤ) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u.toDist m := by
    intro J
    simp_rw [fourierCoeff_lpBlockSmooth]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2
    rw [← sum_dyadicBump_Ico J]
    refine Finset.sum_nbij (fun k : ℕ => (k : ℤ) - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro a _ b _ h; dsimp only at h; omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨(j + 1).toNat, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_range]; omega
    · intro _ _; rfl
  simp_rw [hpart] at htend_m
  have hev : ∀ᶠ J : ℕ in atTop,
      (dyadicLowBump (J : ℤ) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u.toDist m =
        PeriodicDist.fourierCoeff n u.toDist m := by
    obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖freqToEuc m‖)
    refine Filter.eventually_atTop.mpr ⟨J₀, fun J hJ => ?_⟩
    have hgt : (4 / 3 : ℝ) * ‖freqToEuc m‖ < (2 : ℝ) ^ J :=
      hJ₀.trans (lt_of_le_of_lt (Nat.cast_le.mpr hJ)
        (by exact_mod_cast (Nat.lt_two_pow_self (n := J))))
    have hnot : ¬((J : ℤ) ≤ -1) := by omega
    have hchi : chi (((2 : ℝ) ^ J)⁻¹ • freqToEuc m) = 1 := by
      refine chi_eq_one_of_norm_le ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg two_pos.le J)),
        inv_mul_le_iff₀ (pow_pos two_pos J)]
      linarith
    simp [dyadicLowBump, hnot, hchi]
  exact tendsto_nhds_unique htend_m (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

theorem besovZeroOneToLp_injective (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (besovZeroOneToLp n p) := fun u v h => by
  apply BesovSpace.ext
  rw [← lpToDist_besovZeroOneToLp u, ← lpToDist_besovZeroOneToLp v, h]

/-- **Sharp endpoint embedding `L^p(𝕋ⁿ) ↪ B^0_{p, ∞}(𝕋ⁿ)`** (`Theorem 2.2 (2)`) for `1 ≤ p ≤ ∞`,
with norm bound `≤ lpUniformConst n`. -/
theorem besovNorm_lpToDist_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) :
    besovNorm 0 p (∞ : ℝ≥0∞) (lpToDist n p f) ≤
      ENNReal.ofReal (lpUniformConst n) * eLpNorm (f : Torus n → ℂ) p (torusMeasure n) := by
  rw [besovNorm, besovSeqNorm_top]
  refine iSup_le fun j => ?_
  by_cases hj : -1 ≤ j
  · rw [dyadicWeight_zero_of_ge hj, one_mul]
    exact eLpNorm_lpBlock_le j f
  · rw [dyadicWeight_of_lt (not_le.mp hj), zero_mul]; exact zero_le

/-- Continuous linear embedding `L^p(𝕋ⁿ) →L[ℂ] B^0_{p, ∞}(𝕋ⁿ)` for `1 ≤ p ≤ ∞`. -/
def lpToBesovZeroTop (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (torusMeasure n) →L[ℂ] BesovSpace n 0 p (∞ : ℝ≥0∞) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨lpToDist n p f,
          (besovNorm_lpToDist_le f).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))⟩
      map_add' := fun f g => BesovSpace.ext (map_add (lpToDist n p) f g)
      map_smul' := fun c f => BesovSpace.ext (map_smul (lpToDist n p) c f) }
    (lpUniformConst n) fun f => by
      change (besovNorm 0 p (∞ : ℝ≥0∞) (lpToDist n p f)).toReal ≤ lpUniformConst n * ‖f‖
      rw [Lp.norm_def]
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top f).ne)
        (besovNorm_lpToDist_le f)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpUniformConst_nonneg n)] at htr

@[simp] theorem lpToBesovZeroTop_toDist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) :
    (lpToBesovZeroTop n p f).toDist = lpToDist n p f := rfl

theorem lpToBesovZeroTop_injective (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (lpToBesovZeroTop n p) :=
  fun _ _ h => lpToDist_injective n p (congrArg BesovSpace.toDist h)

/-! ### Part (3): Log-convex interpolation -/

/-- **Log-convex Besov interpolation on `besovNorm`** (`Theorem 2.2 (3)`):
for `s₀ < s₁`, `θ ∈ (0, 1)`, `s = (1 - θ) s₀ + θ s₁`, and any `p ∈ [1, ∞]`,
`‖u‖_{B^s_{p, 1}} ≤ besovInterpConst s₀ s₁ θ * ‖u‖_{B^{s₀}_{p, ∞}}^{1 - θ} * ‖u‖_{B^{s₁}_{p, ∞}}^θ`.
-/
theorem besovNorm_interp {n : ℕ} {s₀ s₁ θ : ℝ} (hs : s₀ < s₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (p : ℝ≥0∞) (u : PeriodicDist n) :
    besovNorm ((1 - θ) * s₀ + θ * s₁) p 1 u ≤
      besovInterpConst s₀ s₁ θ *
        (besovNorm s₀ p (∞ : ℝ≥0∞) u) ^ (1 - θ) *
        (besovNorm s₁ p (∞ : ℝ≥0∞) u) ^ θ :=
  besovSeqNorm_interp hs hθ0 hθ1 (fun j => eLpNorm (lpBlockFun j u) p (torusMeasure n))

/-- Real-valued log-convex Besov interpolation for distributions in
`B^{s₀}_{p, ∞}(𝕋ⁿ) ∩ B^{s₁}_{p, ∞}(𝕋ⁿ)`. -/
theorem besovNorm_toReal_interp {n : ℕ} {s₀ s₁ θ : ℝ} (hs : s₀ < s₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (p : ℝ≥0∞) {u : PeriodicDist n}
    (h0 : MemBesov s₀ p (∞ : ℝ≥0∞) u) (h1 : MemBesov s₁ p (∞ : ℝ≥0∞) u) :
    MemBesov ((1 - θ) * s₀ + θ * s₁) p 1 u ∧
      (besovNorm ((1 - θ) * s₀ + θ * s₁) p 1 u).toReal ≤
        (besovInterpConst s₀ s₁ θ).toReal *
          (besovNorm s₀ p (∞ : ℝ≥0∞) u).toReal ^ (1 - θ) *
          (besovNorm s₁ p (∞ : ℝ≥0∞) u).toReal ^ θ := by
  have hle := besovNorm_interp hs hθ0 hθ1 p u
  have hr0 : (besovNorm s₀ p (∞ : ℝ≥0∞) u) ^ (1 - θ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ1.le) h0.ne
  have hr1 : (besovNorm s₁ p (∞ : ℝ≥0∞) u) ^ θ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hθ0.le h1.ne
  have hfin : besovInterpConst s₀ s₁ θ *
      (besovNorm s₀ p (∞ : ℝ≥0∞) u) ^ (1 - θ) *
      (besovNorm s₁ p (∞ : ℝ≥0∞) u) ^ θ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr0) hr1
  refine ⟨hle.trans_lt hfin.lt_top, ?_⟩
  have htr := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htr

/-! ### Part (4): Rellich–Kondrachov compactness -/

/-- For `N ≥ 1` and `j ≤ N - 2`, `Δ_j (u - S_N u) = 0`. -/
theorem lpBlock_sub_lpLow_eq_zero {n : ℕ} {N : ℕ} (hN : 1 ≤ N) {j : ℤ}
    (hj : j ≤ (N : ℤ) - 2) (u : PeriodicDist n) :
    lpBlock j (u - lpLow (N : ℤ) u) = 0 := by
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  change PeriodicDist.fourierCoeff n (lpBlock j (u - lpLow (N : ℤ) u)) m = 0
  rw [fourierCoeff_lpBlock, map_sub]
  change (dyadicBump j (freqToEuc m) : ℂ) *
      (PeriodicDist.fourierCoeff n u m - PeriodicDist.fourierCoeff n (lpLow (N : ℤ) u) m) = 0
  rw [fourierCoeff_lpLow]
  by_cases hnz : dyadicBump j (freqToEuc m) = 0
  · simp [hnz]
  · have hge : -1 ≤ j := by
      by_contra hlt; push Not at hlt
      exact hnz (by unfold dyadicBump; simp [hlt])
    have hlt : ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
      by_contra hgt; push Not at hgt
      by_cases hj1 : j = -1
      · subst hj1
        have h43 : (4 / 3 : ℝ) ≤ ‖freqToEuc m‖ := by norm_num at hgt; linarith
        exact hnz (by simpa [dyadicBump] using chi_eq_zero_of_norm_ge h43)
      · exact hnz (dyadicBump_eq_zero_of_norm_ge (by omega : 0 ≤ j) hgt.le)
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((N : ℤ) - 2) := zpow_le_zpow_right₀ one_le_two hj
    have hlow : dyadicLowBump (N : ℤ) (freqToEuc m) = 1 := by
      have hnot : ¬((N : ℤ) ≤ -1) := by omega
      simp only [dyadicLowBump, hnot, ↓reduceIte]
      refine chi_eq_one_of_norm_le ?_
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _)]
      have hmul : (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ ((N : ℤ) - 2) = 1 / 4 := by
        rw [← zpow_add₀ two_pos.ne', show -(N : ℤ) + ((N : ℤ) - 2) = -2 by ring]
        norm_num
      calc (2 : ℝ) ^ (-(N : ℤ)) * ‖freqToEuc m‖
          ≤ (2 : ℝ) ^ (-(N : ℤ)) * ((8 / 3 : ℝ) * (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hlt (zpow_nonneg two_pos.le _)
        _ ≤ (2 : ℝ) ^ (-(N : ℤ)) * ((8 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℤ) - 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num))
              (zpow_nonneg two_pos.le _)
        _ = (8 / 3 : ℝ) * ((2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ ((N : ℤ) - 2)) := by ring
        _ ≤ 3 / 4 := by rw [hmul]; norm_num
    rw [hlow, Complex.ofReal_one, one_mul, sub_self, mul_zero]

/-- Uniform `L^p` bound for `Δ_j (u - S_N u)`:
`‖Δ_j (u - S_N u)‖_{L^p} ≤ (1 + lpUniformConst n) * ‖Δ_j u‖_{L^p}` for all `j : ℤ` and `N : ℕ`. -/
theorem eLpNorm_lpBlock_sub_lpLow_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (N : ℕ) (j : ℤ) (u : PeriodicDist n) :
    eLpNorm (lpBlockFun j (u - lpLow (N : ℤ) u)) p (torusMeasure n) ≤
      (1 + ENNReal.ofReal (lpUniformConst n)) * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  have hp : 1 ≤ p := Fact.out
  have hcomm : lpBlockSmooth j (lpLow (N : ℤ) u) =
      lpLowSmooth (N : ℤ) (lpToDist n p (continuousToLp n p (lpBlockSmooth j u).onTorus)) := by
    apply (smoothFourierEquiv n).injective; ext m
    change (lpBlockSmooth j (lpLow (N : ℤ) u)).fourierCoeff m =
      (lpLowSmooth (N : ℤ) _).fourierCoeff m
    rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpLow, fourierCoeff_lpLowSmooth,
      fourierCoeff_lpToDist]
    have hfc : torusFourierCoeff n
        (continuousToLp n p (lpBlockSmooth j u).onTorus : Torus n → ℂ) m =
        (lpBlockSmooth j u).fourierCoeff m := by
      unfold torusFourierCoeff
      exact integral_congr_ae
        ((continuousToLp_coeFn (p := p) (lpBlockSmooth j u).onTorus).mono
          fun t ht => by dsimp only; rw [ht])
    rw [hfc, fourierCoeff_lpBlockSmooth]; ring
  have hlow_le : eLpNorm (lpBlockFun j (lpLow (N : ℤ) u)) p (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
    change eLpNorm (lpBlockSmooth j (lpLow (N : ℤ) u)).onTorus p (torusMeasure n) ≤ _
    rw [hcomm]
    refine (eLpNorm_lpLow_le (N : ℤ) (continuousToLp n p (lpBlockSmooth j u).onTorus)).trans ?_
    rw [eLpNorm_congr_ae (continuousToLp_coeFn _)]
    rfl
  rw [lpBlockFun_sub, sub_eq_add_neg]
  calc
    eLpNorm (lpBlockFun j u + -lpBlockFun j (lpLow (N : ℤ) u)) p (torusMeasure n)
        ≤ eLpNorm (lpBlockFun j u) p (torusMeasure n) +
            eLpNorm (-lpBlockFun j (lpLow (N : ℤ) u)) p (torusMeasure n) := eLpNorm_add_le hp
    _ = eLpNorm (lpBlockFun j u) p (torusMeasure n) +
            eLpNorm (lpBlockFun j (lpLow (N : ℤ) u)) p (torusMeasure n) := by rw [eLpNorm_neg]
    _ ≤ 1 * eLpNorm (lpBlockFun j u) p (torusMeasure n) +
            ENNReal.ofReal (lpUniformConst n) * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
          rw [one_mul]; exact add_le_add le_rfl hlow_le
    _ = (1 + ENNReal.ofReal (lpUniformConst n)) * eLpNorm (lpBlockFun j u) p (torusMeasure n) :=
          (add_mul _ _ _).symm

/-- High-frequency tail decay for `u - S_N u` in Besov norm (`N ≥ 1`, `s₂ < s₁`):
`‖u - S_N u‖_{B^{s₂}_{p, q₂}} ≤ C * 2^{-N (s₁ - s₂)} * ‖u‖_{B^{s₁}_{p, ∞}}`. -/
theorem besovNorm_sub_lpLow_le {n : ℕ} {s₁ s₂ : ℝ} (hs : s₂ < s₁) {p q₂ : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q₂)] {N : ℕ} (hN : 1 ≤ N) (u : PeriodicDist n) :
    besovNorm s₂ p q₂ (u - lpLow (N : ℤ) u) ≤
      besovScaleConst s₁ s₂ * ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂))) *
        (1 + ENNReal.ofReal (lpUniformConst n)) * besovNorm s₁ p (∞ : ℝ≥0∞) u := by
  have htail : ∀ j : ℤ, j ≤ (N : ℤ) - 2 →
      eLpNorm (lpBlockFun j (u - lpLow (N : ℤ) u)) p (torusMeasure n) = 0 := fun j hj => by
    have hsm : lpBlockSmooth j (u - lpLow (N : ℤ) u) = 0 := by
      apply (smoothFourierEquiv n).injective; ext m
      change (lpBlockSmooth j (u - lpLow (N : ℤ) u)).fourierCoeff m = (smoothToSchw n 0) m
      rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth]
      have h0 := congrArg (fun d => PeriodicDist.fourierCoeff n d m)
        (lpBlock_sub_lpLow_eq_zero hN hj u)
      rw [fourierCoeff_lpBlock] at h0
      exact h0
    have hfun : lpBlockFun j (u - lpLow (N : ℤ) u) = 0 := by
      ext t; change (lpBlockSmooth j (u - lpLow (N : ℤ) u)).onTorus t = 0
      rw [hsm]; obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
    rw [hfun, eLpNorm_zero]
  have h1 := besovSeqNorm_tail_le hs (Fact.out : 1 ≤ q₂) (N : ℤ) htail
  have h2 : besovNorm s₁ p (∞ : ℝ≥0∞) (u - lpLow (N : ℤ) u) ≤
      (1 + ENNReal.ofReal (lpUniformConst n)) * besovNorm s₁ p (∞ : ℝ≥0∞) u := by
    refine (besovSeqNorm_mono fun j _ => eLpNorm_lpBlock_sub_lpLow_le N j u).trans_eq ?_
    exact besovSeqNorm_smul s₁ le_top _ _
  calc
    besovNorm s₂ p q₂ (u - lpLow (N : ℤ) u)
        ≤ besovScaleConst s₁ s₂ * ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℤ) : ℝ) * (s₁ - s₂))) *
            besovNorm s₁ p (∞ : ℝ≥0∞) (u - lpLow (N : ℤ) u) := h1
    _ ≤ besovScaleConst s₁ s₂ * ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂))) *
            ((1 + ENNReal.ofReal (lpUniformConst n)) * besovNorm s₁ p (∞ : ℝ≥0∞) u) := by
          simp only [Int.cast_natCast]; gcongr
    _ = _ := by ring

/-- Finite-dimensional Fourier coefficient extraction `u ↦ (χ(2^{-N} m) û(m))_{m ∈ B}` for `S_N`. -/
def besovLowCoeffCLM {n : ℕ} (s₁ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    BesovSpace n s₁ p (∞ : ℝ≥0∞) →L[ℂ]
      ({k : Freq n // k ∈ freqBox n (lpFreqBound (N : ℤ))} → ℂ) :=
  let B := freqBox n (lpFreqBound (N : ℤ))
  let coeffLM : BesovSpace n s₁ p (∞ : ℝ≥0∞) →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun u m =>
        (dyadicLowBump (N : ℤ) (freqToEuc m.1) : ℂ) * PeriodicDist.fourierCoeff n u.toDist m.1
      map_add' := fun u v => by
        ext m; simp only [Pi.add_apply]
        change _ * (PeriodicDist.fourierCoeff n (u.toDist + v.toDist) m.1) = _
        rw [map_add]; change _ * (PeriodicDist.fourierCoeff n u.toDist m.1 + _) = _; ring
      map_smul' := fun c u => by
        ext m; change _ * (PeriodicDist.fourierCoeff n (c • u.toDist) m.1) = _
        rw [map_smul]; change _ * (c * _) = _; simp only [Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  let M_c : ℝ := ∑ m ∈ B, 2 * (4 : ℝ) ^ |s₁| * (freqBracket m) ^ (-s₁)
  have hMc0 : 0 ≤ M_c := Finset.sum_nonneg fun m _ =>
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos (freqBracket_pos m) _).le
  coeffLM.mkContinuous M_c fun u => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hMc0 (norm_nonneg u))]
    intro ⟨m, hm⟩
    change ‖(dyadicLowBump (N : ℤ) (freqToEuc m) : ℂ) *
      PeriodicDist.fourierCoeff n u.toDist m‖ ≤ M_c * ‖u‖
    have hbump : ‖(dyadicLowBump (N : ℤ) (freqToEuc m) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      unfold dyadicLowBump
      split_ifs
      · simp
      · rw [Real.norm_of_nonneg (chi_nonneg _)]; exact chi_le_one _
    have hfc := besovNorm_fourierCoeff_le s₁ (Fact.out : 1 ≤ p) le_top u.toDist m
    have hbr_nn : 0 ≤ (freqBracket m) ^ (-s₁) :=
      (Real.rpow_pos_of_pos (freqBracket_pos m) _).le
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) hfc
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hsup : 2 * (4 : ℝ) ^ |s₁| * (freqBracket m) ^ (-s₁) ≤ M_c :=
      Finset.single_le_sum (f := fun k => 2 * (4 : ℝ) ^ |s₁| * (freqBracket k) ^ (-s₁))
        (fun k _ => mul_nonneg (by positivity)
          (Real.rpow_pos_of_pos (freqBracket_pos k) _).le) hm
    calc ‖(dyadicLowBump (N : ℤ) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u.toDist m‖
        = ‖(dyadicLowBump (N : ℤ) (freqToEuc m) : ℂ)‖ *
            ‖PeriodicDist.fourierCoeff n u.toDist m‖ := norm_mul _ _
      _ ≤ 1 * ‖PeriodicDist.fourierCoeff n u.toDist m‖ :=
            mul_le_mul_of_nonneg_right hbump (norm_nonneg _)
      _ = ‖PeriodicDist.fourierCoeff n u.toDist m‖ := one_mul _
      _ ≤ (2 * (4 : ℝ) ^ |s₁| * (freqBracket m) ^ (-s₁)) * ‖u‖ := htr
      _ ≤ M_c * ‖u‖ := mul_le_mul_of_nonneg_right hsup (norm_nonneg u)

/-- Finite-dimensional Fourier synthesis `c ↦ ∑_{m ∈ B} c_m e_m` into `B^{s₂}_{p, q₂}(𝕋ⁿ)`. -/
def besovLowSynthCLM {n : ℕ} (s₂ : ℝ) (p q₂ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₂)] (N : ℕ) :
    ({k : Freq n // k ∈ freqBox n (lpFreqBound (N : ℤ))} → ℂ) →L[ℂ] BesovSpace n s₂ p q₂ :=
  let B := freqBox n (lpFreqBound (N : ℤ))
  have hchar_mem : ∀ m : Freq n,
      MemBesov s₂ p q₂ (smoothToDist n (SmoothPeriodic.fourierChar m)) := fun m => by
    obtain ⟨j₀, hj₀, hvanish, _⟩ := exists_active_pair_dyadicBump m
    change besovNorm s₂ p q₂ (smoothToDist n (SmoothPeriodic.fourierChar m)) < ∞
    refine (besovSeqNorm_mono_q s₂ le_rfl (Fact.out : 1 ≤ q₂) _).trans_lt ?_
    rw [besovSeqNorm_one, tsum_eq_sum (s := ({j₀, j₀ + 1} : Finset ℤ))]
    · refine ENNReal.sum_lt_top.mpr fun j _ => ?_
      exact ENNReal.mul_lt_top (dyadicWeight_ne_top s₂ j).lt_top
        ((lpBlockFun_continuous j _).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hzero : lpBlockSmooth j (smoothToDist n (SmoothPeriodic.fourierChar m)) = 0 := by
        apply (smoothFourierEquiv n).injective; ext k
        change (lpBlockSmooth j _).fourierCoeff k = (smoothToSchw n 0) k
        rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist,
          SmoothPeriodic.fourierCoeff_fourierChar]
        by_cases hkm : m = k
        · subst hkm; simp [hvanish j hj.1 hj.2]
        · simp [hkm]
      have hfun : lpBlockFun j (smoothToDist n (SmoothPeriodic.fourierChar m)) = 0 := by
        ext t; change (lpBlockSmooth j _).onTorus t = 0
        rw [hzero]; obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
      rw [hfun, eLpNorm_zero, mul_zero]
  let synthLM : (B → ℂ) →ₗ[ℂ] BesovSpace n s₂ p q₂ :=
    { toFun := fun c =>
        ∑ m : B, c m • (⟨smoothToDist n (SmoothPeriodic.fourierChar m.1), hchar_mem m.1⟩ :
          BesovSpace n s₂ p q₂)
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [smul_smul, Finset.smul_sum] }
  synthLM.toContinuousLinearMap

/-- Finite-rank truncation operator `S_N : B^{s₁}_{p, ∞}(𝕋ⁿ) →L[ℂ] B^{s₂}_{p, q₂}(𝕋ⁿ)`. -/
def besovLowTruncCLM {n : ℕ} (s₁ s₂ : ℝ) (p q₂ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₂)] (N : ℕ) :
    BesovSpace n s₁ p (∞ : ℝ≥0∞) →L[ℂ] BesovSpace n s₂ p q₂ :=
  (besovLowSynthCLM s₂ p q₂ N).comp (besovLowCoeffCLM s₁ p N)

@[simp] theorem besovLowTruncCLM_toDist {n : ℕ} (s₁ s₂ : ℝ) (p q₂ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₂)] (N : ℕ) (u : BesovSpace n s₁ p (∞ : ℝ≥0∞)) :
    (besovLowTruncCLM s₁ s₂ p q₂ N u).toDist = lpLow (N : ℤ) u.toDist := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  have hsum_toDist : ∀ (F : Finset {k : Freq n // k ∈ freqBox n (lpFreqBound (N : ℤ))})
      (g : {k : Freq n // k ∈ freqBox n (lpFreqBound (N : ℤ))} → BesovSpace n s₂ p q₂),
      (∑ k ∈ F, g k).toDist = ∑ k ∈ F, (g k).toDist := fun F g => by
    classical
    induction F using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BesovSpace.add_toDist, ih]
  unfold besovLowTruncCLM besovLowSynthCLM besovLowCoeffCLM
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [hsum_toDist]
  change PeriodicDist.fourierCoeff n (∑ k : {k // k ∈ freqBox n (lpFreqBound (N : ℤ))}, _) m =
    PeriodicDist.fourierCoeff n (lpLow (N : ℤ) u.toDist) m
  rw [map_sum, fourierCoeff_lpLow]
  have hsum_eq :
      (∑ k : {k // k ∈ freqBox n (lpFreqBound (N : ℤ))},
          ((dyadicLowBump (N : ℤ) (freqToEuc k.1) : ℂ) *
            PeriodicDist.fourierCoeff n u.toDist k.1) *
            (if k.1 = m then (1 : ℂ) else 0)) =
        (dyadicLowBump (N : ℤ) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u.toDist m := by
    by_cases hm : m ∈ freqBox n (lpFreqBound (N : ℤ))
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro k _ hne
        have hk : k.1 ≠ m := fun h => hne (Subtype.ext h)
        simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : dyadicLowBump (N : ℤ) (freqToEuc m) = 0 := by
        by_contra hnz
        exact hm (mem_freqBox_of_dyadicLowBump_ne_zero hnz)
      rw [hzero, Complex.ofReal_zero, zero_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : k.1 ≠ m := fun h => hm (h ▸ k.2)
      simp [hk]
  have hsum_eval : ∀ (F : Finset {k : Freq n // k ∈ freqBox n (lpFreqBound (N : ℤ))})
      (g : {k : Freq n // k ∈ freqBox n (lpFreqBound (N : ℤ))} → TempSeq n),
      (∑ k ∈ F, g k) m = ∑ k ∈ F, g k m := fun F g => by
    classical
    induction F using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (g a m + ·) ih
  rw [hsum_eval]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans hsum_eq
  rw [BesovSpace.smul_toDist, map_smul]
  change _ * PeriodicDist.fourierCoeff n (smoothToDist n (SmoothPeriodic.fourierChar k.1)) m = _
  rw [fourierCoeff_smoothToDist, SmoothPeriodic.fourierCoeff_fourierChar]

/-- Every finite-rank truncation `besovLowTruncCLM` is a compact operator. -/
theorem isCompactOperator_besovLowTruncCLM {n : ℕ} (s₁ s₂ : ℝ) (p q₂ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₂)] (N : ℕ) :
    IsCompactOperator (besovLowTruncCLM (n := n) s₁ s₂ p q₂ N) := by
  have hid : IsCompactOperator
      (_root_.id : ({k : Freq n // k ∈ freqBox n (lpFreqBound (N : ℤ))} → ℂ) →
        ({k : Freq n // k ∈ freqBox n (lpFreqBound (N : ℤ))} → ℂ)) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  exact (hid.clm_comp (besovLowSynthCLM s₂ p q₂ N)).comp_clm (besovLowCoeffCLM s₁ p N)

/-- **Compactness of strict-regularity embedding** `B^{s₁}_{p, ∞}(𝕋ⁿ) ↪ B^{s₂}_{p, q₂}(𝕋ⁿ)`
(`s₂ < s₁`): the finite-rank operators `S_N` converge to `besovEmbedS` in operator norm. -/
theorem isCompactOperator_besovEmbedS_top {n : ℕ} {s₁ s₂ : ℝ} (hs : s₂ < s₁) (p q₂ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₂)] :
    IsCompactOperator (besovEmbedS (n := n) hs p (∞ : ℝ≥0∞) q₂) := by
  refine isCompactOperator_of_tendsto (σ₁₂ := RingHom.id ℂ) (l := atTop)
    (F := fun N : ℕ => besovLowTruncCLM (n := n) s₁ s₂ p q₂ N)
    (f := besovEmbedS (n := n) hs p (∞ : ℝ≥0∞) q₂) ?_
    (Eventually.of_forall fun N => isCompactOperator_besovLowTruncCLM s₁ s₂ p q₂ N)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := (besovScaleConst s₁ s₂).toReal * (1 + lpUniformConst n)
  have hC0 : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg (by linarith [lpUniformConst_nonneg n])
  have hd : 0 < s₁ - s₂ := sub_pos.mpr hs
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ‖besovLowTruncCLM (n := n) s₁ s₂ p q₂ N - besovEmbedS hs p (∞ : ℝ≥0∞) q₂‖ ≤
        C * (2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂)) := fun N hN => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (by positivity)) fun u => ?_
    rw [sub_apply, norm_sub_rev]
    change (besovNorm s₂ p q₂ (u.toDist - (besovLowTruncCLM s₁ s₂ p q₂ N u).toDist)).toReal ≤ _
    rw [besovLowTruncCLM_toDist]
    have hle := besovNorm_sub_lpLow_le (p := p) (q₂ := q₂) hs hN u.toDist
    have hfin : besovScaleConst s₁ s₂ * ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂))) *
        (1 + ENNReal.ofReal (lpUniformConst n)) * besovNorm s₁ p (∞ : ℝ≥0∞) u.toDist ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
          ENNReal.ofReal_ne_top⟩)) u.mem.ne
    have htr := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_pos_of_pos two_pos _).le,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (lpUniformConst_nonneg n)] at htr
    refine htr.trans_eq ?_
    change _ = C * (2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂)) * (besovNorm s₁ p (∞ : ℝ≥0∞) u.toDist).toReal
    dsimp only [C]; ring
  have hgeom : Tendsto (fun N : ℕ => C * (2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂))) atTop (𝓝 0) := by
    have hr_lt : (2 : ℝ) ^ (-(s₁ - s₂)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hd)
    have hr_nn : 0 ≤ (2 : ℝ) ^ (-(s₁ - s₂)) := (Real.rpow_pos_of_pos two_pos _).le
    have hpow : ∀ N : ℕ, (2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂)) = ((2 : ℝ) ^ (-(s₁ - s₂))) ^ N :=
      fun N => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    simp_rw [hpow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C
  refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩) hgeom
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound N hN

/-- General continuous linear embedding
`B^{s₁}_{p₁, q₁}(𝕋ⁿ) →L[ℂ] B^{s₁ - n max(0, 1/p₁ - 1/p₂)}_{p₂, ∞}(𝕋ⁿ)` combining Sobolev–Besov
(`p₁ ≤ p₂`) and probability-space Hölder (`p₂ < p₁`). -/
def besovEmbedToCriticalTop {n : ℕ} (s₁ : ℝ) (p₁ p₂ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] :
    BesovSpace n s₁ p₁ q₁ →L[ℂ]
      BesovSpace n (s₁ - (n : ℝ) * max 0 (p₁⁻¹.toReal - p₂⁻¹.toReal)) p₂ (∞ : ℝ≥0∞) := by
  by_cases hp₁₂ : p₁ ≤ p₂
  · have hmax : max (0 : ℝ) (p₁⁻¹.toReal - p₂⁻¹.toReal) = p₁⁻¹.toReal - p₂⁻¹.toReal := by
      refine max_eq_right (sub_nonneg.mpr ?_)
      have h1 : p₁⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
        (ENNReal.inv_le_one.mpr (Fact.out : 1 ≤ p₁))
      have h21 : p₂⁻¹ ≤ p₁⁻¹ := ENNReal.inv_le_inv.mpr hp₁₂
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top h1 h21) h1).mpr h21
    exact (besovCastS (by rw [hmax]) p₂ (∞ : ℝ≥0∞)).comp
      ((besovEmbedQ _ p₂ (q₁ := q₁) (q₂ := ∞) le_top).comp (besovEmbedSobolev s₁ hp₁₂))
  · have hp₂₁ : p₂ ≤ p₁ := le_of_not_ge hp₁₂
    have hmax : max (0 : ℝ) (p₁⁻¹.toReal - p₂⁻¹.toReal) = 0 := by
      refine max_eq_left (sub_nonpos.mpr ?_)
      have h2 : p₂⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
        (ENNReal.inv_le_one.mpr (Fact.out : 1 ≤ p₂))
      have h12 : p₁⁻¹ ≤ p₂⁻¹ := ENNReal.inv_le_inv.mpr hp₂₁
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top h2 h12) h2).mpr h12
    have hsub : s₁ = s₁ - (n : ℝ) * max (0 : ℝ) (p₁⁻¹.toReal - p₂⁻¹.toReal) := by
      rw [hmax, mul_zero, sub_zero]
    exact (besovCastS hsub p₂ (∞ : ℝ≥0∞)).comp
      ((besovEmbedQ s₁ p₂ (q₁ := q₁) (q₂ := ∞) le_top).comp (besovEmbedHolderP s₁ q₁ hp₂₁))

theorem besovEmbedToCriticalTop_toDist {n : ℕ} (s₁ : ℝ) (p₁ p₂ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] (u : BesovSpace n s₁ p₁ q₁) :
    (besovEmbedToCriticalTop s₁ p₁ p₂ q₁ u).toDist = u.toDist := by
  unfold besovEmbedToCriticalTop
  split_ifs with hp₁₂
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, besovCastS_toDist,
      besovEmbedQ_toDist, besovEmbedSobolev_toDist]
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, besovCastS_toDist,
      besovEmbedQ_toDist, besovEmbedHolderP_toDist]

/-- **Rellich–Kondrachov continuous linear embedding** (`Theorem 2.2 (4)`):
`B^{s₁}_{p₁, q₁}(𝕋ⁿ) →L[ℂ] B^{s₂}_{p₂, q₂}(𝕋ⁿ)` whenever
`s₂ < s₁ - n * max 0 (1/p₁ - 1/p₂)`. -/
def besovEmbedRellich {n : ℕ} {s₁ s₂ : ℝ} (p₁ p₂ q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hgap : s₂ < s₁ - (n : ℝ) * max 0 (p₁⁻¹.toReal - p₂⁻¹.toReal)) :
    BesovSpace n s₁ p₁ q₁ →L[ℂ] BesovSpace n s₂ p₂ q₂ :=
  (besovEmbedS hgap p₂ (∞ : ℝ≥0∞) q₂).comp (besovEmbedToCriticalTop s₁ p₁ p₂ q₁)

@[simp] theorem besovEmbedRellich_toDist {n : ℕ} {s₁ s₂ : ℝ} (p₁ p₂ q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hgap : s₂ < s₁ - (n : ℝ) * max 0 (p₁⁻¹.toReal - p₂⁻¹.toReal))
    (u : BesovSpace n s₁ p₁ q₁) :
    (besovEmbedRellich p₁ p₂ q₁ q₂ hgap u).toDist = u.toDist := by
  simp [besovEmbedRellich, besovEmbedToCriticalTop_toDist]

theorem besovEmbedRellich_injective {n : ℕ} {s₁ s₂ : ℝ} (p₁ p₂ q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hgap : s₂ < s₁ - (n : ℝ) * max 0 (p₁⁻¹.toReal - p₂⁻¹.toReal)) :
    Function.Injective (besovEmbedRellich (n := n) p₁ p₂ q₁ q₂ hgap) :=
  fun _ _ h => BesovSpace.ext (by
    simpa [besovEmbedRellich_toDist] using congrArg BesovSpace.toDist h)

/-- **Rellich–Kondrachov compactness theorem** (`Theorem 2.2 (4)`):
`besovEmbedRellich : B^{s₁}_{p₁, q₁}(𝕋ⁿ) →L[ℂ] B^{s₂}_{p₂, q₂}(𝕋ⁿ)` is a compact operator
whenever `s₂ < s₁ - n * max 0 (1/p₁ - 1/p₂)`. -/
theorem isCompactOperator_besovEmbedRellich {n : ℕ} {s₁ s₂ : ℝ} (p₁ p₂ q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hgap : s₂ < s₁ - (n : ℝ) * max 0 (p₁⁻¹.toReal - p₂⁻¹.toReal)) :
    IsCompactOperator (besovEmbedRellich (n := n) p₁ p₂ q₁ q₂ hgap) :=
  (isCompactOperator_besovEmbedS_top hgap p₂ q₂).comp_clm _

/-! ### Theorem 2.2: Sharp Besov Embeddings, Log-Convex Interpolation, and Compactness -/

/-- **Theorem 2.2 (Sharp Besov embeddings, log-convex interpolation, and compactness).**
Packages:
1. Scale (`q₁ ≤ q₂`, `s₂ < s₁`) and Sobolev–Besov (`p₁ ≤ p₂`) continuous injective embeddings.
2. Sharp endpoint embeddings `B^{n/p}_{p, 1}(𝕋ⁿ) ↪ C(𝕋ⁿ) ↪ L^∞(𝕋ⁿ)` and
   `B^0_{p, 1}(𝕋ⁿ) ↪ L^p(𝕋ⁿ) ↪ B^0_{p, ∞}(𝕋ⁿ)`.
3. Log-convex interpolation `B^{s₀}_{p, ∞} × B^{s₁}_{p, ∞} → B^{(1-θ)s₀ + θs₁}_{p, 1}`.
4. Rellich–Kondrachov compactness of `B^{s₁}_{p₁, q₁}(𝕋ⁿ) ↪ B^{s₂}_{p₂, q₂}(𝕋ⁿ)` whenever
   `s₂ < s₁ - n * max 0 (1/p₁ - 1/p₂)`. -/
theorem thm_besov_embeddings_compactness (n : ℕ) :
    (∀ (s : ℝ) (p q₁ q₂ : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)], q₁ ≤ q₂ →
        ∃ T : BesovSpace n s p q₁ →L[ℂ] BesovSpace n s p q₂,
          Function.Injective T ∧ ∀ u, (T u).toDist = u.toDist) ∧
    (∀ (s₁ s₂ : ℝ) (p q₁ q₂ : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)], s₂ < s₁ →
        ∃ T : BesovSpace n s₁ p q₁ →L[ℂ] BesovSpace n s₂ p q₂,
          Function.Injective T ∧ ∀ u, (T u).toDist = u.toDist) ∧
    (∀ (s : ℝ) (p₁ p₂ q : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)], p₁ ≤ p₂ →
        ∃ T : BesovSpace n s p₁ q →L[ℂ]
            BesovSpace n (s - (n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)) p₂ q,
          Function.Injective T ∧ ∀ u, (T u).toDist = u.toDist) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        (∃ T : BesovSpace n ((n : ℝ) * p⁻¹.toReal) p 1 →L[ℂ] C(Torus n, ℂ),
          Function.Injective T ∧ ∀ u, continuousToDist n (T u) = u.toDist) ∧
        (∃ T : C(Torus n, ℂ) →L[ℂ] Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n),
          Function.Injective T ∧ ∀ f, ‖T f‖ = ‖f‖) ∧
        (∃ T : BesovSpace n 0 p 1 →L[ℂ] Lp ℂ p (torusMeasure n),
          Function.Injective T ∧ ∀ u, lpToDist n p (T u) = u.toDist) ∧
        (∃ T : Lp ℂ p (torusMeasure n) →L[ℂ] BesovSpace n 0 p (∞ : ℝ≥0∞),
          Function.Injective T ∧ ∀ f, (T f).toDist = lpToDist n p f)) ∧
    (∀ {s₀ s₁ θ : ℝ}, s₀ < s₁ → 0 < θ → θ < 1 → ∀ (p : ℝ≥0∞) (u : PeriodicDist n),
        besovNorm ((1 - θ) * s₀ + θ * s₁) p 1 u ≤
          besovInterpConst s₀ s₁ θ *
            (besovNorm s₀ p (∞ : ℝ≥0∞) u) ^ (1 - θ) *
            (besovNorm s₁ p (∞ : ℝ≥0∞) u) ^ θ) ∧
    (∀ (s₁ s₂ : ℝ) (p₁ p₂ q₁ q₂ : ℝ≥0∞)
        [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)],
        s₂ < s₁ - (n : ℝ) * max 0 (p₁⁻¹.toReal - p₂⁻¹.toReal) →
        ∃ T : BesovSpace n s₁ p₁ q₁ →L[ℂ] BesovSpace n s₂ p₂ q₂,
          Function.Injective T ∧ IsCompactOperator T ∧ ∀ u, (T u).toDist = u.toDist) := by
  refine ⟨fun s p q₁ q₂ _ _ _ h12 =>
      ⟨besovEmbedQ s p h12, besovEmbedQ_injective s p h12, besovEmbedQ_toDist s p h12⟩,
    fun s₁ s₂ p q₁ q₂ _ _ _ hs =>
      ⟨besovEmbedS hs p q₁ q₂, besovEmbedS_injective hs p q₁ q₂, besovEmbedS_toDist hs p q₁ q₂⟩,
    fun s p₁ p₂ q _ _ _ hp₁₂ =>
      ⟨besovEmbedSobolev s hp₁₂, besovEmbedSobolev_injective s hp₁₂,
        besovEmbedSobolev_toDist s hp₁₂⟩,
    fun p _ =>
      ⟨⟨besovCriticalToContinuous n p, besovCriticalToContinuous_injective n p,
          fun u => continuousToDist_besovCriticalToContinuous u⟩,
       ⟨continuousToLp n (∞ : ℝ≥0∞), continuousToLp_injective n (∞ : ℝ≥0∞),
          continuousToLp_top_isometry n⟩,
       ⟨besovZeroOneToLp n p, besovZeroOneToLp_injective n p, fun u => lpToDist_besovZeroOneToLp u⟩,
       ⟨lpToBesovZeroTop n p, lpToBesovZeroTop_injective n p,
          fun f => lpToBesovZeroTop_toDist f⟩⟩,
    fun hs hθ0 hθ1 p u => besovNorm_interp hs hθ0 hθ1 p u,
    fun s₁ s₂ p₁ p₂ q₁ q₂ _ _ _ _ hgap =>
      ⟨besovEmbedRellich p₁ p₂ q₁ q₂ hgap, besovEmbedRellich_injective p₁ p₂ q₁ q₂ hgap,
        isCompactOperator_besovEmbedRellich p₁ p₂ q₁ q₂ hgap,
        besovEmbedRellich_toDist p₁ p₂ q₁ q₂ hgap⟩⟩

end BotgeAnalysis3Lean.Besov
