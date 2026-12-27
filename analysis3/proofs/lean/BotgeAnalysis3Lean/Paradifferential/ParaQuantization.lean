/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.Symbols

/-!
# Paradifferential Quantization `T_a` and Mapping Theorem (Theorem 4.3 (1))

This module quantizes paradifferential symbols `a ∈ Γ^m_r(𝕋ⁿ)` (and weak `L^∞` symbols
`a ∈ Γ^m_0(𝕋ⁿ)`) into operators `T_a : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)` at physical frequency `2π k`:

* `paraBlockSmooth`, `paraBlockFun`, `fourierCoeff_paraBlockSmooth_eq_zero_of_le`,
  `fourierCoeff_paraBlockSmooth_eq_zero_of_ge`: exact dyadic paradifferential blocks
  `Op(S_{j-2}^x a)(Δ_j u)` supported in the strict annulus `{(5/12) 2^j < |ξ| < 3 · 2^j}`.
* `eLpNorm_paraBlock_le`, `paraOp`, `lpBlockSmooth_paraOp`, `besovNorm_paraOp_le`, `paraOpCLM`:
  **Mapping Theorem (Theorem 4.3 (1))** `T_a : B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^{s-m}_{p,q}(𝕋ⁿ)` for all
  `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`, with operator norm controlled by `symbolSeminorm (n + 2) a`.
* `eLpNorm_weakParaBlock_le`: single-block `L^p` bound under the weaker `L^∞` spatial seminorm
  `weakSymbolSeminorm (n + 2) a`.
* `paraBlockSmooth_symOfSpatial`: exact reduction to Bony's paraproduct `S_{j-2} f · Δ_j u`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 3. Paradifferential quantization `T_a` and Mapping Theorem 4.3 (1) -/

section QuantizationAndMapping

/-- Dyadic paradifferential block `Op(S_{j-2}^x a)(Δ_j u) ∈ C^∞(𝕋ⁿ)` for `j ≥ 2` (and `0` for
`j < 2`), quantized at physical frequency `2π k`. -/
def paraBlockSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (j : ℤ)
    (u : PeriodicDist n) : SmoothPeriodic n :=
  if 2 ≤ j then
    ∑ k ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
        (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist *
          SmoothPeriodic.fourierChar k)
  else 0

/-- Continuous torus realization `paraBlockFun a j u : 𝕋ⁿ → ℂ` of the `j`-th paradifferential
block. -/
def paraBlockFun {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (j : ℤ)
    (u : PeriodicDist n) : Torus n → ℂ :=
  (paraBlockSmooth a j u).onTorus

theorem paraBlockFun_continuous {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (j : ℤ)
    (u : PeriodicDist n) : Continuous (paraBlockFun a j u) :=
  (paraBlockSmooth a j u).onTorus.continuous

theorem paraBlockSmooth_add_right {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (j : ℤ)
    (u v : PeriodicDist n) :
    paraBlockSmooth a j (u + v) = paraBlockSmooth a j u + paraBlockSmooth a j v := by
  unfold paraBlockSmooth
  split_ifs
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, TempSeq.add_apply, mul_add, add_smul]
  · simp

theorem paraBlockSmooth_smul_right {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (j : ℤ)
    (c : ℂ) (u : PeriodicDist n) :
    paraBlockSmooth a j (c • u) = c • paraBlockSmooth a j u := by
  unfold paraBlockSmooth
  split_ifs
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, TempSeq.smul_apply, smul_smul]; congr 1; ring
  · simp

theorem fourierCoeff_paraBlockSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {j : ℤ} (hj : 2 ≤ j) (u : PeriodicDist n) (ξm : Freq n) :
    (paraBlockSmooth a j u).fourierCoeff ξm =
      ∑ k ∈ freqBox n (lpFreqBound j),
        ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) *
          ((dyadicLowBump (j - 2) (freqToEuc (ξm - k)) : ℂ) *
            PeriodicDist.fourierCoeff n (a.val ((2 * Real.pi) • freqToEuc k)).toDist (ξm - k)) := by
  unfold paraBlockSmooth
  simp only [hj, ↓reduceIte]
  have hsum_fc : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ k ∈ S, g k).fourierCoeff ξm = ∑ k ∈ S, (g k).fourierCoeff ξm := fun S g => by
    classical
    induction S using Finset.induction with
    | empty =>
      change ∫ t : Torus n, UnitAddTorus.mFourier (-ξm) t • (0 : SmoothPeriodic n).onTorus t
        ∂(torusMeasure n) = 0
      have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
        obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
      simp_rw [h0, smul_zero, integral_zero]
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.fourierCoeff_add, ih]
  rw [hsum_fc]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomm : lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist *
      SmoothPeriodic.fourierChar k =
      SmoothPeriodic.fourierChar k *
        lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist := by
    ext x; simp [SmoothPeriodic.mul_apply, mul_comm]
  rw [SmoothPeriodic.fourierCoeff_smul, hcomm,
    fourierCoeff_fourierChar_mul, fourierCoeff_lpLowSmooth]

/-- Annulus lower bound: `(paraBlockSmooth a j u)̂(ξm) = 0` whenever `‖ξm‖ ≤ (5/12) 2^j`. -/
theorem fourierCoeff_paraBlockSmooth_eq_zero_of_le {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {j : ℤ} (u : PeriodicDist n) {ξm : Freq n}
    (hξ : ‖freqToEuc ξm‖ ≤ (5 / 12 : ℝ) * (2 : ℝ) ^ j) :
    (paraBlockSmooth a j u).fourierCoeff ξm = 0 := by
  by_cases hj : 2 ≤ j
  · rw [fourierCoeff_paraBlockSmooth a hj]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : ‖freqToEuc k‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j
    · rw [dyadicBump_eq_zero_of_norm_le (by omega) hk]; simp
    · push Not at hk
      have hdiff : (4 / 3 : ℝ) * (2 : ℝ) ^ (j - 2) ≤ ‖freqToEuc (ξm - k)‖ := by
        have htri : ‖freqToEuc k‖ ≤ ‖freqToEuc ξm‖ + ‖freqToEuc (ξm - k)‖ := by
          have heq : freqToEuc k = freqToEuc ξm - freqToEuc (ξm - k) := by
            ext i; simp [freqToEuc, freqToReal]
          conv_lhs => rw [heq]
          exact norm_sub_le _ _
        have h2 : (2 : ℝ) ^ (j - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ j := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
        linarith
      rw [dyadicLowBump_eq_zero_of_norm_ge (by omega) hdiff]; simp
  · unfold paraBlockSmooth; simp only [hj, ↓reduceIte]
    change ∫ t : Torus n, UnitAddTorus.mFourier (-ξm) t • (0 : SmoothPeriodic n).onTorus t
      ∂(torusMeasure n) = 0
    have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
    simp_rw [h0, smul_zero, integral_zero]

/-- Annulus upper bound: `(paraBlockSmooth a j u)̂(ξm) = 0` whenever `3 · 2^j ≤ ‖ξm‖`. -/
theorem fourierCoeff_paraBlockSmooth_eq_zero_of_ge {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {j : ℤ} (u : PeriodicDist n) {ξm : Freq n}
    (hξ : 3 * (2 : ℝ) ^ j ≤ ‖freqToEuc ξm‖) :
    (paraBlockSmooth a j u).fourierCoeff ξm = 0 := by
  by_cases hj : 2 ≤ j
  · rw [fourierCoeff_paraBlockSmooth a hj]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (8 / 3 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc k‖
    · rw [dyadicBump_eq_zero_of_norm_ge (by omega) hk]; simp
    · push Not at hk
      have hdiff : (4 / 3 : ℝ) * (2 : ℝ) ^ (j - 2) ≤ ‖freqToEuc (ξm - k)‖ := by
        have htri : ‖freqToEuc ξm‖ ≤ ‖freqToEuc (ξm - k)‖ + ‖freqToEuc k‖ := by
          have heq : freqToEuc ξm = freqToEuc (ξm - k) + freqToEuc k := by
            ext i; simp [freqToEuc, freqToReal]
          conv_lhs => rw [heq]
          exact norm_add_le _ _
        have h2 : (2 : ℝ) ^ (j - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ j := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
        linarith
      rw [dyadicLowBump_eq_zero_of_norm_ge (by omega) hdiff]; simp
  · unfold paraBlockSmooth; simp only [hj, ↓reduceIte]
    change ∫ t : Torus n, UnitAddTorus.mFourier (-ξm) t • (0 : SmoothPeriodic n).onTorus t
      ∂(torusMeasure n) = 0
    have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
    simp_rw [h0, smul_zero, integral_zero]

/-- Countable Minkowski inequality for `eLpNorm` on `𝕋ⁿ` (all `1 ≤ p ≤ ∞`). -/
theorem eLpNorm_tsum_countable_le {n : ℕ} {ι : Type*} [Countable ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ι → Torus n → ℂ} (hf_cont : ∀ i, Continuous (f i))
    (hf_sum : ∀ x : Torus n, Summable (fun i => ‖f i x‖)) :
    eLpNorm (fun x => ∑' i, f i x) p (torusMeasure n) ≤
      ∑' i, eLpNorm (f i) p (torusMeasure n) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  have hpt : ∀ x : Torus n, ‖∑' i, f i x‖ₑ ≤ ∑' i, ‖f i x‖ₑ := fun x => by
    rw [← ofReal_norm]
    have h1 : ‖∑' i, f i x‖ ≤ ∑' i, ‖f i x‖ := norm_tsum_le_tsum_norm (hf_sum x)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hf_sum x)]
    simp_rw [ofReal_norm]
    exact le_rfl
  have htsum_aesm : AEStronglyMeasurable (fun x => ∑' i, f i x) (torusMeasure n) := by
    classical
    let e : Encodable ι := Classical.choice (nonempty_encodable ι)
    let F : ℕ → Finset ι := fun N =>
      (Finset.range N).biUnion fun k => (e.decode k).toFinset
    let partialS : ℕ → Torus n → ℂ := fun N x => ∑ i ∈ F N, f i x
    have hmeas_p : ∀ N : ℕ, AEStronglyMeasurable (partialS N) (torusMeasure n) := fun N =>
      Continuous.aestronglyMeasurable (continuous_finsetSum _ fun i _ => hf_cont i)
    have hF_tend : Tendsto F atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup (fun i => e.encode i + 1), fun N hN i hi => ?_⟩
      simp only [F, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
      refine ⟨e.encode i, ?_, e.encodek i⟩
      have hle : e.encode i + 1 ≤ s.sup (fun j => e.encode j + 1) :=
        Finset.le_sup (f := fun j => e.encode j + 1) hi
      omega
    have htend : ∀ x : Torus n, Tendsto (fun N => partialS N x) atTop (𝓝 (∑' i, f i x)) :=
      fun x => (Summable.of_norm (hf_sum x)).hasSum.comp hF_tend
    exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_p (Eventually.of_forall htend)
  have h1 : eLpNorm (fun x => ∑' i, f i x) p (torusMeasure n) ≤
      ennrealLpNorm (fun x => ∑' i, ‖f i x‖ₑ) p (torusMeasure n) := by
    rw [eLpNorm_eq_ennrealLpNorm htsum_aesm]
    exact ennrealLpNorm_mono_ae (Eventually.of_forall hpt) p
  have hmeas_prod : Measurable (Function.uncurry fun (x : Torus n) (i : ι) => ‖f i x‖ₑ) :=
    measurable_from_prod_countable_left fun i => (hf_cont i).measurable.eNorm
  have hmink : ennrealLpNorm (fun x => ∫⁻ i : ι, ‖f i x‖ₑ ∂Measure.count) p (torusMeasure n) ≤
      ∫⁻ i : ι, ennrealLpNorm (fun x => ‖f i x‖ₑ) p (torusMeasure n) ∂Measure.count :=
    ennreal_minkowski_integral_le hp hmeas_prod.aemeasurable
  have hrhs : ∫⁻ i : ι, ennrealLpNorm (fun x => ‖f i x‖ₑ) p (torusMeasure n) ∂Measure.count =
      ∑' i, eLpNorm (f i) p (torusMeasure n) := by
    rw [lintegral_count]
    exact tsum_congr fun i => (eLpNorm_eq_ennrealLpNorm (hf_cont i).aestronglyMeasurable).symm
  simp_rw [lintegral_count] at hmink
  exact h1.trans (hmink.trans_eq (by simpa only [lintegral_count] using hrhs))

/-- Explicit constant in the single-block `L^p` estimate `eLpNorm_paraBlock_le`. -/
def paraBlockConst (n : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) : ℝ :=
  lpUniformConst n * ‖metivierToContinuous n hr‖ *
    elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
    physScaleConst m (n + 2) * (∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ)))

theorem paraBlockConst_nonneg (n : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ paraBlockConst n m hr := by
  unfold paraBlockConst elemSymbolConst symDecayConst
  have hU0 : 0 ≤ lpUniformConst n := lpUniformConst_nonneg n
  have hB0 : 0 ≤ shellCutoffBound n (n + 2) := (isShellCutoff_shellCutoff n (n + 2)).nonneg
  have hS0 : 0 ≤ ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ)) :=
    tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
  positivity [hU0, hB0, hS0, physScaleConst_pos m (n + 2)]

/-- Pointwise evaluation of `paraBlockFun a j u` as `opTrigPoly`. -/
theorem paraBlockFun_eq_opTrigPoly {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {j : ℤ} (hj : 2 ≤ j) (u : PeriodicDist n) (x : Torus n) :
    paraBlockFun a j u x =
      opTrigPoly (freqBox n (lpFreqBound j))
        (fun t k => (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus t)
        (fun k => (dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) x := by
  obtain ⟨y, rfl⟩ := torusMk_surjective n x
  unfold paraBlockFun paraBlockSmooth opTrigPoly
  simp only [hj, ↓reduceIte, SmoothPeriodic.onTorus_torusMk]
  have heval : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ k ∈ S, g k) y = ∑ k ∈ S, g k y := fun S g => by
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
  rw [heval]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply, ← SmoothPeriodic.onTorus_torusMk,
    ← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
  ring

/-- **Uniform single-block `L^p` mapping bound** (`1 ≤ p ≤ ∞`, `j ≥ 2`, `r > 0`):
`‖Op(S_{j-2}^x a)(Δ_j u)‖_{L^p} ≤ C_{n,m,r} M^m_r(a; n + 2) 2^{jm} ‖Δ_j u‖_{L^p}`. -/
theorem eLpNorm_paraBlock_le {n : ℕ} {m r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : SymbolClass n m r) {j : ℤ} (hj : 2 ≤ j) (u : PeriodicDist n) :
    eLpNorm (paraBlockFun a j u) p (torusMeasure n) ≤
      ENNReal.ofReal (paraBlockConst n m hr * symbolSeminorm (n + 2) a *
        (2 : ℝ) ^ ((j : ℝ) * m)) * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  have hdec := elemCoeff_decay_and_reconstruct (n + 2) a
  rcases hdec.2 le_rfl j hj with ⟨hsum_c, hrec⟩
  let cFun : (Fin n → ℤ) → Torus n → ℂ := fun ℓ x =>
    (lpLowSmooth (j - 2) (elemCoeff a j ℓ).toDist).onTorus x
  have hc_le : ∀ ℓ : Fin n → ℤ, ∀ x : Torus n,
      ‖cFun ℓ x‖ ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖ :=
    fun ℓ x => (ContinuousMap.norm_coe_le_norm _ x).trans
      (((lpLowMetivierCLM n hr (j - 2)).le_opNorm (elemCoeff a j ℓ)).trans
        (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (j - 2)) (norm_nonneg _)))
  have hc_sum : ∀ x : Torus n, Summable (fun ℓ : Fin n → ℤ => ‖cFun ℓ x‖) := fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => hc_le ℓ x)
      (hsum_c.mul_left _)
  let S : Finset (Freq n) := (freqBox n (lpFreqBound j)).filter
    (fun k => dyadicBump j (freqToEuc k) ≠ 0)
  let vHat : Freq n → ℂ := fun k =>
    (dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k
  have htrig_eq : ∀ t : Torus n, trigPoly S vHat t = lpBlockFun j u t := fun t => by
    obtain ⟨y, rfl⟩ := torusMk_surjective n t
    unfold trigPoly lpBlockFun
    rw [SmoothPeriodic.onTorus_torusMk]
    change ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k (torusMk y) =
      (∑ k ∈ freqBox n (lpFreqBound j), vHat k • SmoothPeriodic.fourierChar k) y
    have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
        (∑ k ∈ F, g k) y = ∑ k ∈ F, g k y := fun F g => by
      classical
      induction F using Finset.induction with
      | empty => simp
      | @insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
    rw [heval]
    have hfilt : ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k (torusMk y) =
        ∑ k ∈ freqBox n (lpFreqBound j), vHat k * UnitAddTorus.mFourier k (torusMk y) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkS => ?_
      simp only [S, Finset.mem_filter, not_and, not_not] at hkS
      have h0 : dyadicBump j (freqToEuc k) = 0 := hkS (by assumption)
      simp [vHat, h0]
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.fourierChar_onTorus]
  have hop_eq : ∀ x : Torus n, paraBlockFun a j u x =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
        ∑' ℓ : Fin n → ℤ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ) := fun x => by
    rw [paraBlockFun_eq_opTrigPoly a hj u x]
    have hfilt_op :
        opTrigPoly (freqBox n (lpFreqBound j))
            (fun t k =>
              (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus t)
            vHat x =
          opTrigPoly S
            (fun t k =>
              (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus t)
            vHat x := by
      unfold opTrigPoly
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS => ?_
      simp only [S, Finset.mem_filter, hk, true_and, not_not] at hkS
      simp [vHat, hkS]
    rw [hfilt_op]
    have hb : ∀ k ∈ S,
        (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus x =
          ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
            ∑' ℓ : Fin n → ℤ, symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * cFun ℓ x := by
      intro k hk
      have hne : dyadicBump j (freqToEuc k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hk_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc k‖ := by
        by_contra hle; push Not at hle
        exact hne (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have hk_hi : ‖freqToEuc k‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
        by_contra hge; push Not at hge
        exact hne (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
      have hrec_k := hrec k (by linarith) (by linarith)
      let evX : MetivierSpace n r →L[ℂ] ℂ :=
        (ContinuousMap.evalCLM ℂ x).comp (lpLowMetivierCLM n hr (j - 2))
      have hterm_sum : Summable (fun ℓ : Fin n → ℤ =>
          symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff a j ℓ) :=
        Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_c)
      have hev := congrArg evX hrec_k
      change (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus x = _
        at hev
      rw [hev, ← algebraMap_smul ℂ ((2 : ℝ) ^ ((j : ℝ) * m)), map_smul, smul_eq_mul,
        ← (evX.hasSum hterm_sum.hasSum).tsum_eq]
      congr 1
      refine tsum_congr fun ℓ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    have htrans := opTrigPoly_eq_tsum_translate S
      (b := fun t k =>
        (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus t)
      (c := cFun) vHat (hc_sum x) hb
    rw [htrans.2]
    congr 1
    refine tsum_congr fun ℓ => by rw [htrig_eq]
  have hfun_eq : paraBlockFun a j u =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) •
        (fun x => ∑' ℓ : Fin n → ℤ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) :=
    funext hop_eq
  rw [hfun_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
  have hcont_term : ∀ ℓ : Fin n → ℤ,
      Continuous (fun x => cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) := fun ℓ =>
    (lpLowSmooth (j - 2) (elemCoeff a j ℓ).toDist).onTorus.continuous.mul
      ((lpBlockFun_continuous j u).comp (continuous_id.add continuous_const))
  have hsum_x : ∀ x : Torus n,
      Summable (fun ℓ : Fin n → ℤ => ‖cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)‖) := fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm (lpBlockSmooth j u).onTorus _) (norm_nonneg _))
      ((hc_sum x).mul_right _)
  have hmink := eLpNorm_tsum_countable_le hp hcont_term hsum_x
  have hterm_le : ∀ ℓ : Fin n → ℤ,
      eLpNorm (fun x => cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) p (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖) *
          eLpNorm (lpBlockFun j u) p (torusMeasure n) := fun ℓ => by
    set Cℓ : ℝ := lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖
    have hCℓ0 : 0 ≤ Cℓ := by positivity [lpUniformConst_nonneg n]
    have hpt : ∀ x : Torus n,
        ‖cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)‖ ≤
          ‖((Cℓ : ℂ) • (fun y => lpBlockFun j u (y + shiftTorus j ℓ))) x‖ := fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hCℓ0]
      exact mul_le_mul_of_nonneg_right (hc_le ℓ x) (norm_nonneg _)
    calc eLpNorm (fun x => cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) p (torusMeasure n)
        ≤ eLpNorm ((Cℓ : ℂ) • (fun y => lpBlockFun j u (y + shiftTorus j ℓ))) p
            (torusMeasure n) := eLpNorm_mono (hcont_term ℓ).aestronglyMeasurable hpt
      _ = ENNReal.ofReal Cℓ *
            eLpNorm (fun y => lpBlockFun j u (y + shiftTorus j ℓ)) p (torusMeasure n) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCℓ0]
      _ = ENNReal.ofReal Cℓ * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
          rw [eLpNorm_translate_unitAddTorus (lpBlockFun_aestronglyMeasurable j u)
            (shiftTorus j ℓ) p]
  have hdecay_sum : ∑' ℓ : Fin n → ℤ,
      lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖ ≤
      paraBlockConst n m hr * symbolSeminorm (n + 2) a := by
    have hbr_sum : Summable (fun ℓ : Fin n → ℤ => (symBracket ℓ) ^ (-(n + 2 : ℝ))) :=
      summable_symBracket_rpow_neg (by linarith)
    have hpt_ℓ : ∀ ℓ : Fin n → ℤ,
        lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖ ≤
          (lpUniformConst n * ‖metivierToContinuous n hr‖ *
            elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
            physScaleConst m (n + 2) * symbolSeminorm (n + 2) a) *
            (symBracket ℓ) ^ (-(n + 2 : ℝ)) := fun ℓ => by
      have hd := hdec.1 j hj ℓ
      have hpos_br : 0 < (symBracket ℓ) ^ (n + 2) := pow_pos (symBracket_pos ℓ) _
      have hle_c : ‖elemCoeff a j ℓ‖ ≤
          elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
            (physScaleConst m (n + 2) * symbolSeminorm (n + 2) a) *
            (symBracket ℓ) ^ (-(n + 2 : ℝ)) := by
        rw [Real.rpow_neg (symBracket_pos ℓ).le, show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
        exact hd
      calc lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖
          ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ *
              (elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
                (physScaleConst m (n + 2) * symbolSeminorm (n + 2) a) *
                (symBracket ℓ) ^ (-(n + 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hle_c (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg _))
        _ = _ := by ring
    refine (Summable.tsum_le_tsum hpt_ℓ (hsum_c.mul_left _) (hbr_sum.mul_left _)).trans_eq ?_
    rw [tsum_mul_left]; unfold paraBlockConst; ring
  have hsum_enn : ∑' ℓ : Fin n → ℤ,
      eLpNorm (fun x => cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) p (torusMeasure n) ≤
      ENNReal.ofReal (paraBlockConst n m hr * symbolSeminorm (n + 2) a) *
        eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
    calc ∑' ℓ : Fin n → ℤ,
            eLpNorm (fun x => cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) p (torusMeasure n)
        ≤ ∑' ℓ : Fin n → ℤ,
            ENNReal.ofReal (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖) *
              eLpNorm (lpBlockFun j u) p (torusMeasure n) := tsum_le_tsum hterm_le
      _ = (∑' ℓ : Fin n → ℤ, ENNReal.ofReal
              (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖)) *
            eLpNorm (lpBlockFun j u) p (torusMeasure n) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' ℓ : Fin n → ℤ,
              lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖) *
            eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity [lpUniformConst_nonneg n])
            (hsum_c.mul_left _)]
      _ ≤ ENNReal.ofReal (paraBlockConst n m hr * symbolSeminorm (n + 2) a) *
            eLpNorm (lpBlockFun j u) p (torusMeasure n) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hdecay_sum) le_rfl
  calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
          eLpNorm (fun x => ∑' ℓ : Fin n → ℤ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ))
            p (torusMeasure n)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
          (ENNReal.ofReal (paraBlockConst n m hr * symbolSeminorm (n + 2) a) *
            eLpNorm (lpBlockFun j u) p (torusMeasure n)) :=
        mul_le_mul' le_rfl (hmink.trans hsum_enn)
    _ = ENNReal.ofReal (paraBlockConst n m hr * symbolSeminorm (n + 2) a *
          (2 : ℝ) ^ ((j : ℝ) * m)) * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
          mul_comm ((2 : ℝ) ^ ((j : ℝ) * m))]

/-- Finite upper index cutoff for the paradifferential series at frequency `ξm`. -/
def paraFreqCutoff {n : ℕ} (ξm : Freq n) : ℤ :=
  (Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) + 2 : ℕ)

theorem fourierCoeff_paraBlockSmooth_eq_zero_of_gt_cutoff {n : ℕ} {m r : ℝ}
    (a : SymbolClass n m r) (u : PeriodicDist n) {ξm : Freq n} {j : ℤ}
    (hj : paraFreqCutoff ξm < j) :
    (paraBlockSmooth a j u).fourierCoeff ξm = 0 := by
  refine fourierCoeff_paraBlockSmooth_eq_zero_of_le a u ?_
  have hj_nat : 0 ≤ j := by
    have : (0 : ℤ) ≤ paraFreqCutoff ξm := by unfold paraFreqCutoff; positivity
    omega
  lift j to ℕ using hj_nat
  have h1 : (12 / 5 : ℝ) * ‖freqToEuc ξm‖ ≤ (j : ℝ) := by
    have hlt : Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) ≤ j := by
      unfold paraFreqCutoff at hj; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hlt)
  have h2 : (j : ℝ) ≤ (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  linarith

/-- Raw Fourier coefficient of `T_a u` at frequency `ξm`, given by a finite sum over `j ≥ 2`. -/
def paraOpCoeff {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (u : PeriodicDist n) (ξm : Freq n) :
    ℂ :=
  ∑ j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm), (paraBlockSmooth a j u).fourierCoeff ξm

theorem paraOpCoeff_eq_sum_of_ge {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (u : PeriodicDist n) (ξm : Freq n) {J : ℤ} (hJ : paraFreqCutoff ξm ≤ J) :
    paraOpCoeff a u ξm = ∑ j ∈ Finset.Icc (2 : ℤ) J, (paraBlockSmooth a j u).fourierCoeff ξm := by
  unfold paraOpCoeff
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hJ) fun j hj hnot => ?_
  simp only [Finset.mem_Icc] at hj hnot
  exact fourierCoeff_paraBlockSmooth_eq_zero_of_gt_cutoff a u (by omega)

/-- Polynomial growth of `paraOpCoeff a u`, making `paraOp hr a u` a genuine periodic
distribution `PeriodicDist n` for every `u ∈ PeriodicDist n`. -/
theorem paraOpCoeff_growth {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (u : PeriodicDist n) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξm : Freq n,
      ‖paraOpCoeff a u ξm‖ ≤ C * (freqBracket ξm) ^ N := by
  obtain ⟨Nu, Cu, hCu0, hCu⟩ := (PeriodicDist.fourierCoeff n u).growth'
  set Ca : ℝ := paraBlockConst n m hr * symbolSeminorm (n + 2) a
  have hCa0 : 0 ≤ Ca := mul_nonneg (paraBlockConst_nonneg n m hr) (symbolSeminorm_nonneg _ a)
  set M_int : ℕ := Nat.ceil (|m|)
  set K : ℕ := M_int + n + Nu + 2
  set C_tot : ℝ := Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu + 1) * 5 + 1
  refine ⟨K, C_tot, by positivity [hCa0, hCu0], fun ξm => ?_⟩
  unfold paraOpCoeff
  have hterm : ∀ j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm),
      ‖(paraBlockSmooth a j u).fourierCoeff ξm‖ ≤
        if (5 / 12 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc ξm‖ then
          Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu) *
            (freqBracket ξm) ^ (M_int + n + Nu)
        else 0 := fun j hj => by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    by_cases hact : (5 / 12 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc ξm‖
    · simp only [hact, ↓reduceIte]
      have hfc_le : ‖(paraBlockSmooth a j u).fourierCoeff ξm‖ ≤
          ‖(paraBlockSmooth a j u).onTorus‖ := by
        unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
        calc ‖∫ t : Torus n, UnitAddTorus.mFourier (-ξm) t • (paraBlockSmooth a j u).onTorus t
                ∂(torusMeasure n)‖
            ≤ ∫ t : Torus n, ‖UnitAddTorus.mFourier (-ξm) t • (paraBlockSmooth a j u).onTorus t‖
                ∂(torusMeasure n) := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Torus n, ‖(paraBlockSmooth a j u).onTorus‖ ∂(torusMeasure n) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun t => ?_)
              dsimp only
              rw [smul_eq_mul, norm_mul, show ‖UnitAddTorus.mFourier (-ξm) t‖ = 1 by
                simp [UnitAddTorus.mFourier, fourier_apply], one_mul]
              exact ContinuousMap.norm_coe_le_norm _ t
          _ = ‖(paraBlockSmooth a j u).onTorus‖ := by simp
      have hblk_linf : ‖(paraBlockSmooth a j u).onTorus‖ ≤
          Ca * (2 : ℝ) ^ ((j : ℝ) * m) * ‖(lpBlockSmooth j u).onTorus‖ := by
        have h := eLpNorm_paraBlock_le hr (p := (∞ : ℝ≥0∞)) le_top a hj2 u
        change eLpNorm (paraBlockSmooth a j u).onTorus (∞ : ℝ≥0∞) (torusMeasure n) ≤
          ENNReal.ofReal (Ca * (2 : ℝ) ^ ((j : ℝ) * m)) *
            eLpNorm (lpBlockSmooth j u).onTorus (∞ : ℝ≥0∞) (torusMeasure n) at h
        rw [eLpNorm_top_continuousMap_eq, eLpNorm_top_continuousMap_eq,
          ← ENNReal.ofReal_mul (mul_nonneg hCa0 (Real.rpow_pos_of_pos two_pos _).le)] at h
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        rwa [ENNReal.toReal_ofReal (norm_nonneg _),
          ENNReal.toReal_ofReal (by positivity [hCa0])] at htr
      have hlp_bd : ‖(lpBlockSmooth j u).onTorus‖ ≤
          Cu * (10 : ℝ) ^ (n + Nu) * ((2 : ℝ) ^ j) ^ (n + Nu) := by
        rw [ContinuousMap.norm_le _ (by positivity [hCu0])]
        intro t
        obtain ⟨y, rfl⟩ := torusMk_surjective n t
        rw [SmoothPeriodic.onTorus_torusMk]
        change ‖(∑ k ∈ freqBox n (lpFreqBound j),
            ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
              SmoothPeriodic.fourierChar k) y‖ ≤ _
        have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
            (∑ k ∈ F, g k) y = ∑ k ∈ F, g k y := fun F g => by
          classical
          induction F using Finset.induction with
          | empty => simp
          | @insert b s hb ih =>
            rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
        rw [heval]
        have hbox_card : ((freqBox n (lpFreqBound j)).card : ℝ) ≤ (10 * (2 : ℝ) ^ j) ^ n := by
          have hcard : (freqBox n (lpFreqBound j)).card = (2 * lpFreqBound j + 1) ^ n := by
            simp only [freqBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
            congr 1; omega
          rw [hcard, Nat.cast_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have hB : (lpFreqBound j : ℝ) ≤ 4 * (2 : ℝ) ^ j := by
            unfold lpFreqBound
            have hnotneg : ¬(j < 0) := by omega
            simp only [hnotneg, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
            have h2eq : (2 : ℝ) ^ j.toNat = (2 : ℝ) ^ j := by
              rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
            rw [h2eq]
            have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
            linarith
          have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
            calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by norm_num
              _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two (by omega)
          push_cast; linarith
        calc ‖∑ k ∈ freqBox n (lpFreqBound j),
                (((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
                  SmoothPeriodic.fourierChar k) y‖
            ≤ ∑ k ∈ freqBox n (lpFreqBound j),
                ‖(((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
                  SmoothPeriodic.fourierChar k) y‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ freqBox n (lpFreqBound j), Cu * (10 * (2 : ℝ) ^ j) ^ Nu := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [SmoothPeriodic.smul_apply, norm_mul, norm_mul,
                ← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus,
                show ‖UnitAddTorus.mFourier k (torusMk y)‖ = 1 by
                  simp [UnitAddTorus.mFourier, fourier_apply], mul_one, Complex.norm_real]
              by_cases hk0 : dyadicBump j (freqToEuc k) = 0
              · rw [hk0, norm_zero, zero_mul]; positivity [hCu0]
              · have hbd : ‖dyadicBump j (freqToEuc k)‖ ≤ 1 := by
                  rw [Real.norm_eq_abs, abs_of_nonneg (dyadicBump_nonneg j _)]
                  exact dyadicBump_le_one j _
                have hbr_k : freqBracket k ≤ 10 * (2 : ℝ) ^ j := by
                  have hlt : ‖freqToEuc k‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
                    by_contra hge; push Not at hge
                    exact hk0 (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
                  have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
                    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by norm_num
                      _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two (by omega)
                  have hnorm_eq : freqNorm k = ‖freqToEuc k‖ := freqNorm_eq_norm_freqToEuc k
                  have hbr_le : freqBracket k ≤ 1 + freqNorm k := by
                    rw [freqBracket]
                    refine Real.sqrt_le_iff.mpr ⟨by positivity [freqNorm_nonneg k], ?_⟩
                    rw [freqNorm]
                    nlinarith [Real.sq_sqrt (freqNormSq_nonneg k),
                      Real.sqrt_nonneg (freqNormSq k)]
                  linarith
                calc ‖dyadicBump j (freqToEuc k)‖ * ‖PeriodicDist.fourierCoeff n u k‖
                    ≤ 1 * (Cu * (freqBracket k) ^ Nu) :=
                      mul_le_mul hbd (hCu k) (norm_nonneg _) zero_le_one
                  _ ≤ Cu * (10 * (2 : ℝ) ^ j) ^ Nu := by
                      rw [one_mul]
                      exact mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ (by linarith [freqBracket_ge_one k]) hbr_k Nu)
                        hCu0
          _ = ((freqBox n (lpFreqBound j)).card : ℝ) * (Cu * (10 * (2 : ℝ) ^ j) ^ Nu) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (10 * (2 : ℝ) ^ j) ^ n * (Cu * (10 * (2 : ℝ) ^ j) ^ Nu) :=
              mul_le_mul_of_nonneg_right hbox_card (by positivity [hCu0])
          _ = Cu * (10 : ℝ) ^ (n + Nu) * ((2 : ℝ) ^ j) ^ (n + Nu) := by
              rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      have h2j_le : (2 : ℝ) ^ j ≤ 3 * freqBracket ξm := by
        have hnorm_le : ‖freqToEuc ξm‖ ≤ freqBracket ξm := by
          rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqBracket]
          exact Real.sqrt_le_sqrt (by linarith)
        have hnn : 0 ≤ ‖freqToEuc ξm‖ := norm_nonneg _
        linarith
      have h2jm_le : (2 : ℝ) ^ ((j : ℝ) * m) ≤ (3 * freqBracket ξm) ^ M_int := by
        have hm_le : (j : ℝ) * m ≤ (j : ℝ) * (M_int : ℝ) :=
          mul_le_mul_of_nonneg_left ((le_abs_self m).trans (Nat.le_ceil _))
            (by exact_mod_cast (by omega : (0 : ℤ) ≤ j))
        calc (2 : ℝ) ^ ((j : ℝ) * m)
            ≤ (2 : ℝ) ^ ((j : ℝ) * (M_int : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hm_le
          _ = ((2 : ℝ) ^ j) ^ M_int := by
              rw [Real.rpow_mul zero_le_two, Real.rpow_intCast, Real.rpow_natCast]
          _ ≤ (3 * freqBracket ξm) ^ M_int := pow_le_pow_left₀ (by positivity) h2j_le M_int
      calc ‖(paraBlockSmooth a j u).fourierCoeff ξm‖
          ≤ Ca * (2 : ℝ) ^ ((j : ℝ) * m) * (Cu * (10 : ℝ) ^ (n + Nu) * ((2 : ℝ) ^ j) ^ (n + Nu)) :=
            hfc_le.trans (hblk_linf.trans (mul_le_mul_of_nonneg_left hlp_bd (by positivity [hCa0])))
        _ ≤ Ca * (3 * freqBracket ξm) ^ M_int *
              (Cu * (10 : ℝ) ^ (n + Nu) * (3 * freqBracket ξm) ^ (n + Nu)) := by
            have h1 := mul_le_mul_of_nonneg_left h2jm_le hCa0
            have h2 : Cu * (10 : ℝ) ^ (n + Nu) * ((2 : ℝ) ^ j) ^ (n + Nu) ≤
                Cu * (10 : ℝ) ^ (n + Nu) * (3 * freqBracket ξm) ^ (n + Nu) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) h2j_le (n + Nu)) (by positivity [hCu0])
            exact mul_le_mul h1 h2 (by positivity [hCu0])
              (by positivity [hCa0, freqBracket_ge_one ξm])
        _ = Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu) *
              (freqBracket ξm) ^ (M_int + n + Nu) := by
            rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    · simp only [hact, ↓reduceIte]
      rw [fourierCoeff_paraBlockSmooth_eq_zero_of_le a u (not_lt.mp hact), norm_zero]
  have hcard_le : ((Finset.Icc (2 : ℤ) (paraFreqCutoff ξm)).card : ℝ) ≤ 5 * freqBracket ξm := by
    rw [Int.card_Icc]
    have hnorm_le : ‖freqToEuc ξm‖ ≤ freqBracket ξm := by
      rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqBracket]
      exact Real.sqrt_le_sqrt (by linarith)
    have hge1 : 1 ≤ freqBracket ξm := freqBracket_ge_one ξm
    have hnn : 0 ≤ ‖freqToEuc ξm‖ := norm_nonneg _
    have hceil : (Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) : ℝ) <
        (12 / 5 : ℝ) * ‖freqToEuc ξm‖ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsub : ((paraFreqCutoff ξm + 1 - 2).toNat : ℝ) ≤
        (Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) : ℝ) + 1 := by
      unfold paraFreqCutoff
      have hnat : ((Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) + 2 : ℕ) + 1 - 2 : ℤ).toNat ≤
          Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) + 1 := by omega
      exact_mod_cast hnat
    linarith
  have hbr_ge1 : 1 ≤ freqBracket ξm := freqBracket_ge_one ξm
  calc ‖∑ j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm), (paraBlockSmooth a j u).fourierCoeff ξm‖
      ≤ ∑ j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm), ‖(paraBlockSmooth a j u).fourierCoeff ξm‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm),
          Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu) *
            (freqBracket ξm) ^ (M_int + n + Nu) := by
        refine Finset.sum_le_sum fun j hj => (hterm j hj).trans ?_
        split_ifs
        · exact le_rfl
        · positivity [hCa0, hCu0, hbr_ge1]
    _ = ((Finset.Icc (2 : ℤ) (paraFreqCutoff ξm)).card : ℝ) *
          (Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu) *
            (freqBracket ξm) ^ (M_int + n + Nu)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * freqBracket ξm) *
          (Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu) *
            (freqBracket ξm) ^ (M_int + n + Nu)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity [hCa0, hCu0, hbr_ge1])
    _ ≤ C_tot * (freqBracket ξm) ^ K := by
        have hpow : (freqBracket ξm) ^ (M_int + n + Nu + 1) ≤ (freqBracket ξm) ^ K :=
          pow_le_pow_right₀ hbr_ge1 (by omega)
        have hbase0 : 0 ≤ Ca * Cu * (10 : ℝ) ^ (n + Nu) := by positivity [hCa0, hCu0]
        have hC : Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu) * 5 ≤ C_tot := by
          dsimp only [C_tot]
          have h3 : (3 : ℝ) ^ (M_int + n + Nu) ≤ (3 : ℝ) ^ (M_int + n + Nu + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hmul := mul_le_mul_of_nonneg_left h3 hbase0
          linarith
        calc (5 * freqBracket ξm) *
                (Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu) *
                  (freqBracket ξm) ^ (M_int + n + Nu))
            = (Ca * Cu * (10 : ℝ) ^ (n + Nu) * (3 : ℝ) ^ (M_int + n + Nu) * 5) *
                (freqBracket ξm) ^ (M_int + n + Nu + 1) := by rw [pow_succ]; ring
          _ ≤ C_tot * (freqBracket ξm) ^ K :=
              mul_le_mul hC hpow (pow_nonneg (by linarith) _) (by positivity [hCa0, hCu0])

/-- **Paradifferential operator** `T_a : PeriodicDist n →ₗ[ℂ] PeriodicDist n` associated to
`a ∈ Γ^m_r(𝕋ⁿ)` (`r > 0`), defined on all periodic distributions by
`T_a u = ∑_{j ≥ 2} Op(S_{j-2}^x a)(Δ_j u)` (finite sum at every frequency). -/
def paraOp {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r) :
    PeriodicDist n →ₗ[ℂ] PeriodicDist n where
  toFun u := (PeriodicDist.distFourierEquiv n).symm
    ⟨paraOpCoeff a u, paraOpCoeff_growth hr a u⟩
  map_add' u v := by
    apply (PeriodicDist.distFourierEquiv n).injective
    rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    ext ξm
    change paraOpCoeff a (u + v) ξm = paraOpCoeff a u ξm + paraOpCoeff a v ξm
    unfold paraOpCoeff; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      rw [paraBlockSmooth_add_right, SmoothPeriodic.fourierCoeff_add]
  map_smul' c u := by
    apply (PeriodicDist.distFourierEquiv n).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
    ext ξm
    change paraOpCoeff a (c • u) ξm = c * paraOpCoeff a u ξm
    unfold paraOpCoeff; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [paraBlockSmooth_smul_right, SmoothPeriodic.fourierCoeff_smul]

theorem fourierCoeff_paraOp {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (u : PeriodicDist n) (ξm : Freq n) :
    PeriodicDist.fourierCoeff n (paraOp hr a u) ξm = paraOpCoeff a u ξm := by
  change ((PeriodicDist.distFourierEquiv n)
    ((PeriodicDist.distFourierEquiv n).symm ⟨paraOpCoeff a u, paraOpCoeff_growth hr a u⟩)).toFun
      ξm = _
  rw [LinearEquiv.apply_symm_apply]

/-- Exact band-limited block decomposition of `Δ_ℓ (T_a u)`: only `j ∈ [max 2 (ℓ - 1), ℓ + 2]`
can contribute! -/
theorem lpBlockSmooth_paraOp {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (ℓ : ℤ) (u : PeriodicDist n) :
    lpBlockSmooth ℓ (paraOp hr a u) =
      ∑ j ∈ Finset.Icc (max 2 (ℓ - 1)) (ℓ + 2),
        lpBlockSmooth ℓ (smoothToDist n (paraBlockSmooth a j u)) := by
  apply (smoothFourierEquiv n).injective; ext ξm
  change (lpBlockSmooth ℓ (paraOp hr a u)).fourierCoeff ξm =
    (∑ j ∈ Finset.Icc (max 2 (ℓ - 1)) (ℓ + 2),
      lpBlockSmooth ℓ (smoothToDist n (paraBlockSmooth a j u))).fourierCoeff ξm
  have hsum_fc : ∀ (S : Finset ℤ) (g : ℤ → SmoothPeriodic n),
      (∑ j ∈ S, g j).fourierCoeff ξm = ∑ j ∈ S, (g j).fourierCoeff ξm := fun S g => by
    classical
    induction S using Finset.induction with
    | empty =>
      change ∫ t : Torus n, UnitAddTorus.mFourier (-ξm) t • (0 : SmoothPeriodic n).onTorus t
        ∂(torusMeasure n) = 0
      have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
        obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
      simp_rw [h0, smul_zero, integral_zero]
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.fourierCoeff_add, ih]
  rw [hsum_fc, fourierCoeff_lpBlockSmooth, fourierCoeff_paraOp]
  simp_rw [fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist]
  rw [← Finset.mul_sum]
  by_cases hbump : dyadicBump ℓ (freqToEuc ξm) = 0
  · simp [hbump]
  · congr 1
    set J : ℤ := max (paraFreqCutoff ξm) (ℓ + 2)
    rw [paraOpCoeff_eq_sum_of_ge a u ξm (J := J) (le_max_left _ _)]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc (le_max_left _ _) (le_max_right _ _))
      fun j hj hnot => ?_
    simp only [Finset.mem_Icc] at hj hnot
    have hℓge : -1 ≤ ℓ := by
      by_contra hlt; push Not at hlt
      exact hbump (by simp [dyadicBump, hlt])
    have hlt_or_gt : j < ℓ - 1 ∨ ℓ + 2 < j := by omega
    rcases hlt_or_gt with hsmall | hbig
    · refine fourierCoeff_paraBlockSmooth_eq_zero_of_ge a u ?_
      have hℓ0 : 0 ≤ ℓ := by omega
      have hlo : (3 / 4 : ℝ) * (2 : ℝ) ^ ℓ < ‖freqToEuc ξm‖ := by
        by_contra hle; push Not at hle
        exact hbump (dyadicBump_eq_zero_of_norm_le hℓ0 hle)
      have h2 : (2 : ℝ) ^ j ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ ℓ := by
        have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (ℓ - 2) := zpow_le_zpow_right₀ one_le_two (by omega)
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
      linarith
    · refine fourierCoeff_paraBlockSmooth_eq_zero_of_le a u ?_
      have hhi : ‖freqToEuc ξm‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ ℓ := by
        by_cases hℓ0 : 0 ≤ ℓ
        · by_contra hge; push Not at hge
          exact hbump (dyadicBump_eq_zero_of_norm_ge hℓ0 hge)
        · have hℓ1 : ℓ = -1 := by omega
          subst hℓ1
          have h43 : ‖freqToEuc ξm‖ < 4 / 3 := by
            by_contra hge; push Not at hge
            exact hbump (by simpa [dyadicBump] using chi_eq_zero_of_norm_ge hge)
          norm_num; linarith
      have h2 : 8 * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ j := by
        have : (2 : ℝ) ^ (ℓ + 3) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two (by omega)
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos two_pos ℓ
      linarith

/-- Mapping constant in Theorem 4.3 (1) (`paraOpCLM`). -/
def paraMapConst (n : ℕ) (m s : ℝ) {r : ℝ} (hr : 0 < r) : ℝ :=
  lpUniformConst n * paraBlockConst n m hr * (2 : ℝ) ^ (2 * |m|) *
    (besovBandedConst 2 (s - m)).toReal

/-- **Theorem 4.3 (1) — Paradifferential Mapping Theorem on `B^s_{p,q}(𝕋ⁿ)`:**
for every `a ∈ Γ^m_r(𝕋ⁿ)` (`r > 0`), `s ∈ ℝ`, and `1 ≤ p, q ≤ ∞`,
`‖T_a u‖_{B^{s-m}_{p,q}} ≤ C_{n,m,r,s} * M^m_r(a; n + 2) * ‖u‖_{B^s_{p,q}}`. -/
theorem besovNorm_paraOp_le {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : SymbolClass n m r) (u : PeriodicDist n) :
    besovNorm (s - m) p q (paraOp hr a u) ≤
      ENNReal.ofReal (lpUniformConst n * paraBlockConst n m hr * (2 : ℝ) ^ (2 * |m|) *
          symbolSeminorm (n + 2) a) * besovBandedConst 2 (s - m) * besovNorm s p q u := by
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  set C₀ : ℝ := lpUniformConst n * paraBlockConst n m hr * (2 : ℝ) ^ (2 * |m|) *
    symbolSeminorm (n + 2) a
  have hC₀ : 0 ≤ C₀ := by
    positivity [lpUniformConst_nonneg n, paraBlockConst_nonneg n m hr,
      symbolSeminorm_nonneg (n + 2) a]
  let aSeq : ℤ → ℝ≥0∞ := fun k =>
    if -1 ≤ k then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * m)) *
      eLpNorm (lpBlockFun k u) p (torusMeasure n)
    else 0
  have ha_supp : ∀ k : ℤ, k < -1 → aSeq k = 0 := fun k hk => by
    simp [aSeq, not_le.mpr hk]
  have hb : ∀ ℓ : ℤ, -1 ≤ ℓ →
      eLpNorm (lpBlockFun ℓ (paraOp hr a u)) p (torusMeasure n) ≤
        ENNReal.ofReal C₀ * ∑ k ∈ Finset.Icc (ℓ - 2) (ℓ + 2), aSeq k := fun ℓ hℓ => by
    have hfun : lpBlockFun ℓ (paraOp hr a u) =
        fun t => ∑ j ∈ Finset.Icc (max 2 (ℓ - 1)) (ℓ + 2),
          lpBlockFun ℓ (smoothToDist n (paraBlockSmooth a j u)) t := by
      ext t
      unfold lpBlockFun
      rw [lpBlockSmooth_paraOp hr a ℓ u]
      obtain ⟨y, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk]
      have heval : ∀ (F : Finset ℤ) (g : ℤ → SmoothPeriodic n),
          (∑ j ∈ F, g j) y = ∑ j ∈ F, g j y := fun F g => by
        classical
        induction F using Finset.induction with
        | empty => simp
        | @insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
      rw [heval]
      refine Finset.sum_congr rfl fun j _ => by rw [SmoothPeriodic.onTorus_torusMk]
    have hsum_le : ∀ (F : Finset ℤ) (g : ℤ → Torus n → ℂ),
        eLpNorm (fun t => ∑ j ∈ F, g j t) p (torusMeasure n) ≤
          ∑ j ∈ F, eLpNorm (g j) p (torusMeasure n) := fun F g => by
      classical
      induction F using Finset.induction with
      | empty => simp
      | @insert b s hb ih =>
        have hrew : (fun t => ∑ j ∈ insert b s, g j t) =
            (g b) + (fun t => ∑ j ∈ s, g j t) := funext fun t => Finset.sum_insert hb
        rw [hrew, Finset.sum_insert hb]
        exact (MeasureTheory.eLpNorm_add_le hp).trans (add_le_add le_rfl ih)
    rw [hfun]
    refine (hsum_le _ _).trans ?_
    have hsub : Finset.Icc (max 2 (ℓ - 1)) (ℓ + 2) ⊆ Finset.Icc (ℓ - 2) (ℓ + 2) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    have hterm : ∀ j ∈ Finset.Icc (max 2 (ℓ - 1)) (ℓ + 2),
        eLpNorm (lpBlockFun ℓ (smoothToDist n (paraBlockSmooth a j u))) p (torusMeasure n) ≤
          ENNReal.ofReal C₀ * aSeq j := fun j hj => by
      have hj2 : 2 ≤ j := le_trans (le_max_left _ _) (Finset.mem_Icc.mp hj).1
      have hlp_blk : eLpNorm (lpBlockFun ℓ (smoothToDist n (paraBlockSmooth a j u))) p
            (torusMeasure n) ≤
          ENNReal.ofReal (lpUniformConst n) *
            eLpNorm (paraBlockFun a j u) p (torusMeasure n) := by
        have hsd : smoothToDist n (paraBlockSmooth a j u) =
            lpToDist n p (continuousToLp n p (paraBlockSmooth a j u).onTorus) := by
          apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
          change PeriodicDist.fourierCoeff n (smoothToDist n (paraBlockSmooth a j u)) ξm =
            PeriodicDist.fourierCoeff n
              (lpToDist n p (continuousToLp n p (paraBlockSmooth a j u).onTorus)) ξm
          rw [fourierCoeff_smoothToDist, fourierCoeff_lpToDist, SmoothPeriodic.fourierCoeff]
          unfold torusFourierCoeff
          exact (integral_congr_ae
            ((continuousToLp_coeFn (p := p) (paraBlockSmooth a j u).onTorus).mono fun t ht => by
              rw [ht])).symm
        rw [hsd]
        refine (eLpNorm_lpBlock_le (p := p) ℓ
          (continuousToLp n p (paraBlockSmooth a j u).onTorus)).trans_eq ?_
        congr 1
        exact eLpNorm_congr_ae (continuousToLp_coeFn (p := p) (paraBlockSmooth a j u).onTorus)
      have hpara_blk := eLpNorm_paraBlock_le hr hp a hj2 u
      have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * |m|) := Real.one_le_rpow one_le_two (by positivity)
      have hge1 : -1 ≤ j := by omega
      simp only [aSeq, hge1, ↓reduceIte]
      calc eLpNorm (lpBlockFun ℓ (smoothToDist n (paraBlockSmooth a j u))) p (torusMeasure n)
          ≤ ENNReal.ofReal (lpUniformConst n) *
              eLpNorm (paraBlockFun a j u) p (torusMeasure n) := hlp_blk
        _ ≤ ENNReal.ofReal (lpUniformConst n) *
              (ENNReal.ofReal (paraBlockConst n m hr * symbolSeminorm (n + 2) a *
                (2 : ℝ) ^ ((j : ℝ) * m)) * eLpNorm (lpBlockFun j u) p (torusMeasure n)) :=
            mul_le_mul' le_rfl hpara_blk
        _ = ENNReal.ofReal (lpUniformConst n * paraBlockConst n m hr *
              symbolSeminorm (n + 2) a) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
                eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n),
              show lpUniformConst n * (paraBlockConst n m hr * symbolSeminorm (n + 2) a *
                (2 : ℝ) ^ ((j : ℝ) * m)) = (lpUniformConst n * paraBlockConst n m hr *
                  symbolSeminorm (n + 2) a) * (2 : ℝ) ^ ((j : ℝ) * m) by ring,
              ENNReal.ofReal_mul (by positivity [lpUniformConst_nonneg n,
                paraBlockConst_nonneg n m hr, symbolSeminorm_nonneg (n + 2) a]), mul_assoc]
        _ ≤ ENNReal.ofReal C₀ *
              (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
                eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have hbase : 0 ≤ lpUniformConst n * paraBlockConst n m hr *
                symbolSeminorm (n + 2) a := by
              positivity [lpUniformConst_nonneg n, paraBlockConst_nonneg n m hr,
                symbolSeminorm_nonneg (n + 2) a]
            dsimp only [C₀]
            calc lpUniformConst n * paraBlockConst n m hr * symbolSeminorm (n + 2) a
                = (lpUniformConst n * paraBlockConst n m hr * symbolSeminorm (n + 2) a) * 1 :=
                  (mul_one _).symm
              _ ≤ (lpUniformConst n * paraBlockConst n m hr * symbolSeminorm (n + 2) a) *
                    (2 : ℝ) ^ (2 * |m|) := mul_le_mul_of_nonneg_left h2m_ge hbase
              _ = _ := by ring
    calc ∑ j ∈ Finset.Icc (max 2 (ℓ - 1)) (ℓ + 2),
            eLpNorm (lpBlockFun ℓ (smoothToDist n (paraBlockSmooth a j u))) p (torusMeasure n)
        ≤ ∑ j ∈ Finset.Icc (max 2 (ℓ - 1)) (ℓ + 2), ENNReal.ofReal C₀ * aSeq j :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), ENNReal.ofReal C₀ * aSeq j :=
          Finset.sum_le_sum_of_subset hsub
      _ = ENNReal.ofReal C₀ * ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), aSeq j :=
          (Finset.mul_sum _ _ _).symm
  have hband := besovSeqNorm_banded_le (N₀ := 2) (s := s - m) hq ha_supp hb
  have ha_eq : besovSeqNorm (s - m) q aSeq = besovNorm s p q u := by
    unfold besovNorm besovSeqNorm
    congr 1; ext j
    unfold besovWeightedSeq
    by_cases hj : -1 ≤ j
    · simp only [aSeq, hj, ↓reduceIte, dyadicWeight_of_ge hj]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
        ← Real.rpow_add two_pos,
        show (j : ℝ) * (s - m) + (j : ℝ) * m = (j : ℝ) * s by ring]
    · simp only [aSeq, hj, ↓reduceIte, dyadicWeight_of_lt (not_le.mp hj), zero_mul]
  rwa [ha_eq] at hband

/-- Bundled continuous linear paradifferential operator
`T_a : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m) p q` (Theorem 4.3 (1)). -/
def paraOpCLM {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : SymbolClass n m r) :
    BesovSpace n s p q →L[ℂ] BesovSpace n (s - m) p q :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨paraOp hr a u.toDist, by
          have hband_lt : besovBandedConst 2 (s - m) < (∞ : ℝ≥0∞) := by
            unfold besovBandedConst; exact ENNReal.ofReal_lt_top
          exact (besovNorm_paraOp_le hr s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) a u.toDist).trans_lt
            (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hband_lt) u.mem)⟩
      map_add' := fun u v => BesovSpace.ext (map_add (paraOp hr a) u.toDist v.toDist)
      map_smul' := fun c u => BesovSpace.ext (map_smul (paraOp hr a) c u.toDist) }
    (paraMapConst n m s hr * symbolSeminorm (n + 2) a) fun u => by
      change (besovNorm (s - m) p q (paraOp hr a u.toDist)).toReal ≤
        paraMapConst n m s hr * symbolSeminorm (n + 2) a * ‖u‖
      have h := besovNorm_paraOp_le hr s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) a u.toDist
      have hband_ne : besovBandedConst 2 (s - m) ≠ (∞ : ℝ≥0∞) := by
        unfold besovBandedConst; exact ENNReal.ofReal_ne_top
      have hne : ENNReal.ofReal (lpUniformConst n * paraBlockConst n m hr * (2 : ℝ) ^ (2 * |m|) *
            symbolSeminorm (n + 2) a) * besovBandedConst 2 (s - m) * besovNorm s p q u.toDist ≠
          (∞ : ℝ≥0∞) :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hband_ne) u.mem.ne
      have htr := ENNReal.toReal_mono hne h
      have hC0 : 0 ≤ lpUniformConst n * paraBlockConst n m hr * (2 : ℝ) ^ (2 * |m|) *
          symbolSeminorm (n + 2) a := by
        positivity [lpUniformConst_nonneg n, paraBlockConst_nonneg n m hr,
          symbolSeminorm_nonneg (n + 2) a]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr
      exact htr.trans_eq (by
        unfold paraMapConst
        change _ = _ * (besovNorm s p q u.toDist).toReal
        ring)


/-- Continuous linear low-frequency projection `S_j : L^∞(𝕋ⁿ) →L[ℂ] C(𝕋ⁿ, ℂ)` with norm
`≤ lpUniformConst n`. -/
def lpLowLInfCLM (n : ℕ) (j : ℤ) :
    Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n) →L[ℂ] C(Torus n, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => (lpLowSmooth j (lpToDist n (∞ : ℝ≥0∞) f)).onTorus
      map_add' := fun f g => by ext t; simp [map_add, SmoothPeriodic.onTorus_add]
      map_smul' := fun c f => by ext t; simp [map_smul, SmoothPeriodic.onTorus_smul] }
    (lpUniformConst n) fun f => by
      have h := eLpNorm_lpLow_le (p := (∞ : ℝ≥0∞)) j f
      rw [eLpNorm_top_continuousMap_eq] at h
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) h
      rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (lpUniformConst_nonneg n), ← Lp.norm_def] at htr

/-- Dyadic paradifferential block for a weak `L^∞` symbol `a ∈ Γ^m_0(𝕋ⁿ)`. -/
def weakParaBlockSmooth {n : ℕ} {m : ℝ} (a : WeakSymbolClass n m) (j : ℤ)
    (u : PeriodicDist n) : SmoothPeriodic n :=
  if 2 ≤ j then
    ∑ k ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
        (lpLowSmooth (j - 2) (lpToDist n (∞ : ℝ≥0∞) (a.val ((2 * Real.pi) • freqToEuc k))) *
          SmoothPeriodic.fourierChar k)
  else 0

/-- Single-block `L^p` mapping bound under the weak `L^∞` symbol seminorm `M^m_0(a; n + 2)`
(valid for every `a ∈ Γ^m_0(𝕋ⁿ)`, `1 ≤ p ≤ ∞`, `j ≥ 2`). -/
theorem eLpNorm_weakParaBlock_le {n : ℕ} {m : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WeakSymbolClass n m) {j : ℤ} (hj : 2 ≤ j) (u : PeriodicDist n) :
    eLpNorm (weakParaBlockSmooth a j u).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n *
        elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
        physScaleConst m (n + 2) * (∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ))) *
        weakSymbolSeminorm (n + 2) a * (2 : ℝ) ^ ((j : ℝ) * m)) *
        eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  let aPhys : EuclideanSpace ℝ (Fin n) → Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n) :=
    fun ζ => a.val ((2 * Real.pi) • ζ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have habs_class : AbstractSymbolClass n (n + 2) m (fun _ => aPhys)
      (physScaleConst m (n + 2) * weakSymbolSeminorm (n + 2) a) := by
    refine ⟨mul_nonneg (physScaleConst_pos m (n + 2)).le (weakSymbolSeminorm_nonneg _ a), ?_, ?_⟩
    · intro _ _
      let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (2 * Real.pi) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
      exact (a.smooth.of_le (by simp)).comp S.contDiff.contDiffOn fun ζ hζ => by
        change (1 / 4 : ℝ) < ‖(2 * Real.pi) • ζ‖
        rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
        have hζ' : (1 / 4 : ℝ) < ‖ζ‖ := hζ
        nlinarith
    · intro _ _ k hk ζ hζ
      have hnorm : ‖(2 * Real.pi) • ζ‖ = (2 * Real.pi) * ‖ζ‖ := by
        rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
      have h2ζ_ge : (1 / 2 : ℝ) ≤ ‖(2 * Real.pi) • ζ‖ := by rw [hnorm]; nlinarith
      have ha_at : ContDiffAt ℝ k a.val ((2 * Real.pi) • ζ) :=
        (a.smooth.of_le (by simp)).contDiffAt
          (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖(2 * Real.pi) • ζ‖ by linarith))
      change (eucBracket ζ) ^ ((k : ℝ) - m) *
          ‖iteratedFDeriv ℝ k (fun y => a.val ((2 * Real.pi) • y)) ζ‖ ≤ _
      rw [norm_iteratedFDeriv_comp_smul_pos h2pi_pos k ha_at]
      have hsym : (eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) *
          ‖iteratedFDeriv ℝ k a.val ((2 * Real.pi) • ζ)‖ ≤ weakSymbolSeminorm (n + 2) a := by
        unfold weakSymbolSeminorm
        obtain ⟨M, hM0, hM⟩ := a.deriv_bound k
        have hle1 : (eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) *
            ‖iteratedFDeriv ℝ k a.val ((2 * Real.pi) • ζ)‖ ≤
            sSup { t : ℝ | t = 0 ∨ ∃ ξ : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) ≤ ‖ξ‖ ∧
              t = (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖ } :=
          le_csSup ⟨M, by rintro t (rfl | ⟨ξ, hξ, rfl⟩); exacts [hM0, hM ξ hξ]⟩
            (Or.inr ⟨(2 * Real.pi) • ζ, h2ζ_ge, rfl⟩)
        exact hle1.trans (Finset.single_le_sum
          (f := fun j : ℕ => sSup { t : ℝ | t = 0 ∨ ∃ ξ : EuclideanSpace ℝ (Fin n),
            (1 / 2 : ℝ) ≤ ‖ξ‖ ∧
              t = (eucBracket ξ) ^ ((j : ℝ) - m) * ‖iteratedFDeriv ℝ j a.val ξ‖ })
          (fun j _ => by
            obtain ⟨Mj, hMj0, hMj⟩ := a.deriv_bound j
            exact le_csSup ⟨Mj, by rintro t (rfl | ⟨ξ, hξ, rfl⟩); exacts [hMj0, hMj ξ hξ]⟩
              (Or.inl rfl))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      obtain ⟨hbr_lo, hbr_hi⟩ := eucBracket_two_pi_smul_bounds ζ
      have hratio : (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) *
          (2 * Real.pi) ^ k ≤ physScaleConst m (n + 2) := by
        have hq_pos : 0 < eucBracket ζ / eucBracket ((2 * Real.pi) • ζ) :=
          div_pos (eucBracket_pos _) (eucBracket_pos _)
        have hq_le1 : eucBracket ζ / eucBracket ((2 * Real.pi) • ζ) ≤ 1 :=
          (div_le_one (eucBracket_pos _)).mpr hbr_lo
        have hq_inv : (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ))⁻¹ ≤ 2 * Real.pi := by
          rw [inv_div, div_le_iff₀ (eucBracket_pos _)]; exact hbr_hi
        have hpow_le : (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) ≤
            (2 * Real.pi) ^ |m| := by
          by_cases hkm : 0 ≤ (k : ℝ) - m
          · exact (Real.rpow_le_one hq_pos.le hq_le1 hkm).trans
              (Real.one_le_rpow h2pi_ge1 (abs_nonneg m))
          · have hneg : 0 ≤ -((k : ℝ) - m) := by linarith
            rw [show (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) =
                ((eucBracket ζ / eucBracket ((2 * Real.pi) • ζ))⁻¹) ^ (-((k : ℝ) - m)) by
              rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le, neg_neg]]
            exact (Real.rpow_le_rpow (inv_nonneg.mpr hq_pos.le) hq_inv hneg).trans
              (Real.rpow_le_rpow_of_exponent_le h2pi_ge1 (by
                have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                linarith [le_abs_self m]))
        calc _ ≤ (2 * Real.pi) ^ |m| * (2 * Real.pi) ^ (n + 2) :=
              mul_le_mul hpow_le (pow_le_pow_right₀ h2pi_ge1 hk) (by positivity) (by positivity)
          _ = physScaleConst m (n + 2) := by
              unfold physScaleConst
              rw [← Real.rpow_natCast (2 * Real.pi) (n + 2), ← Real.rpow_add h2pi_pos, add_comm]
      have hsplit : (eucBracket ζ) ^ ((k : ℝ) - m) *
            ((2 * Real.pi) ^ k * ‖iteratedFDeriv ℝ k a.val ((2 * Real.pi) • ζ)‖) =
          ((eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) * (2 * Real.pi) ^ k) *
            ((eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) *
              ‖iteratedFDeriv ℝ k a.val ((2 * Real.pi) • ζ)‖) := by
        rw [Real.div_rpow (eucBracket_pos _).le (eucBracket_pos _).le]
        have hne : (eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) ≠ 0 :=
          (Real.rpow_pos_of_pos (eucBracket_pos _) _).ne'
        field_simp [hne]
      rw [hsplit]
      exact mul_le_mul hratio hsym
        (mul_nonneg (Real.rpow_nonneg (eucBracket_pos _).le _) (norm_nonneg _))
        (physScaleConst_pos m (n + 2)).le
  have habs := lem_elementary_symbol_abstract habs_class (isShellCutoff_shellCutoff n (n + 2))
  rcases habs.2 le_rfl j hj with ⟨hsum_c, hrec⟩
  let cCoeff := fun ℓ => symCoeff n (rescaledShell m (fun _ => aPhys) shellCutoff j) ℓ
  let cFun : (Fin n → ℤ) → Torus n → ℂ := fun ℓ x => (lpLowLInfCLM n (j - 2) (cCoeff ℓ)) x
  have hc_le : ∀ ℓ x, ‖cFun ℓ x‖ ≤ lpUniformConst n * ‖cCoeff ℓ‖ := fun ℓ x =>
    (ContinuousMap.norm_coe_le_norm _ x).trans ((lpLowLInfCLM n (j - 2)).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (lpUniformConst_nonneg n) _) (norm_nonneg _)))
  have hc_sum : ∀ x, Summable (fun ℓ => ‖cFun ℓ x‖) := fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => hc_le ℓ x) (hsum_c.mul_left _)
  let S : Finset (Freq n) := (freqBox n (lpFreqBound j)).filter
    (fun k => dyadicBump j (freqToEuc k) ≠ 0)
  let vHat : Freq n → ℂ := fun k =>
    (dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k
  have htrig_eq : ∀ t : Torus n, trigPoly S vHat t = lpBlockFun j u t := fun t => by
    obtain ⟨y, rfl⟩ := torusMk_surjective n t
    unfold trigPoly lpBlockFun; rw [SmoothPeriodic.onTorus_torusMk]
    change ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k (torusMk y) =
      (∑ k ∈ freqBox n (lpFreqBound j), vHat k • SmoothPeriodic.fourierChar k) y
    have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
        (∑ k ∈ F, g k) y = ∑ k ∈ F, g k y := fun F g => by
      classical
      induction F using Finset.induction with
      | empty => simp
      | @insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
    rw [heval]
    have hfilt : ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k (torusMk y) =
        ∑ k ∈ freqBox n (lpFreqBound j), vHat k * UnitAddTorus.mFourier k (torusMk y) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS => by
        simp only [S, Finset.mem_filter, hk, true_and, not_not] at hkS; simp [vHat, hkS]
    rw [hfilt]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.fourierChar_onTorus]
  have hop_eq : ∀ x : Torus n, (weakParaBlockSmooth a j u).onTorus x =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
        ∑' ℓ : Fin n → ℤ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ) := fun x => by
    have hop_lhs : (weakParaBlockSmooth a j u).onTorus x =
        opTrigPoly S (fun t k => (lpLowLInfCLM n (j - 2) (aPhys (freqToEuc k))) t) vHat x := by
      obtain ⟨y, rfl⟩ := torusMk_surjective n x
      unfold weakParaBlockSmooth opTrigPoly
      simp only [hj, ↓reduceIte, SmoothPeriodic.onTorus_torusMk]
      have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
          (∑ k ∈ F, g k) y = ∑ k ∈ F, g k y := fun F g => by
        classical
        induction F using Finset.induction with
        | empty => simp
        | @insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
      rw [heval]
      symm
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS => by
        simp only [Finset.mem_filter, hk, true_and, not_not] at hkS; simp [vHat, hkS]).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply, ← SmoothPeriodic.onTorus_torusMk,
        ← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
      change ((lpLowSmooth (j - 2) (lpToDist n (∞ : ℝ≥0∞)
          (a.val ((2 * Real.pi) • freqToEuc k)))).onTorus (torusMk y)) *
          vHat k * UnitAddTorus.mFourier k (torusMk y) =
        vHat k * ((lpLowSmooth (j - 2) (lpToDist n (∞ : ℝ≥0∞)
          (a.val ((2 * Real.pi) • freqToEuc k)))).onTorus (torusMk y) *
          UnitAddTorus.mFourier k (torusMk y))
      ring
    rw [hop_lhs]
    have hb : ∀ k ∈ S, (lpLowLInfCLM n (j - 2) (aPhys (freqToEuc k))) x =
        ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
          ∑' ℓ : Fin n → ℤ, symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * cFun ℓ x := by
      intro k hk
      have hne : dyadicBump j (freqToEuc k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hk_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc k‖ := by
        by_contra hle; push Not at hle; exact hne (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have hk_hi : ‖freqToEuc k‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
        by_contra hge; push Not at hge; exact hne (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
      set ζ : EuclideanSpace ℝ (Fin n) := ((2 : ℝ) ^ (-j)) • symFreqToEuc k
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
      have hζ_norm : ‖ζ‖ = (2 : ℝ) ^ (-j) * ‖freqToEuc k‖ := by
        simp only [ζ, norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _)]; rfl
      have hζ_lo : (7 / 12 : ℝ) ≤ ‖ζ‖ := by
        rw [hζ_norm, zpow_neg, inv_mul_eq_div, le_div_iff₀ h2j_pos]; linarith
      have hζ_hi : ‖ζ‖ ≤ 17 / 6 := by
        rw [hζ_norm, zpow_neg, inv_mul_eq_div, div_le_iff₀ h2j_pos]; linarith
      have hζ_cube : ζ ∈ cube4 n := fun i => by
        rw [Set.mem_Icc, ← abs_le]
        have hpi : |ζ i| ≤ ‖ζ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
        linarith
      have h2ζ : ((2 : ℝ) ^ j) • ζ = freqToEuc k := by
        simp only [ζ, smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
          one_smul]; rfl
      have hrek := hrec ζ hζ_cube
      rw [shellCutoff_eq_one hζ_lo hζ_hi, one_smul, h2ζ] at hrek
      let evX : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n) →L[ℂ] ℂ :=
        (ContinuousMap.evalCLM ℂ x).comp (lpLowLInfCLM n (j - 2))
      have hterm_sum : Summable (fun ℓ : Fin n → ℤ =>
          symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • cCoeff ℓ) :=
        Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_c)
      have hev : evX (aPhys (freqToEuc k)) =
          evX (((2 : ℝ) ^ ((j : ℝ) * m)) • ∑' ℓ : Fin n → ℤ, symExp ℓ ζ • cCoeff ℓ) :=
        congrArg evX hrek
      have hsm : evX (((2 : ℝ) ^ ((j : ℝ) * m)) • ∑' ℓ : Fin n → ℤ, symExp ℓ ζ • cCoeff ℓ) =
          ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
            evX (∑' ℓ : Fin n → ℤ, symExp ℓ ζ • cCoeff ℓ) :=
        ((evX.restrictScalars ℝ).map_smul ((2 : ℝ) ^ ((j : ℝ) * m))
          (∑' ℓ : Fin n → ℤ, symExp ℓ ζ • cCoeff ℓ)).trans Complex.real_smul
      rw [hsm, ← (evX.hasSum hterm_sum.hasSum).tsum_eq] at hev
      refine hev.trans (congrArg _ (tsum_congr fun ℓ => ?_))
      rw [map_smul, smul_eq_mul]; rfl
    rw [(opTrigPoly_eq_tsum_translate S
      (b := fun t k => (lpLowLInfCLM n (j - 2) (aPhys (freqToEuc k))) t)
      (c := cFun) vHat (hc_sum x) hb).2]
    congr 1; refine tsum_congr fun ℓ => by rw [htrig_eq]
  have hfun_eq : ((weakParaBlockSmooth a j u).onTorus : Torus n → ℂ) =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) •
        (fun x => ∑' ℓ : Fin n → ℤ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) :=
    funext hop_eq
  rw [hfun_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
  have hcont_term : ∀ ℓ : Fin n → ℤ,
      Continuous (fun x => cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) := fun ℓ =>
    (lpLowLInfCLM n (j - 2) (cCoeff ℓ)).continuous.mul
      ((lpBlockFun_continuous j u).comp (continuous_id.add continuous_const))
  have hmink := eLpNorm_tsum_countable_le hp hcont_term
    fun x => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm (lpBlockSmooth j u).onTorus _) (norm_nonneg _))
      ((hc_sum x).mul_right _)
  have hterm_le : ∀ ℓ : Fin n → ℤ,
      eLpNorm (fun x => cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) p (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n * ‖cCoeff ℓ‖) *
          eLpNorm (lpBlockFun j u) p (torusMeasure n) := fun ℓ => by
    set Cℓ : ℝ := lpUniformConst n * ‖cCoeff ℓ‖
    have hCℓ0 : 0 ≤ Cℓ := mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg _)
    have hpt : ∀ x : Torus n,
        ‖cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)‖ ≤
          ‖((Cℓ : ℂ) • (fun y => lpBlockFun j u (y + shiftTorus j ℓ))) x‖ := fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hCℓ0]
      exact mul_le_mul_of_nonneg_right (hc_le ℓ x) (norm_nonneg _)
    calc eLpNorm (fun x => cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) p (torusMeasure n)
        ≤ eLpNorm ((Cℓ : ℂ) • (fun y => lpBlockFun j u (y + shiftTorus j ℓ))) p
            (torusMeasure n) := eLpNorm_mono (hcont_term ℓ).aestronglyMeasurable hpt
      _ = ENNReal.ofReal Cℓ *
            eLpNorm (fun y => lpBlockFun j u (y + shiftTorus j ℓ)) p (torusMeasure n) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCℓ0]
      _ = ENNReal.ofReal Cℓ * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
          rw [eLpNorm_translate_unitAddTorus (lpBlockFun_aestronglyMeasurable j u)
            (shiftTorus j ℓ) p]
  have hdecay_sum : ∑' ℓ : Fin n → ℤ, lpUniformConst n * ‖cCoeff ℓ‖ ≤
      lpUniformConst n * elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
        physScaleConst m (n + 2) * (∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ))) *
        weakSymbolSeminorm (n + 2) a := by
    have hbr_sum : Summable (fun ℓ : Fin n → ℤ => (symBracket ℓ) ^ (-(n + 2 : ℝ))) :=
      summable_symBracket_rpow_neg (by linarith)
    have hpt_ℓ : ∀ ℓ : Fin n → ℤ, lpUniformConst n * ‖cCoeff ℓ‖ ≤
        (lpUniformConst n * elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
          physScaleConst m (n + 2) * weakSymbolSeminorm (n + 2) a) *
          (symBracket ℓ) ^ (-(n + 2 : ℝ)) := fun ℓ => by
      have hd := habs.1 j hj ℓ
      have hpos_br : 0 < (symBracket ℓ) ^ (n + 2) := pow_pos (symBracket_pos ℓ) _
      have hle_c : ‖cCoeff ℓ‖ ≤
          elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
            (physScaleConst m (n + 2) * weakSymbolSeminorm (n + 2) a) *
            (symBracket ℓ) ^ (-(n + 2 : ℝ)) := by
        rw [Real.rpow_neg (symBracket_pos ℓ).le, show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
        exact hd
      exact (mul_le_mul_of_nonneg_left hle_c (lpUniformConst_nonneg n)).trans_eq (by ring)
    refine (Summable.tsum_le_tsum hpt_ℓ (hsum_c.mul_left _) (hbr_sum.mul_left _)).trans_eq ?_
    rw [tsum_mul_left]; ring
  calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
          eLpNorm (fun x => ∑' ℓ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)) p
            (torusMeasure n)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
          ((∑' ℓ, ENNReal.ofReal (lpUniformConst n * ‖cCoeff ℓ‖)) *
            eLpNorm (lpBlockFun j u) p (torusMeasure n)) :=
        mul_le_mul' le_rfl (hmink.trans ((tsum_le_tsum hterm_le).trans_eq
          ENNReal.tsum_mul_right))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (lpUniformConst_nonneg n)
          (norm_nonneg _)) (hsum_c.mul_left _), ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hmul : (2 : ℝ) ^ ((j : ℝ) * m) *
            (∑' ℓ : Fin n → ℤ, lpUniformConst n * ‖cCoeff ℓ‖) ≤
            (2 : ℝ) ^ ((j : ℝ) * m) *
              (lpUniformConst n * elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
                physScaleConst m (n + 2) *
                (∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ))) *
                weakSymbolSeminorm (n + 2) a) :=
          mul_le_mul_of_nonneg_left hdecay_sum (Real.rpow_pos_of_pos two_pos _).le
        exact hmul.trans_eq (by ring)

/-- Exact reduction to Bony's paraproduct: for a `ξ`-independent symbol `f`,
`paraBlockSmooth (symOfSpatial f) j u = S_{j-2} f · Δ_j u`. -/
theorem paraBlockSmooth_symOfSpatial {n : ℕ} {r : ℝ} (f : MetivierSpace n r)
    {j : ℤ} (hj : 2 ≤ j) (u : PeriodicDist n) :
    paraBlockSmooth (symOfSpatial f) j u = lpLowSmooth (j - 2) f.toDist * lpBlockSmooth j u := by
  unfold paraBlockSmooth symOfSpatial
  simp only [hj, ↓reduceIte]
  ext x
  have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ k ∈ F, g k) x = ∑ k ∈ F, g k x := fun F g => by
    classical
    induction F using Finset.induction with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
  change (∑ k ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
        (lpLowSmooth (j - 2) f.toDist * SmoothPeriodic.fourierChar k)) x =
    (lpLowSmooth (j - 2) f.toDist * lpBlockSmooth j u) x
  rw [SmoothPeriodic.mul_apply, heval]
  change ∑ k ∈ freqBox n (lpFreqBound j), _ =
    (lpLowSmooth (j - 2) f.toDist) x *
      (∑ k ∈ freqBox n (lpFreqBound j),
        ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
          SmoothPeriodic.fourierChar k) x
  rw [heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply]; ring

end QuantizationAndMapping


end BotgeAnalysis3Lean.Paradifferential
