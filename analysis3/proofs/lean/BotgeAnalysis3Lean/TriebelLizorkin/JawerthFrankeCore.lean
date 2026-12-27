/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.TriebelLizorkin.Rearrangement
public import BotgeAnalysis3Lean.TriebelLizorkin.TriebelLizorkinSpace
public import BotgeAnalysis3Lean.Besov.BesovDuality
public import BotgeAnalysis3Lean.Besov.BesovEmbeddings

/-!
# Minkowski Comparisons, Jawerth Embedding, and Vector-Valued Dyadic Maximal Bounds

Core infrastructure for Parts (2) and (3) of **Theorem 3.3** (`thm:book-scale-identifications`):

1. **Minkowski comparisons** (`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`): continuous linear embeddings
   `B^s_{p, min(p,q)}(𝕋ⁿ) ↪ F^s_{p,q}(𝕋ⁿ) ↪ B^s_{p, max(p,q)}(𝕋ⁿ)` and isometric diagonal
   equivalence `F^s_{p,p}(𝕋ⁿ) ≃L[ℂ] B^s_{p,p}(𝕋ⁿ)`.
2. **Jawerth embedding** (`1 < p₁ < p₂ < ∞`, `s₁ - n/p₁ = s₂ - n/p₂`):
   `F^{s₁}_{p₁,∞}(𝕋ⁿ) ↪ B^{s₂}_{p₂,p₁}(𝕋ⁿ)` via nonincreasing rearrangement level-set splitting
   and Bernstein/Young bounds.
3. **Vector-valued Littlewood–Paley projection bound** (`1 < p < ∞`, `1 < q ≤ ∞`):
   pointwise maximal control `‖Δ_k g(x)‖ₑ ≤ C_n M_glob g(x)` and `L^p(𝕋ⁿ; ℓ^q)` boundedness
   `tl_lpBlock_seq_le` via Fefferman–Stein.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate SchwartzMap FourierTransform
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-! ### Part 1: Minkowski comparisons and diagonal identification (`Theorem 3.3 (2)`) -/

/-- Monotonicity embedding `F^s_{p, q₁}(𝕋ⁿ) →L[ℂ] F^s_{p, q₂}(𝕋ⁿ)` for `1 ≤ q₁ ≤ q₂ ≤ ∞`
(norm `≤ 1`, preserving the underlying distribution). -/
def triebelLizorkinMonoQ {n : ℕ} (s : ℝ) {p q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (h12 : q₁ ≤ q₂) :
    TriebelLizorkinSpace n s p q₁ →L[ℂ] TriebelLizorkinSpace n s p q₂ :=
  have hle : ∀ u : PeriodicDist n,
      triebelLizorkinNorm s p q₂ u ≤ triebelLizorkinNorm s p q₁ u := fun u => by
    unfold triebelLizorkinNorm
    refine eLpNorm_mono_eNorm (measurable_tlSeqNormENN s q₂ u).aestronglyMeasurable fun x => ?_
    exact lqSeqNormENN_anti_q (Fact.out : 1 ≤ q₁) h12 _
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (hle u.toDist).trans_lt u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      rw [one_mul, TriebelLizorkinSpace.norm_def, TriebelLizorkinSpace.norm_def]
      exact ENNReal.toReal_mono u.mem.ne (hle u.toDist)

@[simp] theorem triebelLizorkinMonoQ_toDist {n : ℕ} (s : ℝ) {p q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (h12 : q₁ ≤ q₂)
    (u : TriebelLizorkinSpace n s p q₁) :
    (triebelLizorkinMonoQ s h12 u).toDist = u.toDist := rfl

/-- Minkowski lower comparison `B^s_{p, min(p,q)}(𝕋ⁿ) →L[ℂ] F^s_{p,q}(𝕋ⁿ)` (`Theorem 3.3 (2)`),
of operator norm `≤ 1` and preserving the underlying distribution. -/
def besovMinToTriebelLizorkin {n : ℕ} (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] [Fact (1 ≤ min p q)] :
    BesovSpace n s p (min p q) →L[ℂ] TriebelLizorkinSpace n s p q :=
  have hle : ∀ u : PeriodicDist n,
      triebelLizorkinNorm s p q u ≤ besovNorm s p (min p q) u :=
    triebelLizorkinNorm_le_besovNorm_min s (Fact.out : 1 ≤ p) (Fact.out : p < ⊤).ne
      (Fact.out : 1 ≤ q)
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (hle u.toDist).trans_lt u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      rw [one_mul, TriebelLizorkinSpace.norm_def, BesovSpace.norm_def]
      exact ENNReal.toReal_mono u.mem.ne (hle u.toDist)

@[simp] theorem besovMinToTriebelLizorkin_toDist {n : ℕ} (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] [Fact (1 ≤ min p q)]
    (u : BesovSpace n s p (min p q)) :
    (besovMinToTriebelLizorkin s p q u).toDist = u.toDist := rfl

/-- Minkowski upper comparison `F^s_{p,q}(𝕋ⁿ) →L[ℂ] B^s_{p, max(p,q)}(𝕋ⁿ)` (`Theorem 3.3 (2)`),
of operator norm `≤ 1` and preserving the underlying distribution. -/
def triebelLizorkinToBesovMax {n : ℕ} (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] :
    TriebelLizorkinSpace n s p q →L[ℂ] BesovSpace n s p (max p q) :=
  have hle : ∀ u : PeriodicDist n,
      besovNorm s p (max p q) u ≤ triebelLizorkinNorm s p q u :=
    besovNorm_max_le_triebelLizorkinNorm s (Fact.out : 1 ≤ p) (Fact.out : p < ⊤).ne
      (Fact.out : 1 ≤ q)
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (hle u.toDist).trans_lt u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      rw [one_mul, BesovSpace.norm_def, TriebelLizorkinSpace.norm_def]
      exact ENNReal.toReal_mono u.mem.ne (hle u.toDist)

@[simp] theorem triebelLizorkinToBesovMax_toDist {n : ℕ} (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (u : TriebelLizorkinSpace n s p q) :
    (triebelLizorkinToBesovMax s p q u).toDist = u.toDist := rfl

/-- Isometric diagonal identification `F^s_{p,p}(𝕋ⁿ) ≃L[ℂ] B^s_{p,p}(𝕋ⁿ)` (`Theorem 3.3 (2)`),
preserving the underlying distribution and exact norm. -/
def triebelLizorkinDiagEquivBesov {n : ℕ} (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ⊤)] :
    TriebelLizorkinSpace n s p p ≃L[ℂ] BesovSpace n s p p :=
  have heq : ∀ u : PeriodicDist n, triebelLizorkinNorm s p p u = besovNorm s p p u :=
    triebelLizorkinNorm_eq_besovNorm_diag s (Fact.out : 1 ≤ p) (Fact.out : p < ⊤).ne
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := fun u => ⟨u.toDist, by unfold MemBesov; rw [← heq]; exact u.mem⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 fun u => by rw [one_mul, BesovSpace.norm_def, TriebelLizorkinSpace.norm_def, heq]; rfl)
    (LinearMap.mkContinuous
      { toFun := fun u => ⟨u.toDist, by unfold MemTriebelLizorkin; rw [heq]; exact u.mem⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 fun u => by rw [one_mul, TriebelLizorkinSpace.norm_def, BesovSpace.norm_def, heq]; rfl)
    (fun _ => rfl) (fun _ => rfl)

@[simp] theorem triebelLizorkinDiagEquivBesov_toDist {n : ℕ} (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ⊤)] (u : TriebelLizorkinSpace n s p p) :
    (triebelLizorkinDiagEquivBesov s p u).toDist = u.toDist := rfl

theorem norm_triebelLizorkinDiagEquivBesov {n : ℕ} (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ⊤)] (u : TriebelLizorkinSpace n s p p) :
    ‖triebelLizorkinDiagEquivBesov s p u‖ = ‖u‖ := by
  rw [BesovSpace.norm_def, TriebelLizorkinSpace.norm_def,
    triebelLizorkinDiagEquivBesov_toDist,
    triebelLizorkinNorm_eq_besovNorm_diag s (Fact.out : 1 ≤ p) (Fact.out : p < ⊤).ne]

/-! ### Part 2: Jawerth embedding `F^{s₁}_{p₁,∞}(𝕋ⁿ) ↪ B^{s₂}_{p₂,p₁}(𝕋ⁿ)` -/

/-- Reproducing identity `Δ_j u = ∑_{k ∈ [j-1, j+1]} Δ_k (Δ_j u)` on `SmoothPeriodic n`. -/
theorem lpBlockSmooth_eq_sum_neighbors {n : ℕ} {j : ℤ} (_hj : -1 ≤ j)
    (u : PeriodicDist n) :
    lpBlockSmooth j u =
      ∑ k ∈ Finset.Icc (j - 1) (j + 1), lpBlockSmooth k (lpBlock j u) := by
  apply (smoothFourierEquiv n).injective
  ext m
  change (lpBlockSmooth j u).fourierCoeff m =
    (∑ k ∈ Finset.Icc (j - 1) (j + 1), lpBlockSmooth k (lpBlock j u)).fourierCoeff m
  rw [fourierCoeff_finset_sum']
  simp_rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpBlock]
  rw [← Finset.sum_mul]
  by_cases h0 : dyadicBump j (freqToEuc m) = 0
  · simp [h0]
  · rw [sum_dyadicBump_eq_one h0 (fun k _ hk => by
      simp only [Finset.mem_Icc]; rw [abs_le] at hk; omega), one_mul]

/-- Fourier support bound for the broadened block `Δ̃_j v = ∑_{k ∈ [j-1, j+1]} Δ_k v` (`j ≥ 0`). -/
private theorem fourierCoeff_wide_eq_zero_of_gt {n : ℕ} (j : ℕ) (v : PeriodicDist n)
    {m : Freq n} (hm : 6 * (2 : ℝ) ^ (j : ℕ) < ‖freqToEuc m‖) :
    (∑ k ∈ Finset.Icc ((j : ℤ) - 1) ((j : ℤ) + 1), lpBlockSmooth k v).fourierCoeff m = 0 := by
  rw [fourierCoeff_finset_sum']
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [fourierCoeff_lpBlockSmooth]
  have hkle : k ≤ (j : ℤ) + 1 := (Finset.mem_Icc.mp hk).2
  have hge : (8 : ℝ) / 3 * (2 : ℝ) ^ k ≤ ‖freqToEuc m‖ := by
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((j : ℤ) + 1) :=
      zpow_le_zpow_right₀ one_le_two hkle
    have h2 : (2 : ℝ) ^ ((j : ℤ) + 1) = 2 * (2 : ℝ) ^ (j : ℕ) := by
      rw [zpow_add₀ two_ne_zero, zpow_natCast, zpow_one, mul_comm]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) := by positivity
    linarith
  have hzero : dyadicBump k (freqToEuc m) = 0 := by
    by_cases hkm1 : k < -1
    · simp [dyadicBump, hkm1]
    · by_cases hk_eq : k = -1
      · subst hk_eq
        have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ one_le_two
        simp [dyadicBump, chi_eq_zero_of_norm_ge (by linarith : (4 : ℝ) / 3 ≤ ‖freqToEuc m‖)]
      · exact dyadicBump_eq_zero_of_norm_ge (by omega) hge
  simp [hzero]

/-- Splitting Bernstein bound for `Δ_j u` (`j : ℕ`): decomposing `Δ_j u = f₁ + f₂` with
`f₁ ∈ L^{p₀}`, `f₂ ∈ L^{p₃}` (`1 ≤ p₀, p₃ ≤ p₂`) yields
`‖Δ_j u‖_{L^{p₂}} ≤ 3 C_B C_n ((6 · 2^j)^{n(1/p₀ - 1/p₂)} ‖f₁‖_{L^{p₀}} +
  (6 · 2^j)^{n(1/p₃ - 1/p₂)} ‖f₂‖_{L^{p₃}})`. -/
private theorem eLpNorm_lpBlock_split_bernstein {n : ℕ} {C_B : ℝ} (hCB0 : 0 ≤ C_B)
    (hBern : ∀ {p q : ℝ≥0∞}, 1 ≤ p → p ≤ q → ∀ {lam : ℝ}, 1 ≤ lam →
      ∀ ψ : SmoothPeriodic n, (∀ m : Freq n, lam < ‖freqToEuc m‖ → ψ.fourierCoeff m = 0) →
        eLpNorm ψ.onTorus q (torusMeasure n) ≤
          ENNReal.ofReal (C_B * lam ^ ((n : ℝ) * (p⁻¹.toReal - q⁻¹.toReal))) *
            eLpNorm ψ.onTorus p (torusMeasure n))
    {p₀ p₃ p₂ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₃)]
    (hp₀₂ : p₀ ≤ p₂) (hp₃₂ : p₃ ≤ p₂) (j : ℕ) (u : PeriodicDist n)
    {f₁ f₂ : Torus n → ℂ} (hf₁ : MemLp f₁ p₀ (torusMeasure n))
    (hf₂ : MemLp f₂ p₃ (torusMeasure n))
    (hsplit : ∀ x : Torus n, lpBlockFun (j : ℤ) u x = f₁ x + f₂ x) :
    eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n) ≤
      3 * ENNReal.ofReal (lpUniformConst n) *
        (ENNReal.ofReal (C_B * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₀⁻¹.toReal - p₂⁻¹.toReal))) *
            eLpNorm f₁ p₀ (torusMeasure n) +
          ENNReal.ofReal (C_B * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₃⁻¹.toReal - p₂⁻¹.toReal))) *
            eLpNorm f₂ p₃ (torusMeasure n)) := by
  have hp₀ : 1 ≤ p₀ := Fact.out
  have hp₃ : 1 ≤ p₃ := Fact.out
  have hp₂ : 1 ≤ p₂ := hp₀.trans hp₀₂
  let F₁ : Lp ℂ p₀ (torusMeasure n) := hf₁.toLp f₁
  let F₂ : Lp ℂ p₃ (torusMeasure n) := hf₂.toLp f₂
  let ψ₁ : SmoothPeriodic n :=
    ∑ k ∈ Finset.Icc ((j : ℤ) - 1) ((j : ℤ) + 1), lpBlockSmooth k (lpToDist n p₀ F₁)
  let ψ₂ : SmoothPeriodic n :=
    ∑ k ∈ Finset.Icc ((j : ℤ) - 1) ((j : ℤ) + 1), lpBlockSmooth k (lpToDist n p₃ F₂)
  have hdist_eq : lpBlock (j : ℤ) u = lpToDist n p₀ F₁ + lpToDist n p₃ F₂ := by
    apply (PeriodicDist.distFourierEquiv n).injective
    ext m
    change PeriodicDist.fourierCoeff n (lpBlock (j : ℤ) u) m =
      PeriodicDist.fourierCoeff n (lpToDist n p₀ F₁ + lpToDist n p₃ F₂) m
    rw [lpBlock, LinearMap.comp_apply, fourierCoeff_smoothToDist, map_add, TempSeq.add_apply,
      fourierCoeff_lpToDist, fourierCoeff_lpToDist]
    have hi1 : Integrable (fun t : Torus n =>
        UnitAddTorus.mFourier (-m) t • (F₁ : Torus n → ℂ) t) (torusMeasure n) := by
      have h1 := (Lp.memLp F₁).integrable hp₀
      exact h1.bdd_mul (c := 1) (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => le_of_eq (by simp [UnitAddTorus.mFourier, fourier_apply]))
    have hi2 : Integrable (fun t : Torus n =>
        UnitAddTorus.mFourier (-m) t • (F₂ : Torus n → ℂ) t) (torusMeasure n) := by
      have h2 := (Lp.memLp F₂).integrable hp₃
      exact h2.bdd_mul (c := 1) (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => le_of_eq (by simp [UnitAddTorus.mFourier, fourier_apply]))
    change torusFourierCoeff n (lpBlockSmooth (j : ℤ) u).onTorus m =
      torusFourierCoeff n (F₁ : Torus n → ℂ) m + torusFourierCoeff n (F₂ : Torus n → ℂ) m
    unfold torusFourierCoeff
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp] with t ht₁ ht₂
    rw [ht₁, ht₂, ← smul_add]
    congr 1
    exact hsplit t
  have hsum_eq : lpBlockSmooth (j : ℤ) u = ψ₁ + ψ₂ := by
    rw [lpBlockSmooth_eq_sum_neighbors (by omega : (-1 : ℤ) ≤ (j : ℤ)) u, hdist_eq]
    simp_rw [map_add, Finset.sum_add_distrib]; rfl
  have hlam : (1 : ℝ) ≤ 6 * (2 : ℝ) ^ j := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
    linarith
  have hwide_bound : ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr₂ : r ≤ p₂)
      (f : Torus n → ℂ) (hf : MemLp f r (torusMeasure n)),
      eLpNorm (∑ k ∈ Finset.Icc ((j : ℤ) - 1) ((j : ℤ) + 1),
          lpBlockSmooth k (lpToDist n r (hf.toLp f))).onTorus p₂ (torusMeasure n) ≤
        3 * ENNReal.ofReal (lpUniformConst n) *
          ENNReal.ofReal (C_B * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (r⁻¹.toReal - p₂⁻¹.toReal))) *
          eLpNorm f r (torusMeasure n) := fun {r} _ hr₂ f hf => by
    have hr : 1 ≤ r := Fact.out
    let ψ := ∑ k ∈ Finset.Icc ((j : ℤ) - 1) ((j : ℤ) + 1),
      lpBlockSmooth k (lpToDist n r (hf.toLp f))
    have hB := hBern hr hr₂ hlam ψ fun m hm => fourierCoeff_wide_eq_zero_of_gt j _ hm
    have hψr : eLpNorm ψ.onTorus r (torusMeasure n) ≤
        3 * ENNReal.ofReal (lpUniformConst n) * eLpNorm f r (torusMeasure n) := by
      dsimp only [ψ]
      rw [onTorus_finset_sum]
      refine (eLpNorm_sum_le hr).trans ?_
      have hcard : (Finset.Icc ((j : ℤ) - 1) ((j : ℤ) + 1)).card = 3 := by
        rw [Int.card_Icc]; omega
      calc ∑ k ∈ Finset.Icc ((j : ℤ) - 1) ((j : ℤ) + 1),
            eLpNorm (lpBlockSmooth k (lpToDist n r (hf.toLp f))).onTorus r (torusMeasure n)
          ≤ ∑ _k ∈ Finset.Icc ((j : ℤ) - 1) ((j : ℤ) + 1),
              ENNReal.ofReal (lpUniformConst n) * eLpNorm f r (torusMeasure n) := by
            refine Finset.sum_le_sum fun k _ => (eLpNorm_lpBlock_le k (hf.toLp f)).trans ?_
            rw [eLpNorm_congr_ae hf.coeFn_toLp]
        _ = 3 * ENNReal.ofReal (lpUniformConst n) * eLpNorm f r (torusMeasure n) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; simp [mul_assoc]
    calc eLpNorm ψ.onTorus p₂ (torusMeasure n)
        ≤ ENNReal.ofReal (C_B * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (r⁻¹.toReal - p₂⁻¹.toReal))) *
            (3 * ENNReal.ofReal (lpUniformConst n) * eLpNorm f r (torusMeasure n)) :=
          hB.trans (mul_le_mul_right hψr _)
      _ = 3 * ENNReal.ofReal (lpUniformConst n) *
            ENNReal.ofReal (C_B * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (r⁻¹.toReal - p₂⁻¹.toReal))) *
            eLpNorm f r (torusMeasure n) := by ring
  have hfun_add : lpBlockFun (j : ℤ) u = ψ₁.onTorus + ψ₂.onTorus := by
    ext x
    change (lpBlockSmooth (j : ℤ) u).onTorus x = ψ₁.onTorus x + ψ₂.onTorus x
    rw [hsum_eq, SmoothPeriodic.onTorus_add, ContinuousMap.add_apply]
  rw [hfun_add]
  refine (eLpNorm_add_le hp₂).trans ?_
  have h1 := hwide_bound hp₀₂ f₁ hf₁
  have h2 := hwide_bound hp₃₂ f₂ hf₂
  have _ := hCB0
  calc eLpNorm ψ₁.onTorus p₂ (torusMeasure n) + eLpNorm ψ₂.onTorus p₂ (torusMeasure n)
      ≤ 3 * ENNReal.ofReal (lpUniformConst n) *
          ENNReal.ofReal (C_B * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₀⁻¹.toReal - p₂⁻¹.toReal))) *
          eLpNorm f₁ p₀ (torusMeasure n) +
        3 * ENNReal.ofReal (lpUniformConst n) *
          ENNReal.ofReal (C_B * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₃⁻¹.toReal - p₂⁻¹.toReal))) *
          eLpNorm f₂ p₃ (torusMeasure n) := add_le_add h1 h2
    _ = _ := by ring

/-- **Jawerth embedding norm inequality** (`Theorem 3.3 (3)`, first embedding):
for all `n : ℕ`, `1 < p₁ < p₂ < ∞`, and `s₁, s₂ : ℝ` with
`s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal`, there exists `C > 0` such that
`‖u‖_{B^{s₂}_{p₂, p₁}(𝕋ⁿ)} ≤ C · ‖u‖_{F^{s₁}_{p₁, ∞}(𝕋ⁿ)}` for all `u : PeriodicDist n`. -/
theorem jawerth_embedding_norm_le {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicDist n,
      besovNorm s₂ p₂ p₁ u ≤ ENNReal.ofReal C * triebelLizorkinNorm s₁ p₁ ⊤ u := by
  have hp₁_ge : 1 ≤ p₁ := hp₁.le
  have hp₁_ne0 : p₁ ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hp₁_top : p₁ ≠ ⊤ := (hp₁₂.trans hp₂).ne
  have hp₂_ne0 : p₂ ≠ 0 := (zero_lt_one.trans (hp₁.trans hp₁₂)).ne'
  have hp₂_top : p₂ ≠ ⊤ := hp₂.ne
  set r₁ : ℝ := p₁.toReal
  set r₂ : ℝ := p₂.toReal
  have hr₁_gt : 1 < r₁ := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top).mpr hp₁
    simpa [r₁] using this
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt
  have hr₁₂ : r₁ < r₂ := (ENNReal.toReal_lt_toReal hp₁_top hp₂_top).mpr hp₁₂
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  obtain ⟨C_B, hCB0, hBern⟩ := bernstein_ball_volume n
  set CB : ℝ := max C_B 1
  have hCB_pos : 0 < CB := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBern' : ∀ {p q : ℝ≥0∞}, 1 ≤ p → p ≤ q → ∀ {lam : ℝ}, 1 ≤ lam →
      ∀ ψ : SmoothPeriodic n, (∀ m : Freq n, lam < ‖freqToEuc m‖ → ψ.fourierCoeff m = 0) →
        eLpNorm ψ.onTorus q (torusMeasure n) ≤
          ENNReal.ofReal (CB * lam ^ ((n : ℝ) * (p⁻¹.toReal - q⁻¹.toReal))) *
            eLpNorm ψ.onTorus p (torusMeasure n) := fun {p q} hp hpq {lam} hlam ψ hsupp =>
    (hBern hp hpq hlam ψ hsupp).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (zero_le_one.trans hlam) _))) _)
  have hm1_bound : ∀ u : PeriodicDist n,
      dyadicWeight s₂ (-1) * eLpNorm (lpBlockFun (-1) u) p₂ (torusMeasure n) ≤
        ENNReal.ofReal (CB * (2 : ℝ) ^ ((n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)) *
          (2 : ℝ) ^ (s₁ - s₂)) * triebelLizorkinNorm s₁ p₁ ⊤ u := fun u => by
    have hsupp_m1 : ∀ m : Freq n, (2 : ℝ) < ‖freqToEuc m‖ →
        (lpBlockSmooth (-1) u).fourierCoeff m = 0 := fun m hm => by
      rw [fourierCoeff_lpBlockSmooth]
      simp [dyadicBump, chi_eq_zero_of_norm_ge (by linarith : (4 : ℝ) / 3 ≤ ‖freqToEuc m‖)]
    have hB := hBern' hp₁_ge hp₁₂.le (by norm_num : (1 : ℝ) ≤ 2) (lpBlockSmooth (-1) u) hsupp_m1
    have hpt_m1 : ∀ x : Torus n,
        dyadicWeight s₁ (-1) * ‖lpBlockFun (-1) u x‖ₑ ≤ tlSeqNormENN s₁ ⊤ u x := fun x => by
      unfold tlSeqNormENN lqSeqNormENN
      simp only [↓reduceIte]
      exact le_iSup_of_le 0 (by simp [dyadicIdx])
    have hlp_m1 : dyadicWeight s₁ (-1) * eLpNorm (lpBlockFun (-1) u) p₁ (torusMeasure n) ≤
        triebelLizorkinNorm s₁ p₁ ⊤ u := by
      rw [triebelLizorkinNorm_of_ne_zero_ne_top s₁ hp₁_ne0 hp₁_top,
        eLpNorm_eq_ennrealLpNorm (lpBlockFun_continuous (-1) u).aestronglyMeasurable]
      simp only [ennrealLpNorm, hp₁_ne0, hp₁_top, ↓reduceIte]
      have hpow : dyadicWeight s₁ (-1) = (dyadicWeight s₁ (-1) ^ r₁) ^ (1 / r₁) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr₁_pos.ne', ENNReal.rpow_one]
      rw [hpow, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hr₁_pos.le (dyadicWeight_ne_top s₁ (-1)))]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le]
      exact ENNReal.rpow_le_rpow (hpt_m1 x) hr₁_pos.le
    have hwt_eq : dyadicWeight s₂ (-1) =
        ENNReal.ofReal ((2 : ℝ) ^ (s₁ - s₂)) * dyadicWeight s₁ (-1) := by
      rw [dyadicWeight_of_ge le_rfl, dyadicWeight_of_ge le_rfl,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    calc dyadicWeight s₂ (-1) * eLpNorm (lpBlockFun (-1) u) p₂ (torusMeasure n)
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ (s₁ - s₂)) * dyadicWeight s₁ (-1)) *
            (ENNReal.ofReal (CB * (2 : ℝ) ^ ((n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal))) *
              eLpNorm (lpBlockFun (-1) u) p₁ (torusMeasure n)) := by
          rw [hwt_eq]; exact mul_le_mul_right hB _
      _ = ENNReal.ofReal (CB * (2 : ℝ) ^ ((n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)) *
            (2 : ℝ) ^ (s₁ - s₂)) *
            (dyadicWeight s₁ (-1) * eLpNorm (lpBlockFun (-1) u) p₁ (torusMeasure n)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hCB_pos.le (Real.rpow_nonneg zero_le_two _))]; ring
      _ ≤ ENNReal.ofReal (CB * (2 : ℝ) ^ ((n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)) *
            (2 : ℝ) ^ (s₁ - s₂)) * triebelLizorkinNorm s₁ p₁ ⊤ u :=
          mul_le_mul_right hlp_m1 _
  by_cases hn0 : n = 0
  · subst hn0
    set Cm1 : ℝ := CB * (2 : ℝ) ^ ((0 : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)) * (2 : ℝ) ^ (s₁ - s₂)
    refine ⟨Cm1, by positivity, fun u => ?_⟩
    have hzero_ge : ∀ j : ℤ, 0 ≤ j → lpBlockFun j u = 0 := fun j hj => by
      have hsp : lpBlockSmooth j u = 0 := by
        apply (smoothFourierEquiv 0).injective; ext m
        change (lpBlockSmooth j u).fourierCoeff m = (smoothToSchw 0 0) m
        rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth]
        have hm0 : freqToEuc m = 0 := Subsingleton.elim _ _
        have hdb : dyadicBump j (freqToEuc m) = 0 := by
          rw [hm0]; exact dyadicBump_eq_zero_of_norm_le hj (by rw [norm_zero]; positivity)
        simp [hdb]
      unfold lpBlockFun; rw [hsp]; exact onTorus_zero_fun
    unfold besovNorm besovSeqNorm ennrealLpNorm
    simp only [hp₁_ne0, hp₁_top, ↓reduceIte, lintegral_count]
    have htsum : ∑' j : ℤ, (besovWeightedSeq s₂ (fun j => eLpNorm (lpBlockFun j u) p₂
        (torusMeasure 0)) j) ^ r₁ =
        (dyadicWeight s₂ (-1) * eLpNorm (lpBlockFun (-1) u) p₂ (torusMeasure 0)) ^ r₁ := by
      rw [tsum_eq_single (-1 : ℤ)]
      · rfl
      · intro j hj
        by_cases hjlt : j < -1
        · simp [besovWeightedSeq, dyadicWeight_of_lt hjlt, ENNReal.zero_rpow_of_pos hr₁_pos]
        · have hj0 : 0 ≤ j := by omega
          simp [besovWeightedSeq, hzero_ge j hj0, ENNReal.zero_rpow_of_pos hr₁_pos]
    rw [htsum, ← ENNReal.rpow_mul, mul_one_div_cancel hr₁_pos.ne', ENNReal.rpow_one]
    simpa only [Cm1, Nat.cast_zero] using hm1_bound u
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    set ε : ℝ := min ((1 - 1 / r₁) / 2) ((1 / r₁ - 1 / r₂) / 2)
    have hε_pos : 0 < ε := lt_min
      (by have : 1 / r₁ < 1 := (div_lt_one hr₁_pos).mpr hr₁_gt; linarith)
      (by have := one_div_lt_one_div_of_lt hr₁_pos hr₁₂; linarith)
    have hε_le1 : ε ≤ (1 - 1 / r₁) / 2 := min_le_left _ _
    have hε_le2 : ε ≤ (1 / r₁ - 1 / r₂) / 2 := min_le_right _ _
    have h1r₀_lt1 : 1 / r₁ + ε < 1 := by
      have : 1 / r₁ < 1 := (div_lt_one hr₁_pos).mpr hr₁_gt; linarith
    have h1r₀_pos : 0 < 1 / r₁ + ε := by positivity
    have h1r₃_gt : 1 / r₂ < 1 / r₁ - ε := by
      have := one_div_lt_one_div_of_lt hr₁_pos hr₁₂; linarith
    have h1r₃_pos : 0 < 1 / r₁ - ε := (one_div_pos.mpr hr₂_pos).trans h1r₃_gt
    set r₀ : ℝ := (1 / r₁ + ε)⁻¹
    set r₃ : ℝ := (1 / r₁ - ε)⁻¹
    have hr₀_gt1 : 1 < r₀ := (one_lt_inv₀ h1r₀_pos).mpr h1r₀_lt1
    have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
    have hr₀₁ : r₀ < r₁ := by
      rw [show r₁ = (1 / r₁)⁻¹ by simp]
      exact inv_strictAnti₀ (one_div_pos.mpr hr₁_pos) (by linarith)
    have hr₁₃ : r₁ < r₃ := by
      rw [show r₁ = (1 / r₁)⁻¹ by simp]
      exact inv_strictAnti₀ h1r₃_pos (by linarith)
    have hr₃₂ : r₃ < r₂ := by
      rw [show r₂ = (1 / r₂)⁻¹ by simp]
      exact inv_strictAnti₀ (one_div_pos.mpr hr₂_pos) h1r₃_gt
    have hr₃_pos : 0 < r₃ := hr₁_pos.trans hr₁₃
    set p₀ : ℝ≥0∞ := ENNReal.ofReal r₀
    set p₃ : ℝ≥0∞ := ENNReal.ofReal r₃
    have : Fact (1 ≤ p₀) := ⟨by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr₀_gt1.le⟩
    have : Fact (1 ≤ p₃) := ⟨by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hr₀_gt1.le.trans (hr₀₁.le.trans hr₁₃.le))⟩
    have hp₀_toReal : p₀.toReal = r₀ := ENNReal.toReal_ofReal hr₀_pos.le
    have hp₃_toReal : p₃.toReal = r₃ := ENNReal.toReal_ofReal hr₃_pos.le
    have hp₀₂ : p₀ ≤ p₂ := by
      rw [← ENNReal.ofReal_toReal hp₂_top]
      exact ENNReal.ofReal_le_ofReal (hr₀₁.le.trans (hr₁₃.le.trans hr₃₂.le))
    have hp₃₂ : p₃ ≤ p₂ := by
      rw [← ENNReal.ofReal_toReal hp₂_top]
      exact ENNReal.ofReal_le_ofReal hr₃₂.le
    have hp₀_inv : p₀⁻¹.toReal = 1 / r₀ := by rw [ENNReal.toReal_inv, hp₀_toReal, one_div]
    have hp₁_inv : p₁⁻¹.toReal = 1 / r₁ := by rw [ENNReal.toReal_inv, one_div]
    have hp₂_inv : p₂⁻¹.toReal = 1 / r₂ := by rw [ENNReal.toReal_inv, one_div]
    have hp₃_inv : p₃⁻¹.toReal = 1 / r₃ := by rw [ENNReal.toReal_inv, hp₃_toReal, one_div]
    set δ : ℝ := (n : ℝ) * ε
    have hδ₀ : δ = (n : ℝ) * (1 / r₀ - 1 / r₁) := by
      dsimp only [δ, r₀]; rw [one_div ((1 / r₁ + ε)⁻¹), inv_inv]; ring
    have hδ₃ : δ = (n : ℝ) * (1 / r₁ - 1 / r₃) := by
      dsimp only [δ, r₃]; rw [one_div ((1 / r₁ - ε)⁻¹), inv_inv]; ring
    set A₀ : ℝ := 3 * lpUniformConst n * CB * (6 : ℝ) ^ ((n : ℝ) * (1 / r₀ - 1 / r₂))
    set A₃ : ℝ := 3 * lpUniformConst n * CB * (6 : ℝ) ^ ((n : ℝ) * (1 / r₃ - 1 / r₂))
    set A : ℝ := max A₀ A₃
    have hA_nn : 0 ≤ A := le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (lpUniformConst_nonneg n)) hCB_pos.le) (Real.rpow_nonneg (by norm_num) _)) (le_max_left _ _)
    set Cm1 : ℝ := CB * (2 : ℝ) ^ ((n : ℝ) * (p₁⁻¹.toReal - p₂⁻¹.toReal)) * (2 : ℝ) ^ (s₁ - s₂)
    set K_enn : ℝ≥0∞ := ENNReal.ofReal (Cm1 ^ r₁) +
      (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) *
        (jawerthFirstConst n r₀ r₁ δ + jawerthSecondConst n r₁ δ)
    have hK_ne_top : K_enn ≠ ⊤ := by
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr₁_gt.le) ENNReal.ofNat_ne_top)
          ENNReal.ofReal_ne_top)
          (ENNReal.add_ne_top.mpr ⟨jawerthFirstConst_ne_top hr₀_pos hr₁_pos,
            jawerthSecondConst_ne_top hr₁_gt.le⟩)⟩
    have hK_pos : 0 < K_enn := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) le_self_add
    set C : ℝ := (K_enn ^ (1 / r₁)).toReal
    have hC_pos : 0 < C := ENNReal.toReal_pos
      (ENNReal.rpow_pos hK_pos hK_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_ne_top)
    have hC_ofReal : ENNReal.ofReal C = K_enn ^ (1 / r₁) :=
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_ne_top)
    refine ⟨C, hC_pos, fun u => ?_⟩
    by_cases htop : triebelLizorkinNorm s₁ p₁ ⊤ u = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
    have htl_eq : triebelLizorkinNorm s₁ p₁ ⊤ u =
        (∫⁻ x, tlSeqNormENN s₁ ⊤ u x ^ r₁ ∂(torusMeasure n)) ^ (1 / r₁) := by
      rw [triebelLizorkinNorm_of_ne_zero_ne_top s₁ hp₁_ne0 hp₁_top]
    have hint_lt : (∫⁻ x, tlSeqNormENN s₁ ⊤ u x ^ r₁ ∂(torusMeasure n)) < ⊤ := by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      rw [htl_eq, hge, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr₁_pos)] at htop
      exact htop rfl
    have hae_fin : ∀ᵐ x ∂(torusMeasure n), tlSeqNormENN s₁ ⊤ u x < ⊤ := by
      have hae_pow := ae_lt_top
        ((measurable_tlSeqNormENN s₁ ⊤ u).pow_const r₁) hint_lt.ne
      exact hae_pow.mono fun x hx => by
        by_contra hge
        rw [not_lt, top_le_iff] at hge
        rw [hge, ENNReal.top_rpow_of_pos hr₁_pos] at hx
        exact lt_irrefl ⊤ hx
    let g : Torus n → ℝ := fun x => (tlSeqNormENN s₁ ⊤ u x).toReal
    have hg_meas : Measurable g := (measurable_tlSeqNormENN s₁ ⊤ u).ennreal_toReal
    have hg_asm : AEStronglyMeasurable g (torusMeasure n) := hg_meas.aestronglyMeasurable
    have hg_ae : ∀ᵐ x ∂(torusMeasure n), ‖g x‖ₑ = tlSeqNormENN s₁ ⊤ u x :=
      hae_fin.mono fun x hx => by
        rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    have hg_int : ∫⁻ x, ‖g x‖ₑ ^ r₁ ∂(torusMeasure n) =
        triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by
      rw [htl_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hr₁_pos.ne', ENNReal.rpow_one]
      exact lintegral_congr_ae (hg_ae.mono fun x hx => by dsimp only; rw [hx])
    have hterm_nat : ∀ j : ℕ,
        dyadicWeight s₂ (j : ℤ) * eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n) ≤
          ENNReal.ofReal A *
            (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) *
              (∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))),
                rearr (torusMeasure n) g t ^ r₀ ∂volume) ^ (1 / r₀) +
            ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
                  rearr (torusMeasure n) g ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ r₃ +
                ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1,
                  rearr (torusMeasure n) g t ^ r₃ ∂volume) ^ (1 / r₃)) := fun j => by
      set sj : ℝ := (2 : ℝ) ^ (-((j * n : ℕ) : ℤ))
      have hsj0 : 0 < sj := by positivity
      have hsj1 : sj ≤ 1 :=
        zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.mpr (Int.natCast_nonneg _))
      set Ej : Set (Torus n) := {x : Torus n | rearr (torusMeasure n) g sj < ‖g x‖ₑ}
      have hEj_meas : MeasurableSet Ej :=
        measurableSet_lt measurable_const hg_meas.eNorm
      let f₁ : Torus n → ℂ := Ej.indicator (lpBlockFun (j : ℤ) u)
      let f₂ : Torus n → ℂ := Ejᶜ.indicator (lpBlockFun (j : ℤ) u)
      have hf₁_mem : MemLp f₁ p₀ (torusMeasure n) :=
        ((lpBlockFun_continuous (j : ℤ) u).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hEj_meas.nullMeasurableSet
      have hf₂_mem : MemLp f₂ p₃ (torusMeasure n) :=
        ((lpBlockFun_continuous (j : ℤ) u).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hEj_meas.compl.nullMeasurableSet
      have hsplit : ∀ x : Torus n, lpBlockFun (j : ℤ) u x = f₁ x + f₂ x := fun x => by
        by_cases hx : x ∈ Ej <;> simp [f₁, f₂, hx]
      have hB := eLpNorm_lpBlock_split_bernstein hCB_pos.le hBern' hp₀₂ hp₃₂ j u
        hf₁_mem hf₂_mem hsplit
      have hpt_j : ∀ᵐ x ∂(torusMeasure n),
          ‖lpBlockFun (j : ℤ) u x‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) * ‖g x‖ₑ := by
        filter_upwards [hg_ae] with x hx
        have hsup : dyadicWeight s₁ (j : ℤ) * ‖lpBlockFun (j : ℤ) u x‖ₑ ≤ ‖g x‖ₑ := by
          rw [hx]; unfold tlSeqNormENN lqSeqNormENN; simp only [↓reduceIte]
          exact le_iSup_of_le (j + 1) (by simp [dyadicIdx])
        have hmul := mul_le_mul_right hsup (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))))
        rw [← mul_assoc, dyadicWeight_of_ge (by omega : (-1 : ℤ) ≤ (j : ℤ)),
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos] at hmul
        have hzero : -((j : ℝ) * s₁) + ((j : ℤ) : ℝ) * s₁ = 0 := by push_cast; ring
        rw [hzero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmul
        exact hmul
      have hf₁_le : eLpNorm f₁ p₀ (torusMeasure n) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) *
            (∫⁻ t in Ioc (0 : ℝ) sj, rearr (torusMeasure n) g t ^ r₀ ∂volume) ^ (1 / r₀) := by
        have hp₀_ne0 : p₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀_pos).ne'
        have hp₀_top : p₀ ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [eLpNorm_eq_ennrealLpNorm hf₁_mem.aestronglyMeasurable]
        simp only [ennrealLpNorm, hp₀_ne0, hp₀_top, ↓reduceIte, hp₀_toReal]
        have h1 : ∫⁻ x, ‖f₁ x‖ₑ ^ r₀ ∂(torusMeasure n) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) ^ r₀ *
              ∫⁻ x in Ej, ‖g x‖ₑ ^ r₀ ∂(torusMeasure n) := by
          rw [← lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hr₀_pos.le ENNReal.ofReal_ne_top),
            ← lintegral_indicator hEj_meas]
          refine lintegral_mono_ae (hpt_j.mono fun x hx => ?_)
          by_cases hmem : x ∈ Ej
          · simp only [f₁, indicator_of_mem hmem]
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hr₀_pos.le]
            exact ENNReal.rpow_le_rpow hx hr₀_pos.le
          · simp [f₁, hmem, ENNReal.zero_rpow_of_pos hr₀_pos]
        calc (∫⁻ x, ‖f₁ x‖ₑ ^ r₀ ∂(torusMeasure n)) ^ (1 / r₀)
            ≤ (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) ^ r₀ *
                ∫⁻ x in Ej, ‖g x‖ₑ ^ r₀ ∂(torusMeasure n)) ^ (1 / r₀) :=
              ENNReal.rpow_le_rpow h1 (by positivity)
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) *
                (∫⁻ x in Ej, ‖g x‖ₑ ^ r₀ ∂(torusMeasure n)) ^ (1 / r₀) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hr₀_pos.ne', ENNReal.rpow_one]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) *
                (∫⁻ t in Ioc (0 : ℝ) sj, rearr (torusMeasure n) g t ^ r₀ ∂volume) ^ (1 / r₀) := by
              gcongr
              exact lintegral_rpow_set_gt_rearr_le (torusMeasure n) hg_asm hsj0 hsj1 hr₀_pos
      have hf₂_le : eLpNorm f₂ p₃ (torusMeasure n) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) *
            (ENNReal.ofReal sj * rearr (torusMeasure n) g sj ^ r₃ +
              ∫⁻ t in Ioc sj 1, rearr (torusMeasure n) g t ^ r₃ ∂volume) ^ (1 / r₃) := by
        have hp₃_ne0 : p₃ ≠ 0 := (ENNReal.ofReal_pos.mpr hr₃_pos).ne'
        have hp₃_top : p₃ ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [eLpNorm_eq_ennrealLpNorm hf₂_mem.aestronglyMeasurable]
        simp only [ennrealLpNorm, hp₃_ne0, hp₃_top, ↓reduceIte, hp₃_toReal]
        have h1 : ∫⁻ x, ‖f₂ x‖ₑ ^ r₃ ∂(torusMeasure n) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) ^ r₃ *
              ∫⁻ x in Ejᶜ, ‖g x‖ₑ ^ r₃ ∂(torusMeasure n) := by
          rw [← lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hr₃_pos.le ENNReal.ofReal_ne_top),
            ← lintegral_indicator hEj_meas.compl]
          refine lintegral_mono_ae (hpt_j.mono fun x hx => ?_)
          by_cases hmem : x ∈ Ejᶜ
          · simp only [f₂, indicator_of_mem hmem]
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hr₃_pos.le]
            exact ENNReal.rpow_le_rpow hx hr₃_pos.le
          · simp [f₂, hmem, ENNReal.zero_rpow_of_pos hr₃_pos]
        calc (∫⁻ x, ‖f₂ x‖ₑ ^ r₃ ∂(torusMeasure n)) ^ (1 / r₃)
            ≤ (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) ^ r₃ *
                ∫⁻ x in Ejᶜ, ‖g x‖ₑ ^ r₃ ∂(torusMeasure n)) ^ (1 / r₃) :=
              ENNReal.rpow_le_rpow h1 (by positivity)
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) *
                (∫⁻ x in Ejᶜ, ‖g x‖ₑ ^ r₃ ∂(torusMeasure n)) ^ (1 / r₃) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hr₃_pos.ne', ENNReal.rpow_one]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) *
                (ENNReal.ofReal sj * rearr (torusMeasure n) g sj ^ r₃ +
                  ∫⁻ t in Ioc sj 1, rearr (torusMeasure n) g t ^ r₃ ∂volume) ^ (1 / r₃) := by
              gcongr
              exact lintegral_rpow_set_le_rearr_le (torusMeasure n) hg_asm hsj0 hsj1 hr₃_pos
      have hexp₀ : (j : ℝ) * s₂ + (n : ℝ) * (1 / r₀ - 1 / r₂) * (j : ℝ) +
          -((j : ℝ) * s₁) = (j : ℝ) * δ := by
        rw [hp₁_inv, hp₂_inv] at hscale
        rw [hδ₀]; linear_combination -(j : ℝ) * hscale
      have hexp₃ : (j : ℝ) * s₂ + (n : ℝ) * (1 / r₃ - 1 / r₂) * (j : ℝ) +
          -((j : ℝ) * s₁) = -((j : ℝ) * δ) := by
        rw [hp₁_inv, hp₂_inv] at hscale
        rw [hδ₃]; linear_combination -(j : ℝ) * hscale
      have hlu : 0 ≤ lpUniformConst n := lpUniformConst_nonneg n
      have hfac₀ : dyadicWeight s₂ (j : ℤ) * (3 * ENNReal.ofReal (lpUniformConst n)) *
          ENNReal.ofReal (CB * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₀⁻¹.toReal - p₂⁻¹.toReal))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) =
          ENNReal.ofReal A₀ * ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) := by
        rw [dyadicWeight_of_ge (by omega : (-1 : ℤ) ≤ (j : ℤ)), hp₀_inv, hp₂_inv,
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two]
        have heq : (2 : ℝ) ^ (((j : ℤ) : ℝ) * s₂) * (3 * lpUniformConst n) *
            (CB * ((6 : ℝ) ^ ((n : ℝ) * (1 / r₀ - 1 / r₂)) *
              (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) * (1 / r₀ - 1 / r₂))))) *
            (2 : ℝ) ^ (-((j : ℝ) * s₁)) =
            A₀ * ((2 : ℝ) ^ ((j : ℝ) * s₂) *
              (2 : ℝ) ^ ((n : ℝ) * (1 / r₀ - 1 / r₂) * (j : ℝ)) *
              (2 : ℝ) ^ (-((j : ℝ) * s₁))) := by
          dsimp only [A₀]; push_cast; ring_nf
        rw [heq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, hexp₀]
      have hfac₃ : dyadicWeight s₂ (j : ℤ) * (3 * ENNReal.ofReal (lpUniformConst n)) *
          ENNReal.ofReal (CB * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₃⁻¹.toReal - p₂⁻¹.toReal))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) =
          ENNReal.ofReal A₃ * ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) := by
        rw [dyadicWeight_of_ge (by omega : (-1 : ℤ) ≤ (j : ℤ)), hp₃_inv, hp₂_inv,
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two]
        have heq : (2 : ℝ) ^ (((j : ℤ) : ℝ) * s₂) * (3 * lpUniformConst n) *
            (CB * ((6 : ℝ) ^ ((n : ℝ) * (1 / r₃ - 1 / r₂)) *
              (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) * (1 / r₃ - 1 / r₂))))) *
            (2 : ℝ) ^ (-((j : ℝ) * s₁)) =
            A₃ * ((2 : ℝ) ^ ((j : ℝ) * s₂) *
              (2 : ℝ) ^ ((n : ℝ) * (1 / r₃ - 1 / r₂) * (j : ℝ)) *
              (2 : ℝ) ^ (-((j : ℝ) * s₁))) := by
          dsimp only [A₃]; push_cast; ring_nf
        rw [heq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, hexp₃]
      calc dyadicWeight s₂ (j : ℤ) * eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n)
          ≤ dyadicWeight s₂ (j : ℤ) * (3 * ENNReal.ofReal (lpUniformConst n) *
              (ENNReal.ofReal (CB * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₀⁻¹.toReal - p₂⁻¹.toReal))) *
                  eLpNorm f₁ p₀ (torusMeasure n) +
                ENNReal.ofReal (CB * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₃⁻¹.toReal - p₂⁻¹.toReal))) *
                  eLpNorm f₂ p₃ (torusMeasure n))) := mul_le_mul_right hB _
        _ ≤ (dyadicWeight s₂ (j : ℤ) * (3 * ENNReal.ofReal (lpUniformConst n)) *
              ENNReal.ofReal (CB * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₀⁻¹.toReal - p₂⁻¹.toReal))) *
              ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁)))) *
              (∫⁻ t in Ioc (0 : ℝ) sj, rearr (torusMeasure n) g t ^ r₀ ∂volume) ^ (1 / r₀) +
            (dyadicWeight s₂ (j : ℤ) * (3 * ENNReal.ofReal (lpUniformConst n)) *
              ENNReal.ofReal (CB * (6 * (2 : ℝ) ^ j) ^ ((n : ℝ) * (p₃⁻¹.toReal - p₂⁻¹.toReal))) *
              ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁)))) *
              (ENNReal.ofReal sj * rearr (torusMeasure n) g sj ^ r₃ +
                ∫⁻ t in Ioc sj 1, rearr (torusMeasure n) g t ^ r₃ ∂volume) ^ (1 / r₃) := by
            rw [mul_add, mul_add]
            refine add_le_add ?_ ?_
            · calc _ ≤ dyadicWeight s₂ (j : ℤ) * (3 * ENNReal.ofReal (lpUniformConst n) *
                    (ENNReal.ofReal (CB * (6 * (2 : ℝ) ^ j) ^
                        ((n : ℝ) * (p₀⁻¹.toReal - p₂⁻¹.toReal))) *
                      (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) *
                        (∫⁻ t in Ioc (0 : ℝ) sj,
                          rearr (torusMeasure n) g t ^ r₀ ∂volume) ^ (1 / r₀)))) :=
                  mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hf₁_le _) _) _
                _ = _ := by ring
            · calc _ ≤ dyadicWeight s₂ (j : ℤ) * (3 * ENNReal.ofReal (lpUniformConst n) *
                    (ENNReal.ofReal (CB * (6 * (2 : ℝ) ^ j) ^
                        ((n : ℝ) * (p₃⁻¹.toReal - p₂⁻¹.toReal))) *
                      (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s₁))) *
                        (ENNReal.ofReal sj * rearr (torusMeasure n) g sj ^ r₃ +
                          ∫⁻ t in Ioc sj 1,
                            rearr (torusMeasure n) g t ^ r₃ ∂volume) ^ (1 / r₃)))) :=
                  mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hf₂_le _) _) _
                _ = _ := by ring
        _ = ENNReal.ofReal A₀ * (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) *
              (∫⁻ t in Ioc (0 : ℝ) sj, rearr (torusMeasure n) g t ^ r₀ ∂volume) ^ (1 / r₀)) +
            ENNReal.ofReal A₃ * (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
              (ENNReal.ofReal sj * rearr (torusMeasure n) g sj ^ r₃ +
                ∫⁻ t in Ioc sj 1, rearr (torusMeasure n) g t ^ r₃ ∂volume) ^ (1 / r₃)) := by
            rw [hfac₀, hfac₃]; ring
        _ ≤ ENNReal.ofReal A * _ := by
            rw [mul_add]
            exact add_le_add
              (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
              (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
    have hsum_nat : ∑' j : ℕ,
        (dyadicWeight s₂ (j : ℤ) * eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n)) ^ r₁ ≤
        (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) *
          (jawerthFirstConst n r₀ r₁ δ + jawerthSecondConst n r₁ δ) *
          triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by
      let T₁ : ℕ → ℝ≥0∞ := fun j =>
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) *
          (∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))),
            rearr (torusMeasure n) g t ^ r₀ ∂volume) ^ (1 / r₀)
      let T₂ : ℕ → ℝ≥0∞ := fun j =>
        ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
              rearr (torusMeasure n) g ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ r₃ +
            ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1,
              rearr (torusMeasure n) g t ^ r₃ ∂volume) ^ (1 / r₃)
      have hj_pow : ∀ j : ℕ,
          (dyadicWeight s₂ (j : ℤ) * eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n)) ^ r₁ ≤
          (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) * (T₁ j ^ r₁ + T₂ j ^ r₁) := fun j => by
        calc (dyadicWeight s₂ (j : ℤ) * eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n)) ^ r₁
            ≤ (ENNReal.ofReal A * (T₁ j + T₂ j)) ^ r₁ :=
              ENNReal.rpow_le_rpow (hterm_nat j) hr₁_pos.le
          _ = ENNReal.ofReal (A ^ r₁) * (T₁ j + T₂ j) ^ r₁ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le,
                ← ENNReal.ofReal_rpow_of_nonneg hA_nn hr₁_pos.le]
          _ ≤ ENNReal.ofReal (A ^ r₁) * ((2 : ℝ≥0∞) ^ (r₁ - 1) * (T₁ j ^ r₁ + T₂ j ^ r₁)) :=
              mul_le_mul_right (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr₁_gt.le) _
          _ = (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) * (T₁ j ^ r₁ + T₂ j ^ r₁) := by
              ring
      have hJ1 : ∑' j : ℕ, T₁ j ^ r₁ ≤
          jawerthFirstConst n r₀ r₁ δ * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by
        simpa only [hg_int] using
          jawerth_first_term_rearr_le (torusMeasure n) hg_asm hn hr₀_gt1.le hr₀₁ hδ₀
      have hJ2 : ∑' j : ℕ, T₂ j ^ r₁ ≤
          jawerthSecondConst n r₁ δ * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by
        simpa only [hg_int] using
          jawerth_second_term_rearr_le (torusMeasure n) hg_asm hn hr₁_gt.le hr₁₃ hδ₃
      calc ∑' j : ℕ,
            (dyadicWeight s₂ (j : ℤ) * eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n)) ^ r₁
          ≤ ∑' j : ℕ, (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) *
              (T₁ j ^ r₁ + T₂ j ^ r₁) := tsum_le_tsum hj_pow
        _ = (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) *
              ((∑' j : ℕ, T₁ j ^ r₁) + ∑' j : ℕ, T₂ j ^ r₁) := by
            rw [ENNReal.tsum_mul_left, tsum_add]
        _ ≤ (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) *
              (jawerthFirstConst n r₀ r₁ δ * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ +
                jawerthSecondConst n r₁ δ * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁) :=
            mul_le_mul_right (add_le_add hJ1 hJ2) _
        _ = (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) *
              (jawerthFirstConst n r₀ r₁ δ + jawerthSecondConst n r₁ δ) *
              triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by ring
    have hsplit_int : ∑' j : ℤ, (besovWeightedSeq s₂
          (fun j => eLpNorm (lpBlockFun j u) p₂ (torusMeasure n)) j) ^ r₁ =
        (dyadicWeight s₂ (-1) * eLpNorm (lpBlockFun (-1) u) p₂ (torusMeasure n)) ^ r₁ +
        ∑' j : ℕ, (dyadicWeight s₂ (j : ℤ) *
          eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n)) ^ r₁ := by
      let F : ℤ → ℝ≥0∞ := fun j =>
        (besovWeightedSeq s₂ (fun j => eLpNorm (lpBlockFun j u) p₂ (torusMeasure n)) j) ^ r₁
      have hsupp : ∀ j : ℤ, j < -1 → F j = 0 := fun j hj => by
        simp [F, besovWeightedSeq, dyadicWeight_of_lt hj, ENNReal.zero_rpow_of_pos hr₁_pos]
      have hidx : (∑' j : ℤ, F j) = ∑' k : ℕ, F (dyadicIdx k) := by
        rw [← tsum_subtype_eq_of_support_subset (s := Set.range dyadicIdx)]
        · exact ((Equiv.ofInjective dyadicIdx dyadicIdx_injective).tsum_eq
            (fun j => F j.1)).symm
        · intro j hj
          simp only [Function.mem_support, ne_eq] at hj
          have hge : -1 ≤ j := by
            by_contra hlt; exact hj (hsupp j (not_le.mp hlt))
          exact ⟨(j + 1).toNat, by unfold dyadicIdx; omega⟩
      rw [hidx, tsum_eq_add_tsum_ite (0 : ℕ)]
      refine congrArg₂ (· + ·) (by simp [F, besovWeightedSeq, dyadicIdx]) ?_
      let e : ℕ ≃ {k : ℕ // k ≠ 0} :=
        { toFun := fun j => ⟨j + 1, Nat.succ_ne_zero j⟩
          invFun := fun k => k.1 - 1
          left_inv := fun j => Nat.add_sub_cancel j 1
          right_inv := fun k => Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero k.2)) }
      calc _
          = ∑' k : ℕ, Set.indicator {k : ℕ | k ≠ 0} (fun k => F (dyadicIdx k)) k :=
            tsum_congr fun k => by by_cases hk : k = 0 <;> simp [hk]
        _ = ∑' k : {k : ℕ // k ≠ 0}, F (dyadicIdx k.1) :=
            (tsum_subtype {k : ℕ | k ≠ 0} (fun k => F (dyadicIdx k))).symm
        _ = ∑' j : ℕ, F (dyadicIdx (j + 1)) := (Equiv.tsum_eq e (fun k => F (dyadicIdx k.1))).symm
        _ = ∑' j : ℕ, (dyadicWeight s₂ (j : ℤ) *
              eLpNorm (lpBlockFun (j : ℤ) u) p₂ (torusMeasure n)) ^ r₁ :=
            tsum_congr fun j => by simp [F, besovWeightedSeq, dyadicIdx]
    have htotal : ∑' j : ℤ, (besovWeightedSeq s₂
          (fun j => eLpNorm (lpBlockFun j u) p₂ (torusMeasure n)) j) ^ r₁ ≤
        K_enn * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by
      rw [hsplit_int]
      have hm1_pow : (dyadicWeight s₂ (-1) *
            eLpNorm (lpBlockFun (-1) u) p₂ (torusMeasure n)) ^ r₁ ≤
          ENNReal.ofReal (Cm1 ^ r₁) * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by
        calc _ ≤ (ENNReal.ofReal Cm1 * triebelLizorkinNorm s₁ p₁ ⊤ u) ^ r₁ :=
              ENNReal.rpow_le_rpow (hm1_bound u) hr₁_pos.le
          _ = ENNReal.ofReal (Cm1 ^ r₁) * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hr₁_pos.le]
      calc _ ≤ ENNReal.ofReal (Cm1 ^ r₁) * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ +
            (2 : ℝ≥0∞) ^ (r₁ - 1) * ENNReal.ofReal (A ^ r₁) *
              (jawerthFirstConst n r₀ r₁ δ + jawerthSecondConst n r₁ δ) *
              triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := add_le_add hm1_pow hsum_nat
        _ = K_enn * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁ := by rw [← add_mul]
    unfold besovNorm besovSeqNorm ennrealLpNorm
    simp only [hp₁_ne0, hp₁_top, ↓reduceIte, lintegral_count]
    calc (∑' j : ℤ, (besovWeightedSeq s₂
            (fun j => eLpNorm (lpBlockFun j u) p₂ (torusMeasure n)) j) ^ r₁) ^ (1 / r₁)
        ≤ (K_enn * triebelLizorkinNorm s₁ p₁ ⊤ u ^ r₁) ^ (1 / r₁) :=
          ENNReal.rpow_le_rpow htotal (by positivity)
      _ = ENNReal.ofReal C * triebelLizorkinNorm s₁ p₁ ⊤ u := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr₁_pos.ne', ENNReal.rpow_one, hC_ofReal]

/-- **Jawerth continuous linear embedding** `F^{s₁}_{p₁, ∞}(𝕋ⁿ) →L[ℂ] B^{s₂}_{p₂, p₁}(𝕋ⁿ)`
(`Theorem 3.3 (3)`) for `1 < p₁ < p₂ < ∞` and `s₁ - n/p₁ = s₂ - n/p₂`, preserving `toDist`. -/
def jawerthEmbed {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (p₁ < ⊤)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal) :
    TriebelLizorkinSpace n s₁ p₁ ⊤ →L[ℂ] BesovSpace n s₂ p₂ p₁ :=
  let hJ := jawerth_embedding_norm_le hp₁ hp₁₂ hp₂ hscale
  let C := hJ.choose
  have hC0 : 0 < C := hJ.choose_spec.1
  have hbd := hJ.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (hbd u.toDist).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    C fun u => by
      rw [BesovSpace.norm_def, TriebelLizorkinSpace.norm_def]
      calc (besovNorm s₂ p₂ p₁ u.toDist).toReal
          ≤ (ENNReal.ofReal C * triebelLizorkinNorm s₁ p₁ ⊤ u.toDist).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) (hbd u.toDist)
        _ = C * (triebelLizorkinNorm s₁ p₁ ⊤ u.toDist).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0.le]

@[simp] theorem jawerthEmbed_toDist {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (p₁ < ⊤)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal)
    (u : TriebelLizorkinSpace n s₁ p₁ ⊤) :
    (jawerthEmbed hp₁ hp₁₂ hp₂ hscale u).toDist = u.toDist := rfl

/-! ### Part 3: Pointwise maximal bound for dyadic blocks and vector-valued `L^{p'}(ℓ^{q'})` -/

/-- Ball integral of a periodic function lifted to `ℝⁿ` is bounded by `C_n r^n M_glob(u)(x)`. -/
private theorem setLIntegral_ball_torusMk_le_globalMaximal {n : ℕ}
    (u : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ v in {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r}, ‖u (x - torusMk v)‖ₑ ≤
      ENNReal.ofReal (max (euclideanUnitBallVol n) ((12 : ℝ) ^ n) * r ^ n) *
        torusGlobalMaximalENN u x := by
  by_cases hr_half : r ≤ 1 / 2
  · let c : Fin n → ℝ := fun _ => -(1 / 2 : ℝ)
    have hsub : {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r} ⊆ shiftedCube c := by
      intro v hv j
      have hcoord : |v j| ≤ ‖WithLp.toLp 2 v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) j
      have hlt : |v j| < 1 / 2 := hcoord.trans_lt (hv.trans_le hr_half)
      rw [abs_lt] at hlt
      exact ⟨hlt.1, by dsimp [c]; linarith⟩
    have hdist_sub : ∀ v ∈ {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r},
        x - torusMk v ∈ torusBall x r := fun v hv => by
      rw [mem_torusBall]
      have h1 : torusDist (x - torusMk v) x = torusDist (torusMk v) 0 := by
        simp only [torusDist, sub_sub_cancel_left, sub_zero, torusNorm]
        congr 1; refine Finset.sum_congr rfl fun j _ => by simp
      rw [h1]
      exact (torusDist_torusMk_zero_le v).trans_lt hv
    have hind : ∀ v : Fin n → ℝ,
        ({v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r}).indicator (fun v => ‖u (x - torusMk v)‖ₑ) v ≤
        (shiftedCube c).indicator
          (fun v => (torusBall x r).indicator (fun z => ‖u z‖ₑ) (x - torusMk v)) v := fun v => by
      by_cases hv : v ∈ {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r}
      · rw [indicator_of_mem hv, indicator_of_mem (hsub hv), indicator_of_mem (hdist_sub v hv)]
      · rw [indicator_of_notMem hv]; exact zero_le
    have hball_meas : MeasurableSet {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r} :=
      isOpen_lt ((piToEucCLE n).continuous.norm) continuous_const |>.measurableSet
    let e : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n) :=
      (Homeomorph.neg _).trans (Homeomorph.addLeft x)
    have he : ∀ y : UnitAddTorus (Fin n), e y = x - y := fun y => (sub_eq_add_neg x y).symm
    have hmp : MeasurePreserving e (torusMeasure n) (torusMeasure n) :=
      (measurePreserving_add_left (torusMeasure n) x).comp
        (Measure.measurePreserving_neg (torusMeasure n))
    calc ∫⁻ v in {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r}, ‖u (x - torusMk v)‖ₑ
        = ∫⁻ v, ({v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r}).indicator
            (fun v => ‖u (x - torusMk v)‖ₑ) v := (lintegral_indicator hball_meas _).symm
      _ ≤ ∫⁻ v, (shiftedCube c).indicator
            (fun v => (torusBall x r).indicator (fun z => ‖u z‖ₑ) (x - torusMk v)) v :=
          lintegral_mono hind
      _ = ∫⁻ v in shiftedCube c, (torusBall x r).indicator (fun z => ‖u z‖ₑ) (x - torusMk v) :=
          lintegral_indicator (shiftedCube_measurableSet c) _
      _ = ∫⁻ y : UnitAddTorus (Fin n), (torusBall x r).indicator (fun z => ‖u z‖ₑ) (x - y) :=
          (torus_lintegral_eq_shiftedCube
            (fun y => (torusBall x r).indicator (fun z => ‖u z‖ₑ) (x - y)) c).symm
      _ = ∫⁻ z : UnitAddTorus (Fin n), (torusBall x r).indicator (fun z => ‖u z‖ₑ) z := by
          simpa only [he] using hmp.lintegral_comp_emb e.measurableEmbedding
            (fun z => (torusBall x r).indicator (fun z => ‖u z‖ₑ) z)
      _ = ∫⁻ z in torusBall x r, ‖u z‖ₑ := lintegral_indicator (measurableSet_torusBall x r) _
      _ ≤ volume (torusBall x r) * torusGlobalMaximalENN u x := by
          have hvol_pos : 0 < volume (torusBall x r) := by
            rw [volume_torusBall_eq x hr hr_half]
            exact ENNReal.ofReal_pos.mpr (mul_pos (euclideanUnitBallVol_pos n) (pow_pos hr n))
          have hvol_ne_top : volume (torusBall x r) ≠ ⊤ := measure_ne_top _ _
          have hsup : (volume (torusBall x r))⁻¹ * ∫⁻ z in torusBall x r, ‖u z‖ₑ ≤
              torusGlobalMaximalENN u x :=
            le_iSup_of_le r (le_iSup_of_le hr le_rfl)
          have hmul := mul_le_mul_right hsup (volume (torusBall x r))
          rwa [← mul_assoc, ENNReal.mul_inv_cancel hvol_pos.ne' hvol_ne_top, one_mul] at hmul
      _ = ENNReal.ofReal (euclideanUnitBallVol n * r ^ n) * torusGlobalMaximalENN u x := by
          rw [volume_torusBall_eq x hr hr_half]
      _ ≤ ENNReal.ofReal (max (euclideanUnitBallVol n) ((12 : ℝ) ^ n) * r ^ n) *
            torusGlobalMaximalENN u x := by
          gcongr; exact le_max_left _ _
  · push Not at hr_half
    set N : ℕ := Nat.ceil r + 1
    let S : Freq n → Set (Fin n → ℝ) := fun k => {v : Fin n → ℝ | v - freqToReal k ∈ shiftedCube 0}
    have hcover : {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r} ⊆ ⋃ k ∈ freqBox n N, S k := by
      intro v hv
      let k : Freq n := fun j => ⌈v j⌉ - 1
      have hk_mem : k ∈ freqBox n N := by
        rw [mem_freqBox_iff]
        intro j
        have hcoord0 : |v j| ≤ ‖WithLp.toLp 2 v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) j
        have hcoord : |v j| < r := hcoord0.trans_lt hv
        rw [abs_lt] at hcoord
        have hceil_le : ⌈v j⌉ ≤ (Nat.ceil r : ℤ) :=
          Int.ceil_le.mpr (by exact_mod_cast hcoord.2.le.trans (Nat.le_ceil r))
        have hceil_ge : -(Nat.ceil r : ℤ) ≤ ⌈v j⌉ := by
          rw [Int.le_ceil_iff]
          have := Nat.le_ceil r; push_cast; linarith
        have hN : (N : ℤ) = (Nat.ceil r : ℤ) + 1 := by simp [N]
        dsimp only [k]; rw [abs_le]; omega
      refine mem_biUnion hk_mem fun j => ?_
      simp only [Pi.sub_apply, freqToReal, Pi.zero_apply, zero_add, mem_Ioc, k]
      push_cast
      have h1 : (⌈v j⌉ : ℝ) < v j + 1 := Int.ceil_lt_add_one (v j)
      have h2 : v j ≤ (⌈v j⌉ : ℝ) := Int.le_ceil (v j)
      exact ⟨by linarith, by linarith⟩
    have hpiece : ∀ k : Freq n, ∫⁻ v in S k, ‖u (x - torusMk v)‖ₑ ≤ torusGlobalMaximalENN u x := by
      intro k
      have hS_eq : S k = (fun w : Fin n → ℝ => w + freqToReal k) '' shiftedCube 0 := by
        ext v; constructor
        · intro hv; exact ⟨v - freqToReal k, hv, sub_add_cancel v _⟩
        · rintro ⟨w, hw, rfl⟩; simpa [S] using hw
      have hmp : MeasurePreserving (fun w : Fin n → ℝ => w + freqToReal k) volume volume :=
        measurePreserving_add_right volume (freqToReal k)
      have h1 : ∫⁻ v in S k, ‖u (x - torusMk v)‖ₑ =
          ∫⁻ w in shiftedCube 0, ‖u (x - torusMk w)‖ₑ := by
        rw [hS_eq, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)]
        have hpre : (fun w : Fin n → ℝ => w + freqToReal k) ⁻¹'
            ((fun w : Fin n → ℝ => w + freqToReal k) '' shiftedCube 0) = shiftedCube 0 :=
          Set.preimage_image_eq _ (add_left_injective _)
        rw [hpre]
        refine setLIntegral_congr_fun (shiftedCube_measurableSet 0) fun w _ => ?_
        rw [torusMk_add_freq]
      rw [h1, ← torus_lintegral_eq_shiftedCube (fun y => ‖u (x - y)‖ₑ) 0]
      let e : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n) :=
        (Homeomorph.neg _).trans (Homeomorph.addLeft x)
      have he : ∀ y : UnitAddTorus (Fin n), e y = x - y := fun y => (sub_eq_add_neg x y).symm
      have hmp2 : MeasurePreserving e (torusMeasure n) (torusMeasure n) :=
        (measurePreserving_add_left (torusMeasure n) x).comp
          (Measure.measurePreserving_neg (torusMeasure n))
      have heq2 : (∫⁻ y : UnitAddTorus (Fin n), ‖u (x - y)‖ₑ) =
          ∫⁻ z : UnitAddTorus (Fin n), ‖u z‖ₑ := by
        simpa only [he] using hmp2.lintegral_comp_emb e.measurableEmbedding (fun z => ‖u z‖ₑ)
      rw [heq2]
      exact lintegral_eNorm_le_torusGlobalMaximalENN u x
    have hbiunion : ∀ F : Finset (Freq n),
        ∫⁻ v in ⋃ k ∈ F, S k, ‖u (x - torusMk v)‖ₑ ≤
          ∑ k ∈ F, ∫⁻ v in S k, ‖u (x - torusMk v)‖ₑ := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (lintegral_union_le _ _ _).trans (by gcongr)
    have hcard_le : ((freqBox n N).card : ℝ) ≤ (12 : ℝ) ^ n * r ^ n := by
      have hbox : (freqBox n N).card = (2 * N + 1) ^ n := by
        unfold freqBox
        rw [Fintype.card_piFinset]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
        exact congrArg (· ^ n) (by omega)
      rw [hbox, Nat.cast_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have hceil_lt : (Nat.ceil r : ℝ) < r + 1 := Nat.ceil_lt_add_one hr.le
      have hN_cast : (N : ℝ) = (Nat.ceil r : ℝ) + 1 := by simp [N]
      push_cast; linarith
    calc ∫⁻ v in {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < r}, ‖u (x - torusMk v)‖ₑ
        ≤ ∫⁻ v in ⋃ k ∈ freqBox n N, S k, ‖u (x - torusMk v)‖ₑ := lintegral_mono_set hcover
      _ ≤ ∑ k ∈ freqBox n N, ∫⁻ v in S k, ‖u (x - torusMk v)‖ₑ := hbiunion _
      _ ≤ ∑ _k ∈ freqBox n N, torusGlobalMaximalENN u x := Finset.sum_le_sum fun k _ => hpiece k
      _ = ((freqBox n N).card : ℝ≥0∞) * torusGlobalMaximalENN u x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((12 : ℝ) ^ n * r ^ n) * torusGlobalMaximalENN u x := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hcard_le
      _ ≤ ENNReal.ofReal (max (euclideanUnitBallVol n) ((12 : ℝ) ^ n) * r ^ n) *
            torusGlobalMaximalENN u x := by
          gcongr; exact le_max_right _ _

/-- Pointwise maximal control of periodized dilated Schwartz convolutions on `𝕋ⁿ`:
for any `ψ ∈ 𝓢(ℝⁿ)` with `‖ψ w‖ ≤ M (1 + ‖w‖)^{-(n+1)}`, `lam > 0`, and any measurable
`u : 𝕋ⁿ → ℂ`, `‖(K_{ψ,lam} * u)(x)‖ₑ ≤ C_{n,M} * torusGlobalMaximalENN u x`. -/
private theorem enorm_torusConv_periodize_dilated_le_globalMaximal {n : ℕ}
    {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hψ : ∀ w, ‖ψ w‖ ≤ M * (1 + ‖w‖) ^ (-((n + 1 : ℕ) : ℝ)))
    {u : UnitAddTorus (Fin n) → ℂ} (hu : Measurable u) (x : UnitAddTorus (Fin n)) :
    ‖torusConv (periodize n (TriebelLizorkin.dilateSchwartz lam hlam ψ)).onTorus u x‖ₑ ≤
      ENNReal.ofReal (M * max (euclideanUnitBallVol n) ((12 : ℝ) ^ n) *
        (1 + (2 : ℝ) ^ (n + 1))) * torusGlobalMaximalENN u x := by
  let K : UnitAddTorus (Fin n) → ℂ :=
    (periodize n (TriebelLizorkin.dilateSchwartz lam hlam ψ)).onTorus
  have hconv_swap : torusConv K u x = ∫ y : UnitAddTorus (Fin n), K y * u (x - y) := by
    unfold torusConv groupConv
    let e : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n) :=
      (Homeomorph.neg _).trans (Homeomorph.addLeft x)
    have hmp : MeasurePreserving e (torusMeasure n) (torusMeasure n) :=
      (measurePreserving_add_left (torusMeasure n) x).comp
        (Measure.measurePreserving_neg (torusMeasure n))
    have h1 := hmp.integral_comp e.measurableEmbedding (fun y => K y * u (x - y))
    have he : ∀ y, e y = x - y := fun y => (sub_eq_add_neg x y).symm
    simpa only [he, sub_sub_cancel] using h1
  have hle1 : ‖torusConv K u x‖ₑ ≤ ∫⁻ y : UnitAddTorus (Fin n), ‖K y‖ₑ * ‖u (x - y)‖ₑ := by
    rw [hconv_swap]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => eNorm_mul _ _)
  have hK_pt : ∀ v : Fin n → ℝ, ‖K (torusMk v)‖ₑ ≤
      ∑' k : Freq n, ENNReal.ofReal (lam ^ n) *
        ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ := fun v => by
    change ‖(periodize n (TriebelLizorkin.dilateSchwartz lam hlam ψ)).onTorus (torusMk v)‖ₑ ≤ _
    rw [SmoothPeriodic.onTorus_torusMk, periodize_apply, ← ofReal_norm]
    have hs := summable_norm_schwartz_shift
      (TriebelLizorkin.dilateSchwartz lam hlam ψ) (WithLp.toLp 2 v)
    calc ENNReal.ofReal ‖∑' k : Freq n,
            TriebelLizorkin.dilateSchwartz lam hlam ψ (WithLp.toLp 2 (v + freqToReal k))‖
        ≤ ENNReal.ofReal (∑' k : Freq n,
            ‖TriebelLizorkin.dilateSchwartz lam hlam ψ (WithLp.toLp 2 (v + freqToReal k))‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
      _ = ∑' k : Freq n, ENNReal.ofReal
            ‖TriebelLizorkin.dilateSchwartz lam hlam ψ (WithLp.toLp 2 (v + freqToReal k))‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs
      _ = ∑' k : Freq n, ENNReal.ofReal (lam ^ n) *
            ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ := tsum_congr fun k => by
          rw [TriebelLizorkin.dilateSchwartz_apply, norm_smul,
            Real.norm_of_nonneg (pow_nonneg hlam.le n),
            ENNReal.ofReal_mul (pow_nonneg hlam.le n), ofReal_norm]
  let H : (Fin n → ℝ) → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (lam ^ n) * ‖ψ (lam • WithLp.toLp 2 v)‖ₑ * ‖u (x - torusMk v)‖ₑ
  have hH_meas : Measurable H := by
    have h1 : Measurable fun v : Fin n → ℝ => ‖ψ (lam • WithLp.toLp 2 v)‖ₑ :=
      (ψ.continuous.comp
        ((continuous_const_smul lam).comp (piToEucCLE n).continuous)).measurable.eNorm
    have h2 : Measurable fun v : Fin n → ℝ => ‖u (x - torusMk v)‖ₑ := by
      have hmk : Continuous (torusMk : (Fin n → ℝ) → UnitAddTorus (Fin n)) :=
        continuous_pi fun j => (AddCircle.continuous_mk' _).comp (continuous_apply j)
      exact (hu.comp (measurable_const.sub hmk.measurable)).eNorm
    exact (measurable_const.mul h1).mul h2
  have hlift : ∫⁻ y : UnitAddTorus (Fin n), ‖K y‖ₑ * ‖u (x - y)‖ₑ ≤ ∫⁻ v : Fin n → ℝ, H v := by
    rw [torus_lintegral_eq_shiftedCube (fun y => ‖K y‖ₑ * ‖u (x - y)‖ₑ) 0]
    calc ∫⁻ v in shiftedCube (0 : Fin n → ℝ), ‖K (torusMk v)‖ₑ * ‖u (x - torusMk v)‖ₑ
        ≤ ∫⁻ v in shiftedCube (0 : Fin n → ℝ), ∑' k : Freq n, H (v + freqToReal k) := by
          refine lintegral_mono fun v => ?_
          calc ‖K (torusMk v)‖ₑ * ‖u (x - torusMk v)‖ₑ
              ≤ (∑' k : Freq n, ENNReal.ofReal (lam ^ n) *
                  ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ) * ‖u (x - torusMk v)‖ₑ := by
                gcongr; exact hK_pt v
            _ = ∑' k : Freq n, ENNReal.ofReal (lam ^ n) *
                  ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ * ‖u (x - torusMk v)‖ₑ :=
                ENNReal.tsum_mul_right.symm
            _ = ∑' k : Freq n, H (v + freqToReal k) :=
                tsum_congr fun k => by dsimp only [H]; rw [torusMk_add_freq]
      _ = ∑' k : Freq n, ∫⁻ v in shiftedCube (0 : Fin n → ℝ), H (v + freqToReal k) :=
          lintegral_tsum fun k => (hH_meas.comp (measurable_id.add measurable_const)).aemeasurable
      _ = ∫⁻ v : Fin n → ℝ, H v := tsum_setLIntegral_shiftedCube H
  let B0 : Set (Fin n → ℝ) := {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < lam⁻¹}
  let A : ℕ → Set (Fin n → ℝ) := fun m =>
    {v : Fin n → ℝ | (2 : ℝ) ^ m * lam⁻¹ ≤ ‖WithLp.toLp 2 v‖ ∧
      ‖WithLp.toLp 2 v‖ < (2 : ℝ) ^ (m + 1) * lam⁻¹}
  have hcover : (Set.univ : Set (Fin n → ℝ)) ⊆ B0 ∪ ⋃ m : ℕ, A m := by
    intro v _
    by_cases hv : ‖WithLp.toLp 2 v‖ < lam⁻¹
    · exact Or.inl hv
    · push Not at hv
      right
      have hge1 : 1 ≤ lam * ‖WithLp.toLp 2 v‖ := by
        have := mul_le_mul_of_nonneg_left hv hlam.le
        rwa [mul_inv_cancel₀ hlam.ne'] at this
      have hex : ∃ m : ℕ, lam * ‖WithLp.toLp 2 v‖ < (2 : ℝ) ^ (m + 1) := by
        obtain ⟨m, hm⟩ := exists_nat_gt (lam * ‖WithLp.toLp 2 v‖)
        refine ⟨m, hm.trans_le ?_⟩
        exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le.trans' (Nat.le_succ m)
      let m := Nat.find hex
      have hm_lt : lam * ‖WithLp.toLp 2 v‖ < (2 : ℝ) ^ (m + 1) := Nat.find_spec hex
      have hm_ge : (2 : ℝ) ^ m ≤ lam * ‖WithLp.toLp 2 v‖ := by
        rcases eq_or_ne m 0 with hm0 | hm0
        · simpa [hm0] using hge1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hnot := Nat.find_min hex (show k < Nat.find hex by omega)
          push Not at hnot
          simpa [hk] using hnot
      refine mem_iUnion.mpr ⟨m, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hm_ge (inv_nonneg.mpr hlam.le)
        rwa [mul_comm lam, mul_assoc, mul_inv_cancel₀ hlam.ne', mul_one] at this
      · have := mul_lt_mul_of_pos_right hm_lt (inv_pos.mpr hlam)
        rwa [mul_comm lam, mul_assoc, mul_inv_cancel₀ hlam.ne', mul_one] at this
  set Cn : ℝ := max (euclideanUnitBallVol n) ((12 : ℝ) ^ n)
  have hCn_pos : 0 < Cn := lt_of_lt_of_le (euclideanUnitBallVol_pos n) (le_max_left _ _)
  have hB0 : ∫⁻ v in B0, H v ≤ ENNReal.ofReal (M * Cn) * torusGlobalMaximalENN u x := by
    have hpt : ∀ v ∈ B0, H v ≤ ENNReal.ofReal (lam ^ n * M) * ‖u (x - torusMk v)‖ₑ := fun v _ => by
      dsimp only [H]
      rw [ENNReal.ofReal_mul (pow_nonneg hlam.le n)]
      gcongr
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hψ _).trans ?_)
      have hle1 : (1 + ‖lam • WithLp.toLp 2 v‖) ^ (-((n + 1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (lam • WithLp.toLp 2 v)])
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      exact mul_le_of_le_one_right hM hle1
    calc ∫⁻ v in B0, H v
        ≤ ∫⁻ v in B0, ENNReal.ofReal (lam ^ n * M) * ‖u (x - torusMk v)‖ₑ :=
          setLIntegral_mono'
            (isOpen_lt ((piToEucCLE n).continuous.norm) continuous_const).measurableSet hpt
      _ = ENNReal.ofReal (lam ^ n * M) * ∫⁻ v in B0, ‖u (x - torusMk v)‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (lam ^ n * M) *
            (ENNReal.ofReal (Cn * (lam⁻¹) ^ n) * torusGlobalMaximalENN u x) := by
          gcongr; exact setLIntegral_ball_torusMk_le_globalMaximal u x (inv_pos.mpr hlam)
      _ = ENNReal.ofReal (M * Cn) * torusGlobalMaximalENN u x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [inv_pow]; field_simp [hlam.ne']
  have hAm : ∀ m : ℕ, ∫⁻ v in A m, H v ≤
      ENNReal.ofReal (M * Cn * (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ m)) * torusGlobalMaximalENN u x :=
    fun m => by
      have hA_sub : A m ⊆ {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < (2 : ℝ) ^ (m + 1) * lam⁻¹} :=
        fun _ hv => hv.2
      have hpt : ∀ v ∈ A m, H v ≤
          ENNReal.ofReal (lam ^ n * (M * ((2 : ℝ) ^ m) ^ (-((n + 1 : ℕ) : ℝ)))) *
            ‖u (x - torusMk v)‖ₑ := fun v hv => by
        dsimp only [H]
        rw [ENNReal.ofReal_mul (pow_nonneg hlam.le n)]
        gcongr
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((hψ _).trans (mul_le_mul_of_nonneg_left ?_ hM))
        have hge : (2 : ℝ) ^ m ≤ 1 + ‖lam • WithLp.toLp 2 v‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
          have := mul_le_mul_of_nonneg_left hv.1 hlam.le
          rw [mul_comm ((2 : ℝ) ^ m), ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
          linarith
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr (Nat.cast_nonneg _))
      have hAm_meas : MeasurableSet (A m) :=
        (isClosed_le continuous_const ((piToEucCLE n).continuous.norm)).measurableSet.inter
          (isOpen_lt ((piToEucCLE n).continuous.norm) continuous_const).measurableSet
      calc ∫⁻ v in A m, H v
          ≤ ∫⁻ v in A m, ENNReal.ofReal (lam ^ n * (M * ((2 : ℝ) ^ m) ^ (-((n + 1 : ℕ) : ℝ)))) *
              ‖u (x - torusMk v)‖ₑ := setLIntegral_mono' hAm_meas hpt
        _ = ENNReal.ofReal (lam ^ n * (M * ((2 : ℝ) ^ m) ^ (-((n + 1 : ℕ) : ℝ)))) *
              ∫⁻ v in A m, ‖u (x - torusMk v)‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (lam ^ n * (M * ((2 : ℝ) ^ m) ^ (-((n + 1 : ℕ) : ℝ)))) *
              ∫⁻ v in {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ < (2 : ℝ) ^ (m + 1) * lam⁻¹},
                ‖u (x - torusMk v)‖ₑ := by gcongr
        _ ≤ ENNReal.ofReal (lam ^ n * (M * ((2 : ℝ) ^ m) ^ (-((n + 1 : ℕ) : ℝ)))) *
              (ENNReal.ofReal (Cn * ((2 : ℝ) ^ (m + 1) * lam⁻¹) ^ n) *
                torusGlobalMaximalENN u x) := by
            gcongr
            exact setLIntegral_ball_torusMk_le_globalMaximal u x (by positivity)
        _ = ENNReal.ofReal (M * Cn * (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ m)) *
              torusGlobalMaximalENN u x := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [mul_pow, inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast,
              pow_succ (2 : ℝ) m, mul_pow, pow_succ ((2 : ℝ) ^ m) n, one_div, inv_pow]
            field_simp [hlam.ne']
  have hsum_A : ∑' m : ℕ, ENNReal.ofReal (M * Cn * (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ m)) =
      ENNReal.ofReal (M * Cn * (2 : ℝ) ^ (n + 1)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_two).mul_left _), tsum_mul_left, tsum_geometric_two]
    congr 1; rw [pow_succ]; ring
  calc ‖torusConv K u x‖ₑ
      ≤ ∫⁻ v : Fin n → ℝ, H v := hle1.trans hlift
    _ = ∫⁻ v in (Set.univ : Set (Fin n → ℝ)), H v := (Measure.restrict_univ.symm ▸ rfl)
    _ ≤ ∫⁻ v in B0 ∪ ⋃ m : ℕ, A m, H v := lintegral_mono_set hcover
    _ ≤ (∫⁻ v in B0, H v) + ∫⁻ v in ⋃ m : ℕ, A m, H v := lintegral_union_le _ _ _
    _ ≤ (∫⁻ v in B0, H v) + ∑' m : ℕ, ∫⁻ v in A m, H v :=
        add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal (M * Cn) * torusGlobalMaximalENN u x +
          ∑' m : ℕ, ENNReal.ofReal (M * Cn * (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ m)) *
            torusGlobalMaximalENN u x :=
        add_le_add hB0 (tsum_le_tsum hAm)
    _ = (ENNReal.ofReal (M * Cn) + ENNReal.ofReal (M * Cn * (2 : ℝ) ^ (n + 1))) *
          torusGlobalMaximalENN u x := by rw [ENNReal.tsum_mul_right, hsum_A, ← add_mul]
    _ = ENNReal.ofReal (M * Cn * (1 + (2 : ℝ) ^ (n + 1))) * torusGlobalMaximalENN u x := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring

/-- Uniform pointwise maximal bound constant for dyadic blocks `Δ_k` on `L^1(𝕋ⁿ)`. -/
private theorem exists_lpBlock_globalMaximal_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℤ)
      {g : UnitAddTorus (Fin n) → ℂ} (_ : Measurable g)
      (hg_mem : MemLp g p (torusMeasure n)),
      ∀ᵐ x ∂(torusMeasure n),
        ‖lpBlockFun k (lpToDist n p (hg_mem.toLp g)) x‖ₑ ≤
          ENNReal.ofReal C * torusGlobalMaximalENN g x := by
  have hdec_sch : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ w, ‖ψ w‖ ≤ M * (1 + ‖w‖) ^ (-((n + 1 : ℕ) : ℝ)) := fun ψ => by
    set C0 : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
    set C1 : ℝ := SchwartzMap.seminorm ℝ (n + 1) 0 ψ
    refine ⟨(2 : ℝ) ^ (n + 1) * (C0 + C1), by positivity, fun w => ?_⟩
    have h0 : ‖ψ w‖ ≤ C0 := by
      have := SchwartzMap.le_seminorm ℝ 0 0 ψ w
      simpa [C0] using this
    have h1 : ‖w‖ ^ (n + 1) * ‖ψ w‖ ≤ C1 := by
      have := SchwartzMap.le_seminorm ℝ (n + 1) 0 ψ w
      simpa [C1] using this
    have hbase : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
    have hpow : (1 + ‖w‖) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖w‖ ^ (n + 1)) := by
      have hm : 1 + ‖w‖ ≤ 2 * max 1 ‖w‖ := by linarith [le_max_left 1 ‖w‖, le_max_right 1 ‖w‖]
      calc (1 + ‖w‖) ^ (n + 1) ≤ (2 * max 1 ‖w‖) ^ (n + 1) := pow_le_pow_left₀ hbase.le hm _
        _ = (2 : ℝ) ^ (n + 1) * (max 1 ‖w‖) ^ (n + 1) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖w‖ ^ (n + 1)) := by
            gcongr
            rcases max_choice (1 : ℝ) ‖w‖ with h | h
            · rw [h, one_pow]; linarith [pow_nonneg (norm_nonneg w) (n + 1)]
            · rw [h]; linarith
    rw [Real.rpow_neg hbase.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hbase _)]
    calc ‖ψ w‖ * (1 + ‖w‖) ^ (n + 1)
        ≤ ‖ψ w‖ * ((2 : ℝ) ^ (n + 1) * (1 + ‖w‖ ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ (n + 1) * (‖ψ w‖ + ‖w‖ ^ (n + 1) * ‖ψ w‖) := by ring
      _ ≤ (2 : ℝ) ^ (n + 1) * (C0 + C1) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
  obtain ⟨M_chi, hMchi0, hMchi⟩ := hdec_sch (𝓕⁻ (chiSchwartz n))
  obtain ⟨M_phi, hMphi0, hMphi⟩ := hdec_sch (𝓕⁻ (phiSchwartz n))
  set M : ℝ := max (max M_chi M_phi) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C : ℝ := M * max (euclideanUnitBallVol n) ((12 : ℝ) ^ n) * (1 + (2 : ℝ) ^ (n + 1))
  have hCn_pos : 0 < max (euclideanUnitBallVol n) ((12 : ℝ) ^ n) :=
    lt_of_lt_of_le (euclideanUnitBallVol_pos n) (le_max_left _ _)
  refine ⟨C, by positivity, fun {p} _ k {g} hg_meas hg_mem => ?_⟩
  have hp : 1 ≤ p := Fact.out
  have hg1 : Integrable g (torusMeasure n) := hg_mem.integrable hp
  by_cases hk_lt : k < -1
  · refine Eventually.of_forall fun x => ?_
    rw [lpBlockFun_eq_zero_of_lt hk_lt]; simp
  · by_cases hk_m1 : k = -1
    · subst hk_m1
      let K := periodize n (TriebelLizorkin.dilateSchwartz 1 zero_lt_one (𝓕⁻ (chiSchwartz n)))
      have hae := ae_eq_torusConv_of_fourierCoeff
        (lpBlockSmooth (-1) (lpToDist n p (hg_mem.toLp g))) K hg1 fun m => by
          rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpToDist, fourierCoeff_periodize,
            fourier_dilateSchwartz]
          have hfc_eq : torusFourierCoeff n (hg_mem.toLp g : Torus n → ℂ) m =
              torusFourierCoeff n g m :=
            integral_congr_ae (hg_mem.coeFn_toLp.mono fun t ht => by dsimp only; rw [ht])
          rw [hfc_eq]
          change ((dyadicBump (-1) (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n g m =
            (𝓕 (𝓕⁻ (chiSchwartz n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
              ((1 : ℝ)⁻¹ • freqToEuc m) * torusFourierCoeff n g m
          rw [FourierInvPair.fourier_fourierInv_eq]
          simp only [dyadicBump, inv_one, one_smul, show ¬ ((-1 : ℤ) < -1) by omega, ↓reduceIte]
          rfl
      filter_upwards [hae] with x hx
      change ‖(lpBlockSmooth (-1) (lpToDist n p (hg_mem.toLp g))).onTorus x‖ₑ ≤ _
      rw [hx]
      exact enorm_torusConv_periodize_dilated_le_globalMaximal zero_lt_one hM_pos.le
        (𝓕⁻ (chiSchwartz n)) (fun w => (hMchi w).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))) hg_meas x
    · have hlam : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
      let K := periodize n (TriebelLizorkin.dilateSchwartz ((2 : ℝ) ^ k) hlam (𝓕⁻ (phiSchwartz n)))
      have hae := ae_eq_torusConv_of_fourierCoeff
        (lpBlockSmooth k (lpToDist n p (hg_mem.toLp g))) K hg1 fun m => by
          rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpToDist, fourierCoeff_periodize,
            fourier_dilateSchwartz]
          have hfc_eq : torusFourierCoeff n (hg_mem.toLp g : Torus n → ℂ) m =
              torusFourierCoeff n g m :=
            integral_congr_ae (hg_mem.coeFn_toLp.mono fun t ht => by dsimp only; rw [ht])
          rw [hfc_eq]
          change ((dyadicBump k (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n g m =
            (𝓕 (𝓕⁻ (phiSchwartz n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
              (((2 : ℝ) ^ k)⁻¹ • freqToEuc m) * torusFourierCoeff n g m
          rw [FourierInvPair.fourier_fourierInv_eq]
          simp only [dyadicBump, hk_lt, hk_m1, ↓reduceIte, zpow_neg]
          rfl
      filter_upwards [hae] with x hx
      change ‖(lpBlockSmooth k (lpToDist n p (hg_mem.toLp g))).onTorus x‖ₑ ≤ _
      rw [hx]
      exact enorm_torusConv_periodize_dilated_le_globalMaximal hlam hM_pos.le
        (𝓕⁻ (phiSchwartz n)) (fun w => (hMphi w).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))) hg_meas x

/-- **Vector-valued Littlewood–Paley block boundedness** on `L^p(𝕋ⁿ; ℓ^q)` (`1 < p < ∞`,
`1 < q ≤ ∞`): for any index map `idx : ℕ → ℤ` and any sequence `g : ℕ → 𝕋ⁿ → ℂ` of measurable
`L^p` functions, `‖(Δ_{idx k} g_k)_k‖_{L^p(ℓ^q)} ≤ C_{n,p,q} ‖(g_k)_k‖_{L^p(ℓ^q)}`. -/
theorem tl_lpBlock_seq_le {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (idx : ℕ → ℤ) (g : ℕ → UnitAddTorus (Fin n) → ℂ)
      (_ : ∀ k, Measurable (g k))
      (hg_mem : ∀ k, MemLp (g k) p (torusMeasure n)),
      (∫⁻ x, lqSeqNormENN q (fun k =>
          ‖lpBlockFun (idx k) (lpToDist n p ((hg_mem k).toLp (g k))) x‖ₑ) ^ p.toReal
        ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
        ENNReal.ofReal C *
          (∫⁻ x, lqSeqNormENN q (fun k => ‖g k x‖ₑ) ^ p.toReal ∂(torusMeasure n)) ^
            (1 / p.toReal) := by
  have hp_r : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).mpr hp
    simpa using this
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_r
  obtain ⟨C_M, hCM_pos, hCM⟩ := exists_lpBlock_globalMaximal_bound n
  refine ⟨C_M * feffermanSteinGlobalConst n p.toReal q,
    mul_pos hCM_pos (feffermanSteinGlobalConst_pos n hp_r hq),
    fun idx g hg_meas hg_mem => ?_⟩
  have hae : ∀ᵐ x ∂(torusMeasure n), ∀ k : ℕ,
      ‖lpBlockFun (idx k) (lpToDist n p ((hg_mem k).toLp (g k))) x‖ₑ ≤
        ENNReal.ofReal C_M * torusGlobalMaximalENN (g k) x :=
    ae_all_iff.mpr fun k => hCM (idx k) (hg_meas k) (hg_mem k)
  have h1 : (∫⁻ x, lqSeqNormENN q (fun k =>
        ‖lpBlockFun (idx k) (lpToDist n p ((hg_mem k).toLp (g k))) x‖ₑ) ^ p.toReal
      ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
      ENNReal.ofReal C_M *
        (∫⁻ x, lqSeqNormENN q (fun k => torusGlobalMaximalENN (g k) x) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) := by
    have hint : ∫⁻ x, lqSeqNormENN q (fun k =>
          ‖lpBlockFun (idx k) (lpToDist n p ((hg_mem k).toLp (g k))) x‖ₑ) ^ p.toReal
        ∂(torusMeasure n) ≤
        ENNReal.ofReal C_M ^ p.toReal *
          ∫⁻ x, lqSeqNormENN q (fun k => torusGlobalMaximalENN (g k) x) ^ p.toReal
            ∂(torusMeasure n) := by
      rw [← lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
      refine lintegral_mono_ae (hae.mono fun x hx => ?_)
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← lqSeqNormENN_smul hq.le]
      exact ENNReal.rpow_le_rpow (lqSeqNormENN_mono' hq.le hx) hp_pos.le
    calc _ ≤ (ENNReal.ofReal C_M ^ p.toReal *
            ∫⁻ x, lqSeqNormENN q (fun k => torusGlobalMaximalENN (g k) x) ^ p.toReal
              ∂(torusMeasure n)) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hint (by positivity)
      _ = ENNReal.ofReal C_M *
            (∫⁻ x, lqSeqNormENN q (fun k => torusGlobalMaximalENN (g k) x) ^ p.toReal
              ∂(torusMeasure n)) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hFS := fefferman_stein_global_maximal hp_r hq (fun k => (hg_meas k).aestronglyMeasurable)
  calc _ ≤ ENNReal.ofReal C_M *
        (ENNReal.ofReal (feffermanSteinGlobalConst n p.toReal q) *
          (∫⁻ x, lqSeqNormENN q (fun k => ‖g k x‖ₑ) ^ p.toReal ∂(torusMeasure n)) ^
            (1 / p.toReal)) := h1.trans (mul_le_mul_right hFS _)
    _ = ENNReal.ofReal (C_M * feffermanSteinGlobalConst n p.toReal q) *
          (∫⁻ x, lqSeqNormENN q (fun k => ‖g k x‖ₑ) ^ p.toReal ∂(torusMeasure n)) ^
            (1 / p.toReal) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hCM_pos.le]

end BotgeAnalysis3Lean.TriebelLizorkin
