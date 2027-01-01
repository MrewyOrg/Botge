/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.TriebelLizorkin.ScaleIdentifications
public import BotgeAnalysis3Lean.Paradifferential.BonyParaproduct
public import BotgeAnalysis3Lean.Paradifferential.MoserCalculus
public import BotgeAnalysis3Lean.Paradifferential.ParaQuantization
public import BotgeAnalysis3Lean.Paradifferential.EllipticParametrix

/-!
# Triebel–Lizorkin Paradifferential Calculus (Theorem 4.5)

Bridges Part III (`BotgeAnalysis3Lean.TriebelLizorkin`) and Part IV
(`BotgeAnalysis3Lean.Paradifferential`) on `𝕋ⁿ = UnitAddTorus (Fin n)` for all `s ∈ ℝ`,
`1 < p < ∞`, and `1 < q ≤ ∞` (including classical spaces `F^0_{p,2} = L^p`, `F^s_{p,2} = H^{s,p}`,
and `F^k_{p,2} = W^{k,p}`):

1. **Banded and ball-supported series bounds on `F^s_{p,q}(𝕋ⁿ)`** (`triebelLizorkinNorm_banded_le`,
   `triebelLizorkinNorm_ball_le`), built directly on `tl_lpBlock_seq_le` (Fefferman–Stein).
2. **Bony paraproduct, remainder, product, and Banach-algebra bounds on `F^s_{p,q}(𝕋ⁿ)`**:
   * `T : L^∞ × F^s_{p,q} → F^s_{p,q}`
   * `T : C_*^{t} × F^s_{p,q} → F^{s+t}_{p,q}` (`t < 0`)
   * `R : C_*^{t} × F^s_{p,q} → F^{s+t}_{p,q}` (`s + t > 0`)
   * Moser tame product
     `‖fg‖_{F^s_{p,q}} ≤ C(‖f‖_{L^∞} ‖g‖_{F^s_{p,q}} + ‖f‖_{F^s_{p,q}} ‖g‖_{L^∞})`
     (`s > 0`) and Banach-algebra closure for `s > n / p`.
3. **`Γ^m_r(𝕋ⁿ)` quantization mapping on `F^s_{p,q}(𝕋ⁿ)`**:
   `paraOpTLCLM : TriebelLizorkinSpace n s p q →L[ℂ] TriebelLizorkinSpace n (s - m) p q`
   using `elemCoeff` at order `2n + 2` + `peetre_maximal_le` (`ρ = 1, a = n + 1`) +
   `tl_lpBlock_seq_le`!
4. **Elliptic a priori estimate on `F^s_{p,q}(𝕋ⁿ)`** (and `H^{s,p}, W^{k,p}`):
   for uniformly elliptic `a ∈ Γ^m_r(𝕋ⁿ)` (`r > 0`) and every `0 < δ < r` (and `δ = r` when
   `p = q`), `‖u‖_{F^{s+m}_{p,q}} ≤ C (‖T_a u‖_{F^s_{p,q}} + ‖u‖_{F^{s+m-δ}_{p,q}})`.
5. **Theorem 4.5 capstone**: `thm_tl_paradifferential` (`thm:book-tl-paradifferential`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### Part 1: Helpers for `L^p(𝕋ⁿ; ℓ^q)` norms and banded/ball series -/

section Helpers

private theorem toReal_one_lt {r : ℝ≥0∞} (hr : 1 < r) (hrt : r < ⊤) : 1 < r.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt.ne).mpr hr

private theorem eLpNorm_lqSeqNormENN_add_le {n : ℕ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p < ⊤) (hq : 1 ≤ q)
    (u v : ℕ → Torus n → ℝ≥0∞)
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) :
    (∫⁻ x, lqSeqNormENN q (fun k => u k x + v k x) ^ p.toReal ∂(torusMeasure n)) ^
        (1 / p.toReal) ≤
      (∫⁻ x, lqSeqNormENN q (fun k => u k x) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) +
      (∫⁻ x, lqSeqNormENN q (fun k => v k x) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) := by
  have hp_r : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt.ne hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_r
  have hm_l : ∀ w : ℕ → Torus n → ℝ≥0∞, (∀ k, Measurable (w k)) →
      Measurable (fun x => lqSeqNormENN q (fun k => w k x)) := fun w hw => by
    unfold lqSeqNormENN
    by_cases hqt : q = ⊤
    · simp only [hqt, ↓reduceIte]; exact Measurable.iSup hw
    · simp only [hqt, ↓reduceIte]
      exact (Measurable.tsum fun k => (hw k).pow_const q.toReal).pow_const _
  have h1 : (∫⁻ x, lqSeqNormENN q (fun k => u k x + v k x) ^ p.toReal ∂(torusMeasure n)) ^
        (1 / p.toReal) ≤
      (∫⁻ x, (lqSeqNormENN q (fun k => u k x) + lqSeqNormENN q (fun k => v k x)) ^ p.toReal
        ∂(torusMeasure n)) ^ (1 / p.toReal) :=
    ENNReal.rpow_le_rpow
      (lintegral_mono fun x => ENNReal.rpow_le_rpow (lqSeqNormENN_add_le' hq _ _) hp_pos.le)
      (one_div_nonneg.mpr hp_pos.le)
  exact h1.trans (ENNReal.lintegral_Lp_add_le (hm_l u hu).aemeasurable
    (hm_l v hv).aemeasurable hp_r)

private theorem eLpNorm_lqSeqNormENN_const_mul {n : ℕ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p < ⊤) (hq : 1 ≤ q) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (u : ℕ → Torus n → ℝ≥0∞) :
    (∫⁻ x, lqSeqNormENN q (fun k => c * u k x) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) =
      c * (∫⁻ x, lqSeqNormENN q (fun k => u k x) ^ p.toReal ∂(torusMeasure n)) ^
        (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt.ne
  simp_rw [lqSeqNormENN_smul hq, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private theorem eLpNorm_lqSeqNormENN_mono {n : ℕ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p < ⊤) (hq : 1 ≤ q)
    {u v : ℕ → Torus n → ℝ≥0∞} (h : ∀ k x, u k x ≤ v k x) :
    (∫⁻ x, lqSeqNormENN q (fun k => u k x) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
      (∫⁻ x, lqSeqNormENN q (fun k => v k x) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt.ne
  exact ENNReal.rpow_le_rpow
    (lintegral_mono fun x => ENNReal.rpow_le_rpow (lqSeqNormENN_mono' hq fun k => h k x) hp_pos.le)
    (one_div_nonneg.mpr hp_pos.le)

private theorem eLpNorm_lqSeqNormENN_finset_sum_le {n : ℕ} {ι : Type*} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p < ⊤) (hq : 1 ≤ q) (S : Finset ι)
    (u : ι → ℕ → Torus n → ℝ≥0∞) (hu : ∀ i ∈ S, ∀ k, Measurable (u i k)) :
    (∫⁻ x, lqSeqNormENN q (fun k => ∑ i ∈ S, u i k x) ^ p.toReal ∂(torusMeasure n)) ^
        (1 / p.toReal) ≤
      ∑ i ∈ S, (∫⁻ x, lqSeqNormENN q (fun k => u i k x) ^ p.toReal ∂(torusMeasure n)) ^
        (1 / p.toReal) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt.ne
    simp [lqSeqNormENN_zero hq, ENNReal.zero_rpow_of_pos hp_pos, hp_pos]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_m : ∀ k, Measurable (fun x => ∑ i ∈ s, u i k x) := fun k =>
      Finset.measurable_sum s fun i hi => hu i (Finset.mem_insert_of_mem hi) k
    exact (eLpNorm_lqSeqNormENN_add_le hp hpt hq (u a) (fun k x => ∑ i ∈ s, u i k x)
      (hu a (Finset.mem_insert_self a s)) hsum_m).trans
      (add_le_add le_rfl (ih fun i hi => hu i (Finset.mem_insert_of_mem hi)))

private theorem eLpNorm_lqSeqNormENN_tsum_le {n : ℕ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p < ⊤) (hq : 1 ≤ q)
    (u : ℕ → ℕ → Torus n → ℝ≥0∞) (hu : ∀ d k, Measurable (u d k)) :
    (∫⁻ x, lqSeqNormENN q (fun k => ∑' d : ℕ, u d k x) ^ p.toReal ∂(torusMeasure n)) ^
        (1 / p.toReal) ≤
      ∑' d : ℕ, (∫⁻ x, lqSeqNormENN q (fun k => u d k x) ^ p.toReal ∂(torusMeasure n)) ^
        (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt.ne
  have hm_sum : ∀ (N : ℕ) (k : ℕ), Measurable (fun x => ∑ d ∈ Finset.range N, u d k x) :=
    fun N k => Finset.measurable_sum _ fun d _ => hu d k
  have hrpow_iSup : ∀ {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ≥0∞), Monotone f →
      (⨆ N : ℕ, f N) ^ r = ⨆ N : ℕ, f N ^ r := fun {r} hr f hmono => by
    refine le_antisymm ?_ (iSup_le fun N => ENNReal.rpow_le_rpow (le_iSup f N) hr.le)
    have ht : Tendsto f atTop (𝓝 (⨆ N : ℕ, f N)) := tendsto_atTop_iSup hmono
    have ht' : Tendsto (fun N => f N ^ r) atTop (𝓝 ((⨆ N : ℕ, f N) ^ r)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp ht
    exact le_of_tendsto ht' (Eventually.of_forall fun N => le_iSup (fun m => f m ^ r) N)
  have htsum_iSup : ∀ (f : ℕ → ℕ → ℝ≥0∞), (∀ k, Monotone (fun N => f N k)) →
      (∑' k : ℕ, ⨆ N : ℕ, f N k) = ⨆ N : ℕ, ∑' k : ℕ, f N k := fun f hmono => by
    have := lintegral_iSup (μ := (Measure.count : Measure ℕ)) (f := f)
      (fun _ => Measurable.of_discrete) (fun N₁ N₂ hN k => hmono k hN)
    simpa only [lintegral_count] using this
  have hmono_lq : ∀ x, lqSeqNormENN q (fun k => ∑' d : ℕ, u d k x) =
      ⨆ N : ℕ, lqSeqNormENN q (fun k => ∑ d ∈ Finset.range N, u d k x) := fun x => by
    refine le_antisymm ?_ (iSup_le fun N => lqSeqNormENN_mono' hq fun k =>
      sum_le_tsum (Finset.range N))
    unfold lqSeqNormENN
    by_cases hqt : q = ⊤
    · simp only [hqt, ↓reduceIte]
      refine iSup_le fun k => ?_
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le fun N => le_iSup_of_le N (le_iSup (fun j => ∑ d ∈ Finset.range N, u d j x) k)
    · simp only [hqt, ↓reduceIte]
      have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
      have hpt_sup : ∀ k, (∑' d : ℕ, u d k x) ^ q.toReal =
          ⨆ N : ℕ, (∑ d ∈ Finset.range N, u d k x) ^ q.toReal := fun k => by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact hrpow_iSup hqr _ fun N₁ N₂ hN =>
          Finset.sum_le_sum_of_subset (Finset.range_mono hN)
      have htsum_eq : ∑' k, (∑' d : ℕ, u d k x) ^ q.toReal =
          ⨆ N : ℕ, ∑' k, (∑ d ∈ Finset.range N, u d k x) ^ q.toReal := by
        simp_rw [hpt_sup]
        exact htsum_iSup _ fun k N₁ N₂ hN =>
          ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) hqr.le
      rw [htsum_eq, hrpow_iSup (one_div_pos.mpr hqr) _ fun N₁ N₂ hN =>
        tsum_le_tsum fun k =>
          ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) hqr.le]
  have h1 : ∫⁻ x, lqSeqNormENN q (fun k => ∑' d : ℕ, u d k x) ^ p.toReal ∂(torusMeasure n) =
      ⨆ N : ℕ, ∫⁻ x, lqSeqNormENN q (fun k => ∑ d ∈ Finset.range N, u d k x) ^ p.toReal
        ∂(torusMeasure n) := by
    simp_rw [hmono_lq]
    have hpow : ∀ x, (⨆ N : ℕ, lqSeqNormENN q (fun k => ∑ d ∈ Finset.range N, u d k x)) ^ p.toReal =
        ⨆ N : ℕ, lqSeqNormENN q (fun k => ∑ d ∈ Finset.range N, u d k x) ^ p.toReal := fun x =>
      hrpow_iSup hp_pos _ fun N₁ N₂ hN =>
        lqSeqNormENN_mono' hq fun k => Finset.sum_le_sum_of_subset (Finset.range_mono hN)
    simp_rw [hpow]
    refine lintegral_iSup (fun N => ?_) (fun N₁ N₂ hN x => ENNReal.rpow_le_rpow
      (lqSeqNormENN_mono' hq fun k => Finset.sum_le_sum_of_subset (Finset.range_mono hN))
      hp_pos.le)
    unfold lqSeqNormENN
    by_cases hqt : q = ⊤
    · simp only [hqt, ↓reduceIte]; exact (Measurable.iSup (hm_sum N)).pow_const p.toReal
    · simp only [hqt, ↓reduceIte]
      exact ((Measurable.tsum fun k => (hm_sum N k).pow_const q.toReal).pow_const _).pow_const _
  rw [h1, hrpow_iSup (one_div_pos.mpr hp_pos) _ fun N₁ N₂ hN =>
    lintegral_mono fun x => ENNReal.rpow_le_rpow
      (lqSeqNormENN_mono' hq fun k => Finset.sum_le_sum_of_subset (Finset.range_mono hN))
      hp_pos.le]
  exact iSup_le fun N =>
    (eLpNorm_lqSeqNormENN_finset_sum_le hp hpt hq (Finset.range N) u fun d _ k => hu d k).trans
      (sum_le_tsum (Finset.range N))

private theorem lqSeqNormENN_shift_le {q : ℝ≥0∞} (hq : 1 ≤ q) (d : ℤ) (v : ℤ → ℝ≥0∞)
    (hv : ∀ j : ℤ, j < -1 → v j = 0) :
    lqSeqNormENN q (fun k : ℕ => v (dyadicIdx k + d)) ≤
      lqSeqNormENN q (fun k : ℕ => v (dyadicIdx k)) := by
  unfold lqSeqNormENN
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte]
    refine iSup_le fun k => ?_
    by_cases hge : -1 ≤ dyadicIdx k + d
    · let k' : ℕ := (dyadicIdx k + d + 1).toNat
      have hk' : dyadicIdx k' = dyadicIdx k + d := by
        change (k' : ℤ) - 1 = dyadicIdx k + d; dsimp [k']; omega
      exact hk' ▸ le_iSup (fun m : ℕ => v (dyadicIdx m)) k'
    · rw [hv _ (not_le.mp hge)]; exact zero_le
  · simp only [hqt, ↓reduceIte]
    have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hqr.le)
    let f : ℕ → ℕ := fun k => (dyadicIdx k + d + 1).toNat
    have hinj : ∀ a b : ℕ, -1 ≤ dyadicIdx a + d → -1 ≤ dyadicIdx b + d → f a = f b → a = b :=
      fun a b ha hb h => by
        dsimp only [f] at h
        have h1 : (dyadicIdx a + d + 1) = (dyadicIdx b + d + 1) := by omega
        change (a : ℤ) - 1 + d + 1 = (b : ℤ) - 1 + d + 1 at h1; omega
    have hterm_eq : ∀ k : ℕ, v (dyadicIdx k + d) ^ q.toReal =
        if -1 ≤ dyadicIdx k + d then v (dyadicIdx (f k)) ^ q.toReal else 0 := fun k => by
      split_ifs with hge
      · have hfk : dyadicIdx (f k) = dyadicIdx k + d := by
          change (f k : ℤ) - 1 = dyadicIdx k + d; dsimp [f]; omega
        rw [hfk]
      · rw [hv _ (not_le.mp hge), ENNReal.zero_rpow_of_pos hqr]
    simp_rw [hterm_eq]
    have hle_sum : ∀ S : Finset ℕ,
        ∑ k ∈ S, (if -1 ≤ dyadicIdx k + d then v (dyadicIdx (f k)) ^ q.toReal else 0) ≤
          ∑' m : ℕ, v (dyadicIdx m) ^ q.toReal := fun S => by
      let S' := S.filter fun k => -1 ≤ dyadicIdx k + d
      calc ∑ k ∈ S, (if -1 ≤ dyadicIdx k + d then v (dyadicIdx (f k)) ^ q.toReal else 0)
          = ∑ k ∈ S', v (dyadicIdx (f k)) ^ q.toReal := by
            rw [Finset.sum_filter]
        _ = ∑ m ∈ S'.image f, v (dyadicIdx m) ^ q.toReal := by
            rw [Finset.sum_image fun a ha b hb h =>
              hinj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h]
        _ ≤ ∑' m : ℕ, v (dyadicIdx m) ^ q.toReal := sum_le_tsum (S'.image f)
    rw [tsum_eq_iSup_sum]
    exact iSup_le hle_sum

private theorem smoothToLp_lpToDist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : SmoothPeriodic n) :
    lpToDist n p (φ.onTorus.toLp (p := p) (μ := torusMeasure n) (𝕜 := ℂ)) =
      smoothToDist n φ := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n _ m = PeriodicDist.fourierCoeff n _ m
  rw [fourierCoeff_lpToDist, fourierCoeff_smoothToDist]
  exact integral_congr_ae
    ((ContinuousMap.coeFn_toLp (p := p) (μ := torusMeasure n) (𝕜 := ℂ) φ.onTorus).mono
      fun _ ht => by dsimp only; rw [ht])

private theorem dyadicWeight_shift_le (s : ℝ) {ℓ j : ℤ} (hℓ : -1 ≤ ℓ) (hj : -1 ≤ j)
    {N : ℕ} (hdist : |ℓ - j| ≤ N) :
    dyadicWeight s ℓ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * |s|)) * dyadicWeight s j := by
  rw [dyadicWeight_of_ge hℓ, dyadicWeight_of_ge hj,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have habs : |(ℓ : ℝ) - (j : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hdist
  have h1 : (ℓ : ℝ) * s - (j : ℝ) * s = ((ℓ : ℝ) - (j : ℝ)) * s := by ring
  have h2 : ((ℓ : ℝ) - (j : ℝ)) * s ≤ (N : ℝ) * |s| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg s))
  linarith

/-- **Banded series bound on `F^s_{p,q}(𝕋ⁿ)`** (`1 < p < ∞`, `1 < q ≤ ∞`):
if `g k ∈ C^∞(𝕋ⁿ)` (`k ≥ -1`) satisfies the pointwise banded block decomposition
`lpBlockFun ℓ u x = ∑_{d ∈ [-N, N]} [ℓ + d ≥ -1] lpBlockFun ℓ (g (ℓ + d)) x`, then
`‖u‖_{F^s_{p,q}} ≤ C_{n,p,q,N,s} ‖(2^{ks} ‖g_k‖)_{k ≥ -1}‖_{L^p(ℓ^q)}`. -/
theorem triebelLizorkinNorm_banded_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PeriodicDist n) (g : ℤ → SmoothPeriodic n),
      (∀ ℓ : ℤ, -1 ≤ ℓ → ∀ x : Torus n,
        lpBlockFun ℓ u x =
          ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            if -1 ≤ ℓ + d then lpBlockFun ℓ (smoothToDist n (g (ℓ + d))) x else 0) →
      triebelLizorkinNorm s p q u ≤
        ENNReal.ofReal C *
          (∫⁻ x, lqSeqNormENN q (fun k : ℕ =>
            dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal) := by
  have hp1 : 1 ≤ p := hp.le
  have hq1 : 1 ≤ q := hq.le
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpt.ne
  obtain ⟨Cblk, hCblk_pos, hCblk⟩ := tl_lpBlock_seq_le (n := n) (p := p) (q := q) hp hpt hq
  set W : ℝ := (2 : ℝ) ^ ((N : ℝ) * |s|)
  have hW_pos : 0 < W := Real.rpow_pos_of_pos two_pos _
  set C : ℝ := ((2 * N + 1 : ℕ) : ℝ) * Cblk * W
  refine ⟨C, by positivity, fun u g hsum => ?_⟩
  rw [triebelLizorkinNorm_of_ne_zero_ne_top s (zero_lt_one.trans hp).ne' hpt.ne]
  let gShift : ℤ → ℕ → Torus n → ℂ := fun d k =>
    if -1 ≤ dyadicIdx k + d then
      (((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ) • (g (dyadicIdx k + d)).onTorus
    else 0
  have hgm : ∀ d k, Measurable (gShift d k) := fun d k => by
    dsimp [gShift]; split_ifs
    · exact (continuous_const.mul (g _).onTorus.continuous).measurable
    · exact measurable_const
  have hgmem : ∀ d k, MemLp (gShift d k) p (torusMeasure n) := fun d k => by
    dsimp [gShift]; split_ifs
    · exact (continuous_const.mul (g _).onTorus.continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact MemLp.zero
  have hblk_eq_all : ∀ (k : ℕ) (x : Torus n),
      (((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ) * lpBlockFun (dyadicIdx k) u x =
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          lpBlockFun (dyadicIdx k) (lpToDist n p ((hgmem d k).toLp (gShift d k))) x := by
    intro k x
    rw [hsum (dyadicIdx k) (dyadicIdx_ge k) x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hge
    · have hdist_eq : lpToDist n p ((hgmem d k).toLp (gShift d k)) =
          (((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ) •
            smoothToDist n (g (dyadicIdx k + d)) := by
        apply (PeriodicDist.distFourierEquiv n).injective; ext m
        change PeriodicDist.fourierCoeff n _ m = PeriodicDist.fourierCoeff n _ m
        rw [fourierCoeff_lpToDist, map_smul, TempSeq.smul_apply, fourierCoeff_smoothToDist]
        simp only [torusFourierCoeff, SmoothPeriodic.fourierCoeff]
        rw [← integral_const_mul]
        refine integral_congr_ae ((MemLp.coeFn_toLp (hgmem d k)).mono fun t ht => ?_)
        dsimp only; rw [ht]; simp only [gShift, hge, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdist_eq]; unfold lpBlockFun
      rw [map_smul, SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul]
    · have h0 : lpToDist n p ((hgmem d k).toLp (gShift d k)) = 0 := by
        apply (PeriodicDist.distFourierEquiv n).injective; ext m
        change PeriodicDist.fourierCoeff n _ m = 0
        rw [fourierCoeff_lpToDist]
        change ∫ t, UnitAddTorus.mFourier (-m) t •
          (((hgmem d k).toLp (gShift d k) : Lp ℂ p (torusMeasure n)) : Torus n → ℂ) t
          ∂(torusMeasure n) = 0
        refine (integral_congr_ae ((MemLp.coeFn_toLp (hgmem d k)).mono fun t ht => ?_)).trans
          (integral_zero (Torus n) ℂ)
        exact (congrArg (UnitAddTorus.mFourier (-m) t • ·) ht).trans
          (by simp only [gShift, hge, ↓reduceIte, Pi.zero_apply, smul_zero])
      rw [h0, mul_zero]; unfold lpBlockFun; rw [map_zero, smoothPeriodic_onTorus_zero]; rfl
  have hpt_le : ∀ (k : ℕ) (x : Torus n),
      dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ ≤
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖lpBlockFun (dyadicIdx k) (lpToDist n p ((hgmem d k).toLp (gShift d k))) x‖ₑ := by
    intro k x
    rw [dyadicWeight_of_ge (dyadicIdx_ge k),
      ← Real.norm_of_nonneg (Real.rpow_nonneg two_pos.le ((dyadicIdx k : ℝ) * s)),
      ← Complex.norm_real, ofReal_norm, ← eNorm_mul, hblk_eq_all k x]
    exact eNorm_sum_le _ _
  have hm_term : ∀ (d : ℤ) (k : ℕ), Measurable (fun x : Torus n =>
      ‖lpBlockFun (dyadicIdx k) (lpToDist n p ((hgmem d k).toLp (gShift d k))) x‖ₑ) := fun d k =>
    (lpBlockFun_continuous _ _).measurable.eNorm
  have hstep1 : (∫⁻ x, tlSeqNormENN s q u x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
      ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (∫⁻ x, lqSeqNormENN q (fun k =>
          ‖lpBlockFun (dyadicIdx k) (lpToDist n p ((hgmem d k).toLp (gShift d k))) x‖ₑ) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) :=
    (eLpNorm_lqSeqNormENN_mono hp1 hpt hq1 hpt_le).trans
      (eLpNorm_lqSeqNormENN_finset_sum_le hp1 hpt hq1 _ _ fun d _ k => hm_term d k)
  have hstep2 : ∀ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (∫⁻ x, lqSeqNormENN q (fun k =>
          ‖lpBlockFun (dyadicIdx k) (lpToDist n p ((hgmem d k).toLp (gShift d k))) x‖ₑ) ^ p.toReal
        ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
      ENNReal.ofReal (Cblk * W) *
        (∫⁻ x, lqSeqNormENN q (fun k =>
          dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) := by
    intro d hd
    have hdm := Finset.mem_Icc.mp hd
    refine (hCblk dyadicIdx (gShift d) (hgm d) (hgmem d)).trans ?_
    have hpt_d : ∀ (k : ℕ) (x : Torus n),
        ‖gShift d k x‖ₑ ≤ ENNReal.ofReal W *
          (if -1 ≤ dyadicIdx k + d then
            dyadicWeight s (dyadicIdx k + d) * ‖(g (dyadicIdx k + d)).onTorus x‖ₑ
          else 0) := fun k x => by
      dsimp only [gShift]
      split_ifs with hge
      · change ‖(((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ) *
            (g (dyadicIdx k + d)).onTorus x‖ₑ ≤ _
        rw [← ofReal_norm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg two_pos.le _),
          ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
          ← dyadicWeight_of_ge (dyadicIdx_ge k), ← mul_assoc, ofReal_norm]
        exact mul_le_mul' (dyadicWeight_shift_le s (dyadicIdx_ge k) hge
          (by rw [show dyadicIdx k - (dyadicIdx k + d) = -d by omega, abs_neg]
              exact abs_le.mpr ⟨by omega, by omega⟩)) le_rfl
      · simp
    calc ENNReal.ofReal Cblk *
            (∫⁻ x, lqSeqNormENN q (fun k => ‖gShift d k x‖ₑ) ^ p.toReal ∂(torusMeasure n)) ^
              (1 / p.toReal)
        ≤ ENNReal.ofReal Cblk * (ENNReal.ofReal W *
            (∫⁻ x, lqSeqNormENN q (fun k =>
              if -1 ≤ dyadicIdx k + d then
                dyadicWeight s (dyadicIdx k + d) * ‖(g (dyadicIdx k + d)).onTorus x‖ₑ
              else 0) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)) := by
          gcongr
          rw [← eLpNorm_lqSeqNormENN_const_mul hp1 hpt hq1 _ ENNReal.ofReal_ne_top]
          exact eLpNorm_lqSeqNormENN_mono hp1 hpt hq1 hpt_d
      _ ≤ ENNReal.ofReal (Cblk * W) *
            (∫⁻ x, lqSeqNormENN q (fun k =>
              dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
              ∂(torusMeasure n)) ^ (1 / p.toReal) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCblk_pos.le]
          refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
            ENNReal.rpow_le_rpow ?_ hp_pos.le) (one_div_nonneg.mpr hp_pos.le))
          let v : ℤ → ℝ≥0∞ := fun j =>
            if -1 ≤ j then dyadicWeight s j * ‖(g j).onTorus x‖ₑ else 0
          have hv_zero : ∀ j : ℤ, j < -1 → v j = 0 := fun j hj => by simp [v, not_le.mpr hj]
          have heq1 : (fun k : ℕ =>
              if -1 ≤ dyadicIdx k + d then
                dyadicWeight s (dyadicIdx k + d) * ‖(g (dyadicIdx k + d)).onTorus x‖ₑ else 0) =
              fun k => v (dyadicIdx k + d) := rfl
          have heq2 : (fun k : ℕ =>
              dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) =
              fun k => v (dyadicIdx k) := funext fun k => by simp [v, dyadicIdx_ge k]
          rw [heq1, heq2]
          exact lqSeqNormENN_shift_le hq1 d v hv_zero
  calc (∫⁻ x, tlSeqNormENN s q u x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)
      ≤ ∑ _d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ENNReal.ofReal (Cblk * W) *
            (∫⁻ x, lqSeqNormENN q (fun k =>
              dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
              ∂(torusMeasure n)) ^ (1 / p.toReal) := hstep1.trans (Finset.sum_le_sum hstep2)
    _ = ENNReal.ofReal C *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
          rw [Int.card_Icc]; omega
        rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2; dsimp [C]; ring

/-- **Ball-supported series bound on `F^s_{p,q}(𝕋ⁿ)`** (`s > 0`, `1 < p < ∞`, `1 < q ≤ ∞`):
if `g k ∈ C^∞(𝕋ⁿ)` (`k ≥ -1`) satisfies `lpBlockSmooth ℓ (g k) = 0` for `ℓ > k + N`, and
`lpBlockSmooth ℓ u = ∑_{k ≥ ℓ - N} lpBlockSmooth ℓ (g k)` (finite at every frequency), then
`‖u‖_{F^s_{p,q}} ≤ C_{n,p,q,N,s} ‖(2^{ks} ‖g_k‖)_{k ≥ -1}‖_{L^p(ℓ^q)}`. -/
theorem triebelLizorkinNorm_ball_le {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PeriodicDist n) (g : ℤ → SmoothPeriodic n),
      (∀ ℓ : ℤ, -1 ≤ ℓ → ∀ x : Torus n,
        ‖lpBlockFun ℓ u x‖ₑ ≤
          ∑' d : ℕ,
            if -1 ≤ ℓ + (d : ℤ) - (N : ℤ) then
              ‖lpBlockFun ℓ (smoothToDist n (g (ℓ + (d : ℤ) - (N : ℤ)))) x‖ₑ
            else 0) →
      triebelLizorkinNorm s p q u ≤
        ENNReal.ofReal C *
          (∫⁻ x, lqSeqNormENN q (fun k : ℕ =>
            dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal) := by
  have hp1 : 1 ≤ p := hp.le
  have hq1 : 1 ≤ q := hq.le
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpt.ne
  obtain ⟨Cblk, hCblk_pos, hCblk⟩ := tl_lpBlock_seq_le (n := n) (p := p) (q := q) hp hpt hq
  set r : ℝ := (2 : ℝ) ^ (-s)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  set C : ℝ := Cblk * (2 : ℝ) ^ ((N : ℝ) * s) / (1 - r)
  refine ⟨C, div_pos (mul_pos hCblk_pos (Real.rpow_pos_of_pos two_pos _)) (sub_pos.mpr hr_lt1),
    fun u g hpt_blk => ?_⟩
  rw [triebelLizorkinNorm_of_ne_zero_ne_top s (zero_lt_one.trans hp).ne' hpt.ne]
  let gShift : ℕ → ℕ → Torus n → ℂ := fun d k =>
    if -1 ≤ dyadicIdx k + (d : ℤ) - (N : ℤ) then
      (((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ) •
        (g (dyadicIdx k + (d : ℤ) - (N : ℤ))).onTorus
    else 0
  have hgm : ∀ d k, Measurable (gShift d k) := fun d k => by
    dsimp [gShift]; split_ifs
    · exact (continuous_const.mul (g _).onTorus.continuous).measurable
    · exact measurable_const
  have hgmem : ∀ d k, MemLp (gShift d k) p (torusMeasure n) := fun d k => by
    dsimp [gShift]; split_ifs
    · exact (continuous_const.mul (g _).onTorus.continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact MemLp.zero
  have hpt_le : ∀ (k : ℕ) (x : Torus n),
      dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ ≤
        ∑' d : ℕ, ‖lpBlockFun (dyadicIdx k) (lpToDist n p ((hgmem d k).toLp (gShift d k))) x‖ₑ :=
    fun k x => by
      rw [dyadicWeight_of_ge (dyadicIdx_ge k)]
      refine (mul_le_mul_right (hpt_blk (dyadicIdx k) (dyadicIdx_ge k) x) _).trans_eq ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun d => ?_
      split_ifs with hge
      · have hdist_eq : lpToDist n p ((hgmem d k).toLp (gShift d k)) =
            (((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ) •
              smoothToDist n (g (dyadicIdx k + (d : ℤ) - (N : ℤ))) := by
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n _ m = PeriodicDist.fourierCoeff n _ m
          rw [fourierCoeff_lpToDist, map_smul, TempSeq.smul_apply, fourierCoeff_smoothToDist]
          simp only [torusFourierCoeff, SmoothPeriodic.fourierCoeff]
          rw [← integral_const_mul]
          refine integral_congr_ae ((MemLp.coeFn_toLp (hgmem d k)).mono fun t ht => ?_)
          dsimp only; rw [ht]; simp only [gShift, hge, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring
        have hsc : ‖(((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ)‖ₑ =
            ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) := by
          rw [← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg two_pos.le _)]
        rw [hdist_eq]; unfold lpBlockFun
        rw [map_smul, SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul,
          eNorm_mul, hsc]
      · have h0 : lpToDist n p ((hgmem d k).toLp (gShift d k)) = 0 := by
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n _ m = 0
          rw [fourierCoeff_lpToDist]
          change ∫ t, UnitAddTorus.mFourier (-m) t •
            (((hgmem d k).toLp (gShift d k) : Lp ℂ p (torusMeasure n)) : Torus n → ℂ) t
            ∂(torusMeasure n) = 0
          refine (integral_congr_ae ((MemLp.coeFn_toLp (hgmem d k)).mono fun t ht => ?_)).trans
            (integral_zero (Torus n) ℂ)
          exact (congrArg (UnitAddTorus.mFourier (-m) t • ·) ht).trans (by
            simp only [gShift, hge, ↓reduceIte, Pi.zero_apply, smul_zero])
        rw [h0]; unfold lpBlockFun; rw [map_zero, smoothPeriodic_onTorus_zero]; simp
  have hstep1 := (eLpNorm_lqSeqNormENN_mono hp1 hpt hq1 hpt_le).trans
    (eLpNorm_lqSeqNormENN_tsum_le hp1 hpt hq1 _ fun d k =>
      (lpBlockFun_continuous _ _).measurable.eNorm)
  have hstep2 : ∀ d : ℕ,
      (∫⁻ x, lqSeqNormENN q (fun k =>
          ‖lpBlockFun (dyadicIdx k) (lpToDist n p ((hgmem d k).toLp (gShift d k))) x‖ₑ) ^ p.toReal
        ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
      ENNReal.ofReal (Cblk * (2 : ℝ) ^ ((N : ℝ) * s) * r ^ d) *
        (∫⁻ x, lqSeqNormENN q (fun k =>
          dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) := fun d => by
    refine (hCblk dyadicIdx (gShift d) (hgm d) (hgmem d)).trans ?_
    set Wd : ℝ := (2 : ℝ) ^ ((N : ℝ) * s) * r ^ d
    have hWd_nn : 0 ≤ Wd := by positivity
    have hpt_d : ∀ (k : ℕ) (x : Torus n),
        ‖gShift d k x‖ₑ ≤ ENNReal.ofReal Wd *
          (if -1 ≤ dyadicIdx k + ((d : ℤ) - (N : ℤ)) then
            dyadicWeight s (dyadicIdx k + ((d : ℤ) - (N : ℤ))) *
              ‖(g (dyadicIdx k + ((d : ℤ) - (N : ℤ)))).onTorus x‖ₑ
          else 0) := fun k x => by
      dsimp only [gShift]
      rw [show dyadicIdx k + (d : ℤ) - (N : ℤ) = dyadicIdx k + ((d : ℤ) - (N : ℤ)) by omega]
      split_ifs with hge
      · change ‖(((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ) *
            (g (dyadicIdx k + ((d : ℤ) - (N : ℤ)))).onTorus x‖ₑ ≤ _
        rw [← ofReal_norm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg two_pos.le _),
          ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), dyadicWeight_of_ge hge,
          ← mul_assoc, ← ENNReal.ofReal_mul hWd_nn, ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hrd : r ^ d = (2 : ℝ) ^ (-(d : ℝ) * s) := by
          dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
        rw [show Wd = (2 : ℝ) ^ ((N : ℝ) * s - (d : ℝ) * s) by
          dsimp [Wd]; rw [hrd, ← Real.rpow_add two_pos]; congr 1; ring,
          ← Real.rpow_add two_pos]
        exact le_of_eq (congrArg (2 ^ ·) (by push_cast; ring))
      · simp
    calc ENNReal.ofReal Cblk *
            (∫⁻ x, lqSeqNormENN q (fun k => ‖gShift d k x‖ₑ) ^ p.toReal ∂(torusMeasure n)) ^
              (1 / p.toReal)
        ≤ ENNReal.ofReal Cblk * (ENNReal.ofReal Wd *
            (∫⁻ x, lqSeqNormENN q (fun k =>
              if -1 ≤ dyadicIdx k + ((d : ℤ) - (N : ℤ)) then
                dyadicWeight s (dyadicIdx k + ((d : ℤ) - (N : ℤ))) *
                  ‖(g (dyadicIdx k + ((d : ℤ) - (N : ℤ)))).onTorus x‖ₑ
              else 0) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)) := by
          exact mul_le_mul_right ((eLpNorm_lqSeqNormENN_mono hp1 hpt hq1 hpt_d).trans_eq
            (eLpNorm_lqSeqNormENN_const_mul hp1 hpt hq1 _ ENNReal.ofReal_ne_top _)) _
      _ ≤ ENNReal.ofReal (Cblk * 2 ^ ((N : ℝ) * s) * r ^ d) *
            (∫⁻ x, lqSeqNormENN q (fun k =>
              dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
              ∂(torusMeasure n)) ^ (1 / p.toReal) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCblk_pos.le,
            show Cblk * Wd = Cblk * 2 ^ ((N : ℝ) * s) * r ^ d by dsimp only [Wd]; ring]
          refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
            ENNReal.rpow_le_rpow ?_ hp_pos.le) (one_div_nonneg.mpr hp_pos.le))
          let v : ℤ → ℝ≥0∞ := fun j =>
            if -1 ≤ j then dyadicWeight s j * ‖(g j).onTorus x‖ₑ else 0
          have hv0 : ∀ j : ℤ, j < -1 → v j = 0 := fun j hj => by simp [v, not_le.mpr hj]
          exact lqSeqNormENN_shift_le hq1 ((d : ℤ) - (N : ℤ)) v hv0 |> fun h => by
            convert h using 2
            ext k; simp [v, dyadicIdx_ge k]
  calc _ ≤ ∑' d : ℕ, ENNReal.ofReal (Cblk * (2 : ℝ) ^ ((N : ℝ) * s) * r ^ d) *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal) := hstep1.trans (tsum_le_tsum hstep2)
    _ = ENNReal.ofReal (∑' d : ℕ, Cblk * (2 : ℝ) ^ ((N : ℝ) * s) * r ^ d) *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal) := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _)]
    _ = ENNReal.ofReal C *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, ← div_eq_mul_inv]

end Helpers

/-! ### Part 2: Bony paraproduct, remainder, and Moser algebra on `F^s_{p,q}(𝕋ⁿ)` -/

section BonyTriebelLizorkin

private theorem continuous_norm_le_eLpNorm_top {n : ℕ} (f : C(Torus n, ℂ)) :
    ∀ x : Torus n, ‖f x‖ₑ ≤ eLpNorm (f : Torus n → ℂ) ∞ (torusMeasure n) := fun x => by
  have hae : ∀ᵐ y ∂(torusMeasure n), ‖f y‖ₑ ≤ eLpNorm (f : Torus n → ℂ) ∞ (torusMeasure n) := by
    rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]; exact ae_le_essSup
  have hfin : eLpNorm (f : Torus n → ℂ) ∞ (torusMeasure n) ≠ ⊤ := by
    rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (essSup_le_of_ae_le _
      (Eventually.of_forall fun z => by
        dsimp only; rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm f z)))
  by_contra hlt; push Not at hlt
  set M : ℝ := (eLpNorm (f : Torus n → ℂ) ∞ (torusMeasure n)).toReal
  have hop : IsOpen {z : Torus n | M < ‖f z‖} := isOpen_lt continuous_const f.continuous.norm
  have hne : Set.Nonempty {z : Torus n | M < ‖f z‖} := by
    refine ⟨x, ?_⟩
    have := (ENNReal.toReal_lt_toReal hfin
      (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top)).mpr hlt
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at this
  have hsub : {z : Torus n | M < ‖f z‖} ⊆
      {z : Torus n | ¬ ‖f z‖ₑ ≤ eLpNorm (f : Torus n → ℂ) ∞ (torusMeasure n)} := fun z hz hle => by
    have hlt_z : M < ‖f z‖ := hz
    have := ENNReal.toReal_mono hfin hle
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at this; linarith
  exact ((hop.measure_pos _ hne).trans_le (measure_mono hsub)).ne' (ae_iff.mp hae)

private theorem lqSeqNormENN_const_le_besovTop {n : ℕ} {t : ℝ} (ht : t < 0) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (a : PeriodicDist n) (j : ℤ) (x : Torus n) :
    ‖(lpLowSmooth (j - 2) a).onTorus x‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * t) / (1 - (2 : ℝ) ^ t)) *
        besovNorm t ∞ ∞ a := by
  have _ := hq
  by_cases hj2 : 2 ≤ j
  · have hsum_eq : lpLowSmooth (j - 2) a =
        ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), lpBlockSmooth k a := by
      have hj2_nat : ((j - 2).toNat : ℤ) = j - 2 := Int.toNat_of_nonneg (by omega)
      rw [← hj2_nat, lpLowSmooth_eq_sum, hj2_nat]
      exact Finset.sum_congr (by ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
        fun _ _ => rfl
    have heval : (lpLowSmooth (j - 2) a).onTorus x =
        ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), lpBlockFun k a x := by
      rw [hsum_eq, finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]; rfl
    rw [heval]
    have hterm : ∀ k ∈ Finset.Icc (-1 : ℤ) (j - 3),
        ‖lpBlockFun k a x‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * t)) * besovNorm t ∞ ∞ a := fun k hk => by
      have hk1 : -1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hle_inf : ‖lpBlockFun k a x‖ₑ ≤ eLpNorm (lpBlockFun k a) ∞ (torusMeasure n) :=
        continuous_norm_le_eLpNorm_top (lpBlockSmooth k a).onTorus x
      have hw : dyadicWeight t k * eLpNorm (lpBlockFun k a) ∞ (torusMeasure n) ≤
          besovNorm t ∞ ∞ a := by
        rw [besovNorm, besovSeqNorm_top]
        exact le_iSup (fun m => besovWeightedSeq t
          (fun i => eLpNorm (lpBlockFun i a) ∞ (torusMeasure n)) m) k
      calc ‖lpBlockFun k a x‖ₑ
          ≤ eLpNorm (lpBlockFun k a) ∞ (torusMeasure n) := hle_inf
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * t)) *
              (dyadicWeight t k * eLpNorm (lpBlockFun k a) ∞ (torusMeasure n)) := by
            rw [← mul_assoc, dyadicWeight_of_ge hk1,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
              ← Real.rpow_add two_pos, show -(k : ℝ) * t + (k : ℝ) * t = 0 by ring,
              Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * t)) * besovNorm t ∞ ∞ a :=
            mul_le_mul_right hw _
    have hr_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos two_pos t
    have hr_lt1 : (2 : ℝ) ^ t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ht
    have hgeom : ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), (2 : ℝ) ^ (-(k : ℝ) * t) ≤
        (2 : ℝ) ^ (-(j : ℝ) * t) / (1 - (2 : ℝ) ^ t) := by
      let m : ℕ := (j - 1).toNat
      have hm : (m : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
      have hre : ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), (2 : ℝ) ^ (-(k : ℝ) * t) ≤
          ∑ d ∈ Finset.range m, (2 : ℝ) ^ (-(j : ℝ) * t) * ((2 : ℝ) ^ t) ^ d := by
        have hsub : Finset.Icc (-1 : ℤ) (j - 3) ⊆
            (Finset.range m).image (fun d : ℕ => j - 3 - (d : ℤ)) := fun k hk => by
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_image]
          refine ⟨(j - 3 - k).toNat, ?_, by omega⟩
          rw [Finset.mem_range]; omega
        calc ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), (2 : ℝ) ^ (-(k : ℝ) * t)
            ≤ ∑ k ∈ (Finset.range m).image (fun d : ℕ => j - 3 - (d : ℤ)),
                (2 : ℝ) ^ (-(k : ℝ) * t) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                Real.rpow_nonneg two_pos.le _
          _ = ∑ d ∈ Finset.range m, (2 : ℝ) ^ (-((j - 3 - (d : ℤ) : ℤ) : ℝ) * t) :=
              Finset.sum_image fun _ _ _ _ h => by omega
          _ ≤ ∑ d ∈ Finset.range m, (2 : ℝ) ^ (-(j : ℝ) * t) * ((2 : ℝ) ^ t) ^ d :=
              Finset.sum_le_sum fun d _ => by
                rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
                refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                push_cast; linarith
      calc ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), (2 : ℝ) ^ (-(k : ℝ) * t)
          ≤ (2 : ℝ) ^ (-(j : ℝ) * t) * ∑ d ∈ Finset.range m, ((2 : ℝ) ^ t) ^ d := by
            rw [Finset.mul_sum]; exact hre
        _ ≤ (2 : ℝ) ^ (-(j : ℝ) * t) * (1 - (2 : ℝ) ^ t)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _)
            exact ((summable_geometric_of_lt_one hr_pos.le hr_lt1).sum_le_tsum (Finset.range m)
              fun _ _ => pow_nonneg hr_pos.le _).trans_eq
              (tsum_geometric_of_lt_one hr_pos.le hr_lt1)
        _ = (2 : ℝ) ^ (-(j : ℝ) * t) / (1 - (2 : ℝ) ^ t) := by rw [div_eq_mul_inv]
    calc ‖∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), lpBlockFun k a x‖ₑ
        ≤ ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), ‖lpBlockFun k a x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3),
            ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * t)) * besovNorm t ∞ ∞ a :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), (2 : ℝ) ^ (-(k : ℝ) * t)) *
            besovNorm t ∞ ∞ a := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
            fun _ _ => Real.rpow_nonneg two_pos.le _]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * t) / (1 - (2 : ℝ) ^ t)) *
            besovNorm t ∞ ∞ a := mul_le_mul_left (ENNReal.ofReal_le_ofReal hgeom) _
  · rw [lpLowSmooth_eq_zero_of_le_neg_one (by omega), smoothPeriodic_onTorus_zero]
    simp

/-- **Paraproduct `L^∞ × F^s_{p,q} → F^s_{p,q}` estimate** (`s ∈ ℝ`, `1 < p < ∞`, `1 < q ≤ ∞`). -/
theorem triebelLizorkinNorm_paraproduct_lp_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Lp ℂ ∞ (torusMeasure n)) (u : PeriodicDist n),
      triebelLizorkinNorm s p q (paraproduct (lpToDist n ∞ a) u) ≤
        ENNReal.ofReal C * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n) *
          triebelLizorkinNorm s p q u := by
  obtain ⟨Cband, hCband_pos, hCband⟩ :=
    triebelLizorkinNorm_banded_le (n := n) (s := s) (p := p) (q := q) hp hpt hq 2
  refine ⟨Cband * lpUniformConst n, mul_pos hCband_pos (lpUniformConst_pos n), fun a u => ?_⟩
  let g : ℤ → SmoothPeriodic n := fun j => paraproductTerm j (lpToDist n ∞ a) u
  have hsum : ∀ ℓ : ℤ, -1 ≤ ℓ → ∀ x : Torus n,
      lpBlockFun ℓ (paraproduct (lpToDist n ∞ a) u) x =
        ∑ d ∈ Finset.Icc (-2 : ℤ) 2,
          if -1 ≤ ℓ + d then lpBlockFun ℓ (smoothToDist n (g (ℓ + d))) x else 0 := fun ℓ _ x => by
    have hsp : lpBlockSmooth ℓ (paraproduct (lpToDist n ∞ a) u) =
        ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), lpBlockSmooth ℓ (smoothToDist n (g j)) := by
      apply smoothToDist_injective n; rw [map_sum]; exact lpBlock_paraproduct_eq_sum ℓ _ u
    change (lpBlockSmooth ℓ (paraproduct (lpToDist n ∞ a) u)).onTorus x = _
    rw [hsp, finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]
    have hre : ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
          (lpBlockSmooth ℓ (smoothToDist n (g j))).onTorus x =
        ∑ d ∈ Finset.Icc (-2 : ℤ) 2, (lpBlockSmooth ℓ (smoothToDist n (g (ℓ + d)))).onTorus x :=
      Finset.sum_bij (fun j _ => j - ℓ) (fun j hj => by
          simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun d hd => ⟨ℓ + d, by simp only [Finset.mem_Icc] at hd ⊢; omega, by omega⟩)
        (fun j _ => by rw [show ℓ + (j - ℓ) = j by omega])
    rw [hre]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hge
    · rfl
    · have h0 : g (ℓ + d) = 0 := by
        dsimp [g, paraproductTerm]
        rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega), smoothPeriodic_mul_zero]
      rw [h0, map_zero, map_zero, smoothPeriodic_onTorus_zero]
      rfl
  have h1 := hCband (paraproduct (lpToDist n ∞ a) u) g hsum
  have ha_pt : ∀ (k : ℕ) (x : Torus n),
      dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ ≤
        (ENNReal.ofReal (lpUniformConst n) * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n)) *
          (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := fun k x => by
    have hlow : ‖(lpLowSmooth (dyadicIdx k - 2) (lpToDist n ∞ a)).onTorus x‖ₑ ≤
        ENNReal.ofReal (lpUniformConst n) * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n) :=
      (continuous_norm_le_eLpNorm_top (lpLowSmooth (dyadicIdx k - 2) (lpToDist n ∞ a)).onTorus x)
        |>.trans (eLpNorm_lpLow_le (dyadicIdx k - 2) a)
    dsimp [g, paraproductTerm]
    rw [SmoothPeriodic.onTorus_mul, ContinuousMap.mul_apply, eNorm_mul]
    calc dyadicWeight s (dyadicIdx k) *
            (‖(lpLowSmooth (dyadicIdx k - 2) (lpToDist n ∞ a)).onTorus x‖ₑ *
              ‖lpBlockFun (dyadicIdx k) u x‖ₑ)
        = ‖(lpLowSmooth (dyadicIdx k - 2) (lpToDist n ∞ a)).onTorus x‖ₑ *
            (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := by ring
      _ ≤ (ENNReal.ofReal (lpUniformConst n) * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n)) *
            (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) :=
          mul_le_mul_left hlow _
  by_cases ha_top : eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n) = ⊤
  · by_cases hu0 : triebelLizorkinNorm s p q u = 0
    · have hu_eq : u = 0 :=
        (triebelLizorkinNorm_eq_zero_iff s hp.le hpt.ne hq.le u).mp hu0
      subst hu_eq
      have h0 : paraproduct (lpToDist n ∞ a) 0 = 0 := by simp
      rw [h0, triebelLizorkinNorm_zero s hq.le]; exact zero_le
    · have hCpos : ENNReal.ofReal (Cband * lpUniformConst n) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (mul_pos hCband_pos (lpUniformConst_pos n))).ne'
      rw [ha_top, ENNReal.mul_top hCpos, ENNReal.top_mul hu0]; exact le_top
  refine h1.trans ?_
  calc ENNReal.ofReal Cband *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            dyadicWeight s (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal)
      ≤ ENNReal.ofReal Cband *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            (ENNReal.ofReal (lpUniformConst n) * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n)) *
              (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ)) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal) :=
        mul_le_mul_right (eLpNorm_lqSeqNormENN_mono hp.le hpt hq.le ha_pt) _
    _ = ENNReal.ofReal Cband *
          ((ENNReal.ofReal (lpUniformConst n) * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n)) *
            triebelLizorkinNorm s p q u) := by
        rw [eLpNorm_lqSeqNormENN_const_mul hp.le hpt hq.le _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha_top)]
        congr 2
        rw [triebelLizorkinNorm_of_ne_zero_ne_top s (zero_lt_one.trans hp).ne' hpt.ne]
        rfl
    _ = ENNReal.ofReal (Cband * lpUniformConst n) *
          eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n) * triebelLizorkinNorm s p q u := by
        rw [ENNReal.ofReal_mul hCband_pos.le]; ring

/-- **Paraproduct `C_*^t × F^s_{p,q} → F^{s+t}_{p,q}` estimate** (`t < 0`, `s ∈ ℝ`,
`1 < p < ∞`, `1 < q ≤ ∞`). -/
theorem triebelLizorkinNorm_paraproduct_neg_le {n : ℕ} {s t : ℝ} (ht : t < 0)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a u : PeriodicDist n),
      triebelLizorkinNorm (s + t) p q (paraproduct a u) ≤
        ENNReal.ofReal C * besovNorm t ∞ ∞ a * triebelLizorkinNorm s p q u := by
  obtain ⟨Cband, hCband_pos, hCband⟩ :=
    triebelLizorkinNorm_banded_le (n := n) (s := s + t) (p := p) (q := q) hp hpt hq 2
  have hden_pos : 0 < 1 - (2 : ℝ) ^ t :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ht)
  refine ⟨Cband / (1 - (2 : ℝ) ^ t), div_pos hCband_pos hden_pos, fun a u => ?_⟩
  let g : ℤ → SmoothPeriodic n := fun j => paraproductTerm j a u
  have hsum : ∀ ℓ : ℤ, -1 ≤ ℓ → ∀ x : Torus n,
      lpBlockFun ℓ (paraproduct a u) x =
        ∑ d ∈ Finset.Icc (-2 : ℤ) 2,
          if -1 ≤ ℓ + d then lpBlockFun ℓ (smoothToDist n (g (ℓ + d))) x else 0 := fun ℓ _ x => by
    have hsp : lpBlockSmooth ℓ (paraproduct a u) =
        ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), lpBlockSmooth ℓ (smoothToDist n (g j)) := by
      apply smoothToDist_injective n; rw [map_sum]; exact lpBlock_paraproduct_eq_sum ℓ a u
    change (lpBlockSmooth ℓ (paraproduct a u)).onTorus x = _
    rw [hsp, finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]
    have hre : ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
          (lpBlockSmooth ℓ (smoothToDist n (g j))).onTorus x =
        ∑ d ∈ Finset.Icc (-2 : ℤ) 2, (lpBlockSmooth ℓ (smoothToDist n (g (ℓ + d)))).onTorus x :=
      Finset.sum_bij (fun j _ => j - ℓ) (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun d hd => ⟨ℓ + d, by simp only [Finset.mem_Icc] at hd ⊢; omega, by omega⟩)
        (fun j _ => by rw [show ℓ + (j - ℓ) = j by omega])
    rw [hre]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hge
    · rfl
    · have h0 : g (ℓ + d) = 0 := by
        dsimp [g, paraproductTerm]
        rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega), smoothPeriodic_mul_zero]
      rw [h0, map_zero, map_zero, smoothPeriodic_onTorus_zero]
      rfl
  by_cases ha_top : besovNorm t ∞ ∞ a = ⊤
  · by_cases hu0 : triebelLizorkinNorm s p q u = 0
    · have hu_eq : u = 0 :=
        (triebelLizorkinNorm_eq_zero_iff s hp.le hpt.ne hq.le u).mp hu0
      subst hu_eq; rw [map_zero, triebelLizorkinNorm_zero (s + t) hq.le]; exact zero_le
    · rw [ha_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos hCband_pos hden_pos)).ne',
        ENNReal.top_mul hu0]; exact le_top
  have h1 := hCband (paraproduct a u) g hsum
  have hpt_le : ∀ (k : ℕ) (x : Torus n),
      dyadicWeight (s + t) (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ ≤
        (ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ t)) * besovNorm t ∞ ∞ a) *
          (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := fun k x => by
    dsimp [g, paraproductTerm]
    rw [SmoothPeriodic.onTorus_mul, ContinuousMap.mul_apply, eNorm_mul]
    have hlow := lqSeqNormENN_const_le_besovTop ht hq.le a (dyadicIdx k) x
    calc dyadicWeight (s + t) (dyadicIdx k) *
            (‖(lpLowSmooth (dyadicIdx k - 2) a).onTorus x‖ₑ * ‖lpBlockFun (dyadicIdx k) u x‖ₑ)
        ≤ dyadicWeight (s + t) (dyadicIdx k) *
            ((ENNReal.ofReal ((2 : ℝ) ^ (-(dyadicIdx k : ℝ) * t) / (1 - (2 : ℝ) ^ t)) *
              besovNorm t ∞ ∞ a) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := by gcongr
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (-(dyadicIdx k : ℝ) * t) / (1 - (2 : ℝ) ^ t)) *
            dyadicWeight (s + t) (dyadicIdx k) * besovNorm t ∞ ∞ a) *
            ‖lpBlockFun (dyadicIdx k) u x‖ₑ := by ring
      _ = (ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ t)) * besovNorm t ∞ ∞ a) *
            (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := by
          rw [dyadicWeight_of_ge (dyadicIdx_ge k), dyadicWeight_of_ge (dyadicIdx_ge k),
            ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg two_pos.le _) hden_pos.le),
            show (2 : ℝ) ^ (-(dyadicIdx k : ℝ) * t) / (1 - (2 : ℝ) ^ t) *
                (2 : ℝ) ^ ((dyadicIdx k : ℝ) * (s + t)) =
              1 / (1 - (2 : ℝ) ^ t) * (2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) by
                rw [div_mul_eq_mul_div, ← Real.rpow_add two_pos,
                  show -(dyadicIdx k : ℝ) * t + (dyadicIdx k : ℝ) * (s + t) =
                    (dyadicIdx k : ℝ) * s by ring]; ring,
            ENNReal.ofReal_mul (div_nonneg zero_le_one hden_pos.le)]
          ring
  refine h1.trans ?_
  calc ENNReal.ofReal Cband *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            dyadicWeight (s + t) (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal)
      ≤ ENNReal.ofReal Cband *
          ((ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ t)) * besovNorm t ∞ ∞ a) *
            triebelLizorkinNorm s p q u) := by
        refine mul_le_mul_right ((eLpNorm_lqSeqNormENN_mono hp.le hpt hq.le hpt_le).trans_eq ?_) _
        rw [eLpNorm_lqSeqNormENN_const_mul hp.le hpt hq.le _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha_top)]
        congr 1
        rw [triebelLizorkinNorm_of_ne_zero_ne_top s (zero_lt_one.trans hp).ne' hpt.ne]
        rfl
    _ = ENNReal.ofReal (Cband / (1 - (2 : ℝ) ^ t)) * besovNorm t ∞ ∞ a *
          triebelLizorkinNorm s p q u := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hCband_pos.le,
          show Cband * (1 / (1 - (2 : ℝ) ^ t)) = Cband / (1 - (2 : ℝ) ^ t) by ring]

private theorem lpBlockFun_resonantRem_le_tsum {n : ℕ} {a u : PeriodicDist n}
    (hres : ResonantSummable a u) (ℓ : ℤ) (x : Torus n) :
    ‖lpBlockFun ℓ (resonantRem a u) x‖ₑ ≤
      ∑' d : ℕ,
        if -1 ≤ ℓ + (d : ℤ) - 4 then
          ‖lpBlockFun ℓ (smoothToDist n (resonantTerm (ℓ + (d : ℤ) - 4) a u)) x‖ₑ
        else 0 := by
  have heval : ∀ v : PeriodicDist n, (lpBlockSmooth ℓ v).onTorus x =
      ∑ m ∈ freqBox n (lpFreqBound ℓ),
        ((dyadicBump ℓ (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n v m) *
          (SmoothPeriodic.fourierChar m).onTorus x := fun v => by
    change (∑ m ∈ freqBox n (lpFreqBound ℓ),
      ((dyadicBump ℓ (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n v m) •
        SmoothPeriodic.fourierChar m).onTorus x = _
    rw [finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ => by
      rw [SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul]
  have hts : lpBlockFun ℓ (resonantRem a u) x =
      ∑' k : ℤ, lpBlockFun ℓ (smoothToDist n (resonantTerm k a u)) x := by
    change (lpBlockSmooth ℓ (resonantRem a u)).onTorus x = _
    rw [heval (resonantRem a u)]
    simp_rw [fourierCoeff_resonantRem hres, lpBlockFun, heval (smoothToDist n _),
      fourierCoeff_smoothToDist]
    rw [Summable.tsum_finsetSum (fun m _ => by
      have hs := (resonantTerm_summable_norm hres m).1.of_norm
      exact (hs.mul_left (dyadicBump ℓ (freqToEuc m) : ℂ)).mul_right
        ((SmoothPeriodic.fourierChar m).onTorus x))]
    exact Finset.sum_congr rfl fun m _ => by rw [← tsum_mul_left, ← tsum_mul_right]
  have hmaj : Summable (fun k : ℤ =>
      ∑ m ∈ freqBox n (lpFreqBound ℓ),
        ‖(dyadicBump ℓ (freqToEuc m) : ℂ)‖ * ‖(resonantTerm k a u).fourierCoeff m‖) :=
    summable_sum (s := freqBox n (lpFreqBound ℓ)) fun m _ =>
      (resonantTerm_summable_norm hres m).1.mul_left ‖(dyadicBump ℓ (freqToEuc m) : ℂ)‖
  have hnorm_sum : Summable (fun k : ℤ =>
      ‖lpBlockFun ℓ (smoothToDist n (resonantTerm k a u)) x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj
    change ‖(lpBlockSmooth ℓ (smoothToDist n (resonantTerm k a u))).onTorus x‖ ≤ _
    rw [heval (smoothToDist n (resonantTerm k a u))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [fourierCoeff_smoothToDist, norm_mul, norm_mul,
      show ‖(SmoothPeriodic.fourierChar m).onTorus x‖ = 1 by
        simp [SmoothPeriodic.fourierChar_onTorus, UnitAddTorus.mFourier, fourier_apply],
      mul_one]
  have h1 : ‖lpBlockFun ℓ (resonantRem a u) x‖ₑ ≤
      ∑' k : ℤ, ‖lpBlockFun ℓ (smoothToDist n (resonantTerm k a u)) x‖ₑ := by
    rw [hts, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hnorm_sum)).trans_eq (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hnorm_sum]
      exact tsum_congr fun _ => ofReal_norm _)
  have hzero_k : ∀ k : ℤ, k < ℓ - 4 →
      ‖lpBlockFun ℓ (smoothToDist n (resonantTerm k a u)) x‖ₑ = 0 := fun k hk => by
    have hsp : lpBlockSmooth ℓ (smoothToDist n (resonantTerm k a u)) = 0 :=
      smoothToDist_injective n
        ((lpBlock_resonantTerm_eq_zero (ℓ := ℓ) (k := k) (by omega) a u).trans
          (map_zero (smoothToDist n)).symm)
    unfold lpBlockFun; rw [hsp, smoothPeriodic_onTorus_zero]; simp
  have hsplit :
      (∑' k : ℤ, ‖lpBlockFun ℓ (smoothToDist n (resonantTerm k a u)) x‖ₑ) =
        ∑' d : ℕ, ‖lpBlockFun ℓ (smoothToDist n (resonantTerm (ℓ + (d : ℤ) - 4) a u)) x‖ₑ :=
    tsum_eq_tsum_of_ne_zero_bij (fun d => ℓ + (d.1 : ℤ) - 4)
      (fun a b h => Subtype.ext (by dsimp at h; omega))
      (fun k hk => by
        have hkge : ℓ - 4 ≤ k := by
          by_contra hlt; push Not at hlt
          exact (Function.mem_support.mp hk) (hzero_k k hlt)
        refine ⟨⟨(k - (ℓ - 4)).toNat, ?_⟩, ?_⟩
        · rw [Function.mem_support]
          have hidx : ℓ + (((k - (ℓ - 4)).toNat : ℕ) : ℤ) - 4 = k := by omega
          rw [hidx]; exact Function.mem_support.mp hk
        · dsimp only; omega)
      (fun _ => rfl)
  refine h1.trans_eq (hsplit.trans (tsum_congr fun d => ?_))
  split_ifs with hge
  · rfl
  · have hg0 : resonantTerm (ℓ + (d : ℤ) - 4) a u = 0 := by
      dsimp [resonantTerm]
      rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega)]
      exact Finset.sum_eq_zero fun _ _ => smoothPeriodic_mul_zero _
    rw [hg0, map_zero]
    change ‖((lpBlockSmooth ℓ 0).onTorus x)‖ₑ = 0
    rw [map_zero, smoothPeriodic_onTorus_zero]
    simp

private theorem resonantTerm_weight_le {n : ℕ} (s t : ℝ) (a u : PeriodicDist n)
    (k : ℕ) (x : Torus n) :
    dyadicWeight (s + t) (dyadicIdx k) * ‖(resonantTerm (dyadicIdx k) a u).onTorus x‖ₑ ≤
      (ENNReal.ofReal (∑ d ∈ Finset.Icc (-2 : ℤ) 2, (2 : ℝ) ^ (-(d : ℝ) * t)) *
          besovNorm t ∞ ∞ a) *
        (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := by
  set W : ℝ := ∑ d ∈ Finset.Icc (-2 : ℤ) 2, (2 : ℝ) ^ (-(d : ℝ) * t)
  dsimp [resonantTerm]
  rw [finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]
  have hsum_le : ‖∑ j ∈ Finset.Icc (dyadicIdx k - 2) (dyadicIdx k + 2),
        (lpBlockSmooth j a * lpBlockSmooth (dyadicIdx k) u).onTorus x‖ₑ ≤
      ∑ j ∈ Finset.Icc (dyadicIdx k - 2) (dyadicIdx k + 2),
        ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * t)) * besovNorm t ∞ ∞ a *
          ‖lpBlockFun (dyadicIdx k) u x‖ₑ := by
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [SmoothPeriodic.onTorus_mul, ContinuousMap.mul_apply, eNorm_mul]
    refine mul_le_mul_left ?_ _
    by_cases hj1 : -1 ≤ j
    · have hle_inf := continuous_norm_le_eLpNorm_top (lpBlockSmooth j a).onTorus x
      have hw : dyadicWeight t j * eLpNorm (lpBlockFun j a) ∞ (torusMeasure n) ≤
          besovNorm t ∞ ∞ a := by
        rw [besovNorm, besovSeqNorm_top]
        exact le_iSup (fun m => besovWeightedSeq t
          (fun i => eLpNorm (lpBlockFun i a) ∞ (torusMeasure n)) m) j
      calc ‖(lpBlockSmooth j a).onTorus x‖ₑ
          ≤ eLpNorm (lpBlockFun j a) ∞ (torusMeasure n) := hle_inf
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * t)) *
              (dyadicWeight t j * eLpNorm (lpBlockFun j a) ∞ (torusMeasure n)) := by
            rw [← mul_assoc, dyadicWeight_of_ge hj1,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
              ← Real.rpow_add two_pos, show -(j : ℝ) * t + (j : ℝ) * t = 0 by ring,
              Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * t)) * besovNorm t ∞ ∞ a :=
            mul_le_mul_right hw _
    · rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega), smoothPeriodic_onTorus_zero]; simp
  have hre_W : ∑ j ∈ Finset.Icc (dyadicIdx k - 2) (dyadicIdx k + 2),
        (2 : ℝ) ^ (-(j : ℝ) * t) = (2 : ℝ) ^ (-(dyadicIdx k : ℝ) * t) * W := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - dyadicIdx k)
      (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun d hd => ⟨dyadicIdx k + d, by simp only [Finset.mem_Icc] at hd ⊢; omega, by omega⟩)
      (fun j _ => by rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring)
  calc dyadicWeight (s + t) (dyadicIdx k) *
          ‖∑ j ∈ Finset.Icc (dyadicIdx k - 2) (dyadicIdx k + 2),
            (lpBlockSmooth j a * lpBlockSmooth (dyadicIdx k) u).onTorus x‖ₑ
      ≤ dyadicWeight (s + t) (dyadicIdx k) *
          ((∑ j ∈ Finset.Icc (dyadicIdx k - 2) (dyadicIdx k + 2),
            ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * t))) *
            besovNorm t ∞ ∞ a * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact mul_le_mul_right hsum_le _
    _ = (ENNReal.ofReal W * besovNorm t ∞ ∞ a) *
          (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg two_pos.le _,
          hre_W, ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
          dyadicWeight_of_ge (dyadicIdx_ge k), dyadicWeight_of_ge (dyadicIdx_ge k)]
        calc ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * (s + t))) *
                ((ENNReal.ofReal ((2 : ℝ) ^ (-(dyadicIdx k : ℝ) * t)) * ENNReal.ofReal W) *
                  besovNorm t ∞ ∞ a * ‖lpBlockFun (dyadicIdx k) u x‖ₑ)
            = (ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * (s + t))) *
                ENNReal.ofReal ((2 : ℝ) ^ (-(dyadicIdx k : ℝ) * t))) *
                ENNReal.ofReal W * besovNorm t ∞ ∞ a * ‖lpBlockFun (dyadicIdx k) u x‖ₑ := by
              ring
          _ = _ := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
                ← Real.rpow_add two_pos,
                show (dyadicIdx k : ℝ) * (s + t) + -(dyadicIdx k : ℝ) * t =
                  (dyadicIdx k : ℝ) * s by ring]
              ring

/-- **Resonant remainder `C_*^t × F^s_{p,q} → F^{s+t}_{p,q}` estimate** (`s + t > 0`,
`1 < p < ∞`, `1 < q ≤ ∞`). -/
theorem triebelLizorkinNorm_resonantRem_le {n : ℕ} {s t : ℝ} (hst : 0 < s + t)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a u : PeriodicDist n),
      MemBesov t ∞ ∞ a → MemTriebelLizorkin s p q u →
      triebelLizorkinNorm (s + t) p q (resonantRem a u) ≤
        ENNReal.ofReal C * besovNorm t ∞ ∞ a * triebelLizorkinNorm s p q u := by
  set W : ℝ := ∑ d ∈ Finset.Icc (-2 : ℤ) 2, (2 : ℝ) ^ (-(d : ℝ) * t)
  have hW_pos : 0 < W := Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos two_pos _)
    ⟨0, by simp⟩
  obtain ⟨Cball, hCball_pos, hCball⟩ :=
    triebelLizorkinNorm_ball_le (n := n) (s := s + t) hst (p := p) (q := q) hp hpt hq 4
  refine ⟨Cball * W, mul_pos hCball_pos hW_pos, fun a u ha hu => ?_⟩
  have hu_B : MemBesov s p (max p q) u :=
    (besovNorm_max_le_triebelLizorkinNorm s hp.le hpt.ne hq.le u).trans_lt hu
  have hres : ResonantSummable a u :=
    resonantSummable_of_pos hst hp.le le_top (le_trans hp.le (le_max_left _ _))
      (by simp) ha hu_B
  have hball := hCball (resonantRem a u) (fun k => resonantTerm k a u)
    (fun ℓ _ x => lpBlockFun_resonantRem_le_tsum hres ℓ x)
  refine hball.trans ?_
  calc ENNReal.ofReal Cball *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            dyadicWeight (s + t) (dyadicIdx k) *
              ‖(resonantTerm (dyadicIdx k) a u).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal)
      ≤ ENNReal.ofReal Cball *
          ((ENNReal.ofReal W * besovNorm t ∞ ∞ a) * triebelLizorkinNorm s p q u) := by
        refine mul_le_mul_right ((eLpNorm_lqSeqNormENN_mono hp.le hpt hq.le
          (resonantTerm_weight_le s t a u)).trans_eq ?_) _
        rw [eLpNorm_lqSeqNormENN_const_mul hp.le hpt hq.le _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha.ne)]
        congr 1
        rw [triebelLizorkinNorm_of_ne_zero_ne_top s (zero_lt_one.trans hp).ne' hpt.ne]
        rfl
    _ = ENNReal.ofReal (Cball * W) * besovNorm t ∞ ∞ a * triebelLizorkinNorm s p q u := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hCball_pos.le]

/-- **Resonant remainder `L^∞ × F^s_{p,q} → F^s_{p,q}` estimate** (`s > 0`, `1 < p < ∞`,
`1 < q ≤ ∞`). -/
theorem triebelLizorkinNorm_resonantRem_lp_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Lp ℂ ∞ (torusMeasure n)) (u : PeriodicDist n),
      MemTriebelLizorkin s p q u →
      triebelLizorkinNorm s p q (resonantRem (lpToDist n ∞ a) u) ≤
        ENNReal.ofReal C * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n) *
          triebelLizorkinNorm s p q u := by
  obtain ⟨Cr, hCr_pos, hCr⟩ :=
    triebelLizorkinNorm_resonantRem_le (n := n) (s := s) (t := 0) (by linarith) hp hpt hq
  refine ⟨Cr * lpUniformConst n, mul_pos hCr_pos (lpUniformConst_pos n), fun a u hu => ?_⟩
  have hB : besovNorm 0 ∞ ∞ (lpToDist n ∞ a) ≤
      ENNReal.ofReal (lpUniformConst n) * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n) :=
    besovNorm_lpToDist_le a
  have hmem : MemBesov 0 ∞ ∞ (lpToDist n ∞ a) :=
    hB.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top a))
  have h := hCr (lpToDist n ∞ a) u hmem hu
  rw [add_zero] at h
  refine h.trans ?_
  calc ENNReal.ofReal Cr * besovNorm 0 ∞ ∞ (lpToDist n ∞ a) * triebelLizorkinNorm s p q u
      ≤ ENNReal.ofReal Cr * (ENNReal.ofReal (lpUniformConst n) *
          eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n)) * triebelLizorkinNorm s p q u := by gcongr
    _ = ENNReal.ofReal (Cr * lpUniformConst n) * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n) *
          triebelLizorkinNorm s p q u := by rw [← mul_assoc, ← ENNReal.ofReal_mul hCr_pos.le]

/-- **Moser tame product estimate on `F^s_{p,q}(𝕋ⁿ)`** (`s > 0`, `1 < p < ∞`, `1 < q ≤ ∞`). -/
theorem triebelLizorkinNorm_moser_tame_product {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u v : Lp ℂ ∞ (torusMeasure n)),
      MemTriebelLizorkin s p q (lpToDist n ∞ u) → MemTriebelLizorkin s p q (lpToDist n ∞ v) →
      triebelLizorkinNorm s p q (lpToDist n ∞ (lpMulTop u v)) ≤
        ENNReal.ofReal C *
          (eLpNorm (u : Torus n → ℂ) ∞ (torusMeasure n) *
              triebelLizorkinNorm s p q (lpToDist n ∞ v) +
           eLpNorm (v : Torus n → ℂ) ∞ (torusMeasure n) *
              triebelLizorkinNorm s p q (lpToDist n ∞ u)) := by
  obtain ⟨Cp, hCp_pos, hCp⟩ :=
    triebelLizorkinNorm_paraproduct_lp_le (n := n) s (p := p) (q := q) hp hpt hq
  obtain ⟨Cr, hCr_pos, hCr⟩ :=
    triebelLizorkinNorm_resonantRem_lp_le (n := n) hs (p := p) (q := q) hp hpt hq
  refine ⟨Cp + Cr, add_pos hCp_pos hCr_pos, fun u v hu hv => ?_⟩
  have hmem01 : ∀ w : Lp ℂ ∞ (torusMeasure n), MemTriebelLizorkin s p q (lpToDist n ∞ w) →
      MemBesov 0 1 1 (lpToDist n ∞ w) := fun w hw => by
    have h1 := besovNorm_max_le_triebelLizorkinNorm s hp.le hpt.ne hq.le (lpToDist n ∞ w)
    have h2 : besovNorm s 1 (max p q) (lpToDist n ∞ w) ≤
        besovNorm s p (max p q) (lpToDist n ∞ w) :=
      besovNorm_mono_p s hp.le (max p q) (lpToDist n ∞ w)
    have h3 := besovNorm_lt_s (n := n) (s₁ := s) (s₂ := 0) hs 1 (q₁ := max p q) (q₂ := 1)
      (le_trans hp.le (le_max_left p q)) le_rfl (lpToDist n ∞ w)
    exact (h3.trans (mul_le_mul_right (h2.trans h1) _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw)
  rw [bony_decomp_lpMulTop (hmem01 u hu) (hmem01 v hv)]
  refine (triebelLizorkinNorm_add_le s hp.le hpt.ne hq.le _ _).trans
    ((add_le_add (triebelLizorkinNorm_add_le s hp.le hpt.ne hq.le _ _) le_rfl).trans ?_)
  have hA := hCp u (lpToDist n ∞ v)
  have hB := hCp v (lpToDist n ∞ u)
  have hC := hCr u (lpToDist n ∞ v) hv
  refine (add_le_add (add_le_add hA hB) hC).trans ?_
  rw [ENNReal.ofReal_add hCp_pos.le hCr_pos.le]
  calc (ENNReal.ofReal Cp * eLpNorm (u : Torus n → ℂ) ∞ (torusMeasure n) *
          triebelLizorkinNorm s p q (lpToDist n ∞ v) +
        ENNReal.ofReal Cp * eLpNorm (v : Torus n → ℂ) ∞ (torusMeasure n) *
          triebelLizorkinNorm s p q (lpToDist n ∞ u)) +
        ENNReal.ofReal Cr * eLpNorm (u : Torus n → ℂ) ∞ (torusMeasure n) *
          triebelLizorkinNorm s p q (lpToDist n ∞ v)
      ≤ (ENNReal.ofReal Cp + ENNReal.ofReal Cr) *
          (eLpNorm (u : Torus n → ℂ) ∞ (torusMeasure n) *
              triebelLizorkinNorm s p q (lpToDist n ∞ v) +
           eLpNorm (v : Torus n → ℂ) ∞ (torusMeasure n) *
              triebelLizorkinNorm s p q (lpToDist n ∞ u)) := by
        calc _ = (ENNReal.ofReal Cp + ENNReal.ofReal Cr) *
                (eLpNorm (u : Torus n → ℂ) ∞ (torusMeasure n) *
                  triebelLizorkinNorm s p q (lpToDist n ∞ v)) +
              ENNReal.ofReal Cp * (eLpNorm (v : Torus n → ℂ) ∞ (torusMeasure n) *
                triebelLizorkinNorm s p q (lpToDist n ∞ u)) := by ring
          _ ≤ (ENNReal.ofReal Cp + ENNReal.ofReal Cr) *
                (eLpNorm (u : Torus n → ℂ) ∞ (torusMeasure n) *
                  triebelLizorkinNorm s p q (lpToDist n ∞ v)) +
              (ENNReal.ofReal Cp + ENNReal.ofReal Cr) *
                (eLpNorm (v : Torus n → ℂ) ∞ (torusMeasure n) *
                  triebelLizorkinNorm s p q (lpToDist n ∞ u)) :=
              add_le_add le_rfl (mul_le_mul_left le_self_add _)
          _ = _ := by rw [← mul_add]

/-- **Embedding `F^s_{p,q}(𝕋ⁿ) ↪ L^∞(𝕋ⁿ)`** for `s > n / p`, `1 < p < ∞`, `1 ≤ q ≤ ∞`. -/
theorem triebelLizorkin_embed_lpTop {n : ℕ} {s : ℝ} {p q : ℝ≥0∞}
    (hp : 1 < p) (hpt : p < ⊤) (hq : 1 ≤ q) (hs : (n : ℝ) * p⁻¹.toReal < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicDist n, MemTriebelLizorkin s p q u →
      ∃ f : Lp ℂ ∞ (torusMeasure n),
        lpToDist n ∞ f = u ∧
        eLpNorm (f : Torus n → ℂ) ∞ (torusMeasure n) ≤
          ENNReal.ofReal C * triebelLizorkinNorm s p q u := by
  set σ : ℝ := s - (n : ℝ) * p⁻¹.toReal
  have hσ : 0 < σ := sub_pos.mpr hs
  have hscale_pos : 0 < (besovScaleConst σ 0).toReal :=
    ENNReal.toReal_pos (by
      unfold besovScaleConst
      have hlt : (2 : ℝ) ^ (-(σ : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      exact (ENNReal.ofReal_pos.mpr (by
        rw [sub_zero]; exact div_pos (Real.rpow_pos_of_pos two_pos σ) (sub_pos.mpr hlt))).ne')
      (by unfold besovScaleConst; exact ENNReal.ofReal_ne_top)
  set C : ℝ := (besovScaleConst σ 0).toReal * max 1 (besovSobolevConst n)
  refine ⟨C, mul_pos hscale_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun u hu => ?_⟩
  have h1 : besovNorm s p (max p q) u ≤ triebelLizorkinNorm s p q u :=
    besovNorm_max_le_triebelLizorkinNorm s hp.le hpt.ne hq u
  have h2 : besovNorm σ ∞ (max p q) u ≤
      ENNReal.ofReal (besovSobolevConst n) * besovNorm s p (max p q) u := by
    have h := besovNorm_sobolev_le (n := n) s hp.le (le_top : p ≤ ∞)
      (q := max p q) (le_trans hp.le (le_max_left _ _)) u
    simpa [σ, ENNReal.inv_top] using h
  have h3 : besovNorm 0 ∞ 1 u ≤ besovScaleConst σ 0 * besovNorm σ ∞ (max p q) u :=
    besovNorm_lt_s hσ ∞ (le_trans hp.le (le_max_left _ _)) le_rfl u
  have hB01 : MemBesov 0 ∞ 1 u :=
    (h3.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h1 _)) _)).trans_lt
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu))
  let w : BesovSpace n 0 ∞ 1 := ⟨u, hB01⟩
  let f : Lp ℂ ∞ (torusMeasure n) := besovZeroOneToLp n ∞ w
  refine ⟨f, lpToDist_besovZeroOneToLp w, ?_⟩
  have hf_le : eLpNorm (f : Torus n → ℂ) ∞ (torusMeasure n) ≤ besovNorm 0 ∞ 1 u := by
    have hsum : HasSum (fun k : ℕ =>
        continuousToLp n ∞ (lpBlockSmooth ((k : ℤ) - 1) u).onTorus) f :=
      ((summable_lpBlock_Lp w).1.of_norm).hasSum
    have hnorm : ‖f‖ ≤ ∑' k : ℕ,
        ‖continuousToLp n ∞ (lpBlockSmooth ((k : ℤ) - 1) u).onTorus‖ :=
      le_of_tendsto (tendsto_norm.comp hsum.tendsto_sum_nat)
        (Eventually.of_forall fun N => (norm_sum_le _ _).trans
          ((summable_lpBlock_Lp w).1.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _))
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top f).ne, ← Lp.norm_def]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (summable_lpBlock_Lp w).1,
      besovNorm, besovSeqNorm_one]
    have hts : (∑' k : ℕ, dyadicWeight 0 ((k : ℤ) - 1) *
          eLpNorm (lpBlockFun ((k : ℤ) - 1) u) ∞ (torusMeasure n)) =
        ∑' j : ℤ, dyadicWeight 0 j * eLpNorm (lpBlockFun j u) ∞ (torusMeasure n) := by
      symm
      exact tsum_eq_tsum_of_ne_zero_bij (fun k => (k.1 : ℤ) - 1)
        (fun a b h => Subtype.ext (by dsimp at h; omega))
        (fun j hj => by
          have hj1 : -1 ≤ j := by
            by_contra hlt; push Not at hlt
            exact (Function.mem_support.mp hj) (by simp [dyadicWeight_of_lt hlt])
          refine ⟨⟨(j + 1).toNat, ?_⟩, ?_⟩
          · rw [Function.mem_support]
            have hidx : (((j + 1).toNat : ℕ) : ℤ) - 1 = j := by omega
            rw [hidx]; exact Function.mem_support.mp hj
          · dsimp only; omega)
        (fun _ => rfl)
    rw [← hts]
    refine tsum_le_tsum fun k => ?_
    rw [dyadicWeight_zero_of_ge (by omega), one_mul]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
    exact le_of_eq (eLpNorm_congr_ae
      (continuousToLp_coeFn (p := ∞) (lpBlockSmooth ((k : ℤ) - 1) u).onTorus))
  refine hf_le.trans ?_
  calc besovNorm 0 ∞ 1 u
      ≤ besovScaleConst σ 0 * (ENNReal.ofReal (besovSobolevConst n) *
          triebelLizorkinNorm s p q u) :=
        h3.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h1 _)) _)
    _ ≤ ENNReal.ofReal (besovScaleConst σ 0).toReal *
          (ENNReal.ofReal (max 1 (besovSobolevConst n)) * triebelLizorkinNorm s p q u) := by
        rw [ENNReal.ofReal_toReal (by unfold besovScaleConst; exact ENNReal.ofReal_ne_top)]
        gcongr; exact le_max_right _ _
    _ = ENNReal.ofReal C * triebelLizorkinNorm s p q u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hscale_pos.le]

/-- **Banach-algebra product bound on `F^s_{p,q}(𝕋ⁿ)`** for `s > n / p`, `1 < p < ∞`,
`1 < q ≤ ∞`. -/
theorem triebelLizorkinNorm_algebra_le {n : ℕ} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q)
    (hs : (n : ℝ) * p⁻¹.toReal < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u v : PeriodicDist n),
      MemTriebelLizorkin s p q u → MemTriebelLizorkin s p q v →
      ∃ (fu fv : Lp ℂ ∞ (torusMeasure n)),
        lpToDist n ∞ fu = u ∧ lpToDist n ∞ fv = v ∧
        triebelLizorkinNorm s p q (lpToDist n ∞ (lpMulTop fu fv)) ≤
          ENNReal.ofReal C * triebelLizorkinNorm s p q u * triebelLizorkinNorm s p q v := by
  have hs0 : 0 < s := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg) hs
  obtain ⟨Ce, hCe_pos, hCe⟩ := triebelLizorkin_embed_lpTop hp hpt hq.le hs
  obtain ⟨Ct, hCt_pos, hCt⟩ :=
    triebelLizorkinNorm_moser_tame_product (n := n) hs0 (p := p) (q := q) hp hpt hq
  refine ⟨2 * Ct * Ce, by positivity, fun u v hu hv => ?_⟩
  obtain ⟨fu, hfu, hfu_bd⟩ := hCe u hu
  obtain ⟨fv, hfv, hfv_bd⟩ := hCe v hv
  refine ⟨fu, fv, hfu, hfv, ?_⟩
  have hm := hCt fu fv (hfu.symm ▸ hu) (hfv.symm ▸ hv)
  rw [hfu, hfv] at hm
  refine hm.trans ?_
  calc ENNReal.ofReal Ct *
          (eLpNorm (fu : Torus n → ℂ) ∞ (torusMeasure n) * triebelLizorkinNorm s p q v +
           eLpNorm (fv : Torus n → ℂ) ∞ (torusMeasure n) * triebelLizorkinNorm s p q u)
      ≤ ENNReal.ofReal Ct *
          ((ENNReal.ofReal Ce * triebelLizorkinNorm s p q u) * triebelLizorkinNorm s p q v +
           (ENNReal.ofReal Ce * triebelLizorkinNorm s p q v) * triebelLizorkinNorm s p q u) := by
        gcongr
    _ = ENNReal.ofReal (2 * Ct * Ce) * triebelLizorkinNorm s p q u *
          triebelLizorkinNorm s p q v := by
        rw [show ENNReal.ofReal (2 * Ct * Ce) = 2 * ENNReal.ofReal Ct * ENNReal.ofReal Ce by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]]; ring

end BonyTriebelLizorkin

end BotgeAnalysis3Lean.Paradifferential
