/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.TriebelLizorkin.JawerthFrankeCore

/-!
# Franke Embedding and `q`-Independent Triebel–Lizorkin Sobolev Embeddings on `𝕋ⁿ`

Completes Parts (2) and (3) of **Theorem 3.3** (`thm:book-scale-identifications` in the monograph):

1. **Franke embedding** (`1 < p₁ < p₂ < ∞`, `1 < q₂ ≤ ∞`, `s₁ - n/p₁ = s₂ - n/p₂`):
   `B^{s₁}_{p₁,p₂}(𝕋ⁿ) ↪ F^{s₂}_{p₂,q₂}(𝕋ⁿ)`, proved by finite-window explicit Hölder dual
   norming, Fefferman–Stein vector-valued Littlewood–Paley boundedness (`tl_lpBlock_seq_le`),
   Jawerth embedding on the dual pair, and Besov duality (`Besov.BesovDualityCore`).
2. **`q`-independent Sobolev embedding** (`1 < p₁ < p₂ < ∞`, `1 < q₁, q₂ ≤ ∞`,
   `s₁ - n/p₁ = s₂ - n/p₂`):
   `F^{s₁}_{p₁,q₁}(𝕋ⁿ) ↪ F^{s₂}_{p₂,q₂}(𝕋ⁿ)`, obtained by chaining Jawerth, `ℓ^{p₁} ↪ ℓ^{p₂}`,
   and Franke through an intermediate exponent `p_m ∈ (p₁, p₂)`.
3. Bundled theorem `thm_jawerth_franke_embeddings` combining Minkowski comparisons, diagonal
   equality `F^s_{p,p} = B^s_{p,p}`, Jawerth, Franke, and `q`-independent Sobolev embeddings.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-! ### Part 4: Franke embedding `B^{s₁}_{p₁,p₂}(𝕋ⁿ) ↪ F^{s₂}_{p₂,q₂}(𝕋ⁿ)` -/

/-- Exact Besov pairing of a single dyadic block `Δ_j w` with any `u ∈ 𝒟'(𝕋ⁿ)`:
`besovPair (lpBlock j w) u = u (lpBlockSmooth j w)`. -/
private theorem besovPair_lpBlock {n : ℕ} {j : ℤ} (hj : -1 ≤ j) (w u : PeriodicDist n) :
    besovPair (lpBlock j w) u = u (lpBlockSmooth j w) := by
  unfold besovPair
  have hsymm : ∀ ℓ : ℤ, (lpBlock j w) (lpBlockSmooth ℓ u) = u (lpBlockSmooth ℓ (lpBlock j w)) :=
    fun ℓ => apply_lpBlockSmooth_symm ℓ (lpBlock j w) u
  simp_rw [hsymm]
  rw [tsum_eq_sum (s := Finset.Icc (j - 1) (j + 1)) fun ℓ hℓ => by
    have h2 : 2 ≤ |ℓ - j| := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hℓ
      rcases hℓ with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    rw [lpBlockSmooth_lpBlock_eq_zero h2, apply_zero_smooth]]
  change (∑ ℓ ∈ Finset.Icc (j - 1) (j + 1), u.toLinearMap (lpBlockSmooth ℓ (lpBlock j w))) =
    u.toLinearMap (lpBlockSmooth j w)
  rw [← map_sum, ← lpBlockSmooth_eq_sum_neighbors hj w]

/-- Finite-`q₂` Franke embedding norm inequality (`1 < p₁ < p₂ < ∞`, `1 < q₂ < ∞`,
`s₁ - n/p₁ = s₂ - n/p₂`): `‖u‖_{F^{s₂}_{p₂, q₂}} ≤ C · ‖u‖_{B^{s₁}_{p₁, p₂}}`. -/
private theorem franke_embedding_norm_le_finite_q {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ q₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤) (hq₂ : 1 < q₂) (hq₂t : q₂ < ⊤)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicDist n,
      triebelLizorkinNorm s₂ p₂ q₂ u ≤ ENNReal.ofReal C * besovNorm s₁ p₁ p₂ u := by
  have hp₁_ne0 : p₁ ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hp₁_top : p₁ ≠ ⊤ := (hp₁₂.trans hp₂).ne
  have hp₂_gt1 : 1 < p₂ := hp₁.trans hp₁₂
  have hp₂_ne0 : p₂ ≠ 0 := (zero_lt_one.trans hp₂_gt1).ne'
  have hp₂_top : p₂ ≠ ⊤ := hp₂.ne
  have hq₂_ne0 : q₂ ≠ 0 := (zero_lt_one.trans hq₂).ne'
  have hq₂_top : q₂ ≠ ⊤ := hq₂t.ne
  set p₁' : ℝ≥0∞ := (1 - p₁⁻¹)⁻¹
  set p₂' : ℝ≥0∞ := (1 - p₂⁻¹)⁻¹
  set q₂' : ℝ≥0∞ := (1 - q₂⁻¹)⁻¹
  have hconj : ∀ {r : ℝ≥0∞}, 1 < r → r < ⊤ →
      1 < (1 - r⁻¹)⁻¹ ∧ (1 - r⁻¹)⁻¹ < ⊤ ∧ ((1 - r⁻¹)⁻¹)⁻¹ + r⁻¹ = 1 := fun {r} hr hrt => by
    have hinv_lt1 : r⁻¹ < 1 := ENNReal.inv_lt_one.mpr hr
    have hinv_pos : 0 < r⁻¹ := ENNReal.inv_pos.mpr hrt.ne
    have hsub_pos : 0 < 1 - r⁻¹ := tsub_pos_of_lt hinv_lt1
    have hsub_lt1 : 1 - r⁻¹ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hinv_pos.ne'
    refine ⟨ENNReal.one_lt_inv.mpr hsub_lt1,
      ENNReal.inv_lt_top.mpr hsub_pos, ?_⟩
    rw [inv_inv]
    exact tsub_add_cancel_of_le hinv_lt1.le
  obtain ⟨hp₁'_gt, hp₁'_lt, hpp₁⟩ := hconj hp₁ (hp₁₂.trans hp₂)
  obtain ⟨hp₂'_gt, hp₂'_lt, hpp₂⟩ := hconj hp₂_gt1 hp₂
  obtain ⟨hq₂'_gt, hq₂'_lt, hqq₂⟩ := hconj hq₂ hq₂t
  have hp₂'_ne : p₂' ≠ ⊤ := hp₂'_lt.ne
  have hq₂'_ne : q₂' ≠ ⊤ := hq₂'_lt.ne
  have hpp₂' : p₂'⁻¹ + p₂⁻¹ = 1 := hpp₂
  have hqq₂' : q₂'⁻¹ + q₂⁻¹ = 1 := hqq₂
  have hp₂₁' : p₂' < p₁' := by
    have hinv_lt : p₂⁻¹ < p₁⁻¹ := ENNReal.inv_lt_inv.mpr hp₁₂
    have hsub_ne1 : 1 - p₁⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hsub_ne2 : 1 - p₂⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have h1 : 1 - p₁⁻¹ < 1 - p₂⁻¹ := by
      rw [← ENNReal.toReal_lt_toReal hsub_ne1 hsub_ne2,
        ENNReal.toReal_sub_of_le (ENNReal.inv_lt_one.mpr hp₁).le ENNReal.one_ne_top,
        ENNReal.toReal_sub_of_le (ENNReal.inv_lt_one.mpr hp₂_gt1).le ENNReal.one_ne_top]
      have hinv_r := (ENNReal.toReal_lt_toReal (ENNReal.inv_lt_one.mpr hp₂_gt1).ne_top
        (ENNReal.inv_lt_one.mpr hp₁).ne_top).mpr hinv_lt
      linarith
    exact ENNReal.inv_lt_inv.mpr h1
  have hscale_dual : (-s₂) - (n : ℝ) * p₂'⁻¹.toReal = (-s₁) - (n : ℝ) * p₁'⁻¹.toReal := by
    have h1 : p₁'⁻¹.toReal + p₁⁻¹.toReal = 1 := by
      have := congrArg ENNReal.toReal hpp₁
      rwa [ENNReal.toReal_add (ENNReal.inv_lt_one.mpr hp₁'_gt).ne_top
        (ENNReal.inv_lt_one.mpr hp₁).ne_top, ENNReal.toReal_one] at this
    have h2 : p₂'⁻¹.toReal + p₂⁻¹.toReal = 1 := by
      have := congrArg ENNReal.toReal hpp₂
      rwa [ENNReal.toReal_add (ENNReal.inv_lt_one.mpr hp₂'_gt).ne_top
        (ENNReal.inv_lt_one.mpr hp₂_gt1).ne_top, ENNReal.toReal_one] at this
    nlinarith
  obtain ⟨C_J, hCJ_pos, hJawerth⟩ := jawerth_embedding_norm_le hp₂'_gt hp₂₁' hp₁'_lt hscale_dual
  have : Fact (1 ≤ p₂') := ⟨hp₂'_gt.le⟩
  obtain ⟨C_LP, hCLP_pos, hLP_seq⟩ := tl_lpBlock_seq_le (n := n) hp₂'_gt hp₂'_lt hq₂'_gt
  set rp : ℝ := p₂.toReal
  set rq : ℝ := q₂.toReal
  set rp' : ℝ := p₂'.toReal
  set rq' : ℝ := q₂'.toReal
  have hrp_gt : 1 < rp := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₂_top).mpr hp₂_gt1
    simpa only [ENNReal.toReal_one] using this
  have hrq_gt : 1 < rq := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq₂_top).mpr hq₂
    simpa only [ENNReal.toReal_one] using this
  have hrp'_gt : 1 < rp' := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₂'_lt.ne).mpr hp₂'_gt
    simpa only [ENNReal.toReal_one] using this
  have hrq'_gt : 1 < rq' := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq₂'_lt.ne).mpr hq₂'_gt
    simpa only [ENNReal.toReal_one] using this
  have hrp_pos : 0 < rp := zero_lt_one.trans hrp_gt
  have hrq_pos : 0 < rq := zero_lt_one.trans hrq_gt
  have hrp'_pos : 0 < rp' := zero_lt_one.trans hrp'_gt
  have hrq'_pos : 0 < rq' := zero_lt_one.trans hrq'_gt
  have hrp_conj : 1 / rp' + 1 / rp = 1 := by
    have := congrArg ENNReal.toReal hpp₂'
    rw [ENNReal.toReal_add (ENNReal.inv_lt_one.mpr hp₂'_gt).ne_top
      (ENNReal.inv_lt_one.mpr hp₂_gt1).ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv p₂', ENNReal.toReal_inv p₂] at this
    rw [one_div, one_div]; exact this
  have hrq_conj : 1 / rq' + 1 / rq = 1 := by
    have := congrArg ENNReal.toReal hqq₂'
    rw [ENNReal.toReal_add (ENNReal.inv_lt_one.mpr hq₂'_gt).ne_top
      (ENNReal.inv_lt_one.mpr hq₂).ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv q₂', ENNReal.toReal_inv q₂] at this
    rw [one_div, one_div]; exact this
  have hrp_mul : (rp - 1) * rp' = rp := by
    have : rp'⁻¹ + rp⁻¹ = 1 := by simpa [one_div] using hrp_conj
    field_simp [hrp_pos.ne', hrp'_pos.ne'] at this ⊢; linarith
  have hrq_mul : (rq - 1) * rq' = rq := by
    have : rq'⁻¹ + rq⁻¹ = 1 := by simpa [one_div] using hrq_conj
    field_simp [hrq_pos.ne', hrq'_pos.ne'] at this ⊢; linarith
  set C_tot : ℝ := (besovPairConst s₁).toReal * C_J * (3 * (2 : ℝ) ^ |s₂| * C_LP ^ 2)
  have hpair_pos : 0 < (besovPairConst s₁).toReal := by
    unfold besovPairConst besovBandedConst
    rw [ENNReal.toReal_ofReal (by positivity)]; positivity
  have hCtot_pos : 0 < C_tot := by positivity
  have hCtot_enn : ENNReal.ofReal C_tot =
      besovPairConst s₁ * ENNReal.ofReal C_J *
        (3 * ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * ENNReal.ofReal C_LP ^ 2) := by
    dsimp only [C_tot]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (besovPairConst_ne_top s₁),
      ENNReal.ofReal_pow hCLP_pos.le, ENNReal.ofReal_ofNat]
  refine ⟨C_tot, hCtot_pos, fun u => ?_⟩
  have htrunc : ∀ N : ℕ,
      (∫⁻ x, (∑ k ∈ Finset.range N,
          (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq)
        ∂(torusMeasure n)) ^ (1 / rp) ≤
        ENNReal.ofReal C_tot * besovNorm s₁ p₁ p₂ u := fun N => by
    let a : ℕ → Torus n → ℝ := fun k x =>
      (dyadicWeight s₂ (dyadicIdx k)).toReal * ‖lpBlockFun (dyadicIdx k) u x‖
    have ha_nn : ∀ k x, 0 ≤ a k x := fun k x =>
      mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
    have ha_cont : ∀ k, Continuous (a k) := fun k =>
      continuous_const.mul (lpBlockFun_continuous (dyadicIdx k) u).norm
    let S : Torus n → ℝ := fun x => (∑ k ∈ Finset.range N, a k x ^ rq) ^ (1 / rq)
    have hS_nn : ∀ x, 0 ≤ S x := fun x =>
      Real.rpow_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (ha_nn k x) rq) _
    have hS_cont : Continuous S := by
      refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
      have hcs : ∀ F : Finset ℕ, Continuous fun x : Torus n => ∑ k ∈ F, a k x ^ rq := fun F => by
        induction F using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert k s hk ih =>
          simp_rw [Finset.sum_insert hk]
          exact ((ha_cont k).rpow_const fun _ => Or.inr hrq_pos.le).add ih
      exact hcs (Finset.range N)
    have hS_rpow_eq : ∀ x, ENNReal.ofReal (S x ^ rp) =
        (∑ k ∈ Finset.range N,
          (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq) :=
      fun x => by
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, a k x ^ rq :=
          Finset.sum_nonneg fun k _ => Real.rpow_nonneg (ha_nn k x) rq
        dsimp only [S]
        rw [← Real.rpow_mul hsum_nn, one_div_mul_eq_div,
          ← ENNReal.ofReal_rpow_of_nonneg hsum_nn (div_nonneg hrp_pos.le hrq_pos.le),
          ENNReal.ofReal_sum_of_nonneg fun k _ => Real.rpow_nonneg (ha_nn k x) rq]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (ha_nn k x) hrq_pos.le]
        dsimp only [a]
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (dyadicWeight_ne_top s₂ _), ofReal_norm]
    set MN : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal (S x ^ rp) ∂(torusMeasure n)) ^ (1 / rp)
    rw [show (∫⁻ x, (∑ k ∈ Finset.range N,
          (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq)
        ∂(torusMeasure n)) ^ (1 / rp) = MN by
      dsimp only [MN]; congr 1; exact lintegral_congr fun x => (hS_rpow_eq x).symm]
    by_cases hMN0 : MN = 0
    · rw [hMN0]; exact zero_le
    have hMN_ne_top : MN ≠ ⊤ := by
      have hSr_cont : Continuous (fun x => S x ^ rp) :=
        hS_cont.rpow_const fun _ => Or.inr hrp_pos.le
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hSr_cont.continuousOn
      have hint_ne : (∫⁻ x, ENNReal.ofReal (S x ^ rp) ∂(torusMeasure n)) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (by simp : ENNReal.ofReal B * 1 ≠ ⊤) ?_
        calc ∫⁻ x, ENNReal.ofReal (S x ^ rp) ∂(torusMeasure n)
            ≤ ∫⁻ _x, ENNReal.ofReal B ∂(torusMeasure n) := lintegral_mono fun x =>
              ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hB x (mem_univ x)))
          _ = ENNReal.ofReal B * 1 := by rw [lintegral_const, measure_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hint_ne
    let g : ℕ → Torus n → ℂ := fun k x =>
      if k < N ∧ a k x ≠ 0 then
        ((S x ^ (rp - rq) * a k x ^ (rq - 1) : ℝ) : ℂ) * phase (lpBlockFun (dyadicIdx k) u x)
      else 0
    have hphase_meas : Measurable (phase : ℂ → ℂ) := by
      unfold phase
      exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
        (Complex.continuous_conj.measurable.div
          (Complex.continuous_ofReal.comp continuous_norm).measurable)
    have hg_meas : ∀ k, Measurable (g k) := fun k => by
      dsimp only [g]
      have hcond : MeasurableSet {x : Torus n | k < N ∧ a k x ≠ 0} :=
        (MeasurableSet.const _).inter
          (measurableSet_eq_fun (ha_cont k).measurable measurable_const).compl
      exact Measurable.ite hcond
        ((Complex.continuous_ofReal.measurable.comp
          ((hS_cont.measurable.pow_const (rp - rq)).mul
            ((ha_cont k).measurable.pow_const (rq - 1)))).mul
          (hphase_meas.comp (lpBlockFun_continuous (dyadicIdx k) u).measurable))
        measurable_const
    have hg_le_S : ∀ k x, ‖g k x‖ ≤ S x ^ (rp - 1) := fun k x => by
      dsimp only [g]
      split_ifs with hcond
      · have hkN : k ∈ Finset.range N := Finset.mem_range.mpr hcond.1
        have ha_pos : 0 < a k x := lt_of_le_of_ne (ha_nn k x) (Ne.symm hcond.2)
        have ha_le_S : a k x ≤ S x := by
          have h1 : a k x ^ rq ≤ ∑ i ∈ Finset.range N, a i x ^ rq :=
            Finset.single_le_sum (fun i _ => Real.rpow_nonneg (ha_nn i x) rq) hkN
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg ha_pos.le rq) h1
            (one_div_nonneg.mpr hrq_pos.le)
          rwa [← Real.rpow_mul ha_pos.le, mul_one_div_cancel hrq_pos.ne', Real.rpow_one] at h2
        have hS_pos : 0 < S x := ha_pos.trans_le ha_le_S
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg ha_pos.le _))]
        calc S x ^ (rp - rq) * a k x ^ (rq - 1) * ‖phase (lpBlockFun (dyadicIdx k) u x)‖
            ≤ S x ^ (rp - rq) * a k x ^ (rq - 1) * 1 :=
              mul_le_mul_of_nonneg_left (norm_phase_le _) (by positivity)
          _ = S x ^ (rp - rq) * a k x ^ (rq - 1) := mul_one _
          _ ≤ S x ^ (rp - rq) * S x ^ (rq - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow ha_pos.le ha_le_S (sub_nonneg.mpr hrq_gt.le)) (by positivity)
          _ = S x ^ (rp - 1) := by rw [← Real.rpow_add hS_pos]; congr 1; ring
      · rw [norm_zero]; exact Real.rpow_nonneg (hS_nn x) _
    have hg_mem : ∀ k, MemLp (g k) p₂' (torusMeasure n) := fun k => by
      have hSr_cont : Continuous (fun x => S x ^ (rp - 1)) :=
        hS_cont.rpow_const fun _ => Or.inr (sub_nonneg.mpr hrp_gt.le)
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hSr_cont.continuousOn
      exact MemLp.of_bound (hg_meas k).aestronglyMeasurable B (Eventually.of_forall fun x =>
        (hg_le_S k x).trans ((le_abs_self _).trans (by simpa using hB x (mem_univ x))))
    have hg_lq_le : ∀ x : Torus n,
        lqSeqNormENN q₂' (fun k => ‖g k x‖ₑ) ≤ ENNReal.ofReal (S x ^ (rp - 1)) := fun x => by
      unfold lqSeqNormENN
      simp only [hq₂'_ne, ↓reduceIte]
      have hsum_le : ∑' k : ℕ, ‖g k x‖ₑ ^ rq' ≤ ENNReal.ofReal ((S x ^ (rp - 1)) ^ rq') := by
        rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
          have hnot : ¬ (k < N ∧ a k x ≠ 0) := fun h => hk (Finset.mem_range.mpr h.1)
          simp [g, hnot, ENNReal.zero_rpow_of_pos hrq'_pos]]
        by_cases hS0 : S x = 0
        · have ha0 : ∀ k ∈ Finset.range N, a k x = 0 := fun k hk => by
            have h1 : a k x ^ rq ≤ ∑ i ∈ Finset.range N, a i x ^ rq :=
              Finset.single_le_sum (fun i _ => Real.rpow_nonneg (ha_nn i x) rq) hk
            have hsum0 : ∑ i ∈ Finset.range N, a i x ^ rq = 0 := by
              have h2 := congrArg (· ^ rq) hS0
              dsimp only [S] at h2
              rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha_nn i x) rq),
                one_div_mul_cancel hrq_pos.ne', Real.rpow_one,
                Real.zero_rpow hrq_pos.ne'] at h2
              exact h2
            have ha_le0 : a k x ^ rq ≤ 0 := h1.trans_eq hsum0
            have ha_eq0 : a k x ^ rq = 0 := le_antisymm ha_le0 (Real.rpow_nonneg (ha_nn k x) rq)
            by_contra hne
            exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (ha_nn k x) (Ne.symm hne)) rq).ne' ha_eq0
          have hzero : ∑ k ∈ Finset.range N, ‖g k x‖ₑ ^ rq' = 0 :=
            Finset.sum_eq_zero fun k hk => by
              simp [g, ha0 k hk, ENNReal.zero_rpow_of_pos hrq'_pos]
          rw [hzero]; exact zero_le
        · have hS_pos : 0 < S x := lt_of_le_of_ne (hS_nn x) (Ne.symm hS0)
          have hterm : ∀ k ∈ Finset.range N,
              ‖g k x‖ₑ ^ rq' ≤ ENNReal.ofReal (S x ^ ((rp - rq) * rq') * a k x ^ rq) :=
            fun k hk => by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrq'_pos.le]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [g]
              split_ifs with hcond
              · have ha_pos : 0 < a k x := lt_of_le_of_ne (ha_nn k x) (Ne.symm hcond.2)
                have hnorm : ‖((S x ^ (rp - rq) * a k x ^ (rq - 1) : ℝ) : ℂ) *
                    phase (lpBlockFun (dyadicIdx k) u x)‖ ≤
                    S x ^ (rp - rq) * a k x ^ (rq - 1) := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                  exact mul_le_of_le_one_right (by positivity) (norm_phase_le _)
                calc _ ≤ (S x ^ (rp - rq) * a k x ^ (rq - 1)) ^ rq' :=
                      Real.rpow_le_rpow (norm_nonneg _) hnorm hrq'_pos.le
                  _ = (S x ^ (rp - rq)) ^ rq' * (a k x ^ (rq - 1)) ^ rq' :=
                      Real.mul_rpow (by positivity) (by positivity)
                  _ = S x ^ ((rp - rq) * rq') * a k x ^ rq := by
                      rw [← Real.rpow_mul hS_pos.le, ← Real.rpow_mul ha_pos.le, hrq_mul]
              · rw [norm_zero, Real.zero_rpow hrq'_pos.ne']
                exact mul_nonneg (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg (ha_nn k x) rq)
          calc ∑ k ∈ Finset.range N, ‖g k x‖ₑ ^ rq'
              ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (S x ^ ((rp - rq) * rq') * a k x ^ rq) :=
                Finset.sum_le_sum hterm
            _ = ENNReal.ofReal (∑ k ∈ Finset.range N, S x ^ ((rp - rq) * rq') * a k x ^ rq) :=
                (ENNReal.ofReal_sum_of_nonneg fun k _ =>
                  mul_nonneg (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg (ha_nn k x) rq)).symm
            _ = ENNReal.ofReal ((S x ^ (rp - 1)) ^ rq') := by
                congr 1
                rw [← Finset.mul_sum]
                have hsum_S : ∑ k ∈ Finset.range N, a k x ^ rq = S x ^ rq := by
                  dsimp only [S]
                  rw [← Real.rpow_mul
                      (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (ha_nn k x) rq),
                    one_div_mul_cancel hrq_pos.ne', Real.rpow_one]
                rw [hsum_S, ← Real.rpow_add hS_pos, ← Real.rpow_mul hS_pos.le]
                congr 1
                have : (rp - rq) * rq' + rq = (rp - 1) * rq' := by nlinarith [hrq_mul]
                exact this
      calc (∑' k : ℕ, ‖g k x‖ₑ ^ rq') ^ (1 / rq')
          ≤ ENNReal.ofReal ((S x ^ (rp - 1)) ^ rq') ^ (1 / rq') :=
            ENNReal.rpow_le_rpow hsum_le (by positivity)
        _ = ENNReal.ofReal (S x ^ (rp - 1)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg
                (Real.rpow_nonneg (Real.rpow_nonneg (hS_nn x) _) _) (by positivity),
              ← Real.rpow_mul (Real.rpow_nonneg (hS_nn x) _),
              mul_one_div_cancel hrq'_pos.ne', Real.rpow_one]
    have hg_lplq_le : (∫⁻ x, lqSeqNormENN q₂' (fun k => ‖g k x‖ₑ) ^ rp' ∂(torusMeasure n)) ^
        (1 / rp') ≤ MN ^ (rp - 1) := by
      have hint_le : ∫⁻ x, lqSeqNormENN q₂' (fun k => ‖g k x‖ₑ) ^ rp' ∂(torusMeasure n) ≤
          ∫⁻ x, ENNReal.ofReal (S x ^ rp) ∂(torusMeasure n) := by
        refine lintegral_mono fun x => ?_
        calc lqSeqNormENN q₂' (fun k => ‖g k x‖ₑ) ^ rp'
            ≤ ENNReal.ofReal (S x ^ (rp - 1)) ^ rp' := ENNReal.rpow_le_rpow (hg_lq_le x) hrp'_pos.le
          _ = ENNReal.ofReal (S x ^ rp) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hS_nn x) _) hrp'_pos.le,
                ← Real.rpow_mul (hS_nn x), hrp_mul]
      calc _ ≤ (∫⁻ x, ENNReal.ofReal (S x ^ rp) ∂(torusMeasure n)) ^ (1 / rp') :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ = MN ^ (rp - 1) := by
            dsimp only [MN]
            rw [← ENNReal.rpow_mul]
            congr 1
            have : (1 / rp) * (rp - 1) = 1 / rp' := by
              field_simp [hrp_pos.ne', hrp'_pos.ne']
              linarith [hrp_mul]
            exact this.symm
    let G : ℕ → Lp ℂ p₂' (torusMeasure n) := fun k => (hg_mem k).toLp (g k)
    let v : PeriodicDist n := ∑ k ∈ Finset.range N,
      ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) • lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))
    -- Step 1: Bound `‖v‖_{F^{-s₂}_{p₂', q₂'}}` using `hLP_seq` twice!
    let h : ℕ → Torus n → ℂ := fun k =>
      if k < N then lpBlockFun (dyadicIdx k) (lpToDist n p₂' (G k)) else 0
    have hh_meas : ∀ k, Measurable (h k) := fun k => by
      dsimp only [h]; split_ifs
      · exact (lpBlockFun_continuous _ _).measurable
      · exact measurable_const
    have hh_mem : ∀ k, MemLp (h k) p₂' (torusMeasure n) := fun k => by
      dsimp only [h]; split_ifs
      · exact (lpBlockFun_continuous _ _).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact MemLp.zero
    have hh_norm : (∫⁻ x, lqSeqNormENN q₂' (fun k => ‖h k x‖ₑ) ^ rp' ∂(torusMeasure n)) ^
        (1 / rp') ≤ ENNReal.ofReal C_LP * MN ^ (rp - 1) := by
      have h1 : (∫⁻ x, lqSeqNormENN q₂' (fun k => ‖h k x‖ₑ) ^ rp' ∂(torusMeasure n)) ^ (1 / rp') ≤
          (∫⁻ x, lqSeqNormENN q₂' (fun k =>
            ‖lpBlockFun (dyadicIdx k) (lpToDist n p₂' (G k)) x‖ₑ) ^ rp' ∂(torusMeasure n)) ^
            (1 / rp') := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow
          (lqSeqNormENN_mono' hq₂'_gt.le fun k => ?_) hrp'_pos.le) (by positivity)
        dsimp only [h]; split_ifs
        · exact le_rfl
        · simp
      exact h1.trans ((hLP_seq dyadicIdx g hg_meas hg_mem).trans (mul_le_mul_right hg_lplq_le _))
    have hv_tl_le : triebelLizorkinNorm (-s₂) p₂' q₂' v ≤
        (3 * ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * ENNReal.ofReal C_LP ^ 2) * MN ^ (rp - 1) := by
      -- For each shift d ∈ {-1, 0, 1}, define shifted sequence `hShift d m`
      let hShift : Fin 3 → ℕ → Torus n → ℂ := fun d m =>
        match d with
        | ⟨0, _⟩ => if m = 0 then 0 else h (m - 1)
        | ⟨1, _⟩ => h m
        | ⟨2, _⟩ => h (m + 1)
      have hhS_meas : ∀ d m, Measurable (hShift d m) := fun d m => by
        fin_cases d
        · dsimp [hShift]; split_ifs
          · exact measurable_const
          · exact hh_meas _
        · exact hh_meas m
        · exact hh_meas (m + 1)
      have hhS_mem : ∀ d m, MemLp (hShift d m) p₂' (torusMeasure n) := fun d m => by
        fin_cases d
        · dsimp [hShift]; split_ifs
          · exact MemLp.zero
          · exact hh_mem _
        · exact hh_mem m
        · exact hh_mem (m + 1)
      have hhS_norm : ∀ d : Fin 3,
          (∫⁻ x, lqSeqNormENN q₂' (fun m => ‖hShift d m x‖ₑ) ^ rp' ∂(torusMeasure n)) ^ (1 / rp') ≤
          (∫⁻ x, lqSeqNormENN q₂' (fun k => ‖h k x‖ₑ) ^ rp' ∂(torusMeasure n)) ^ (1 / rp') := by
        intro d
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hrp'_pos.le)
          (by positivity)
        unfold lqSeqNormENN; simp only [hq₂'_ne, ↓reduceIte]
        refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hrq'_pos.le)
        fin_cases d
        · rw [tsum_eq_add_tsum_ite (0 : ℕ)]
          have h0 : ‖hShift ⟨0, by omega⟩ 0 x‖ₑ ^ rq' = 0 := by
            simp [hShift, ENNReal.zero_rpow_of_pos hrq'_pos]
          rw [h0, zero_add]
          let e : ℕ ≃ {m : ℕ // m ≠ 0} :=
            { toFun := fun k => ⟨k + 1, Nat.succ_ne_zero k⟩
              invFun := fun m => m.1 - 1
              left_inv := fun k => Nat.add_sub_cancel k 1
              right_inv := fun m => Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero m.2)) }
          refine le_of_eq ?_
          calc _
              = ∑' m : ℕ, Set.indicator {m : ℕ | m ≠ 0}
                  (fun m => ‖hShift ⟨0, by omega⟩ m x‖ₑ ^ rq') m :=
                tsum_congr fun m => by by_cases hm : m = 0 <;> simp [hm]; rfl
            _ = ∑' m : {m : ℕ // m ≠ 0}, ‖hShift ⟨0, by omega⟩ m.1 x‖ₑ ^ rq' :=
                (tsum_subtype {m : ℕ | m ≠ 0} (fun m => ‖hShift ⟨0, by omega⟩ m x‖ₑ ^ rq')).symm
            _ = ∑' k : ℕ, ‖hShift ⟨0, by omega⟩ (k + 1) x‖ₑ ^ rq' :=
                (Equiv.tsum_eq e (fun m => ‖hShift ⟨0, by omega⟩ m.1 x‖ₑ ^ rq')).symm
            _ = ∑' k : ℕ, ‖h k x‖ₑ ^ rq' :=
                tsum_congr fun k => by simp [hShift]
        · exact le_rfl
        · calc ∑' m : ℕ, ‖hShift ⟨2, by omega⟩ m x‖ₑ ^ rq'
              = ∑' m : Set.range Nat.succ, ‖h m.1 x‖ₑ ^ rq' :=
                (Equiv.ofInjective Nat.succ Nat.succ_injective).tsum_eq
                  (fun m => ‖h m.1 x‖ₑ ^ rq')
            _ = ∑' m : ℕ, Set.indicator (Set.range Nat.succ) (fun m => ‖h m x‖ₑ ^ rq') m :=
                tsum_subtype (Set.range Nat.succ) (fun m => ‖h m x‖ₑ ^ rq')
            _ ≤ ∑' m : ℕ, ‖h m x‖ₑ ^ rq' := tsum_le_tsum fun m => Set.indicator_le_self _ _ m
      have hblock_v : ∀ m : ℕ, ∀ x : Torus n,
          dyadicWeight (-s₂) (dyadicIdx m) * ‖lpBlockFun (dyadicIdx m) v x‖ₑ ≤
            ENNReal.ofReal ((2 : ℝ) ^ |s₂|) *
              ∑ d : Fin 3, ‖lpBlockFun (dyadicIdx m)
                (lpToDist n p₂' ((hhS_mem d m).toLp (hShift d m))) x‖ₑ := fun m x => by
        have hlp_sum : lpBlockFun (dyadicIdx m) v x =
            ∑ k ∈ Finset.range N, ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              lpBlockFun (dyadicIdx m) (lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))) x := by
          dsimp only [v]; rw [lpBlockFun_finset_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun k _ => by rw [lpBlockFun_smul]; rfl
        have htoDist_h : ∀ k : ℕ, k < N →
            lpToDist n p₂' ((hh_mem k).toLp (h k)) = lpBlock (dyadicIdx k) (lpToDist n p₂' (G k)) :=
          fun k hk => by
            rw [lpBlock, LinearMap.comp_apply, ← lpToDist_comp_smoothToLp n p₂']
            congr 1; apply Lp.ext
            filter_upwards [(hh_mem k).coeFn_toLp,
              ContinuousMap.coeFn_toLp (p := p₂') (𝕜 := ℂ) (torusMeasure n)
                (lpBlockSmooth (dyadicIdx k) (lpToDist n p₂' (G k))).onTorus] with t ht1 ht2
            change ((hh_mem k).toLp (h k) : Torus n → ℂ) t =
              (ContinuousMap.toLp p₂' (torusMeasure n) ℂ
                (lpBlockSmooth (dyadicIdx k) (lpToDist n p₂' (G k))).onTorus : Torus n → ℂ) t
            rw [ht1, ht2]; simp [h, hk, lpBlockFun]
        have hwt_ratio : ∀ k : ℕ, |dyadicIdx k - dyadicIdx m| ≤ 1 →
            dyadicWeight (-s₂) (dyadicIdx m) * dyadicWeight s₂ (dyadicIdx k) ≤
              ENNReal.ofReal ((2 : ℝ) ^ |s₂|) := fun k hkm => by
          rw [dyadicWeight_of_ge (dyadicIdx_ge m), dyadicWeight_of_ge (dyadicIdx_ge k),
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          have hdiff : ((dyadicIdx m : ℝ) * -s₂ + (dyadicIdx k : ℝ) * s₂) =
              ((dyadicIdx k - dyadicIdx m : ℤ) : ℝ) * s₂ := by push_cast; ring
          rw [hdiff]
          have habs : |((dyadicIdx k - dyadicIdx m : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hkm
          calc ((dyadicIdx k - dyadicIdx m : ℤ) : ℝ) * s₂
              ≤ |((dyadicIdx k - dyadicIdx m : ℤ) : ℝ) * s₂| := le_abs_self _
            _ = |((dyadicIdx k - dyadicIdx m : ℤ) : ℝ)| * |s₂| := abs_mul _ _
            _ ≤ 1 * |s₂| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
            _ = |s₂| := one_mul _
        rw [hlp_sum]
        have htri : ‖∑ k ∈ Finset.range N, ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              lpBlockFun (dyadicIdx m) (lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))) x‖ₑ ≤
            ∑ k ∈ Finset.range N, dyadicWeight s₂ (dyadicIdx k) *
              ‖lpBlockFun (dyadicIdx m) (lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))) x‖ₑ := by
          refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (dyadicWeight_ne_top s₂ _)]
        calc _
            ≤ dyadicWeight (-s₂) (dyadicIdx m) * ∑ k ∈ Finset.range N,
                dyadicWeight s₂ (dyadicIdx k) *
                  ‖lpBlockFun (dyadicIdx m) (lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))) x‖ₑ :=
              mul_le_mul_right htri _
          _ = ∑ k ∈ Finset.range N,
                (dyadicWeight (-s₂) (dyadicIdx m) * dyadicWeight s₂ (dyadicIdx k)) *
                  ‖lpBlockFun (dyadicIdx m) (lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))) x‖ₑ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ ∑ k ∈ Finset.range N,
                if |dyadicIdx k - dyadicIdx m| ≤ 1 then
                  ENNReal.ofReal ((2 : ℝ) ^ |s₂|) *
                    ‖lpBlockFun (dyadicIdx m) (lpToDist n p₂' ((hh_mem k).toLp (h k))) x‖ₑ
                else 0 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkN : k < N := Finset.mem_range.mp hk
              by_cases hkm : |dyadicIdx k - dyadicIdx m| ≤ 1
              · simp only [hkm, ↓reduceIte, htoDist_h k hkN]
                exact mul_le_mul_left (hwt_ratio k hkm) _
              · simp only [hkm, ↓reduceIte]
                have hnot : dyadicIdx k ∉ Finset.Icc (dyadicIdx m - 1) (dyadicIdx m + 1) := by
                  simp only [Finset.mem_Icc, not_and_or, not_le]
                  rw [abs_le, not_and_or, not_le, not_le] at hkm
                  rcases hkm with h | h <;> [left; right] <;> omega
                rw [lpBlockFun_lpBlock_eq_zero hnot]; simp
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ |s₂|) *
                ∑ d : Fin 3, ‖lpBlockFun (dyadicIdx m)
                  (lpToDist n p₂' ((hhS_mem d m).toLp (hShift d m))) x‖ₑ := by
              rw [Finset.mul_sum, Fin.sum_univ_three]
              -- Only k ∈ {m-1, m, m+1} satisfy |dyadicIdx k - dyadicIdx m| ≤ 1!
              let S3 : Finset ℕ := (if m = 0 then ∅ else {m - 1}) ∪ ({m} ∪ {m + 1})
              have hsub_S3 : ∑ k ∈ Finset.range N,
                  (if |dyadicIdx k - dyadicIdx m| ≤ 1 then
                    ENNReal.ofReal ((2 : ℝ) ^ |s₂|) *
                      ‖lpBlockFun (dyadicIdx m) (lpToDist n p₂' ((hh_mem k).toLp (h k))) x‖ₑ
                  else 0) ≤
                  ∑ k ∈ S3, ENNReal.ofReal ((2 : ℝ) ^ |s₂|) *
                    ‖lpBlockFun (dyadicIdx m) (lpToDist n p₂' ((hh_mem k).toLp (h k))) x‖ₑ := by
                have hfilt := (Finset.sum_filter (p := fun k => |dyadicIdx k - dyadicIdx m| ≤ 1)
                  (s := Finset.range N) (f := fun k => ENNReal.ofReal ((2 : ℝ) ^ |s₂|) *
                    ‖lpBlockFun (dyadicIdx m) (lpToDist n p₂' ((hh_mem k).toLp (h k))) x‖ₑ)).symm
                rw [hfilt]
                refine Finset.sum_le_sum_of_subset fun k hk => ?_
                have hkm := (Finset.mem_filter.mp hk).2
                simp only [dyadicIdx] at hkm
                rw [abs_le] at hkm
                simp only [S3, Finset.mem_union, Finset.mem_singleton]
                by_cases hm0 : m = 0
                · simp only [hm0, ↓reduceIte, Finset.notMem_empty, false_or]
                  omega
                · simp only [hm0, ↓reduceIte, Finset.mem_singleton]
                  omega
              refine hsub_S3.trans ?_
              have h0_eq : ∀ (hm : m = 0),
                  lpToDist n p₂' ((hhS_mem 0 m).toLp (hShift 0 m)) = 0 := fun hm => by
                rw [show (hhS_mem 0 m).toLp (hShift 0 m) = 0 by
                  apply Lp.ext; filter_upwards [(hhS_mem 0 m).coeFn_toLp,
                    Lp.coeFn_zero ℂ p₂' (torusMeasure n)] with t ht1 ht2
                  rw [ht1, ht2]; simp [hShift, hm]]
                exact map_zero _
              have h0_ne : ∀ (hm : m ≠ 0),
                  lpToDist n p₂' ((hhS_mem 0 m).toLp (hShift 0 m)) =
                    lpToDist n p₂' ((hh_mem (m - 1)).toLp (h (m - 1))) := fun hm => by
                congr 1; apply Lp.ext
                filter_upwards [(hhS_mem 0 m).coeFn_toLp, (hh_mem (m - 1)).coeFn_toLp] with t h1 h2
                rw [h1, h2]; simp [hShift, hm]
              have h1_eq : lpToDist n p₂' ((hhS_mem 1 m).toLp (hShift 1 m)) =
                  lpToDist n p₂' ((hh_mem m).toLp (h m)) := rfl
              have h2_eq : lpToDist n p₂' ((hhS_mem 2 m).toLp (hShift 2 m)) =
                  lpToDist n p₂' ((hh_mem (m + 1)).toLp (h (m + 1))) := rfl
              rw [h1_eq, h2_eq]
              by_cases hm0 : m = 0
              · subst hm0
                rw [h0_eq rfl]
                have hzero_lp : lpBlockFun (dyadicIdx 0) (0 : PeriodicDist n) x = 0 := by
                  unfold lpBlockFun; rw [map_zero, onTorus_zero_fun]; rfl
                rw [hzero_lp, eNorm_zero, mul_zero, zero_add]
                simp only [S3, ↓reduceIte, Finset.empty_union]
                rw [Finset.sum_union (Finset.disjoint_singleton.mpr (by omega)),
                  Finset.sum_singleton, Finset.sum_singleton]
              · have hdisj1 : Disjoint ({m - 1} : Finset ℕ) ({m} ∪ {m + 1}) := by
                  simp [Finset.disjoint_singleton_left]; omega
                have hdisj2 : Disjoint ({m} : Finset ℕ) {m + 1} :=
                  Finset.disjoint_singleton.mpr (by omega)
                simp only [S3, hm0, ↓reduceIte, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
                  Finset.sum_singleton, h0_ne hm0, add_assoc]
                exact le_rfl
      have htl_pt : ∀ x : Torus n, tlSeqNormENN (-s₂) q₂' v x ≤
          ENNReal.ofReal ((2 : ℝ) ^ |s₂|) *
            ∑ d : Fin 3, lqSeqNormENN q₂' (fun m => ‖lpBlockFun (dyadicIdx m)
              (lpToDist n p₂' ((hhS_mem d m).toLp (hShift d m))) x‖ₑ) := fun x => by
        unfold tlSeqNormENN
        refine (lqSeqNormENN_mono' hq₂'_gt.le fun m => hblock_v m x).trans ?_
        rw [lqSeqNormENN_smul hq₂'_gt.le]
        refine mul_le_mul_right ?_ _
        simp_rw [Fin.sum_univ_three]
        exact (lqSeqNormENN_add_le' hq₂'_gt.le _ _).trans
          (add_le_add (lqSeqNormENN_add_le' hq₂'_gt.le _ _) le_rfl)
      have htl_lp : triebelLizorkinNorm (-s₂) p₂' q₂' v ≤
          ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * ∑ d : Fin 3,
            (∫⁻ x, lqSeqNormENN q₂' (fun m => ‖lpBlockFun (dyadicIdx m)
              (lpToDist n p₂' ((hhS_mem d m).toLp (hShift d m))) x‖ₑ) ^ rp' ∂(torusMeasure n)) ^
              (1 / rp') := by
        rw [triebelLizorkinNorm_of_ne_zero_ne_top (-s₂) (zero_lt_one.trans hp₂'_gt).ne' hp₂'_lt.ne]
        have hmeas_d : ∀ d : Fin 3, Measurable fun x : Torus n =>
            lqSeqNormENN q₂' (fun m => ‖lpBlockFun (dyadicIdx m)
              (lpToDist n p₂' ((hhS_mem d m).toLp (hShift d m))) x‖ₑ) := fun d => by
          unfold lqSeqNormENN; simp only [hq₂'_ne, ↓reduceIte]
          exact (Measurable.tsum fun m =>
            ((lpBlockFun_continuous _ _).measurable.eNorm).pow_const rq').pow_const _
        have hstep1 : (∫⁻ x, tlSeqNormENN (-s₂) q₂' v x ^ rp' ∂(torusMeasure n)) ^ (1 / rp') ≤
            ENNReal.ofReal ((2 : ℝ) ^ |s₂|) *
              (∫⁻ x, (∑ d : Fin 3, lqSeqNormENN q₂' (fun m => ‖lpBlockFun (dyadicIdx m)
                (lpToDist n p₂' ((hhS_mem d m).toLp (hShift d m))) x‖ₑ)) ^ rp'
                ∂(torusMeasure n)) ^ (1 / rp') := by
          have hint : ∫⁻ x, tlSeqNormENN (-s₂) q₂' v x ^ rp' ∂(torusMeasure n) ≤
              ENNReal.ofReal ((2 : ℝ) ^ |s₂|) ^ rp' *
                ∫⁻ x, (∑ d : Fin 3, lqSeqNormENN q₂' (fun m => ‖lpBlockFun (dyadicIdx m)
                  (lpToDist n p₂' ((hhS_mem d m).toLp (hShift d m))) x‖ₑ)) ^ rp'
                  ∂(torusMeasure n) := by
            rw [← lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hrp'_pos.le ENNReal.ofReal_ne_top)]
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hrp'_pos.le]
            exact ENNReal.rpow_le_rpow (htl_pt x) hrp'_pos.le
          calc _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ |s₂|) ^ rp' * _) ^ (1 / rp') :=
                ENNReal.rpow_le_rpow hint (by positivity)
            _ = ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * _ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  mul_one_div_cancel hrp'_pos.ne', ENNReal.rpow_one]
        refine hstep1.trans (mul_le_mul_right ?_ _)
        simp_rw [Fin.sum_univ_three]
        exact (ENNReal.lintegral_Lp_add_le ((hmeas_d 0).add (hmeas_d 1)).aemeasurable
          (hmeas_d 2).aemeasurable hrp'_gt.le).trans
          (add_le_add (ENNReal.lintegral_Lp_add_le (hmeas_d 0).aemeasurable
            (hmeas_d 1).aemeasurable hrp'_gt.le) le_rfl)
      calc triebelLizorkinNorm (-s₂) p₂' q₂' v
          ≤ ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * ∑ d : Fin 3,
              (ENNReal.ofReal C_LP * (ENNReal.ofReal C_LP * MN ^ (rp - 1))) := by
            refine htl_lp.trans (mul_le_mul_right (Finset.sum_le_sum fun d _ => ?_) _)
            exact (hLP_seq dyadicIdx (hShift d) (hhS_meas d) (hhS_mem d)).trans
              (mul_le_mul_right ((hhS_norm d).trans hh_norm) _)
        _ = (3 * ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * ENNReal.ofReal C_LP ^ 2) * MN ^ (rp - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [Nat.cast_ofNat, sq]; ring
    -- Step 2: Apply Jawerth to `v`
    have hv_besov : besovNorm (-s₁) p₁' p₂' v ≤
        ENNReal.ofReal C_J * (3 * ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * ENNReal.ofReal C_LP ^ 2) *
          MN ^ (rp - 1) := by
      have hmono : triebelLizorkinNorm (-s₂) p₂' ⊤ v ≤ triebelLizorkinNorm (-s₂) p₂' q₂' v := by
        unfold triebelLizorkinNorm
        refine eLpNorm_mono_eNorm (measurable_tlSeqNormENN (-s₂) ⊤ v).aestronglyMeasurable
          fun x => ?_
        exact lqSeqNormENN_anti_q hq₂'_gt.le le_top _
      calc besovNorm (-s₁) p₁' p₂' v
          ≤ ENNReal.ofReal C_J * triebelLizorkinNorm (-s₂) p₂' ⊤ v := hJawerth v
        _ ≤ ENNReal.ofReal C_J * triebelLizorkinNorm (-s₂) p₂' q₂' v :=
            mul_le_mul_right hmono _
        _ ≤ ENNReal.ofReal C_J *
              ((3 * ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * ENNReal.ofReal C_LP ^ 2) * MN ^ (rp - 1)) :=
            mul_le_mul_right hv_tl_le _
        _ = _ := by ring
    -- Step 3: Exact computation of `besovPair v u = ∫ S^rp`
    have hpair_eq : besovPair v u =
        ((∫ t : Torus n, S t ^ rp ∂(torusMeasure n) : ℝ) : ℂ) := by
      have hpair_sum : besovPair v u = ∑ k ∈ Finset.range N,
          ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
            besovPair (lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))) u := by
        unfold besovPair
        have hterm_eq : ∀ ℓ : ℤ, v (lpBlockSmooth ℓ u) = ∑ k ∈ Finset.range N,
            ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              (lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))) (lpBlockSmooth ℓ u) := fun ℓ => by
          dsimp only [v]
          have h1 : ∀ F : Finset ℕ, ∀ c : ℕ → ℂ, ∀ w : ℕ → PeriodicDist n,
              (∑ k ∈ F, c k • w k) (lpBlockSmooth ℓ u) =
                ∑ k ∈ F, c k * (w k) (lpBlockSmooth ℓ u) := by
            intro F c w
            induction F using Finset.induction_on with
            | empty => simp [PeriodicDist.zero_apply]
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change (c a • w a) (lpBlockSmooth ℓ u) +
                (∑ k ∈ s, c k • w k) (lpBlockSmooth ℓ u) = _
              rw [ih]; rfl
          exact h1 _ _ _
        simp_rw [hterm_eq]
        rw [Summable.tsum_finsetSum fun k _ => ?_]
        · refine Finset.sum_congr rfl fun k _ => tsum_mul_left
        · refine (summable_of_ne_finset_zero (s := Finset.Icc (dyadicIdx k - 1) (dyadicIdx k + 1))
            fun ℓ hℓ => ?_)
          rw [apply_lpBlockSmooth_symm]
          have h2 : 2 ≤ |ℓ - dyadicIdx k| := by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hℓ
            rcases hℓ with h | h
            · rw [abs_of_neg (by omega)]; omega
            · rw [abs_of_nonneg (by omega)]; omega
          rw [lpBlockSmooth_lpBlock_eq_zero h2, apply_zero_smooth, mul_zero]
      rw [hpair_sum]
      have hterm_int : ∀ k ∈ Finset.range N,
          ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
            besovPair (lpBlock (dyadicIdx k) (lpToDist n p₂' (G k))) u =
          ∫ t : Torus n, ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
            lpBlockFun (dyadicIdx k) u t * g k t ∂(torusMeasure n) := fun k _ => by
        rw [besovPair_lpBlock (dyadicIdx_ge k),
          ← integral_lpBlockFun_mul_eq (dyadicIdx k) u (hg_mem k), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => by ring)
      have hint_fin : ∀ F : Finset ℕ,
          (∀ k ∈ F, Integrable (fun t : Torus n =>
            ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              lpBlockFun (dyadicIdx k) u t * g k t) (torusMeasure n)) →
          Integrable (fun t : Torus n => ∑ k ∈ F, ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              lpBlockFun (dyadicIdx k) u t * g k t) (torusMeasure n) := by
        intro F hF
        induction F using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          have hadd := (hF k (Finset.mem_insert_self k s)).add
            (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
          exact hadd.congr (Eventually.of_forall fun t => by
            rw [Pi.add_apply]; dsimp only; rw [Finset.sum_insert hk])
      have hint_sum : ∀ F : Finset ℕ,
          (∀ k ∈ F, Integrable (fun t : Torus n =>
            ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              lpBlockFun (dyadicIdx k) u t * g k t) (torusMeasure n)) →
          ∑ k ∈ F, ∫ t : Torus n, ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              lpBlockFun (dyadicIdx k) u t * g k t ∂(torusMeasure n) =
          ∫ t : Torus n, ∑ k ∈ F, ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              lpBlockFun (dyadicIdx k) u t * g k t ∂(torusMeasure n) := by
        intro F hF
        induction F using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          rw [Finset.sum_insert hk, ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)),
            ← integral_add (hF k (Finset.mem_insert_self k s))
              (hint_fin s fun j hj => hF j (Finset.mem_insert_of_mem hj))]
          refine integral_congr_ae (Eventually.of_forall fun t => by
            dsimp only; rw [Finset.sum_insert hk])
      rw [Finset.sum_congr rfl hterm_int, hint_sum _ fun k _ => ?_]
      · have hpt_sum : ∀ t : Torus n,
            ∑ k ∈ Finset.range N, ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
              lpBlockFun (dyadicIdx k) u t * g k t = ((S t ^ rp : ℝ) : ℂ) := fun t => by
          by_cases hS0 : S t = 0
          · have ha0 : ∀ k ∈ Finset.range N, a k t = 0 := fun k hk => by
              have h1 : a k t ^ rq ≤ ∑ i ∈ Finset.range N, a i t ^ rq :=
                Finset.single_le_sum (fun i _ => Real.rpow_nonneg (ha_nn i t) rq) hk
              have hsum0 : ∑ i ∈ Finset.range N, a i t ^ rq = 0 := by
                have h2 := congrArg (· ^ rq) hS0
                dsimp only [S] at h2
                rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha_nn i t) rq),
                  one_div_mul_cancel hrq_pos.ne', Real.rpow_one, Real.zero_rpow hrq_pos.ne'] at h2
                exact h2
              have ha_eq0 : a k t ^ rq = 0 :=
                le_antisymm (h1.trans_eq hsum0) (Real.rpow_nonneg (ha_nn k t) rq)
              by_contra hne
              exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (ha_nn k t) (Ne.symm hne)) rq).ne' ha_eq0
            rw [hS0, Real.zero_rpow hrp_pos.ne', Complex.ofReal_zero]
            exact Finset.sum_eq_zero fun k hk => by simp [g, ha0 k hk]
          · have hS_pos : 0 < S t := lt_of_le_of_ne (hS_nn t) (Ne.symm hS0)
            have hterm_pt : ∀ k ∈ Finset.range N,
                ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
                  lpBlockFun (dyadicIdx k) u t * g k t =
                ((S t ^ (rp - rq) * a k t ^ rq : ℝ) : ℂ) := fun k hk => by
              have hkN : k < N := Finset.mem_range.mp hk
              dsimp only [g]
              by_cases hak : a k t = 0
              · simp [hkN, hak, Real.zero_rpow hrq_pos.ne']
              · have ha_pos : 0 < a k t := lt_of_le_of_ne (ha_nn k t) (Ne.symm hak)
                have hif : (if k < N ∧ a k t ≠ 0 then
                    ((S t ^ (rp - rq) * a k t ^ (rq - 1) : ℝ) : ℂ) *
                      phase (lpBlockFun (dyadicIdx k) u t) else 0) =
                    ((S t ^ (rp - rq) * a k t ^ (rq - 1) : ℝ) : ℂ) *
                      phase (lpBlockFun (dyadicIdx k) u t) :=
                  ite_eq_left_iff.mpr fun h => absurd ⟨hkN, hak⟩ h
                rw [hif]
                calc ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) * lpBlockFun (dyadicIdx k) u t *
                      (((S t ^ (rp - rq) * a k t ^ (rq - 1) : ℝ) : ℂ) *
                        phase (lpBlockFun (dyadicIdx k) u t))
                    = ((S t ^ (rp - rq) * a k t ^ (rq - 1) *
                        (dyadicWeight s₂ (dyadicIdx k)).toReal : ℝ) : ℂ) *
                        (phase (lpBlockFun (dyadicIdx k) u t) * lpBlockFun (dyadicIdx k) u t) := by
                      push_cast; ring
                  _ = ((S t ^ (rp - rq) * a k t ^ (rq - 1) * a k t : ℝ) : ℂ) := by
                      rw [phase_mul_self]; dsimp only [a]; push_cast; ring
                  _ = ((S t ^ (rp - rq) * a k t ^ rq : ℝ) : ℂ) := by
                      congr 1; rw [mul_assoc, ← Real.rpow_add_one ha_pos.ne']; congr 2; ring
            rw [Finset.sum_congr rfl hterm_pt, ← Complex.ofReal_sum, ← Finset.mul_sum]
            congr 1
            have hsum_S : ∑ k ∈ Finset.range N, a k t ^ rq = S t ^ rq := by
              dsimp only [S]
              rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (ha_nn k t) rq),
                one_div_mul_cancel hrq_pos.ne', Real.rpow_one]
            rw [hsum_S, ← Real.rpow_add hS_pos]; congr 1; ring
        simp_rw [hpt_sum]
        exact integral_ofReal
      · have hg1 : Integrable (g k) (torusMeasure n) := (hg_mem k).integrable hp₂'_gt.le
        have hcont : Continuous fun t => ((dyadicWeight s₂ (dyadicIdx k)).toReal : ℂ) *
            lpBlockFun (dyadicIdx k) u t :=
          continuous_const.mul (lpBlockFun_continuous (dyadicIdx k) u)
        obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
        exact hg1.bdd_mul hcont.aestronglyMeasurable
          (Eventually.of_forall fun t => hB t (mem_univ t))
    have hpair_enorm : ‖besovPair v u‖ₑ = MN ^ rp := by
      rw [hpair_eq, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun t => Real.rpow_nonneg (hS_nn t) rp)]
      have hSr_cont : Continuous (fun t => S t ^ rp) :=
        hS_cont.rpow_const fun _ => Or.inr hrp_pos.le
      have hSr_int : Integrable (fun t => S t ^ rp) (torusMeasure n) :=
        hSr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [ofReal_integral_eq_lintegral_ofReal hSr_int
        (Eventually.of_forall fun t => Real.rpow_nonneg (hS_nn t) rp)]
      dsimp only [MN]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hrp_pos.ne', ENNReal.rpow_one]
    -- Step 4: Combine via `enorm_besovPair_le` and cancel `MN ^ (rp - 1)`
    have hbp := enorm_besovPair_le s₁ hp₁'_gt.le hp₂_gt1.le hp₂'_gt.le hpp₁ hpp₂ v u
    have hineq : MN ^ rp ≤ ENNReal.ofReal C_tot * besovNorm s₁ p₁ p₂ u * MN ^ (rp - 1) := by
      calc MN ^ rp = ‖besovPair v u‖ₑ := hpair_enorm.symm
        _ ≤ besovPairConst s₁ * besovNorm (-s₁) p₁' p₂' v * besovNorm s₁ p₁ p₂ u := hbp
        _ ≤ besovPairConst s₁ *
              (ENNReal.ofReal C_J *
                (3 * ENNReal.ofReal ((2 : ℝ) ^ |s₂|) * ENNReal.ofReal C_LP ^ 2) * MN ^ (rp - 1)) *
              besovNorm s₁ p₁ p₂ u := by gcongr
        _ = ENNReal.ofReal C_tot * besovNorm s₁ p₁ p₂ u * MN ^ (rp - 1) := by
            rw [hCtot_enn]; ring
    have hMN_pow_ne0 : MN ^ (rp - 1) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hMN0) hMN_ne_top).ne'
    have hMN_pow_ne_top : MN ^ (rp - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hrp_gt.le) hMN_ne_top
    have hMN_split : MN ^ rp = MN * MN ^ (rp - 1) := by
      conv_lhs => rw [show rp = 1 + (rp - 1) by ring]
      rw [ENNReal.rpow_add _ _ hMN0 hMN_ne_top, ENNReal.rpow_one]
    rw [hMN_split] at hineq
    have hmul := mul_le_mul_left hineq (MN ^ (rp - 1))⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hMN_pow_ne0 hMN_pow_ne_top,
      mul_one, mul_one] at hmul
  -- Step 5: Monotone convergence as N → ∞
  rw [triebelLizorkinNorm_of_ne_zero_ne_top s₂ hp₂_ne0 hp₂_top]
  have hmono_seq : Monotone fun N : ℕ => fun x : Torus n =>
      (∑ k ∈ Finset.range N,
        (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq) := by
    intro N₁ N₂ hN x
    refine ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) (div_nonneg hrp_pos.le hrq_pos.le)
  have hmeas_seq : ∀ N : ℕ, Measurable fun x : Torus n =>
      (∑ k ∈ Finset.range N,
        (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq) :=
    fun N => (Finset.measurable_sum _ fun k _ =>
      (measurable_const.mul
        (lpBlockFun_continuous (dyadicIdx k) u).measurable.eNorm).pow_const rq).pow_const _
  have hsup_eq : ∀ x : Torus n, tlSeqNormENN s₂ q₂ u x ^ rp =
      ⨆ N : ℕ, (∑ k ∈ Finset.range N,
        (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq) := by
    intro x
    unfold tlSeqNormENN lqSeqNormENN
    simp only [hq₂_top, ↓reduceIte]
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.tsum_eq_iSup_nat]
    have hprq : 0 < rp / rq := div_pos hrp_pos hrq_pos
    apply le_antisymm
    · rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hprq), ← ENNReal.rpow_mul,
        mul_inv_cancel₀ hprq.ne', ENNReal.rpow_one]
      refine iSup_le fun N => ?_
      have h1 := ENNReal.rpow_le_rpow
        (le_iSup (fun N : ℕ => (∑ k ∈ Finset.range N,
          (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq)) N)
        (inv_nonneg.mpr hprq.le)
      rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hprq.ne', ENNReal.rpow_one] at h1
    · refine iSup_le fun N => ENNReal.rpow_le_rpow
        (le_iSup (fun N : ℕ => ∑ k ∈ Finset.range N,
          (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) N) hprq.le
  have hint_eq : ∫⁻ x, tlSeqNormENN s₂ q₂ u x ^ rp ∂(torusMeasure n) =
      ⨆ N : ℕ, ∫⁻ x, (∑ k ∈ Finset.range N,
        (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq)
        ∂(torusMeasure n) := by
    simp_rw [hsup_eq]
    exact lintegral_iSup hmeas_seq hmono_seq
  rw [hint_eq]
  have hsup_rpow : (⨆ N : ℕ, ∫⁻ x, (∑ k ∈ Finset.range N,
        (dyadicWeight s₂ (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ rq) ^ (rp / rq)
        ∂(torusMeasure n)) ^ (1 / rp) ≤
      ENNReal.ofReal C_tot * besovNorm s₁ p₁ p₂ u := by
    rw [← ENNReal.rpow_le_rpow_iff hrp_pos, ← ENNReal.rpow_mul,
      one_div_mul_cancel hrp_pos.ne', ENNReal.rpow_one]
    refine iSup_le fun N => ?_
    have hN := ENNReal.rpow_le_rpow (htrunc N) hrp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hrp_pos.ne', ENNReal.rpow_one] at hN
  exact hsup_rpow

/-- **Franke embedding norm inequality** (`Theorem 3.3 (3)`, second embedding):
for all `n : ℕ`, `1 < p₁ < p₂ < ∞`, `1 < q₂ ≤ ∞`, and `s₁, s₂ : ℝ` with
`s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal`, there exists `C > 0` such that
`‖u‖_{F^{s₂}_{p₂, q₂}(𝕋ⁿ)} ≤ C · ‖u‖_{B^{s₁}_{p₁, p₂}(𝕋ⁿ)}` for all `u : PeriodicDist n`. -/
theorem franke_embedding_norm_le {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ q₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤) (hq₂ : 1 < q₂)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicDist n,
      triebelLizorkinNorm s₂ p₂ q₂ u ≤ ENNReal.ofReal C * besovNorm s₁ p₁ p₂ u := by
  by_cases hq₂t : q₂ < ⊤
  · exact franke_embedding_norm_le_finite_q hp₁ hp₁₂ hp₂ hq₂ hq₂t hscale
  · obtain ⟨C, hC0, hbd⟩ := franke_embedding_norm_le_finite_q hp₁ hp₁₂ hp₂
      (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) < ⊤) hscale
    refine ⟨C, hC0, fun u => ?_⟩
    have hq₂_eq : q₂ = ⊤ := top_le_iff.mp (not_lt.mp hq₂t)
    subst hq₂_eq
    have hmono : triebelLizorkinNorm s₂ p₂ ⊤ u ≤ triebelLizorkinNorm s₂ p₂ 2 u := by
      unfold triebelLizorkinNorm
      refine eLpNorm_mono_eNorm (measurable_tlSeqNormENN s₂ ⊤ u).aestronglyMeasurable fun x => ?_
      exact lqSeqNormENN_anti_q (by norm_num : (1 : ℝ≥0∞) ≤ 2) le_top _
    exact hmono.trans (hbd u)

/-- **Franke continuous linear embedding** `B^{s₁}_{p₁, p₂}(𝕋ⁿ) →L[ℂ] F^{s₂}_{p₂, q₂}(𝕋ⁿ)`
(`Theorem 3.3 (3)`) for `1 < p₁ < p₂ < ∞`, `1 < q₂ ≤ ∞`, and `s₁ - n/p₁ = s₂ - n/p₂`,
preserving `toDist`. -/
def frankeEmbed {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (p₂ < ⊤)] [Fact (1 ≤ q₂)]
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤) (hq₂ : 1 < q₂)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal) :
    BesovSpace n s₁ p₁ p₂ →L[ℂ] TriebelLizorkinSpace n s₂ p₂ q₂ :=
  let hF := franke_embedding_norm_le hp₁ hp₁₂ hp₂ hq₂ hscale
  let C := hF.choose
  have hC0 : 0 < C := hF.choose_spec.1
  have hbd := hF.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (hbd u.toDist).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    C fun u => by
      rw [TriebelLizorkinSpace.norm_def, BesovSpace.norm_def]
      calc (triebelLizorkinNorm s₂ p₂ q₂ u.toDist).toReal
          ≤ (ENNReal.ofReal C * besovNorm s₁ p₁ p₂ u.toDist).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) (hbd u.toDist)
        _ = C * (besovNorm s₁ p₁ p₂ u.toDist).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0.le]

@[simp] theorem frankeEmbed_toDist {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (p₂ < ⊤)] [Fact (1 ≤ q₂)]
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤) (hq₂ : 1 < q₂)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal)
    (u : BesovSpace n s₁ p₁ p₂) :
    (frankeEmbed hp₁ hp₁₂ hp₂ hq₂ hscale u).toDist = u.toDist := rfl

/-! ### Part 5: `q`-independent Sobolev embedding and Theorem 3.3 (2)–(3) bundle -/

/-- **`q`-independent Triebel–Lizorkin Sobolev norm inequality** (`Theorem 3.3 (3)`, third
embedding): for all `n : ℕ`, `1 < p₁ < p₂ < ∞`, `1 < q₁, q₂ ≤ ∞`, and `s₁, s₂ : ℝ` with
`s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal`, there exists `C > 0` such that
`‖u‖_{F^{s₂}_{p₂, q₂}(𝕋ⁿ)} ≤ C · ‖u‖_{F^{s₁}_{p₁, q₁}(𝕋ⁿ)}` for all `u : PeriodicDist n`. -/
theorem tlSobolev_norm_le {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤) (hq₁ : 1 ≤ q₁) (hq₂ : 1 < q₂)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicDist n,
      triebelLizorkinNorm s₂ p₂ q₂ u ≤ ENNReal.ofReal C * triebelLizorkinNorm s₁ p₁ q₁ u := by
  have hp₁_top : p₁ ≠ ⊤ := (hp₁₂.trans hp₂).ne
  have hp₂_top : p₂ ≠ ⊤ := hp₂.ne
  set r₁ : ℝ := p₁.toReal
  set r₂ : ℝ := p₂.toReal
  have hr₁_gt : 1 < r₁ := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top).mpr hp₁
    simpa [r₁] using this
  have hr₁₂ : r₁ < r₂ := (ENNReal.toReal_lt_toReal hp₁_top hp₂_top).mpr hp₁₂
  set rm : ℝ := (r₁ + r₂) / 2
  have hrm_gt1 : r₁ < rm := by dsimp only [rm]; linarith
  have hrm_lt2 : rm < r₂ := by dsimp only [rm]; linarith
  set pm : ℝ≥0∞ := ENNReal.ofReal rm
  have hpm_gt : p₁ < pm := by
    rw [← ENNReal.ofReal_toReal hp₁_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hrm_gt1
  have hpm_lt : pm < p₂ := by
    rw [← ENNReal.ofReal_toReal hp₂_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hrm_lt2
  have hpm_top : pm < ⊤ := ENNReal.ofReal_lt_top
  set sm : ℝ := s₁ - (n : ℝ) * (p₁⁻¹.toReal - pm⁻¹.toReal)
  have hscale1 : s₁ - (n : ℝ) * p₁⁻¹.toReal = sm - (n : ℝ) * pm⁻¹.toReal := by
    dsimp only [sm]; ring
  have hscale2 : sm - (n : ℝ) * pm⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal :=
    hscale1.symm.trans hscale
  obtain ⟨C₁, hC₁_pos, hJ⟩ := jawerth_embedding_norm_le hp₁ hpm_gt hpm_top hscale1
  obtain ⟨C₂, hC₂_pos, hF⟩ := franke_embedding_norm_le (hp₁.trans hpm_gt) hpm_lt hp₂ hq₂ hscale2
  refine ⟨C₂ * C₁, mul_pos hC₂_pos hC₁_pos, fun u => ?_⟩
  have hmono_tl : triebelLizorkinNorm s₁ p₁ ⊤ u ≤ triebelLizorkinNorm s₁ p₁ q₁ u := by
    unfold triebelLizorkinNorm
    refine eLpNorm_mono_eNorm (measurable_tlSeqNormENN s₁ ⊤ u).aestronglyMeasurable fun x => ?_
    exact lqSeqNormENN_anti_q hq₁ le_top _
  have hmono_b : besovNorm sm pm p₂ u ≤ besovNorm sm pm p₁ u :=
    besovNorm_mono_q sm pm hp₁.le hp₁₂.le u
  calc triebelLizorkinNorm s₂ p₂ q₂ u
      ≤ ENNReal.ofReal C₂ * besovNorm sm pm p₂ u := hF u
    _ ≤ ENNReal.ofReal C₂ * besovNorm sm pm p₁ u := mul_le_mul_right hmono_b _
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * triebelLizorkinNorm s₁ p₁ ⊤ u) :=
        mul_le_mul_right (hJ u) _
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * triebelLizorkinNorm s₁ p₁ q₁ u) :=
        mul_le_mul_right (mul_le_mul_right hmono_tl _) _
    _ = ENNReal.ofReal (C₂ * C₁) * triebelLizorkinNorm s₁ p₁ q₁ u := by
        rw [← mul_assoc, ENNReal.ofReal_mul hC₂_pos.le]

/-- **`q`-independent Triebel–Lizorkin Sobolev continuous linear embedding**
`F^{s₁}_{p₁, q₁}(𝕋ⁿ) →L[ℂ] F^{s₂}_{p₂, q₂}(𝕋ⁿ)` (`Theorem 3.3 (3)`) for `1 < p₁ < p₂ < ∞`,
`1 ≤ q₁ ≤ ∞`, `1 < q₂ ≤ ∞`, and `s₁ - n/p₁ = s₂ - n/p₂`, preserving `toDist`. -/
def tlSobolevEmbed {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (p₁ < ⊤)] [Fact (1 ≤ p₂)] [Fact (p₂ < ⊤)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤) (hq₂ : 1 < q₂)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal) :
    TriebelLizorkinSpace n s₁ p₁ q₁ →L[ℂ] TriebelLizorkinSpace n s₂ p₂ q₂ :=
  let hS := tlSobolev_norm_le hp₁ hp₁₂ hp₂ (Fact.out : 1 ≤ q₁) hq₂ hscale
  let C := hS.choose
  have hC0 : 0 < C := hS.choose_spec.1
  have hbd := hS.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (hbd u.toDist).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    C fun u => by
      rw [TriebelLizorkinSpace.norm_def, TriebelLizorkinSpace.norm_def]
      calc (triebelLizorkinNorm s₂ p₂ q₂ u.toDist).toReal
          ≤ (ENNReal.ofReal C * triebelLizorkinNorm s₁ p₁ q₁ u.toDist).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) (hbd u.toDist)
        _ = C * (triebelLizorkinNorm s₁ p₁ q₁ u.toDist).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0.le]

@[simp] theorem tlSobolevEmbed_toDist {n : ℕ} {s₁ s₂ : ℝ} {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (p₁ < ⊤)] [Fact (1 ≤ p₂)] [Fact (p₂ < ⊤)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < ⊤) (hq₂ : 1 < q₂)
    (hscale : s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal)
    (u : TriebelLizorkinSpace n s₁ p₁ q₁) :
    (tlSobolevEmbed hp₁ hp₁₂ hp₂ hq₂ hscale u).toDist = u.toDist := rfl

/-- **Theorem 3.3 (Parts 2 & 3)**: Minkowski comparisons, diagonal equality `F^s_{p,p} = B^s_{p,p}`,
Jawerth embedding `F^{s₁}_{p₁,∞} ↪ B^{s₂}_{p₂,p₁}`, Franke embedding
`B^{s₁}_{p₁,p₂} ↪ F^{s₂}_{p₂,q₂}`, and `q`-independent Sobolev embedding
`F^{s₁}_{p₁,q₁} ↪ F^{s₂}_{p₂,q₂}`. -/
theorem thm_jawerth_franke_embeddings (n : ℕ) :
    (∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
        [Fact (1 ≤ min p q)] [Fact (1 ≤ max p q)],
      (∃ ι₁ : BesovSpace n s p (min p q) →L[ℂ] TriebelLizorkinSpace n s p q,
        ∀ u, (ι₁ u).toDist = u.toDist) ∧
      (∃ ι₂ : TriebelLizorkinSpace n s p q →L[ℂ] BesovSpace n s p (max p q),
        ∀ u, (ι₂ u).toDist = u.toDist) ∧
      (∃ e : TriebelLizorkinSpace n s p p ≃L[ℂ] BesovSpace n s p p,
        (∀ u, (e u).toDist = u.toDist) ∧ (∀ u, ‖e u‖ = ‖u‖))) ∧
    (∀ (s₁ s₂ : ℝ) (p₁ p₂ q₁ q₂ : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (p₁ < ⊤)]
        [Fact (1 ≤ p₂)] [Fact (p₂ < ⊤)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)],
      1 < p₁ → p₁ < p₂ → p₂ < ⊤ → 1 < q₁ → 1 < q₂ →
      s₁ - (n : ℝ) * p₁⁻¹.toReal = s₂ - (n : ℝ) * p₂⁻¹.toReal →
      (∃ ιJ : TriebelLizorkinSpace n s₁ p₁ ⊤ →L[ℂ] BesovSpace n s₂ p₂ p₁,
        ∀ u, (ιJ u).toDist = u.toDist) ∧
      (∃ ιF : BesovSpace n s₁ p₁ p₂ →L[ℂ] TriebelLizorkinSpace n s₂ p₂ q₂,
        ∀ u, (ιF u).toDist = u.toDist) ∧
      (∃ ιS : TriebelLizorkinSpace n s₁ p₁ q₁ →L[ℂ] TriebelLizorkinSpace n s₂ p₂ q₂,
        ∀ u, (ιS u).toDist = u.toDist)) := by
  refine ⟨fun s p q _ _ _ _ _ =>
      ⟨⟨besovMinToTriebelLizorkin s p q, fun _ => rfl⟩,
       ⟨triebelLizorkinToBesovMax s p q, fun _ => rfl⟩,
       ⟨triebelLizorkinDiagEquivBesov s p, fun _ => rfl,
         norm_triebelLizorkinDiagEquivBesov s p⟩⟩,
    fun s₁ s₂ p₁ p₂ q₁ q₂ _ _ _ _ _ _ hp₁ hp₁₂ hp₂ _ hq₂ hscale =>
      ⟨⟨jawerthEmbed hp₁ hp₁₂ hp₂ hscale, fun _ => rfl⟩,
       ⟨frankeEmbed hp₁ hp₁₂ hp₂ hq₂ hscale, fun _ => rfl⟩,
       ⟨tlSobolevEmbed hp₁ hp₁₂ hp₂ hq₂ hscale, fun _ => rfl⟩⟩⟩

end BotgeAnalysis3Lean.TriebelLizorkin
