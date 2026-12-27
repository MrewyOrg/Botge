/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.TriebelLizorkin.JawerthFranke
public import BotgeAnalysis3Lean.LittlewoodPaley.SquareFunction

/-!
# Classical Scale Identifications and Theorem 3.3 (`thm:book-scale-identifications`)

Completes Theorem 3.3 of Analysis Book Three (`analysis3/docs/botge-analysis3-book.tex`) on the
canonical `n`-torus `𝕋ⁿ = UnitAddTorus (Fin n)` for all `1 < p < ∞`:

* **Part 1 (`F⁰_{p,2} ≃L[ℂ] L^p`):** `triebelLizorkinNorm_zero_two_lpToDist`,
  `exists_lpToDist_of_mem_tlZeroTwo`, `tlZeroTwoEquivLp` — via the Littlewood–Paley
  square-function equivalence (`LittlewoodPaley.SquareFunction`) and Cauchy completeness of `L^p`
  using vector-valued block boundedness (`tl_lpBlock_seq_le`).
* **Part 2 (`F^s_{p,2} ≃L[ℂ] H^{s,p}`):** `BesselPotentialSpace n s p` (general `s : ℝ`) as a
  normed space of periodic distributions, `tlTwoEquivBesselPotential` via Bessel lifting
  (`tlBesselPotentialEquiv`) and Part 1.
* **Part 3 (`F^k_{p,2} ≃L[ℂ] W^{k,p}`):** `SobolevSpaceLp n k p` (`k : ℕ`),
  `besselPotentialEquivSobolev` (from `LittlewoodPaley.besselPotential_iff_sobolev`), and
  `tlNatTwoEquivSobolev`.
* **Theorem 3.3 capstone:** `thm_triebel_lizorkin_identifications` combining Parts (1), (2), and
  (3) of `thm:book-scale-identifications`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov
open SmoothPeriodic (multiIndexBall mem_multiIndexBall_iff)

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-! ### Part 1: Alignment of Bessel potentials and `F⁰_{p,2}` vs `lpSquare` -/

/-- The Bessel potential operators defined in `LittlewoodPaley.SquareFunction` and
`Besov.BesovLifting` coincide on every periodic distribution. -/
theorem besselPotentialDist_eq_besselPotential {n : ℕ} (σ : ℝ) (u : PeriodicDist n) :
    besselPotentialDist σ u = besselPotential σ u := by
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  change PeriodicDist.fourierCoeff n (besselPotentialDist σ u) m =
    PeriodicDist.fourierCoeff n (besselPotential σ u) m
  rw [fourierCoeff_besselPotentialDist, fourierCoeff_besselPotential]
  rfl

/-- Almost everywhere on `𝕋ⁿ`, the Triebel–Lizorkin `s = 0, q = 2` sequence norm of
`lpToDist n p f` equals `‖lpSquare f x‖ₑ`. -/
theorem tlSeqNormENN_zero_two_lpToDist_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp_top : p < ⊤) (f : Lp ℂ p (torusMeasure n)) :
    ∀ᵐ x ∂(torusMeasure n),
      tlSeqNormENN 0 2 (lpToDist n p f) x = ‖lpSquare (f : Torus n → ℂ) x‖ₑ := by
  filter_upwards [(eLpNorm_lpSquare_le hp₁ hp_top (Lp.memLp f)).1] with x hx
  have h2_ne : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  unfold tlSeqNormENN lqSeqNormENN lpSquare
  simp only [h2_ne, ↓reduceIte, ENNReal.toReal_ofNat]
  have hterm : ∀ k : ℕ,
      (dyadicWeight 0 (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) (lpToDist n p f) x‖ₑ) ^ (2 : ℝ) =
        ENNReal.ofReal (‖lpBlockFn ((k : ℤ) - 1) (f : Torus n → ℂ) x‖ ^ 2) := fun k => by
    have hw : dyadicWeight 0 (dyadicIdx k) = 1 := by
      rw [dyadicWeight_of_ge (dyadicIdx_ge k), mul_zero, Real.rpow_zero, ENNReal.ofReal_one]
    have hblk : lpBlockFun (dyadicIdx k) (lpToDist n p f) x =
        lpBlockFn ((k : ℤ) - 1) (f : Torus n → ℂ) x := by
      unfold lpBlockFun dyadicIdx
      exact (congrFun (lpBlockFn_eq_lpBlockSmooth ((k : ℤ) - 1) f) x).symm
    rw [hw, one_mul, hblk, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hx,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by positivity),
    ← Real.sqrt_eq_rpow, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]

/-- On `L^p(𝕋ⁿ)` (`1 < p < ∞`), `‖lpToDist f‖_{F⁰_{p,2}} = ‖S f‖_{L^p}`. -/
theorem triebelLizorkinNorm_zero_two_lpToDist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp_top : p < ⊤) (f : Lp ℂ p (torusMeasure n)) :
    triebelLizorkinNorm 0 p 2 (lpToDist n p f) =
      eLpNorm (lpSquare (f : Torus n → ℂ)) p (torusMeasure n) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hae := tlSeqNormENN_zero_two_lpToDist_ae hp₁ hp_top f
  have hsq_meas : AEStronglyMeasurable (lpSquare (f : Torus n → ℂ)) (torusMeasure n) := by
    refine ((measurable_tlSeqNormENN 0 2 (lpToDist n p f)).ennreal_toReal).aestronglyMeasurable
      |>.congr (hae.mono fun x hx => ?_)
    dsimp only
    rw [hx]; unfold lpSquare
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  unfold triebelLizorkinNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne
      (measurable_tlSeqNormENN 0 2 _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hsq_meas]
  congr 1
  exact lintegral_congr_ae (hae.mono fun x hx => by simp [hx])

/-- Upper square-function bound in Triebel–Lizorkin form:
`‖lpToDist f‖_{F⁰_{p,2}} ≤ C_{n,p} ‖f‖_{L^p}` for `1 < p < ∞`. -/
theorem triebelLizorkinNorm_zero_two_lpToDist_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp_top : p < ⊤) (f : Lp ℂ p (torusMeasure n)) :
    triebelLizorkinNorm 0 p 2 (lpToDist n p f) ≤
      ENNReal.ofReal (lpSquareUpperConst n p) * eLpNorm (f : Torus n → ℂ) p (torusMeasure n) := by
  rw [triebelLizorkinNorm_zero_two_lpToDist hp₁ hp_top f]
  exact (eLpNorm_lpSquare_le hp₁ hp_top (Lp.memLp f)).2

/-- Lower square-function bound in Triebel–Lizorkin form:
`c_{n,p} ‖f‖_{L^p} ≤ ‖lpToDist f‖_{F⁰_{p,2}}` for `1 < p < ∞`. -/
theorem eLpNorm_le_triebelLizorkinNorm_zero_two_lpToDist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp_top : p < ⊤) (f : Lp ℂ p (torusMeasure n)) :
    ENNReal.ofReal (lpSquareLowerConst n p) * eLpNorm (f : Torus n → ℂ) p (torusMeasure n) ≤
      triebelLizorkinNorm 0 p 2 (lpToDist n p f) := by
  rw [triebelLizorkinNorm_zero_two_lpToDist hp₁ hp_top f]
  exact eLpNorm_le_lpSquare hp₁ hp_top (Lp.memLp f)

/-! ### Part 2: Surjectivity of `lpToDist n p` onto `F⁰_{p,2}(𝕋ⁿ)` and `F⁰_{p,2} ≃L[ℂ] L^p` -/

private theorem lpToDist_smooth_eq_smoothToDist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : SmoothPeriodic n) :
    lpToDist n p (φ.onTorus.toLp (p := p) (μ := torusMeasure n) (𝕜 := ℂ)) =
      smoothToDist n φ := by
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  change PeriodicDist.fourierCoeff n
      (lpToDist n p (φ.onTorus.toLp (p := p) (μ := torusMeasure n) (𝕜 := ℂ))) m =
    PeriodicDist.fourierCoeff n (smoothToDist n φ) m
  rw [fourierCoeff_lpToDist, fourierCoeff_smoothToDist]
  have hfc : torusFourierCoeff n
      ((φ.onTorus.toLp (p := p) (μ := torusMeasure n) (𝕜 := ℂ) : Lp ℂ p (torusMeasure n)) :
        Torus n → ℂ) m = torusFourierCoeff n φ.onTorus m :=
    integral_congr_ae ((ContinuousMap.coeFn_toLp (p := p) (μ := torusMeasure n) (𝕜 := ℂ)
      φ.onTorus).mono fun _ hx => by dsimp only; rw [hx])
  rw [hfc]; rfl

private theorem finset_sum_fourierCoeff_si {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → SmoothPeriodic n) (m : Freq n) :
    (∑ i ∈ s, g i).fourierCoeff m = ∑ i ∈ s, (g i).fourierCoeff m := by
  classical
  induction s using Finset.induction with
  | empty =>
    change (smoothToSchw n 0) m = 0
    rw [map_zero, SchwSeq.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]

private theorem measurable_lqSeqNormENN_two {α : Type*} [MeasurableSpace α]
    (g : ℕ → α → ℝ≥0∞) (hg : ∀ k, Measurable (g k)) :
    Measurable (fun x => lqSeqNormENN 2 (fun k => g k x)) := by
  have h2_ne : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  unfold lqSeqNormENN
  simp only [h2_ne, ↓reduceIte, ENNReal.toReal_ofNat]
  exact (Measurable.tsum fun k => (hg k).pow_const 2).pow_const (1 / 2 : ℝ)

private theorem tendsto_tsum_tail_zero {a : ℕ → ℝ≥0∞} (ha : ∑' k : ℕ, a k ≠ ⊤) :
    Tendsto (fun M : ℕ => ∑' k : ℕ, if M ≤ k then a k else 0) atTop (𝓝 0) := by
  have hsum : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, a k) + (∑' k : ℕ, if M ≤ k then a k else 0) = ∑' k : ℕ, a k := by
    intro M
    have hfin : ∑ k ∈ Finset.range M, a k = ∑' k : ℕ, if k < M then a k else 0 := by
      rw [tsum_eq_sum (s := Finset.range M)]
      · exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      · intro k hk; simp [Finset.mem_range.not.mp hk]
    rw [hfin, ← tsum_add]
    refine tsum_congr fun k => ?_
    by_cases hk : k < M
    · have hge : ¬(M ≤ k) := by omega
      simp [hk, hge]
    · have hge : M ≤ k := by omega
      simp [hk, hge]
  have hsub : ∀ M : ℕ,
      (∑' k : ℕ, if M ≤ k then a k else 0) = (∑' k : ℕ, a k) - ∑ k ∈ Finset.range M, a k := by
    intro M
    have hfin_ne : ∑ k ∈ Finset.range M, a k ≠ ⊤ :=
      ne_top_of_le_ne_top ha (le_of_le_of_eq le_self_add (hsum M))
    exact ENNReal.eq_sub_of_add_eq hfin_ne (by rw [add_comm]; exact hsum M)
  simp_rw [hsub]
  have ht : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, a k) atTop (𝓝 (∑' k : ℕ, a k)) :=
    CompleteLattice.summable.hasSum.tendsto_sum_nat
  have hsub_t := ENNReal.Tendsto.sub tendsto_const_nhds ht (Or.inl ha)
  simpa [tsub_self] using hsub_t

/-- Every distribution `u ∈ F⁰_{p,2}(𝕋ⁿ)` (`1 < p < ∞`) is represented by a function
`f ∈ L^p(𝕋ⁿ)` with `lpToDist n p f = u`, obtained as the `L^p`-limit of the dyadic partial sums
`∑_{k < N} Δ_{k-1} u`. -/
theorem exists_lpToDist_of_mem_tlZeroTwo {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp_top : p < ⊤) {u : PeriodicDist n}
    (hu : triebelLizorkinNorm 0 p 2 u < ⊤) :
    ∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hpr : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top.ne).mpr hp₁
    simpa using this
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr
  have h2_ne : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h1_lt_2 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hc_pos : 0 < lpSquareLowerConst n p := lpSquareLowerConst_pos n hp₁ hp_top
  obtain ⟨C_blk, hCblk_pos, hCblk⟩ := tl_lpBlock_seq_le (n := n) (p := p) (q := 2)
    hp₁ hp_top h1_lt_2
  let S : ℕ → SmoothPeriodic n := fun N => ∑ k ∈ Finset.range N, lpBlockSmooth (dyadicIdx k) u
  let fSeq : ℕ → Lp ℂ p (torusMeasure n) := fun N =>
    (S N).onTorus.toLp (p := p) (μ := torusMeasure n) (𝕜 := ℂ)
  let tailSeq : ℕ → Torus n → ℝ≥0∞ := fun M x =>
    lqSeqNormENN 2 (fun k => if M ≤ k then ‖lpBlockFun (dyadicIdx k) u x‖ₑ else 0)
  let tailNorm : ℕ → ℝ≥0∞ := fun M =>
    (∫⁻ x, tailSeq M x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)
  have htail_le_tl : ∀ M x, tailSeq M x ≤ tlSeqNormENN 0 2 u x := fun M x => by
    unfold tailSeq tlSeqNormENN
    refine lqSeqNormENN_mono' (by norm_num) fun k => ?_
    have hw : dyadicWeight 0 (dyadicIdx k) = 1 := by
      rw [dyadicWeight_of_ge (dyadicIdx_ge k), mul_zero, Real.rpow_zero, ENNReal.ofReal_one]
    rw [hw, one_mul]
    split_ifs
    · exact le_rfl
    · exact zero_le
  have hdiff_bd : ∀ M N : ℕ, M ≤ N →
      ENNReal.ofReal (lpSquareLowerConst n p) *
          eLpNorm ((fSeq N - fSeq M : Lp ℂ p (torusMeasure n)) : Torus n → ℂ) p (torusMeasure n) ≤
        ENNReal.ofReal (3 * C_blk) * tailNorm M := by
    intro M N hMN
    refine (eLpNorm_le_triebelLizorkinNorm_zero_two_lpToDist hp₁ hp_top (fSeq N - fSeq M)).trans ?_
    let g : Fin 3 → ℕ → Torus n → ℂ := fun d j =>
      match d with
      | ⟨0, _⟩ => if 0 < j ∧ M ≤ j - 1 ∧ j - 1 < N then lpBlockFun (dyadicIdx (j - 1)) u else 0
      | ⟨1, _⟩ => if M ≤ j ∧ j < N then lpBlockFun (dyadicIdx j) u else 0
      | ⟨2, _⟩ => if M ≤ j + 1 ∧ j + 1 < N then lpBlockFun (dyadicIdx (j + 1)) u else 0
    have hg_cont : ∀ d j, Continuous (g d j) := fun d j => by
      fin_cases d <;> dsimp only [g] <;> split_ifs
      · exact lpBlockFun_continuous _ u
      · exact continuous_const
      · exact lpBlockFun_continuous _ u
      · exact continuous_const
      · exact lpBlockFun_continuous _ u
      · exact continuous_const
    have hg_meas : ∀ d j, Measurable (g d j) := fun d j => (hg_cont d j).measurable
    have hg_mem : ∀ d j, MemLp (g d j) p (torusMeasure n) := fun d j =>
      (hg_cont d j).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hblk_split : ∀ (j : ℕ) (x : Torus n),
        lpBlockFun (dyadicIdx j) (lpToDist n p (fSeq N - fSeq M)) x =
          ∑ d : Fin 3, lpBlockFun (dyadicIdx j)
            (lpToDist n p ((hg_mem d j).toLp (g d j))) x := by
      intro j x
      have hsp_eq : lpBlockSmooth (dyadicIdx j) (lpToDist n p (fSeq N - fSeq M)) =
          ∑ d : Fin 3, lpBlockSmooth (dyadicIdx j)
            (lpToDist n p ((hg_mem d j).toLp (g d j))) := by
        apply (smoothFourierEquiv n).injective; ext m
        change (lpBlockSmooth (dyadicIdx j) (lpToDist n p (fSeq N - fSeq M))).fourierCoeff m =
          (∑ d : Fin 3, lpBlockSmooth (dyadicIdx j)
            (lpToDist n p ((hg_mem d j).toLp (g d j)))).fourierCoeff m
        have hfc_diff : PeriodicDist.fourierCoeff n (lpToDist n p (fSeq N - fSeq M)) m =
            (S N).fourierCoeff m - (S M).fourierCoeff m := by
          rw [map_sub, lpToDist_smooth_eq_smoothToDist, lpToDist_smooth_eq_smoothToDist,
            sub_eq_add_neg, ← neg_one_smul ℂ (smoothToDist n (S M)), map_add, map_smul,
            TempSeq.add_apply, TempSeq.smul_apply, neg_one_mul,
            fourierCoeff_smoothToDist, fourierCoeff_smoothToDist, ← sub_eq_add_neg]
        rw [fourierCoeff_lpBlockSmooth, hfc_diff]
        have hS_fc : ∀ K : ℕ, (S K).fourierCoeff m =
            ∑ k ∈ Finset.range K,
              (dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m := by
          intro K; dsimp only [S]
          rw [finset_sum_fourierCoeff_si]
          exact Finset.sum_congr rfl fun k _ => fourierCoeff_lpBlockSmooth (dyadicIdx k) u m
        rw [hS_fc N, hS_fc M]
        have hsub_range : (∑ k ∈ Finset.range N,
              (dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) -
            (∑ k ∈ Finset.range M,
              (dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) =
            ∑ k ∈ Finset.Ico M N,
              (dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m := by
          have hdisj : Disjoint (Finset.range M) (Finset.Ico M N) :=
            Finset.disjoint_left.mpr fun k hk1 hk2 => by
              have := Finset.mem_range.mp hk1; have := (Finset.mem_Ico.mp hk2).1; omega
          have hunion : Finset.range M ∪ Finset.Ico M N = Finset.range N := by
            ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
        rw [hsub_range, Finset.mul_sum, finset_sum_fourierCoeff_si, Fin.sum_univ_three]
        have hfc_g : ∀ d : Fin 3,
            (lpBlockSmooth (dyadicIdx j) (lpToDist n p ((hg_mem d j).toLp (g d j)))).fourierCoeff
              m = (dyadicBump (dyadicIdx j) (freqToEuc m) : ℂ) *
                torusFourierCoeff n (g d j) m := fun d => by
          rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpToDist]
          congr 1
          exact integral_congr_ae ((hg_mem d j).coeFn_toLp.mono fun _ ht => by
            dsimp only; rw [ht])
        rw [hfc_g 0, hfc_g 1, hfc_g 2]
        have hterm_zero : ∀ k : ℕ, k ≠ j - 1 ∧ k ≠ j ∧ k ≠ j + 1 →
            (dyadicBump (dyadicIdx j) (freqToEuc m) : ℂ) *
              ((dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) *
                PeriodicDist.fourierCoeff n u m) = 0 := fun k hk => by
          have hdiff_ge : 2 ≤ |dyadicIdx j - dyadicIdx k| := by
            unfold dyadicIdx; rw [le_abs]; rcases j with _ | j' <;> omega
          have hmul0 : dyadicBump (dyadicIdx j) (freqToEuc m) *
              dyadicBump (dyadicIdx k) (freqToEuc m) = 0 :=
            dyadicBump_mul_eq_zero hdiff_ge (freqToEuc m)
          calc (dyadicBump (dyadicIdx j) (freqToEuc m) : ℂ) *
                ((dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) *
                  PeriodicDist.fourierCoeff n u m)
              = ((dyadicBump (dyadicIdx j) (freqToEuc m) *
                  dyadicBump (dyadicIdx k) (freqToEuc m) : ℝ) : ℂ) *
                  PeriodicDist.fourierCoeff n u m := by push_cast; ring
            _ = 0 := by rw [hmul0, Complex.ofReal_zero, zero_mul]
        have hfc_blk : ∀ k : ℕ, torusFourierCoeff n (lpBlockFun (dyadicIdx k) u) m =
            (dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m :=
          fun k => fourierCoeff_lpBlockSmooth (dyadicIdx k) u m
        have hfc_0 : torusFourierCoeff n (0 : Torus n → ℂ) m = 0 := by
          unfold torusFourierCoeff; simp
        let T : Finset ℕ := (if 0 < j then {j - 1} else ∅) ∪ {j, j + 1}
        have hIco_eq : ∑ k ∈ Finset.Ico M N,
              (dyadicBump (dyadicIdx j) (freqToEuc m) : ℂ) *
                ((dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) *
                  PeriodicDist.fourierCoeff n u m) =
            ∑ k ∈ Finset.Ico M N ∩ T,
              (dyadicBump (dyadicIdx j) (freqToEuc m) : ℂ) *
                ((dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) *
                  PeriodicDist.fourierCoeff n u m) := by
          refine (Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_).symm
          apply hterm_zero
          simp only [Finset.mem_inter, hk, true_and, T, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton] at hnot
          split_ifs at hnot with hj0
          · simp only [Finset.mem_singleton, not_or] at hnot
            exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
          · simp only [Finset.notMem_empty, false_or, not_or] at hnot
            exact ⟨by omega, hnot.1, hnot.2⟩
        rw [hIco_eq]
        have hsum_T : ∑ k ∈ Finset.Ico M N ∩ T,
              (dyadicBump (dyadicIdx j) (freqToEuc m) : ℂ) *
                ((dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) *
                  PeriodicDist.fourierCoeff n u m) =
            ∑ k ∈ T, if M ≤ k ∧ k < N then
              (dyadicBump (dyadicIdx j) (freqToEuc m) : ℂ) *
                ((dyadicBump (dyadicIdx k) (freqToEuc m) : ℂ) *
                  PeriodicDist.fourierCoeff n u m)
            else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_Ico]; tauto
        rw [hsum_T]
        by_cases hj0 : 0 < j
        · have hT_eq : T = {j - 1, j, j + 1} := by
            dsimp only [T]; simp only [hj0, ↓reduceIte]; ext k; simp; tauto
          have hm1 : j - 1 ∉ ({j, j + 1} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by omega, by omega⟩
          have hm2 : j ∉ ({j + 1} : Finset ℕ) := by simp
          rw [hT_eq, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
          dsimp only [g]
          simp only [hj0, true_and]
          split_ifs <;> simp [hfc_blk, hfc_0, add_assoc]
        · have hT_eq : T = {j, j + 1} := by
            dsimp only [T]; simp only [hj0, ↓reduceIte, Finset.empty_union]
          have hm2 : j ∉ ({j + 1} : Finset ℕ) := by simp
          rw [hT_eq, Finset.sum_insert hm2, Finset.sum_singleton]
          dsimp only [g]
          simp only [hj0, false_and, ↓reduceIte, hfc_0, mul_zero, zero_add]
          split_ifs <;> simp [hfc_blk, hfc_0]
      unfold lpBlockFun; rw [hsp_eq]
      have hsum_on : ∀ (s : Finset (Fin 3)) (h : Fin 3 → SmoothPeriodic n),
          (∑ d ∈ s, h d).onTorus x = ∑ d ∈ s, (h d).onTorus x := fun s h => by
        induction s using Finset.induction with
        | empty => obtain ⟨t, rfl⟩ := torusMk_surjective n x; simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add,
            ContinuousMap.add_apply, ih]
      exact hsum_on Finset.univ _
    let B : Fin 3 → Torus n → ℝ≥0∞ := fun d x =>
      lqSeqNormENN 2 (fun j =>
        ‖lpBlockFun (dyadicIdx j) (lpToDist n p ((hg_mem d j).toLp (g d j))) x‖ₑ)
    have hpt_le : ∀ x : Torus n,
        tlSeqNormENN 0 2 (lpToDist n p (fSeq N - fSeq M)) x ≤ B 0 x + B 1 x + B 2 x := by
      intro x
      have htri_seq : tlSeqNormENN 0 2 (lpToDist n p (fSeq N - fSeq M)) x ≤
          lqSeqNormENN 2 (fun j =>
            (‖lpBlockFun (dyadicIdx j) (lpToDist n p ((hg_mem 0 j).toLp (g 0 j))) x‖ₑ +
             ‖lpBlockFun (dyadicIdx j) (lpToDist n p ((hg_mem 1 j).toLp (g 1 j))) x‖ₑ) +
             ‖lpBlockFun (dyadicIdx j) (lpToDist n p ((hg_mem 2 j).toLp (g 2 j))) x‖ₑ) := by
        unfold tlSeqNormENN
        refine lqSeqNormENN_mono' (by norm_num) fun j => ?_
        have hw : dyadicWeight 0 (dyadicIdx j) = 1 := by
          rw [dyadicWeight_of_ge (dyadicIdx_ge j), mul_zero, Real.rpow_zero, ENNReal.ofReal_one]
        rw [hw, one_mul, hblk_split j x, Fin.sum_univ_three]
        exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
      refine htri_seq.trans ((lqSeqNormENN_add_le' (by norm_num) _ _).trans ?_)
      exact add_le_add (lqSeqNormENN_add_le' (by norm_num) _ _) le_rfl
    have hB_meas : ∀ d : Fin 3, Measurable (B d) := fun d =>
      measurable_lqSeqNormENN_two _ fun j =>
        (lpBlockFun_continuous _ _).measurable.eNorm
    have hlp_B : ∀ d : Fin 3,
        eLpNorm (B d) p (torusMeasure n) ≤ ENNReal.ofReal C_blk * tailNorm M := fun d => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne (hB_meas d).aestronglyMeasurable]
      have h1 := hCblk dyadicIdx (g d) (hg_meas d) (hg_mem d)
      refine h1.trans (mul_le_mul_right ?_ _)
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hpr_pos.le)
        (by positivity)
      unfold tailSeq lqSeqNormENN
      simp only [h2_ne, ↓reduceIte, ENNReal.toReal_ofNat]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      fin_cases d
      · have hshift : ∑' j : ℕ, ‖g 0 j x‖ₑ ^ (2 : ℝ) =
            ∑' k : ℕ, ‖g 0 (k + 1) x‖ₑ ^ (2 : ℝ) := by
          refine tsum_eq_tsum_of_ne_zero_bij
            (f := fun j : ℕ => ‖g 0 j x‖ₑ ^ (2 : ℝ))
            (g := fun k : ℕ => ‖g 0 (k + 1) x‖ₑ ^ (2 : ℝ))
            (fun k => k.1 + 1)
            (fun _ _ h => Subtype.ext (Nat.succ.inj h))
            (fun j hj => ?_) (fun _ => rfl)
          rcases j with _ | j'
          · exact absurd (by simp [g]) hj
          · exact ⟨⟨j', hj⟩, rfl⟩
        rw [hshift]
        refine tsum_le_tsum fun k => ?_
        dsimp only [g]
        have hkpos : 0 < k + 1 := Nat.succ_pos k
        simp only [hkpos, true_and, Nat.add_sub_cancel]
        by_cases hMk : M ≤ k
        · by_cases hkN : k < N
          · simp [hMk, hkN]
          · simp [hMk, hkN]
        · simp [hMk]
      · refine tsum_le_tsum fun k => ?_
        dsimp only [g]
        by_cases hMk : M ≤ k
        · by_cases hkN : k < N
          · simp [hMk, hkN]
          · simp [hMk, hkN]
        · simp [hMk]
      · refine (tsum_le_tsum fun k => ?_).trans
          (tsum_comp_le_tsum_of_injective Nat.succ_injective
            (fun m : ℕ => (if M ≤ m then ‖lpBlockFun (dyadicIdx m) u x‖ₑ else 0) ^ (2 : ℝ)))
        dsimp only [g]
        by_cases hMk : M ≤ k + 1
        · by_cases hkN : k + 1 < N
          · simp [hMk, hkN]
          · simp [hMk, hkN]
        · simp [hMk]
    unfold triebelLizorkinNorm
    have htri_lp : eLpNorm (tlSeqNormENN 0 2 (lpToDist n p (fSeq N - fSeq M))) p (torusMeasure n) ≤
        eLpNorm (B 0) p (torusMeasure n) + eLpNorm (B 1) p (torusMeasure n) +
          eLpNorm (B 2) p (torusMeasure n) := by
      have hmono : eLpNorm (tlSeqNormENN 0 2 (lpToDist n p (fSeq N - fSeq M))) p (torusMeasure n) ≤
          eLpNorm (fun x => B 0 x + B 1 x + B 2 x) p (torusMeasure n) :=
        eLpNorm_mono_eNorm (measurable_tlSeqNormENN 0 2 _).aestronglyMeasurable hpt_le
      have hsum1 : eLpNorm (fun x => B 0 x + B 1 x + B 2 x) p (torusMeasure n) ≤
          eLpNorm (fun x => B 0 x + B 1 x) p (torusMeasure n) +
            eLpNorm (B 2) p (torusMeasure n) :=
        eLpNorm_add_le hp₁.le
      have hsum2 : eLpNorm (fun x => B 0 x + B 1 x) p (torusMeasure n) ≤
          eLpNorm (B 0) p (torusMeasure n) + eLpNorm (B 1) p (torusMeasure n) :=
        eLpNorm_add_le hp₁.le
      exact hmono.trans (hsum1.trans (add_le_add hsum2 le_rfl))
    calc eLpNorm (tlSeqNormENN 0 2 (lpToDist n p (fSeq N - fSeq M))) p (torusMeasure n)
        ≤ eLpNorm (B 0) p (torusMeasure n) + eLpNorm (B 1) p (torusMeasure n) +
            eLpNorm (B 2) p (torusMeasure n) := htri_lp
      _ ≤ ENNReal.ofReal C_blk * tailNorm M + ENNReal.ofReal C_blk * tailNorm M +
            ENNReal.ofReal C_blk * tailNorm M :=
          add_le_add (add_le_add (hlp_B 0) (hlp_B 1)) (hlp_B 2)
      _ = ENNReal.ofReal (3 * C_blk) * tailNorm M := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
          ring
  have htail_tendsto : Tendsto tailNorm atTop (𝓝 0) := by
    have hdom_lt : ∫⁻ x, tlSeqNormENN 0 2 u x ^ p.toReal ∂(torusMeasure n) ≠ ⊤ := by
      have hrew := triebelLizorkinNorm_of_ne_zero_ne_top 0 hp0 hp_top.ne (q := 2) (u := u)
      rw [hrew] at hu
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpr_pos)] at hu
      exact lt_irrefl ⊤ hu
    have hae_fin : ∀ᵐ x ∂(torusMeasure n), tlSeqNormENN 0 2 u x ≠ ⊤ := by
      have hpow_ae := ae_lt_top ((measurable_tlSeqNormENN 0 2 u).pow_const p.toReal) hdom_lt
      filter_upwards [hpow_ae] with x hx
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos hpr_pos] at hx
      exact lt_irrefl ⊤ hx
    have hint_tend : Tendsto (fun M : ℕ => ∫⁻ x, tailSeq M x ^ p.toReal ∂(torusMeasure n))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∫⁻ _ : Torus n, (0 : ℝ≥0∞) ∂(torusMeasure n) by simp]
      refine tendsto_lintegral_of_dominated_convergence
        (fun x => tlSeqNormENN 0 2 u x ^ p.toReal)
        (fun M => (measurable_lqSeqNormENN_two _ fun k => by
          by_cases hMk : M ≤ k
          · simp only [hMk, ↓reduceIte]; exact (lpBlockFun_continuous _ u).measurable.eNorm
          · simp only [hMk, ↓reduceIte]; exact measurable_const).pow_const p.toReal)
        (fun M => Eventually.of_forall fun x => ENNReal.rpow_le_rpow (htail_le_tl M x) hpr_pos.le)
        hdom_lt ?_
      filter_upwards [hae_fin] with x hx
      have hsum_fin : ∑' k : ℕ, ‖lpBlockFun (dyadicIdx k) u x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
        intro htop
        apply hx
        unfold tlSeqNormENN lqSeqNormENN
        simp only [h2_ne, ↓reduceIte, ENNReal.toReal_ofNat]
        have hrew : (fun k : ℕ => (dyadicWeight 0 (dyadicIdx k) *
              ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ (2 : ℝ)) =
            fun k : ℕ => ‖lpBlockFun (dyadicIdx k) u x‖ₑ ^ (2 : ℝ) := by
          ext k
          have hw : dyadicWeight 0 (dyadicIdx k) = 1 := by
            rw [dyadicWeight_of_ge (dyadicIdx_ge k), mul_zero, Real.rpow_zero, ENNReal.ofReal_one]
          rw [hw, one_mul]
        rw [hrew, htop, ENNReal.top_rpow_of_pos (by positivity)]
      have htail_eq : ∀ M : ℕ, tailSeq M x ^ p.toReal =
          (∑' k : ℕ, if M ≤ k then ‖lpBlockFun (dyadicIdx k) u x‖ₑ ^ (2 : ℝ) else 0) ^
            (p.toReal / 2) := fun M => by
        unfold tailSeq lqSeqNormENN
        simp only [h2_ne, ↓reduceIte, ENNReal.toReal_ofNat]
        rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
        congr 1
        refine tsum_congr fun k => ?_
        split_ifs
        · rfl
        · simp
      simp_rw [htail_eq]
      have ht_inner := tendsto_tsum_tail_zero hsum_fin
      have ht_pow := ((ENNReal.continuous_rpow_const (y := p.toReal / 2)).tendsto 0).comp ht_inner
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (div_pos hpr_pos two_pos)] using
        ht_pow
    rw [← ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpr_pos)]
    exact ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hint_tend
  have hcauchy : CauchySeq fSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let K : ℝ := (3 * C_blk) / lpSquareLowerConst n p
    have hK_pos : 0 < K := div_pos (by positivity) hc_pos
    have ht_real : Tendsto (fun M : ℕ => (tailNorm M).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htail_tendsto
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp ht_real (ε / (K + 1)) (by positivity)
    refine ⟨M₀, fun a ha b hb => ?_⟩
    have hbd_ord : ∀ i j : ℕ, M₀ ≤ i → i ≤ j → dist (fSeq j) (fSeq i) < ε := fun i j hi hij => by
      rw [dist_eq_norm, Lp.norm_def]
      have htail_lt : tailNorm i < ⊤ := by
        have h1 : tailNorm i ≤ triebelLizorkinNorm 0 p 2 u := by
          rw [triebelLizorkinNorm_of_ne_zero_ne_top 0 hp0 hp_top.ne]
          exact ENNReal.rpow_le_rpow
            (lintegral_mono fun x => ENNReal.rpow_le_rpow (htail_le_tl i x) hpr_pos.le)
            (by positivity)
        exact h1.trans_lt hu
      have hmul_bd := hdiff_bd i j hij
      have hfin_rhs : ENNReal.ofReal (3 * C_blk) * tailNorm i ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top htail_lt.ne
      have htoReal := ENNReal.toReal_mono hfin_rhs hmul_bd
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 * C_blk)] at htoReal
      have hle : (eLpNorm ((fSeq j - fSeq i : Lp ℂ p (torusMeasure n)) : Torus n → ℂ)
            p (torusMeasure n)).toReal ≤ K * (tailNorm i).toReal := by
        dsimp only [K]; rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
      have hi' := hM₀ i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hi'
      calc (eLpNorm ((fSeq j - fSeq i : Lp ℂ p (torusMeasure n)) : Torus n → ℂ)
              p (torusMeasure n)).toReal
          ≤ K * (tailNorm i).toReal := hle
        _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hi'.le hK_pos.le
        _ = K / (K + 1) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
        _ = ε := one_mul ε
    rcases le_total a b with hab | hba
    · rw [dist_comm]; exact hbd_ord a b ha hab
    · exact hbd_ord b a hb hba
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f, ?_⟩
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  change PeriodicDist.fourierCoeff n (lpToDist n p f) m = PeriodicDist.fourierCoeff n u m
  rw [fourierCoeff_lpToDist]
  have ht1 := ((continuous_torusFourierCoeff_Lp hp₁ m).tendsto f).comp hf
  have hfc_N : ∀ N : ℕ, torusFourierCoeff n (fSeq N : Torus n → ℂ) m =
      (dyadicLowBump ((N : ℤ) - 1) (freqToEuc m) : ℂ) *
        PeriodicDist.fourierCoeff n u m := fun N => by
    have h1 : torusFourierCoeff n (fSeq N : Torus n → ℂ) m = (S N).fourierCoeff m :=
      integral_congr_ae ((ContinuousMap.coeFn_toLp (p := p) (μ := torusMeasure n) (𝕜 := ℂ)
        (S N).onTorus).mono fun _ ht => by dsimp only; rw [ht])
    rw [h1]; dsimp only [S]
    rw [finset_sum_fourierCoeff_si,
      Finset.sum_congr rfl fun k _ => fourierCoeff_lpBlockSmooth (dyadicIdx k) u m,
      ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2; exact sum_dyadicBump_range_eq N (freqToEuc m)
  simp_rw [Function.comp_def, hfc_N] at ht1
  have ht2 : Tendsto (fun N : ℕ =>
      (dyadicLowBump ((N : ℤ) - 1) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m)
      atTop (𝓝 (PeriodicDist.fourierCoeff n u m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_dyadicLowBump_eq_one m] with N hN
    simp [hN]
  exact tendsto_nhds_unique ht1 ht2

/-- **Theorem 3.3 (1a) (`F⁰_{p,2}(𝕋ⁿ) ≃L[ℂ] L^p(𝕋ⁿ)`):**
For every `1 < p < ∞`, the canonical identification `L^p(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)` restricts to a
topological linear isomorphism `TriebelLizorkinSpace n 0 p 2 ≃L[ℂ] Lp ℂ p (torusMeasure n)`. -/
def tlZeroTwoEquivLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] :
    TriebelLizorkinSpace n 0 p 2 ≃L[ℂ] Lp ℂ p (torusMeasure n) :=
  have hp₁ : 1 < p := Fact.out
  have hp_top : p < ⊤ := Fact.out
  have h12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let toFun : TriebelLizorkinSpace n 0 p 2 → Lp ℂ p (torusMeasure n) := fun u =>
    Classical.choose (exists_lpToDist_of_mem_tlZeroTwo hp₁ hp_top u.mem)
  have htoFun : ∀ u : TriebelLizorkinSpace n 0 p 2, lpToDist n p (toFun u) = u.toDist := fun u =>
    Classical.choose_spec (exists_lpToDist_of_mem_tlZeroTwo hp₁ hp_top u.mem)
  let toLin : TriebelLizorkinSpace n 0 p 2 →ₗ[ℂ] Lp ℂ p (torusMeasure n) :=
    { toFun := toFun
      map_add' := fun u v => lpToDist_injective n p (by
        rw [htoFun, map_add, htoFun, htoFun]; rfl)
      map_smul' := fun c u => lpToDist_injective n p (by
        rw [htoFun, map_smul, htoFun]; rfl) }
  let invLin : Lp ℂ p (torusMeasure n) →ₗ[ℂ] TriebelLizorkinSpace n 0 p 2 :=
    { toFun := fun f => ⟨lpToDist n p f,
        (triebelLizorkinNorm_zero_two_lpToDist_le hp₁ hp_top f).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top)⟩
      map_add' := fun f g => TriebelLizorkinSpace.ext (map_add (lpToDist n p) f g)
      map_smul' := fun c f => TriebelLizorkinSpace.ext (map_smul (lpToDist n p) c f) }
  let toCLM : TriebelLizorkinSpace n 0 p 2 →L[ℂ] Lp ℂ p (torusMeasure n) :=
    toLin.mkContinuous (lpSquareLowerConst n p)⁻¹ fun u => by
      have hc_pos : 0 < lpSquareLowerConst n p := lpSquareLowerConst_pos n hp₁ hp_top
      change ‖toFun u‖ ≤ (lpSquareLowerConst n p)⁻¹ * ‖u‖
      rw [Lp.norm_def, TriebelLizorkinSpace.norm_def]
      have hbd := eLpNorm_le_triebelLizorkinNorm_zero_two_lpToDist hp₁ hp_top (toFun u)
      rw [htoFun u] at hbd
      have htr := ENNReal.toReal_mono u.mem.ne hbd
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at htr
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos]; linarith
  let invCLM : Lp ℂ p (torusMeasure n) →L[ℂ] TriebelLizorkinSpace n 0 p 2 :=
    invLin.mkContinuous (lpSquareUpperConst n p) fun f => by
      have hC_pos : 0 < lpSquareUpperConst n p := lpSquareUpperConst_pos n hp₁ hp_top
      rw [TriebelLizorkinSpace.norm_def, Lp.norm_def]
      have hbd := triebelLizorkinNorm_zero_two_lpToDist_le hp₁ hp_top f
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) hbd
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htr
  ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun u => TriebelLizorkinSpace.ext (htoFun u))
    (fun f => lpToDist_injective n p (htoFun _))

@[simp] theorem lpToDist_tlZeroTwoEquivLp {n : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] (u : TriebelLizorkinSpace n 0 p 2) :
    lpToDist n p (tlZeroTwoEquivLp n p u) = u.toDist :=
  Classical.choose_spec (exists_lpToDist_of_mem_tlZeroTwo (Fact.out : 1 < p) (Fact.out : p < ⊤)
    u.mem)

@[simp] theorem tlZeroTwoEquivLp_symm_toDist {n : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] (f : Lp ℂ p (torusMeasure n)) :
    ((tlZeroTwoEquivLp n p).symm f).toDist = lpToDist n p f := rfl

/-! ### Part 3: Algebraic properties of `distLpNorm` and Bessel potential spaces `H^{s,p}(𝕋ⁿ)` -/

theorem distLpNorm_zero {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    distLpNorm p (0 : PeriodicDist n) = 0 := by
  have h0 : lpToDist n p (0 : Lp ℂ p (torusMeasure n)) = 0 := map_zero _
  rw [← h0, distLpNorm_lpToDist]
  exact (eLpNorm_congr_ae (Lp.coeFn_zero ℂ p (torusMeasure n))).trans eLpNorm_zero

theorem distLpNorm_neg {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) :
    distLpNorm p (-u) = distLpNorm p u := by
  classical
  by_cases hu : IsLpDist p u
  · obtain ⟨f, rfl⟩ := hu
    rw [← map_neg, distLpNorm_lpToDist, distLpNorm_lpToDist,
      eLpNorm_congr_ae (Lp.coeFn_neg f), eLpNorm_neg]
  · have hneg : ¬IsLpDist p (-u) := fun ⟨f, hf⟩ => hu ⟨-f, by rw [map_neg, hf, neg_neg]⟩
    simp only [distLpNorm, show ¬∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = u from hu,
      show ¬∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = -u from hneg, ↓reduceDIte]

theorem distLpNorm_add_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u v : PeriodicDist n) :
    distLpNorm p (u + v) ≤ distLpNorm p u + distLpNorm p v := by
  classical
  by_cases hu : IsLpDist p u
  · by_cases hv : IsLpDist p v
    · obtain ⟨f, rfl⟩ := hu; obtain ⟨g, rfl⟩ := hv
      rw [← map_add, distLpNorm_lpToDist, distLpNorm_lpToDist, distLpNorm_lpToDist,
        eLpNorm_congr_ae (Lp.coeFn_add f g)]
      exact eLpNorm_add_le (Fact.out : 1 ≤ p)
    · have hv_top : distLpNorm p v = ⊤ := by
        simp only [distLpNorm, show ¬∃ g : Lp ℂ p (torusMeasure n), lpToDist n p g = v from hv,
          ↓reduceDIte]
      rw [hv_top, add_top]; exact le_top
  · have hu_top : distLpNorm p u = ⊤ := by
      simp only [distLpNorm, show ¬∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = u from hu,
        ↓reduceDIte]
    rw [hu_top, top_add]; exact le_top

theorem distLpNorm_smul {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ) (u : PeriodicDist n) :
    distLpNorm p (c • u) = ‖c‖ₑ * distLpNorm p u := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [distLpNorm_zero]
  · by_cases hu : IsLpDist p u
    · obtain ⟨f, rfl⟩ := hu
      rw [← map_smul, distLpNorm_lpToDist, distLpNorm_lpToDist,
        eLpNorm_congr_ae (Lp.coeFn_smul c f)]
      exact eLpNorm_const_smul c (f : Torus n → ℂ) p (torusMeasure n)
    · have hcu : ¬IsLpDist p (c • u) := fun ⟨f, hf⟩ =>
        hu ⟨c⁻¹ • f, by rw [map_smul, hf, inv_smul_smul₀ hc]⟩
      have hu_top : distLpNorm p u = ⊤ := by
        simp only [distLpNorm, show ¬∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = u from hu,
          ↓reduceDIte]
      have hcu_top : distLpNorm p (c • u) = ⊤ := by
        simp only [distLpNorm, show ¬∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = c • u from hcu,
          ↓reduceDIte]
      rw [hu_top, hcu_top, ENNReal.mul_top (by simp [hc])]

theorem distLpNorm_eq_zero_iff {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) :
    distLpNorm p u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    have hu : IsLpDist p u := (isLpDist_iff_distLpNorm_lt_top p u).mpr (h0 ▸ ENNReal.zero_lt_top)
    obtain ⟨f, rfl⟩ := hu
    rw [distLpNorm_lpToDist] at h0
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
    have hf0 : (f : Torus n → ℂ) =ᵐ[torusMeasure n] 0 :=
      (eLpNorm_eq_zero_iff hp0).mp h0
    have hf : f = 0 := Lp.ext (hf0.trans (Lp.coeFn_zero ℂ p (torusMeasure n)).symm)
    rw [hf, map_zero]
  · rintro rfl; exact distLpNorm_zero p

/-- The periodic Bessel potential space `H^{s,p}(𝕋ⁿ) = {u ∈ 𝒟'(𝕋ⁿ) : J^s u ∈ L^p(𝕋ⁿ)}`
for arbitrary regularity `s : ℝ` and `1 ≤ p ≤ ∞`. -/
structure BesselPotentialSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Underlying periodic distribution `u ∈ 𝒟'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Proof that `J^s u ∈ L^p(𝕋ⁿ)`. -/
  mem : IsLpDist p (besselPotential s toDist)

namespace BesselPotentialSpace

variable {n : ℕ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[ext]
theorem ext {u v : BesselPotentialSpace n s p} (h : u.toDist = v.toDist) : u = v := by
  cases u; cases v; congr

instance : Zero (BesselPotentialSpace n s p) :=
  ⟨⟨0, ⟨0, by rw [map_zero, map_zero]⟩⟩⟩

instance : Add (BesselPotentialSpace n s p) :=
  ⟨fun u v => ⟨u.toDist + v.toDist, by
    obtain ⟨f, hf⟩ := u.mem; obtain ⟨g, hg⟩ := v.mem
    exact ⟨f + g, by rw [map_add, hf, hg, map_add]⟩⟩⟩

instance : Neg (BesselPotentialSpace n s p) :=
  ⟨fun u => ⟨-u.toDist, by
    obtain ⟨f, hf⟩ := u.mem
    exact ⟨-f, by rw [map_neg, hf, map_neg]⟩⟩⟩

instance : SMul ℂ (BesselPotentialSpace n s p) :=
  ⟨fun c u => ⟨c • u.toDist, by
    obtain ⟨f, hf⟩ := u.mem
    exact ⟨c • f, by rw [map_smul, hf, map_smul]⟩⟩⟩

@[simp] theorem zero_toDist : (0 : BesselPotentialSpace n s p).toDist = 0 := rfl
@[simp] theorem neg_toDist (u : BesselPotentialSpace n s p) : (-u).toDist = -u.toDist := rfl

@[simp] theorem add_toDist (u v : BesselPotentialSpace n s p) :
    (u + v).toDist = u.toDist + v.toDist := rfl

@[simp] theorem smul_toDist (c : ℂ) (u : BesselPotentialSpace n s p) :
    (c • u).toDist = c • u.toDist := rfl

instance : AddCommGroup (BesselPotentialSpace n s p) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (BesselPotentialSpace n s p) where
  one_smul u := ext (one_smul ℂ u.toDist)
  mul_smul a b u := ext (mul_smul a b u.toDist)
  smul_zero a := ext (smul_zero a)
  smul_add a u v := ext (smul_add a u.toDist v.toDist)
  add_smul a b u := ext (add_smul a b u.toDist)
  zero_smul u := ext (zero_smul ℂ u.toDist)

theorem distLpNorm_lt_top (u : BesselPotentialSpace n s p) :
    distLpNorm p (besselPotential s u.toDist) < ⊤ :=
  (isLpDist_iff_distLpNorm_lt_top p _).mp u.mem

instance : NormedAddCommGroup (BesselPotentialSpace n s p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u => (distLpNorm p (besselPotential s u.toDist)).toReal
      map_zero' := by rw [zero_toDist, map_zero, distLpNorm_zero, ENNReal.toReal_zero]
      add_le' := fun u v => by
        rw [add_toDist, map_add, ← ENNReal.toReal_add u.distLpNorm_lt_top.ne v.distLpNorm_lt_top.ne]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨u.distLpNorm_lt_top.ne, v.distLpNorm_lt_top.ne⟩)
          (distLpNorm_add_le p _ _)
      neg' := fun u => by rw [neg_toDist, map_neg, distLpNorm_neg]
      eq_zero_of_map_eq_zero' := fun u h => by
        rw [ENNReal.toReal_eq_zero_iff] at h
        rcases h with h0 | ht
        · have hJ0 := (distLpNorm_eq_zero_iff p _).mp h0
          have := congrArg (besselPotential (-s)) hJ0
          rw [besselPotential_neg_comp, map_zero] at this
          exact ext this
        · exact False.elim (u.distLpNorm_lt_top.ne ht) }

theorem norm_def (u : BesselPotentialSpace n s p) :
    ‖u‖ = (distLpNorm p (besselPotential s u.toDist)).toReal := rfl

instance : NormedSpace ℂ (BesselPotentialSpace n s p) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, smul_toDist, map_smul, distLpNorm_smul,
      ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

end BesselPotentialSpace

/-- **Theorem 3.3 (1b) (`F^s_{p,2}(𝕋ⁿ) ≃L[ℂ] H^{s,p}(𝕋ⁿ)`):**
For every `s : ℝ` and `1 < p < ∞`, the identity on `𝒟'(𝕋ⁿ)` restricts to a topological linear
isomorphism `TriebelLizorkinSpace n s p 2 ≃L[ℂ] BesselPotentialSpace n s p`. -/
def tlTwoEquivBesselPotential (n : ℕ) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] :
    TriebelLizorkinSpace n s p 2 ≃L[ℂ] BesselPotentialSpace n s p :=
  have hp₁ : 1 < p := Fact.out
  have hp_top : p < ⊤ := Fact.out
  have h12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hlt2 : (1 : ℝ≥0∞) < 2 := by norm_num
  let hLift := triebelLizorkinNorm_besselPotential_equiv n s hp₁ hp_top hlt2
  let cL : ℝ := hLift.choose
  let CL : ℝ := hLift.choose_spec.choose
  have hcL_pos : 0 < cL := hLift.choose_spec.choose_spec.1
  have hCL_pos : 0 < CL := hLift.choose_spec.choose_spec.2.1
  have hL := hLift.choose_spec.choose_spec.2.2
  have hc_pos : 0 < lpSquareLowerConst n p := lpSquareLowerConst_pos n hp₁ hp_top
  have hC_pos : 0 < lpSquareUpperConst n p := lpSquareUpperConst_pos n hp₁ hp_top
  have hfwd_norm : ∀ u : PeriodicDist n,
      distLpNorm p (besselPotential s u) ≤
        ENNReal.ofReal ((lpSquareLowerConst n p)⁻¹ * CL) *
          triebelLizorkinNorm s p 2 u := fun u => by
    by_cases hu : triebelLizorkinNorm s p 2 u < ⊤
    · have h0 : triebelLizorkinNorm 0 p 2 (besselPotential s u) ≤
          ENNReal.ofReal CL * triebelLizorkinNorm s p 2 u := by
        have h' := (hL s u).2
        rw [sub_self] at h'
        exact h'
      have h0_lt : triebelLizorkinNorm 0 p 2 (besselPotential s u) < ⊤ :=
        h0.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)
      obtain ⟨f, hf⟩ := exists_lpToDist_of_mem_tlZeroTwo hp₁ hp_top h0_lt
      rw [← hf, distLpNorm_lpToDist]
      have hlp := eLpNorm_le_triebelLizorkinNorm_zero_two_lpToDist hp₁ hp_top f
      rw [hf] at hlp
      have hmul := mul_le_mul_right (hlp.trans h0) (ENNReal.ofReal (lpSquareLowerConst n p)⁻¹)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
        inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul,
        ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)] at hmul
      exact hmul
    · rw [not_lt, top_le_iff] at hu
      rw [hu, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hbwd_norm : ∀ u : PeriodicDist n,
      triebelLizorkinNorm s p 2 u ≤
        ENNReal.ofReal (cL⁻¹ * lpSquareUpperConst n p) *
          distLpNorm p (besselPotential s u) := fun u => by
    by_cases hu : IsLpDist p (besselPotential s u)
    · obtain ⟨f, hf⟩ := hu
      have h1 : ENNReal.ofReal cL * triebelLizorkinNorm s p 2 u ≤
          triebelLizorkinNorm 0 p 2 (besselPotential s u) := by
        have h' := (hL s u).1
        rw [sub_self] at h'
        exact h'
      have h2 : triebelLizorkinNorm 0 p 2 (besselPotential s u) ≤
          ENNReal.ofReal (lpSquareUpperConst n p) * distLpNorm p (besselPotential s u) := by
        rw [← hf, distLpNorm_lpToDist]
        exact triebelLizorkinNorm_zero_two_lpToDist_le hp₁ hp_top f
      have hmul := mul_le_mul_right (h1.trans h2) (ENNReal.ofReal cL⁻¹)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcL_pos.le),
        inv_mul_cancel₀ hcL_pos.ne', ENNReal.ofReal_one, one_mul,
        ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcL_pos.le)] at hmul
      exact hmul
    · have htop : distLpNorm p (besselPotential s u) = ⊤ := by
        by_contra hne
        exact hu ((isLpDist_iff_distLpNorm_lt_top p _).mpr (lt_top_iff_ne_top.mpr hne))
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  let toCLM : TriebelLizorkinSpace n s p 2 →L[ℂ] BesselPotentialSpace n s p :=
    LinearMap.mkContinuous
      { toFun := fun u => ⟨u.toDist, (isLpDist_iff_distLpNorm_lt_top p _).mpr
          ((hfwd_norm u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ((lpSquareLowerConst n p)⁻¹ * CL) fun u => by
        rw [BesselPotentialSpace.norm_def, TriebelLizorkinSpace.norm_def]
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) (hfwd_norm u.toDist)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  let invCLM : BesselPotentialSpace n s p →L[ℂ] TriebelLizorkinSpace n s p 2 :=
    LinearMap.mkContinuous
      { toFun := fun v => ⟨v.toDist,
          (hbwd_norm v.toDist).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top v.distLpNorm_lt_top)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (cL⁻¹ * lpSquareUpperConst n p) fun v => by
        rw [TriebelLizorkinSpace.norm_def, BesselPotentialSpace.norm_def]
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.distLpNorm_lt_top.ne) (hbwd_norm v.toDist)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  ContinuousLinearEquiv.equivOfInverse toCLM invCLM (fun _ => rfl) (fun _ => rfl)

@[simp] theorem tlTwoEquivBesselPotential_toDist {n : ℕ} (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] (u : TriebelLizorkinSpace n s p 2) :
    (tlTwoEquivBesselPotential n s p u).toDist = u.toDist := rfl

@[simp] theorem tlTwoEquivBesselPotential_symm_toDist {n : ℕ} (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] (v : BesselPotentialSpace n s p) :
    ((tlTwoEquivBesselPotential n s p).symm v).toDist = v.toDist := rfl

/-! ### Part 4: Classical Sobolev space `W^{k,p}(𝕋ⁿ)` and `F^k_{p,2} ≃L[ℂ] W^{k,p}` -/

/-- The classical periodic Sobolev space
`W^{k,p}(𝕋ⁿ) = {u ∈ 𝒟'(𝕋ⁿ) : ∀ |α| ≤ k, ∂^α u ∈ L^p(𝕋ⁿ)}` for `k : ℕ` and `1 ≤ p ≤ ∞`. -/
structure SobolevSpaceLp (n : ℕ) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Underlying periodic distribution `u ∈ 𝒟'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Proof that every distributional derivative of order `≤ k` lies in `L^p(𝕋ⁿ)`. -/
  mem : IsSobolev k p toDist

namespace SobolevSpaceLp

variable {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[ext]
theorem ext {u v : SobolevSpaceLp n k p} (h : u.toDist = v.toDist) : u = v := by
  cases u; cases v; congr

instance : Zero (SobolevSpaceLp n k p) :=
  ⟨⟨0, fun α _ => ⟨0, by rw [map_zero, map_zero]⟩⟩⟩

instance : Add (SobolevSpaceLp n k p) :=
  ⟨fun u v => ⟨u.toDist + v.toDist, fun α hα => by
    obtain ⟨f, hf⟩ := u.mem α hα; obtain ⟨g, hg⟩ := v.mem α hα
    exact ⟨f + g, by rw [map_add, hf, hg, map_add]⟩⟩⟩

instance : Neg (SobolevSpaceLp n k p) :=
  ⟨fun u => ⟨-u.toDist, fun α hα => by
    obtain ⟨f, hf⟩ := u.mem α hα
    exact ⟨-f, by rw [map_neg, hf, map_neg]⟩⟩⟩

instance : SMul ℂ (SobolevSpaceLp n k p) :=
  ⟨fun c u => ⟨c • u.toDist, fun α hα => by
    obtain ⟨f, hf⟩ := u.mem α hα
    exact ⟨c • f, by rw [map_smul, hf, map_smul]⟩⟩⟩

@[simp] theorem zero_toDist : (0 : SobolevSpaceLp n k p).toDist = 0 := rfl
@[simp] theorem neg_toDist (u : SobolevSpaceLp n k p) : (-u).toDist = -u.toDist := rfl

@[simp] theorem add_toDist (u v : SobolevSpaceLp n k p) :
    (u + v).toDist = u.toDist + v.toDist := rfl

@[simp] theorem smul_toDist (c : ℂ) (u : SobolevSpaceLp n k p) :
    (c • u).toDist = c • u.toDist := rfl

instance : AddCommGroup (SobolevSpaceLp n k p) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (SobolevSpaceLp n k p) where
  one_smul u := ext (one_smul ℂ u.toDist)
  mul_smul a b u := ext (mul_smul a b u.toDist)
  smul_zero a := ext (smul_zero a)
  smul_add a u v := ext (smul_add a u.toDist v.toDist)
  add_smul a b u := ext (add_smul a b u.toDist)
  zero_smul u := ext (zero_smul ℂ u.toDist)

theorem sobolevNorm_lt_top (u : SobolevSpaceLp n k p) : sobolevNorm k p u.toDist < ⊤ :=
  ENNReal.sum_lt_top.mpr fun α hα =>
    (isLpDist_iff_distLpNorm_lt_top p _).mp (u.mem α (mem_multiIndexBall_iff.mp hα))

private theorem distDeriv_zero_eq (u : PeriodicDist n) :
    PeriodicDist.distDeriv (0 : MultiIndex n) u = u := by
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv (0 : MultiIndex n) u) m =
    PeriodicDist.fourierCoeff n u m
  rw [PeriodicDist.fourierCoeff_distDeriv, fourierDerivSymbol]
  simp

instance : NormedAddCommGroup (SobolevSpaceLp n k p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u => (sobolevNorm k p u.toDist).toReal
      map_zero' := by
        rw [zero_toDist]
        have h0 : sobolevNorm k p (0 : PeriodicDist n) = 0 := by
          unfold sobolevNorm
          exact Finset.sum_eq_zero fun α _ => by rw [map_zero, distLpNorm_zero]
        rw [h0, ENNReal.toReal_zero]
      add_le' := fun u v => by
        rw [add_toDist, ← ENNReal.toReal_add u.sobolevNorm_lt_top.ne v.sobolevNorm_lt_top.ne]
        refine ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨u.sobolevNorm_lt_top.ne, v.sobolevNorm_lt_top.ne⟩) ?_
        unfold sobolevNorm
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun α _ => by rw [map_add]; exact distLpNorm_add_le p _ _
      neg' := fun u => by
        rw [neg_toDist]
        congr 1; unfold sobolevNorm
        exact Finset.sum_congr rfl fun α _ => by rw [map_neg, distLpNorm_neg]
      eq_zero_of_map_eq_zero' := fun u h => by
        rw [ENNReal.toReal_eq_zero_iff] at h
        rcases h with h0 | ht
        · have h0_mem : (0 : MultiIndex n) ∈ multiIndexBall n k :=
            mem_multiIndexBall_iff.mpr (by simp [multiIndexAbs])
          have hle : distLpNorm p u.toDist ≤ sobolevNorm k p u.toDist :=
            calc distLpNorm p u.toDist
                = distLpNorm p (PeriodicDist.distDeriv (0 : MultiIndex n) u.toDist) := by
                    rw [distDeriv_zero_eq]
              _ ≤ sobolevNorm k p u.toDist :=
                    Finset.single_le_sum
                      (f := fun α => distLpNorm p (PeriodicDist.distDeriv α u.toDist))
                      (fun _ _ => zero_le) h0_mem
          have hu0 : distLpNorm p u.toDist = 0 := le_antisymm (hle.trans_eq h0) zero_le
          exact ext ((distLpNorm_eq_zero_iff p u.toDist).mp hu0)
        · exact False.elim (u.sobolevNorm_lt_top.ne ht) }

theorem norm_def (u : SobolevSpaceLp n k p) : ‖u‖ = (sobolevNorm k p u.toDist).toReal := rfl

instance : NormedSpace ℂ (SobolevSpaceLp n k p) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, smul_toDist]
    have hsmul : sobolevNorm k p (c • u.toDist) = ‖c‖ₑ * sobolevNorm k p u.toDist := by
      unfold sobolevNorm; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [map_smul, distLpNorm_smul]
    rw [hsmul, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

end SobolevSpaceLp

/-- Topological linear isomorphism `H^{k,p}(𝕋ⁿ) ≃L[ℂ] W^{k,p}(𝕋ⁿ)` for every `k : ℕ` and
`1 < p < ∞`, bundling `LittlewoodPaley.besselPotential_iff_sobolev`. -/
def besselPotentialEquivSobolev (n : ℕ) (k : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] :
    BesselPotentialSpace n (k : ℝ) p ≃L[ℂ] SobolevSpaceLp n k p :=
  have hp₁ : 1 < p := Fact.out
  have hp_top : p < ⊤ := Fact.out
  let hEq := besselPotential_iff_sobolev (n := n) k hp₁ hp_top
  let c : ℝ := hEq.choose
  let C : ℝ := hEq.choose_spec.choose
  have hc_pos : 0 < c := hEq.choose_spec.choose_spec.1
  have hC_pos : 0 < C := hEq.choose_spec.choose_spec.2.1
  have hS := hEq.choose_spec.choose_spec.2.2
  let toCLM : BesselPotentialSpace n (k : ℝ) p →L[ℂ] SobolevSpaceLp n k p :=
    LinearMap.mkContinuous
      { toFun := fun u => ⟨u.toDist, (hS u.toDist).1.mp (by
          unfold IsBesselPotential
          rw [besselPotentialDist_eq_besselPotential]
          exact u.mem)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      c⁻¹ fun u => by
        change (sobolevNorm k p u.toDist).toReal ≤
          c⁻¹ * (distLpNorm p (besselPotential (k : ℝ) u.toDist)).toReal
        have h1 : ENNReal.ofReal c * sobolevNorm k p u.toDist ≤
            distLpNorm p (besselPotential (k : ℝ) u.toDist) := by
          have h' := (hS u.toDist).2.1
          unfold besselPotentialNorm at h'
          rwa [besselPotentialDist_eq_besselPotential] at h'
        have htr := ENNReal.toReal_mono u.distLpNorm_lt_top.ne h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at htr
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos]; linarith
  let invCLM : SobolevSpaceLp n k p →L[ℂ] BesselPotentialSpace n (k : ℝ) p :=
    LinearMap.mkContinuous
      { toFun := fun v => ⟨v.toDist, by
          have := (hS v.toDist).1.mpr v.mem
          unfold IsBesselPotential at this
          rwa [besselPotentialDist_eq_besselPotential] at this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      C fun v => by
        change (distLpNorm p (besselPotential (k : ℝ) v.toDist)).toReal ≤
          C * (sobolevNorm k p v.toDist).toReal
        have h2 : distLpNorm p (besselPotential (k : ℝ) v.toDist) ≤
            ENNReal.ofReal C * sobolevNorm k p v.toDist := by
          have h' := (hS v.toDist).2.2
          unfold besselPotentialNorm at h'
          rwa [besselPotentialDist_eq_besselPotential] at h'
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.sobolevNorm_lt_top.ne) h2
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htr
  ContinuousLinearEquiv.equivOfInverse toCLM invCLM (fun _ => rfl) (fun _ => rfl)

@[simp] theorem besselPotentialEquivSobolev_toDist {n k : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] (u : BesselPotentialSpace n (k : ℝ) p) :
    (besselPotentialEquivSobolev n k p u).toDist = u.toDist := rfl

@[simp] theorem besselPotentialEquivSobolev_symm_toDist {n k : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] (v : SobolevSpaceLp n k p) :
    ((besselPotentialEquivSobolev n k p).symm v).toDist = v.toDist := rfl

/-- **Theorem 3.3 (1c) (`F^k_{p,2}(𝕋ⁿ) ≃L[ℂ] W^{k,p}(𝕋ⁿ)`):**
For every `k : ℕ` and `1 < p < ∞`, the identity on `𝒟'(𝕋ⁿ)` restricts to a topological linear
isomorphism `TriebelLizorkinSpace n (k : ℝ) p 2 ≃L[ℂ] SobolevSpaceLp n k p`. -/
def tlNatTwoEquivSobolev (n : ℕ) (k : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] :
    TriebelLizorkinSpace n (k : ℝ) p 2 ≃L[ℂ] SobolevSpaceLp n k p :=
  (tlTwoEquivBesselPotential n (k : ℝ) p).trans (besselPotentialEquivSobolev n k p)

@[simp] theorem tlNatTwoEquivSobolev_toDist {n k : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] (u : TriebelLizorkinSpace n (k : ℝ) p 2) :
    (tlNatTwoEquivSobolev n k p u).toDist = u.toDist := rfl

@[simp] theorem tlNatTwoEquivSobolev_symm_toDist {n k : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] (v : SobolevSpaceLp n k p) :
    ((tlNatTwoEquivSobolev n k p).symm v).toDist = v.toDist := rfl

/-! ### Part 5: Theorem 3.3 (`thm:book-scale-identifications`) -/

/-- **Theorem 3.3 (Unified Scale Identifications and Jawerth–Franke Embeddings)**,
faithful to `thm:book-scale-identifications` in Analysis Book Three:
1. *Classical identifications* (`1 < p < ∞`):
   - `F⁰_{p,2}(𝕋ⁿ) ≃L[ℂ] L^p(𝕋ⁿ)`
   - `F^s_{p,2}(𝕋ⁿ) ≃L[ℂ] H^{s,p}(𝕋ⁿ)` for every `s : ℝ`
   - `F^k_{p,2}(𝕋ⁿ) ≃L[ℂ] W^{k,p}(𝕋ⁿ)` for every `k : ℕ`
2. *Minkowski comparison* (`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`):
   - `B^s_{p, min(p,q)}(𝕋ⁿ) ↪ F^s_{p,q}(𝕋ⁿ) ↪ B^s_{p, max(p,q)}(𝕋ⁿ)` and isometric
     `F^s_{p,p}(𝕋ⁿ) ≃L[ℂ] B^s_{p,p}(𝕋ⁿ)`.
3. *Jawerth–Franke and `q`-independent Sobolev embeddings* (`1 < p₁ < p₂ < ∞`,
   `1 < q₁, q₂ ≤ ∞`, `s₁ - n/p₁ = s₂ - n/p₂`):
   - `F^{s₁}_{p₁,∞}(𝕋ⁿ) ↪ B^{s₂}_{p₂,p₁}(𝕋ⁿ)` (Jawerth)
   - `B^{s₁}_{p₁,p₂}(𝕋ⁿ) ↪ F^{s₂}_{p₂,q₂}(𝕋ⁿ)` (Franke)
   - `F^{s₁}_{p₁,q₁}(𝕋ⁿ) ↪ F^{s₂}_{p₂,q₂}(𝕋ⁿ)` (`q`-independent Sobolev). -/
theorem thm_triebel_lizorkin_identifications (n : ℕ) :
    (∀ (p : ℝ≥0∞) [Fact (1 < p)] [Fact (p < ⊤)],
      letI : Fact (1 ≤ p) := ⟨(Fact.out : 1 < p).le⟩
      (∃ e₀ : TriebelLizorkinSpace n 0 p 2 ≃L[ℂ] Lp ℂ p (torusMeasure n),
        (∀ u, lpToDist n p (e₀ u) = u.toDist) ∧
        (∀ f, (e₀.symm f).toDist = lpToDist n p f)) ∧
      (∀ s : ℝ, ∃ eH : TriebelLizorkinSpace n s p 2 ≃L[ℂ] BesselPotentialSpace n s p,
        (∀ u, (eH u).toDist = u.toDist) ∧
        (∀ v, (eH.symm v).toDist = v.toDist)) ∧
      (∀ k : ℕ, ∃ eW : TriebelLizorkinSpace n (k : ℝ) p 2 ≃L[ℂ] SobolevSpaceLp n k p,
        (∀ u, (eW u).toDist = u.toDist) ∧
        (∀ v, (eW.symm v).toDist = v.toDist))) ∧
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
  refine ⟨fun p _ _ => ?_, (thm_jawerth_franke_embeddings n).1,
    (thm_jawerth_franke_embeddings n).2⟩
  have : Fact (1 ≤ p) := ⟨(Fact.out : 1 < p).le⟩
  exact ⟨⟨tlZeroTwoEquivLp n p, fun u => lpToDist_tlZeroTwoEquivLp p u, fun _ => rfl⟩,
    fun s => ⟨tlTwoEquivBesselPotential n s p, fun _ => rfl, fun _ => rfl⟩,
    fun k => ⟨tlNatTwoEquivSobolev n k p, fun _ => rfl, fun _ => rfl⟩⟩

end BotgeAnalysis3Lean.TriebelLizorkin
