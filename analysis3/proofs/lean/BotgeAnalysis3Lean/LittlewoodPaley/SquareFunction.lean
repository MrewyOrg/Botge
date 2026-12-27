/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.LittlewoodPaley.SquareFunctionCore

/-!
# Littlewood–Paley Square-Function Equivalence and `H^{k,p} ≃ W^{k,p}` on `𝕋ⁿ`

Completes Theorem 1.4 (`thm:book-square-function`) of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`), building on `SquareFunctionCore.lean`:

* `lpBlockLp`, `hasSum_lpBlockLp`, `tendsto_lpLow_eLpNorm`: unconditional convergence of
  `∑_{j ≥ -1} Δ_j f` to `f` in `L^p(𝕋ⁿ)` for all `1 < p < ∞`.
* `exists_mhMultiplier_lp`: `L^p(𝕋ⁿ)` extension of `periodicMultiplier m` (`1 < p < ∞`) with exact
  Fourier multiplier law on all of `L^p(𝕋ⁿ)`.
* `besselPotentialDist`, `IsBesselPotential`, `IsSobolev`, `besselDerivSymbol`,
  `besselPotential_iff_sobolev`: coincidence `H^{k,p}(𝕋ⁿ) = W^{k,p}(𝕋ⁿ)` with two-sided equivalent
  norms for every `k : ℕ`, `1 < p < ∞`.
* `thm_littlewood_paley_square_function`: combined export of Theorem 1.4.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology ComplexConjugate
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core

namespace BotgeAnalysis3Lean.LittlewoodPaley
open SmoothPeriodic (multiIndexBall mem_multiIndexBall_iff)

/-! ### Part 3b: Square-function lower bound by duality -/

/-- **Theorem 1.4, Step 2 (Square-function lower bound by duality):**
For `1 < p < ∞` and `f ∈ L^p(𝕋ⁿ)`, `c_{n,p} ‖f‖_{L^p} ≤ ‖S f‖_{L^p}`. -/
theorem eLpNorm_le_lpSquare {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    {f : Torus n → ℂ} (hf : MemLp f p volume) :
    ENNReal.ofReal (lpSquareLowerConst n p) * eLpNorm f p volume ≤
      eLpNorm (lpSquare f) p volume := by
  have hq1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top.ne hp₁
  have hconj := Real.HolderConjugate.conjExponent hq1
  set p' : ℝ≥0∞ := ENNReal.ofReal p.toReal.conjExponent
  have hp'₁ : 1 < p' := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hconj.symm.pos).mpr hconj.symm.lt
  have hp'_top : p' < ⊤ := ENNReal.ofReal_lt_top
  set C_dual : ℝ := 3 * lpSquareUpperConst n p'
  have hCd_pos : 0 < C_dual := mul_pos (by norm_num) (lpSquareUpperConst_pos n hp'₁ hp'_top)
  have hLinf : ∀ h : Torus n → ℂ, MemLp h ⊤ volume →
      eLpNorm h p volume ≤ ENNReal.ofReal C_dual * eLpNorm (lpSquare h) p volume := fun h hh => by
    have hhp : MemLp h p volume := hh.mono_exponent le_top
    have hh2 : MemLp h 2 volume := hh.mono_exponent le_top
    refine eLpNorm_le_of_dual_pair hp₁ hp_top hh fun g hg => ?_
    have hg1 : Integrable g volume := memLp_one_iff_integrable.mp (hg.mono_exponent le_top)
    have hg2 : MemLp g 2 volume := hg.mono_exponent le_top
    have hparseval : Tendsto (fun N : ℕ =>
        ∫ x : Torus n, (∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) * conj (g x))
        atTop (𝓝 (∫ x : Torus n, h x * conj (g x))) := by
      have hinner : ∫ x : Torus n, h x * conj (g x) =
          ∑' m : Freq n, torusFourierCoeff n h m * conj (torusFourierCoeff n g m) := by
        have hhb := (torusFourierBasis n).hasSum_inner_mul_inner (hg2.toLp g) (hh2.toLp h)
        have hI : inner ℂ (hg2.toLp g) (hh2.toLp h) = ∫ x : Torus n, h x * conj (g x) := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hg2.coeFn_toLp, hh2.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply]
        rw [← hI, ← hhb.tsum_eq]
        refine tsum_congr fun m => ?_
        have h1 : torusFourierCoeff n (hh2.toLp h : Torus n → ℂ) m = torusFourierCoeff n h m :=
          integral_congr_ae (hh2.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
        have h2 : torusFourierCoeff n (hg2.toLp g : Torus n → ℂ) m = torusFourierCoeff n g m :=
          integral_congr_ae (hg2.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
        rw [← inner_conj_symm (hg2.toLp g) (torusFourierBasis n m),
          ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
          torusFourierBasis_repr, torusFourierBasis_repr, h1, h2]; ring
      have hterm_N : ∀ N : ℕ,
          ∫ x : Torus n, (∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) * conj (g x) =
            ∑' m : Freq n, (dyadicLowBump ((N : ℤ) - 1) (freqToEuc m) : ℂ) *
              (torusFourierCoeff n h m * conj (torusFourierCoeff n g m)) := fun N => by
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum (Finset.range N) fun j _ =>
          integrable_mul_conj_sf (lpBlockFn_continuous _ h) hg1]
        simp_rw [integral_lpBlockFn_mul_conj _ h hg1, integral_lpBlockFn_mul_conj_tilde]
        have hM : ∀ j ∈ Finset.range N, freqBox n (lpFreqBound ((j : ℤ) - 1)) ⊆
            freqBox n (lpFreqBound ((N : ℤ) - 1)) := fun j hj m hm => by
          rw [mem_freqBox_iff] at hm ⊢; intro i; refine (hm i).trans ?_
          have hjN : j < N := Finset.mem_range.mp hj
          unfold lpFreqBound; split_ifs with h1 h2 h2
          · exact le_rfl
          · have : (1 : ℕ) ≤ 2 ^ (((N : ℤ) - 1).toNat) := Nat.one_le_two_pow; omega
          · omega
          · have hpow : 2 ^ (((j : ℤ) - 1).toNat) ≤ 2 ^ (((N : ℤ) - 1).toNat) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
        have hfin : ∑ j ∈ Finset.range N, ∑ m ∈ freqBox n (lpFreqBound ((j : ℤ) - 1)),
              (dyadicBump ((j : ℤ) - 1) (freqToEuc m) : ℂ) * torusFourierCoeff n h m *
                conj (torusFourierCoeff n g m) =
            ∑ m ∈ freqBox n (lpFreqBound ((N : ℤ) - 1)),
              (dyadicLowBump ((N : ℤ) - 1) (freqToEuc m) : ℂ) *
                (torusFourierCoeff n h m * conj (torusFourierCoeff n g m)) := by
          have hex : ∀ j ∈ Finset.range N,
              ∑ m ∈ freqBox n (lpFreqBound ((j : ℤ) - 1)),
                (dyadicBump ((j : ℤ) - 1) (freqToEuc m) : ℂ) * torusFourierCoeff n h m *
                  conj (torusFourierCoeff n g m) =
              ∑ m ∈ freqBox n (lpFreqBound ((N : ℤ) - 1)),
                (dyadicBump ((j : ℤ) - 1) (freqToEuc m) : ℂ) * torusFourierCoeff n h m *
                  conj (torusFourierCoeff n g m) := fun j hj =>
            Finset.sum_subset (hM j hj) fun m _ hnot => by
              have h0 : dyadicBump ((j : ℤ) - 1) (freqToEuc m) = 0 := by
                by_contra hne; exact hnot (mem_freqBox_of_dyadicBump_ne_zero hne)
              simp [h0]
          rw [Finset.sum_congr rfl hex, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp_rw [mul_assoc, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_dyadicBump_range_eq]
        rw [hfin, tsum_eq_sum (s := freqBox n (lpFreqBound ((N : ℤ) - 1)))]
        intro m hnot
        have h0 : dyadicLowBump ((N : ℤ) - 1) (freqToEuc m) = 0 := by
          by_contra hne; exact hnot (mem_freqBox_of_dyadicLowBump_ne_zero hne)
        simp [h0]
      simp_rw [hterm_N]; rw [hinner]
      have hsumm : Summable fun m : Freq n =>
          ‖torusFourierCoeff n h m * conj (torusFourierCoeff n g m)‖ := by
        have h1 := ((torusFourierBasis n).repr (hh2.toLp h)).2.summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        have h2 := ((torusFourierBasis n).repr (hg2.toLp g)).2.summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          ((h1.add h2).mul_left (1 / 2 : ℝ))
        have hf1' : torusFourierCoeff n (hh2.toLp h : Torus n → ℂ) m = torusFourierCoeff n h m :=
          integral_congr_ae (hh2.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
        have hg1' : torusFourierCoeff n (hg2.toLp g : Torus n → ℂ) m = torusFourierCoeff n g m :=
          integral_congr_ae (hg2.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, torusFourierBasis_repr, hf1', hg1']
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [sq_nonneg (‖torusFourierCoeff n h m‖ - ‖torusFourierCoeff n g m‖)]
      refine tendsto_tsum_of_dominated_convergence hsumm (fun m => ?_)
        (Eventually.of_forall fun N m => ?_)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_dyadicLowBump_eq_one m] with N hN; simp [hN]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicLowBump_nonneg _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (dyadicLowBump_le_one _ _)
    have hbd_N : ∀ N : ℕ,
        ENNReal.ofReal ‖∫ x : Torus n, (∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) *
            conj (g x)‖ ≤ ENNReal.ofReal C_dual * eLpNorm (lpSquare h) p volume *
            eLpNorm g p' volume := fun N => by
      have hfin_bd := eLpNorm_finset_lpBlock_le_square hp₁ hp_top (Finset.range N)
        (ε := fun _ => 1) (fun _ => by norm_num) h
      have hcont_s : Continuous (fun x => ∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) :=
        continuous_finset_sum_sf _ fun j _ => lpBlockFn_continuous _ h
      have hprod_int := integrable_mul_conj_sf hcont_s hg1
      have h1 : ENNReal.ofReal ‖∫ x : Torus n, (∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) *
            conj (g x)‖ ≤
          eLpNorm (fun x => ∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) p volume *
            eLpNorm g p' volume :=
        calc ENNReal.ofReal ‖∫ x : Torus n, (∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) *
                conj (g x)‖
            ≤ ENNReal.ofReal (∫ x : Torus n, ‖(∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) *
                conj (g x)‖) := ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
          _ = ∫⁻ x : Torus n, ‖∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x‖ₑ * ‖g x‖ₑ := by
              rw [ofReal_integral_eq_lintegral_ofReal hprod_int.norm
                (Eventually.of_forall fun _ => norm_nonneg _)]
              refine lintegral_congr fun x => by
                rw [norm_mul, RCLike.norm_conj, ENNReal.ofReal_mul (norm_nonneg _),
                  ofReal_norm, ofReal_norm]
          _ ≤ (∫⁻ x, ‖∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x‖ₑ ^ p.toReal) ^
                (1 / p.toReal) *
              (∫⁻ x, ‖g x‖ₑ ^ p.toReal.conjExponent) ^ (1 / p.toReal.conjExponent) :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
                hcont_s.measurable.eNorm.aemeasurable hg.aestronglyMeasurable.eNorm
          _ = eLpNorm (fun x => ∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x) p volume *
                eLpNorm g p' volume := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
                  hcont_s.aestronglyMeasurable,
                eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp'₁).ne' hp'_top.ne
                  hg.aestronglyMeasurable, ENNReal.toReal_ofReal hconj.symm.pos.le]
      have hSN_cont : Continuous (fun x => Real.sqrt (∑ j ∈ Finset.range N,
          ‖lpBlockFn ((j : ℤ) - 1) h x‖ ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_finset_sum_sf _ fun j _ =>
          ((lpBlockFn_continuous _ h).norm).pow 2)
      have hSN_le : eLpNorm (fun x => Real.sqrt (∑ j ∈ Finset.range N,
            ‖lpBlockFn ((j : ℤ) - 1) h x‖ ^ 2)) p volume ≤ eLpNorm (lpSquare h) p volume := by
        refine eLpNorm_mono_ae hSN_cont.aestronglyMeasurable ?_
        filter_upwards [(eLpNorm_lpSquare_le hp₁ hp_top hhp).1] with x hx
        unfold lpSquare
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hx.sum_le_tsum (Finset.range N) fun _ _ => sq_nonneg _)
      have hfin_bd' : eLpNorm (fun x => ∑ j ∈ Finset.range N, lpBlockFn ((j : ℤ) - 1) h x)
            p volume ≤ ENNReal.ofReal C_dual * eLpNorm (lpSquare h) p volume := by
        simpa only [Complex.ofReal_one, one_mul] using hfin_bd.trans (mul_le_mul' le_rfl hSN_le)
      exact h1.trans (mul_le_mul' hfin_bd' le_rfl)
    exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_norm.tendsto _).comp hparseval)) (Eventually.of_forall hbd_N)
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent hp₁.le)
  have hsub_lp := tendsto_eLpNorm_czTrunc_sub hp₁ hp_top hf
  have hS_sub : ∀ N : ℕ, eLpNorm (lpSquare (czTrunc f N)) p volume ≤
      eLpNorm (lpSquare f) p volume +
        ENNReal.ofReal (lpSquareUpperConst n p) *
          eLpNorm (fun x => czTrunc f N x - f x) p volume := fun N => by
    have hN_top := czTrunc_memLp_top hf.aestronglyMeasurable N
    have hN_1 : Integrable (czTrunc f N) volume :=
      memLp_one_iff_integrable.mp (hN_top.mono_exponent le_top)
    have hdiff_p : MemLp (fun x => czTrunc f N x - f x) p volume :=
      (hN_top.mono_exponent le_top).sub hf
    have hSn_mem : MemLp (lpSquare (czTrunc f N)) p volume :=
      (eLpNorm_lpSquare_le hp₁ hp_top (hN_top.mono_exponent le_top)).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hN_top.mono_exponent le_top).eLpNorm_lt_top)
    have hpt_S : ∀ᵐ x : Torus n, lpSquare (czTrunc f N) x ≤
        lpSquare f x + lpSquare (fun y => czTrunc f N y - f y) x := by
      filter_upwards [(eLpNorm_lpSquare_le hp₁ hp_top hf).1,
        (eLpNorm_lpSquare_le hp₁ hp_top hdiff_p).1,
        (eLpNorm_lpSquare_le hp₁ hp_top (hN_top.mono_exponent le_top)).1] with x hsf hsd hsn
      have htrunc : ∀ M : ℕ, lpSquareTrunc M (czTrunc f N) x ≤
          lpSquareTrunc M f x + lpSquareTrunc M (fun y => czTrunc f N y - f y) x := fun M => by
        let u : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun r => ‖lpBlockFn ((r : ℤ) - 1) f x‖
        let v : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun r =>
          ‖lpBlockFn ((r : ℤ) - 1) (fun y => czTrunc f N y - f y) x‖
        have htri_M : lpSquareTrunc M (czTrunc f N) x ≤ ‖u + v‖ := by
          unfold lpSquareTrunc; rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => ?_)
          have hadd : lpBlockFn ((r : ℤ) - 1) (czTrunc f N) x =
              lpBlockFn ((r : ℤ) - 1) f x +
                lpBlockFn ((r : ℤ) - 1) (fun y => czTrunc f N y - f y) x := by
            rw [lpBlockFn_sub _ hN_1 hf1]; ring
          have huv : (u + v) r = ‖lpBlockFn ((r : ℤ) - 1) f x‖ +
              ‖lpBlockFn ((r : ℤ) - 1) (fun y => czTrunc f N y - f y) x‖ := rfl
          rw [hadd, huv, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        have hu : ‖u‖ = lpSquareTrunc M f x := by
          rw [EuclideanSpace.norm_eq]; unfold lpSquareTrunc
          congr 1; exact Finset.sum_congr rfl fun r _ => by simp [u]
        have hv : ‖v‖ = lpSquareTrunc M (fun y => czTrunc f N y - f y) x := by
          rw [EuclideanSpace.norm_eq]; unfold lpSquareTrunc
          congr 1; exact Finset.sum_congr rfl fun r _ => by simp [v]
        exact htri_M.trans ((norm_add_le u v).trans_eq (by rw [hu, hv]))
      have ht_fn : ∀ (g : Torus n → ℂ),
          Summable (fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 1) g x‖ ^ 2) →
          Tendsto (fun M : ℕ => lpSquareTrunc M g x) atTop (𝓝 (lpSquare g x)) := fun g hg => by
        unfold lpSquareTrunc lpSquare
        refine (Real.continuous_sqrt.tendsto _).comp ?_
        have : (fun M : ℕ => ∑ r : Fin M, ‖lpBlockFn ((r : ℤ) - 1) g x‖ ^ 2) =
            fun M => ∑ j ∈ Finset.range M, ‖lpBlockFn ((j : ℤ) - 1) g x‖ ^ 2 :=
          funext fun M => Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 1) g x‖ ^ 2)
            M
        rw [this]; exact hg.hasSum.tendsto_sum_nat
      exact le_of_tendsto_of_tendsto (ht_fn _ hsn) ((ht_fn _ hsf).add (ht_fn _ hsd))
        (Eventually.of_forall htrunc)
    calc eLpNorm (lpSquare (czTrunc f N)) p volume
        ≤ eLpNorm (fun x => lpSquare f x + lpSquare (fun y => czTrunc f N y - f y) x) p volume :=
          eLpNorm_mono_ae hSn_mem.aestronglyMeasurable (hpt_S.mono fun x hx => by
            unfold lpSquare
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
              Real.norm_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
            exact hx)
      _ ≤ eLpNorm (lpSquare f) p volume +
            eLpNorm (lpSquare (fun y => czTrunc f N y - f y)) p volume :=
          eLpNorm_add_le (f := lpSquare f) (g := lpSquare (fun y => czTrunc f N y - f y)) hp₁.le
      _ ≤ eLpNorm (lpSquare f) p volume +
            ENNReal.ofReal (lpSquareUpperConst n p) *
              eLpNorm (fun x => czTrunc f N x - f x) p volume := by
          have := (eLpNorm_lpSquare_le hp₁ hp_top hdiff_p).2; gcongr
  have hmain : eLpNorm f p volume ≤ ENNReal.ofReal C_dual * eLpNorm (lpSquare f) p volume := by
    have hN_le : ∀ N : ℕ, eLpNorm f p volume ≤
        ENNReal.ofReal C_dual * eLpNorm (lpSquare f) p volume +
          (1 + ENNReal.ofReal C_dual * ENNReal.ofReal (lpSquareUpperConst n p)) *
            eLpNorm (fun x => czTrunc f N x - f x) p volume := fun N => by
      have htri : eLpNorm f p volume ≤
          eLpNorm (czTrunc f N) p volume + eLpNorm (fun x => czTrunc f N x - f x) p volume := by
        have heq : f = czTrunc f N + (fun x => f x - czTrunc f N x) := by ext x; simp
        have hneg : eLpNorm (fun x => f x - czTrunc f N x) p volume =
            eLpNorm (fun x => czTrunc f N x - f x) p volume := by
          rw [show (fun x => f x - czTrunc f N x) = -(fun x => czTrunc f N x - f x) by
            ext x; simp, eLpNorm_neg]
        conv_lhs => rw [heq]
        exact (eLpNorm_add_le hp₁.le).trans_eq (by rw [hneg])
      have hL := hLinf (czTrunc f N) (czTrunc_memLp_top hf.aestronglyMeasurable N)
      have hS := hS_sub N
      have hLS : eLpNorm (czTrunc f N) p volume ≤
          ENNReal.ofReal C_dual * (eLpNorm (lpSquare f) p volume +
            ENNReal.ofReal (lpSquareUpperConst n p) *
              eLpNorm (fun x => czTrunc f N x - f x) p volume) :=
        hL.trans (mul_le_mul' le_rfl hS)
      calc eLpNorm f p volume
          ≤ ENNReal.ofReal C_dual * (eLpNorm (lpSquare f) p volume +
              ENNReal.ofReal (lpSquareUpperConst n p) *
                eLpNorm (fun x => czTrunc f N x - f x) p volume) +
              eLpNorm (fun x => czTrunc f N x - f x) p volume :=
            htri.trans (add_le_add hLS le_rfl)
        _ = ENNReal.ofReal C_dual * eLpNorm (lpSquare f) p volume +
              (1 + ENNReal.ofReal C_dual * ENNReal.ofReal (lpSquareUpperConst n p)) *
                eLpNorm (fun x => czTrunc f N x - f x) p volume := by ring
    have htend_rhs : Tendsto (fun N : ℕ =>
        ENNReal.ofReal C_dual * eLpNorm (lpSquare f) p volume +
          (1 + ENNReal.ofReal C_dual * ENNReal.ofReal (lpSquareUpperConst n p)) *
            eLpNorm (fun x => czTrunc f N x - f x) p volume)
        atTop (𝓝 (ENNReal.ofReal C_dual * eLpNorm (lpSquare f) p volume)) := by
      have hmul : Tendsto (fun N : ℕ =>
          (1 + ENNReal.ofReal C_dual * ENNReal.ofReal (lpSquareUpperConst n p)) *
            eLpNorm (fun x => czTrunc f N x - f x) p volume) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hsub_lp
          (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩))
      simpa using tendsto_const_nhds.add hmul
    exact ge_of_tendsto htend_rhs (Eventually.of_forall hN_le)
  have hle_inv : lpSquareLowerConst n p ≤ C_dual⁻¹ := min_le_right _ _
  calc ENNReal.ofReal (lpSquareLowerConst n p) * eLpNorm f p volume
      ≤ ENNReal.ofReal C_dual⁻¹ * (ENNReal.ofReal C_dual * eLpNorm (lpSquare f) p volume) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hle_inv) hmain
    _ = eLpNorm (lpSquare f) p volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCd_pos.le),
          inv_mul_cancel₀ hCd_pos.ne', ENNReal.ofReal_one, one_mul]

/-! ### Part 4: Unconditional `L^p` convergence of `∑_{j ≥ -1} Δ_j f` -/

/-- The `j`-th Littlewood–Paley block `Δ_j f` viewed as an element of `Lp ℂ p volume`. -/
def lpBlockLp {n : ℕ} (p : ℝ≥0∞) (j : ℤ) (f : Torus n → ℂ) : Lp ℂ p (volume : Measure (Torus n)) :=
  (lpBlockFn_memLp j f p).toLp (lpBlockFn j f)

private theorem coeFn_finset_sum_lpBlockLp {n : ℕ} (p : ℝ≥0∞) (F : Finset ℕ) (f : Torus n → ℂ) :
    ((∑ j ∈ F, lpBlockLp p ((j : ℤ) - 1) f : Lp ℂ p volume) : Torus n → ℂ) =ᵐ[volume]
      fun x => ∑ j ∈ F, lpBlockFn ((j : ℤ) - 1) f x := by
  classical
  induction F using Finset.induction with
  | empty =>
    exact (Lp.coeFn_zero ℂ p volume).mono fun x hx => by
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (lpBlockLp p ((a : ℤ) - 1) f)
        (∑ j ∈ s, lpBlockLp p ((j : ℤ) - 1) f),
      (lpBlockFn_memLp ((a : ℤ) - 1) f p).coeFn_toLp, ih] with x h1 h2 h3
    dsimp only [lpBlockLp] at h1 h3 ⊢
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]

/-- **Theorem 1.4, Step 3a (Unconditional `L^p` convergence):**
For `1 < p < ∞` and `f ∈ L^p(𝕋ⁿ)`, `∑_{j ≥ -1} Δ_j f` converges unconditionally to `f`
in `Lp ℂ p volume`. -/
theorem hasSum_lpBlockLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp_top : p < ⊤)
    {f : Torus n → ℂ} (hf : MemLp f p volume) :
    HasSum (fun j : ℕ => lpBlockLp p ((j : ℤ) - 1) f) (hf.toLp f) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  have hq1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top.ne hp₁
  have hconj := Real.HolderConjugate.conjExponent hq1
  set p' : ℝ≥0∞ := ENNReal.ofReal p.toReal.conjExponent
  have hp'₁ : 1 < p' := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hconj.symm.pos).mpr hconj.symm.lt
  have hp'_top : p' < ⊤ := ENNReal.ofReal_lt_top
  set C_dual : ℝ := 3 * lpSquareUpperConst n p'
  have hCd_pos : 0 < C_dual := mul_pos (by norm_num) (lpSquareUpperConst_pos n hp'₁ hp'_top)
  have hS_upper := eLpNorm_lpSquare_le hp₁ hp_top hf
  have hS_mem : MemLp (lpSquare f) p volume :=
    hS_upper.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  let tailSq : ℕ → Torus n → ℝ := fun N x =>
    Real.sqrt (∑' j : ℕ, if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0)
  have htail_meas : ∀ N : ℕ, AEStronglyMeasurable (fun x => (tailSq N x) ^ p.toReal) volume :=
    fun N => by
      have hlim : ∀ᵐ x : Torus n, Tendsto (fun M : ℕ =>
          Real.sqrt (∑ j ∈ Finset.range M,
            if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0)) atTop (𝓝 (tailSq N x)) := by
        filter_upwards [hS_upper.1] with x hx
        have hsub_sum : Summable fun j : ℕ =>
            if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0 :=
          Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
            (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hx
        exact (Real.continuous_sqrt.tendsto _).comp hsub_sum.hasSum.tendsto_sum_nat
      have hm : AEStronglyMeasurable (tailSq N) volume :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun M =>
          (Real.continuous_sqrt.comp (continuous_finset_sum_sf _ fun j _ => by
            split_ifs
            · exact ((lpBlockFn_continuous _ f).norm).pow 2
            · exact continuous_const)).aestronglyMeasurable) hlim
      exact (continuous_id.rpow_const fun _ => Or.inr hp_pos.le).comp_aestronglyMeasurable hm
  have htail_dom : ∀ N : ℕ, ∀ᵐ x : Torus n, ‖(tailSq N x) ^ p.toReal‖ ≤ (lpSquare f x) ^ p.toReal :=
    fun N => by
      filter_upwards [hS_upper.1] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
      refine Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) hp_pos.le
      exact Summable.tsum_le_tsum (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        (Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
          (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hx) hx
  have hS_int : Integrable (fun x : Torus n => (lpSquare f x) ^ p.toReal) volume :=
    (hS_mem.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne).congr
      (Eventually.of_forall fun x => by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ lpSquare f x from Real.sqrt_nonneg _)])
  have htail_tend : Tendsto (fun N : ℕ => ∫ x : Torus n, (tailSq N x) ^ p.toReal) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Torus n, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => (lpSquare f x) ^ p.toReal)
      htail_meas hS_int htail_dom ?_
    filter_upwards [hS_upper.1] with x hx
    have htail0 : Tendsto (fun N : ℕ =>
        ∑' j : ℕ, if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0) atTop (𝓝 0) := by
      have heq : ∀ N : ℕ,
          (∑' j : ℕ, if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0) =
            (∑' j : ℕ, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2) -
              ∑ j ∈ Finset.range N, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 := fun N => by
        have hlt_s : Summable fun j : ℕ =>
            if j < N then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0 :=
          Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
            (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hx
        have hge_s : Summable fun j : ℕ =>
            if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0 :=
          Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
            (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hx
        have htot : (∑' j : ℕ, if j < N then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0) +
            (∑' j : ℕ, if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0) =
            ∑' j : ℕ, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 := by
          rw [← hlt_s.tsum_add hge_s]
          refine tsum_congr fun j => ?_
          by_cases hj : j < N
          · have hnl : ¬(N ≤ j) := not_le.mpr hj
            simp only [hj, hnl, ↓reduceIte, add_zero]
          · have hle : N ≤ j := not_lt.mp hj
            simp only [hj, hle, ↓reduceIte, zero_add]
        have hfin : (∑' j : ℕ, if j < N then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0) =
            ∑ j ∈ Finset.range N, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 := by
          rw [tsum_eq_sum (s := Finset.range N) fun j hj => by
            have : ¬(j < N) := Finset.mem_range.not.mp hj; simp only [this, ↓reduceIte]]
          exact Finset.sum_congr rfl fun j hj => by
            have : j < N := Finset.mem_range.mp hj; simp only [this, ↓reduceIte]
        linarith
      simp_rw [heq]
      have ht := (tendsto_const_nhds (x := ∑' j : ℕ, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)).sub
        hx.hasSum.tendsto_sum_nat
      simpa only [sub_self] using ht
    have hsq0 : Tendsto (fun N : ℕ => tailSq N x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp htail0
    simpa only [Function.comp_def, id_eq, Real.zero_rpow hp_pos.ne'] using
      ((continuous_id.rpow_const fun _ => Or.inr hp_pos.le).tendsto 0).comp hsq0
  have hnorm_fin : ∀ F : Finset ℕ,
      ‖∑ j ∈ F, lpBlockLp p ((j : ℤ) - 1) f‖ ≤
        C_dual * (∫ x : Torus n,
          (Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) ^ p.toReal) ^ (1 / p.toReal) :=
    fun F => by
      have hae := coeFn_finset_sum_lpBlockLp p F f
      have hbd := eLpNorm_finset_lpBlock_le_square hp₁ hp_top F (ε := fun _ => 1)
        (fun _ => by norm_num) f
      simp only [Complex.ofReal_one, one_mul] at hbd
      have hSF_cont : Continuous (fun x =>
          Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_finset_sum_sf _ fun j _ =>
          ((lpBlockFn_continuous _ f).norm).pow 2)
      have hSF_int : Integrable (fun x =>
          (Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) ^ p.toReal) volume :=
        (hSF_cont.rpow_const fun _ => Or.inr hp_pos.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hSF_norm : eLpNorm (fun x =>
            Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) p volume =
          ENNReal.ofReal ((∫ x : Torus n,
            (Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) ^ p.toReal) ^
              (1 / p.toReal)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
            hSF_cont.aestronglyMeasurable,
          ← ENNReal.ofReal_rpow_of_nonneg
            (integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
            (one_div_nonneg.mpr hp_pos.le),
          ofReal_integral_eq_lintegral_ofReal hSF_int
            (Eventually.of_forall fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
        congr 1; refine lintegral_congr fun x => by
          rw [← ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp_pos.le, ← ofReal_norm,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
      have hle : eLpNorm (fun x => ∑ j ∈ F, lpBlockFn ((j : ℤ) - 1) f x) p volume ≤
          ENNReal.ofReal (C_dual * (∫ x : Torus n,
            (Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) ^ p.toReal) ^
              (1 / p.toReal)) := by
        rw [ENNReal.ofReal_mul hCd_pos.le, ← hSF_norm]; exact hbd
      exact ((ENNReal.toReal_le_toReal
        ((continuous_finset_sum_sf _ fun j _ => lpBlockFn_continuous _ f).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne ENNReal.ofReal_ne_top).mpr hle
        ).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hCd_pos.le
          (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) _)))
  have htail_fin : ∀ (N : ℕ) (F : Finset ℕ), (∀ j ∈ F, N ≤ j) →
      ‖∑ j ∈ F, lpBlockLp p ((j : ℤ) - 1) f‖ ≤
        C_dual * (∫ x : Torus n, (tailSq N x) ^ p.toReal) ^ (1 / p.toReal) := fun N F hFN => by
    refine (hnorm_fin F).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        ?_ (one_div_nonneg.mpr hp_pos.le)) hCd_pos.le)
    have hSF_int : Integrable (fun x =>
        (Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) ^ p.toReal) volume :=
      ((Real.continuous_sqrt.comp (continuous_finset_sum_sf _ fun j _ =>
        ((lpBlockFn_continuous _ f).norm).pow 2)).rpow_const fun _ =>
        Or.inr hp_pos.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hT_int : Integrable (fun x => (tailSq N x) ^ p.toReal) volume :=
      hS_int.mono' (htail_meas N) (htail_dom N)
    refine integral_mono_ae hSF_int hT_int ?_
    filter_upwards [hS_upper.1] with x hx
    refine Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) hp_pos.le
    have hsub : Summable fun j : ℕ => if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0 :=
      Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
        (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hx
    calc ∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2
        = ∑ j ∈ F, (if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun j hj => by simp [hFN j hj]
      _ ≤ ∑' j : ℕ, (if N ≤ j then ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 else 0) :=
          hsub.sum_le_tsum F fun j _ => by split_ifs <;> positivity
  have hs_summable : Summable (fun j : ℕ => lpBlockLp p ((j : ℤ) - 1) f) := by
    rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < (ε / (2 * C_dual)) ^ p.toReal := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_tend ((ε / (2 * C_dual)) ^ p.toReal) hε'
    have hhalf_bd : ∀ s : Finset ℕ, Finset.range N ⊆ s →
        ‖∑ j ∈ s, lpBlockLp p ((j : ℤ) - 1) f -
          ∑ j ∈ Finset.range N, lpBlockLp p ((j : ℤ) - 1) f‖ < ε / 2 := fun s hs => by
      rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
      have h1 := htail_fin N (s \ Finset.range N) fun j hj =>
        not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
      have h2 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
        Real.rpow_nonneg (Real.sqrt_nonneg _) _)] at h2
      calc ‖∑ j ∈ s \ Finset.range N, lpBlockLp p ((j : ℤ) - 1) f‖
          ≤ C_dual * (∫ x : Torus n, (tailSq N x) ^ p.toReal) ^ (1 / p.toReal) := h1
        _ < C_dual * ((ε / (2 * C_dual)) ^ p.toReal) ^ (1 / p.toReal) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow
              (integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) h2
              (one_div_pos.mpr hp_pos)) hCd_pos
        _ = ε / 2 := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
            field_simp
    refine ⟨Finset.range N, fun s hs t ht => ?_⟩
    rw [dist_eq_norm]
    calc ‖∑ j ∈ s, lpBlockLp p ((j : ℤ) - 1) f - ∑ j ∈ t, lpBlockLp p ((j : ℤ) - 1) f‖
        = ‖(∑ j ∈ s, lpBlockLp p ((j : ℤ) - 1) f -
              ∑ j ∈ Finset.range N, lpBlockLp p ((j : ℤ) - 1) f) -
            (∑ j ∈ t, lpBlockLp p ((j : ℤ) - 1) f -
              ∑ j ∈ Finset.range N, lpBlockLp p ((j : ℤ) - 1) f)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖∑ j ∈ s, lpBlockLp p ((j : ℤ) - 1) f -
              ∑ j ∈ Finset.range N, lpBlockLp p ((j : ℤ) - 1) f‖ +
            ‖∑ j ∈ t, lpBlockLp p ((j : ℤ) - 1) f -
              ∑ j ∈ Finset.range N, lpBlockLp p ((j : ℤ) - 1) f‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hhalf_bd s hs) (hhalf_bd t ht)
      _ = ε := add_halves ε
  obtain ⟨L, hL⟩ := hs_summable
  have hLeq : L = hf.toLp f := by
    have hL_nat := hL.tendsto_sum_nat
    have hfc_eq : ∀ m : Freq n,
        torusFourierCoeff n (L : Torus n → ℂ) m = torusFourierCoeff n (hf.toLp f : Torus n → ℂ) m :=
      fun m => by
        have ht1 := ((continuous_torusFourierCoeff_Lp hp₁ m).tendsto L).comp hL_nat
        have hsn_fc : ∀ N : ℕ,
            torusFourierCoeff n ((∑ j ∈ Finset.range N, lpBlockLp p ((j : ℤ) - 1) f :
              Lp ℂ p volume) : Torus n → ℂ) m =
              (dyadicLowBump ((N : ℤ) - 1) (freqToEuc m) : ℂ) * torusFourierCoeff n f m :=
          fun N => by
            simp only [torusFourierCoeff, torusMeasure]
            rw [integral_congr_ae ((coeFn_finset_sum_lpBlockLp p (Finset.range N) f).mono
              fun x hx => congrArg (UnitAddTorus.mFourier (-m) x • ·) hx)]
            simp only [Finset.smul_sum]
            rw [integral_finsetSum (f := fun j x => UnitAddTorus.mFourier (-m) x •
                lpBlockFn ((j : ℤ) - 1) f x) (Finset.range N) fun j _ =>
              ((UnitAddTorus.mFourier (-m)).continuous.smul
                (lpBlockFn_continuous _ f)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)]
            simp_rw [show ∀ j : ℕ, ∫ x : Torus n, UnitAddTorus.mFourier (-m) x •
                lpBlockFn ((j : ℤ) - 1) f x = torusFourierCoeff n (lpBlockFn ((j : ℤ) - 1) f) m
              from fun _ => rfl, torusFourierCoeff_lpBlockFn, ← Finset.sum_mul,
              ← Complex.ofReal_sum, sum_dyadicBump_range_eq]; rfl
        have ht2 : Tendsto (fun N : ℕ =>
            torusFourierCoeff n ((∑ j ∈ Finset.range N, lpBlockLp p ((j : ℤ) - 1) f :
              Lp ℂ p volume) : Torus n → ℂ) m) atTop
            (𝓝 (torusFourierCoeff n (hf.toLp f : Torus n → ℂ) m)) := by
          simp_rw [hsn_fc]
          have hfeq : torusFourierCoeff n (hf.toLp f : Torus n → ℂ) m =
              torusFourierCoeff n f m :=
            integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
          rw [hfeq]; refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_dyadicLowBump_eq_one m] with N hN; simp [hN]
        exact tendsto_nhds_unique ht1 ht2
    have hdiff1 : Integrable (fun x : Torus n =>
        (L : Torus n → ℂ) x - (hf.toLp f : Torus n → ℂ) x) volume :=
      (memLp_one_iff_integrable.mp ((Lp.memLp L).mono_exponent hp₁.le)).sub
        (memLp_one_iff_integrable.mp ((Lp.memLp (hf.toLp f)).mono_exponent hp₁.le))
    have hzero : ∀ m : Freq n, torusFourierCoeff n (fun x : Torus n =>
        (L : Torus n → ℂ) x - (hf.toLp f : Torus n → ℂ) x) m = 0 := fun m => by
      have hsub : torusFourierCoeff n (fun x : Torus n =>
            (L : Torus n → ℂ) x - (hf.toLp f : Torus n → ℂ) x) m =
          torusFourierCoeff n (L : Torus n → ℂ) m -
            torusFourierCoeff n (hf.toLp f : Torus n → ℂ) m := by
        simp only [torusFourierCoeff, torusMeasure, smul_sub]
        exact integral_sub
          (integrable_mFourier_smul_sf (memLp_one_iff_integrable.mp
            ((Lp.memLp L).mono_exponent hp₁.le)) m)
          (integrable_mFourier_smul_sf (memLp_one_iff_integrable.mp
            ((Lp.memLp (hf.toLp f)).mono_exponent hp₁.le)) m)
      rw [hsub, hfc_eq m, sub_self]
    exact Lp.ext ((ae_eq_zero_of_torusFourierCoeff_eq_zero hdiff1 hzero).mono fun _ hx =>
      sub_eq_zero.mp hx)
  rwa [← hLeq]

/-- Convergence of the partial sums `∑_{j = -1}^N Δ_j f → f` in `L^p(𝕋ⁿ)` (`1 < p < ∞`). -/
theorem tendsto_lpLow_eLpNorm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp_top : p < ⊤)
    {f : Torus n → ℂ} (hf : MemLp f p volume) :
    Tendsto (fun N : ℕ =>
      eLpNorm (fun x => (∑ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), lpBlockFn j f x) - f x) p volume)
      atTop (𝓝 0) := by
  have h1 := (hasSum_lpBlockLp hp₁ hp_top hf).tendsto_sum_nat
  have h1' : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range (N + 2), lpBlockLp p ((j : ℤ) - 1) f) atTop (𝓝 (hf.toLp f)) :=
    h1.comp (tendsto_add_atTop_nat 2)
  have hnorm : Tendsto (fun N : ℕ =>
      ‖(∑ j ∈ Finset.range (N + 2), lpBlockLp p ((j : ℤ) - 1) f) - hf.toLp f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp h1'
  have heq : ∀ N : ℕ,
      eLpNorm (fun x => (∑ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), lpBlockFn j f x) - f x) p volume =
        ENNReal.ofReal ‖(∑ j ∈ Finset.range (N + 2), lpBlockLp p ((j : ℤ) - 1) f) - hf.toLp f‖ :=
    fun N => by
      have hae : (((∑ j ∈ Finset.range (N + 2), lpBlockLp p ((j : ℤ) - 1) f) - hf.toLp f :
            Lp ℂ p volume) : Torus n → ℂ) =ᵐ[volume]
          fun x => (∑ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), lpBlockFn j f x) - f x := by
        filter_upwards [Lp.coeFn_sub (∑ j ∈ Finset.range (N + 2), lpBlockLp p ((j : ℤ) - 1) f)
          (hf.toLp f), coeFn_finset_sum_lpBlockLp p (Finset.range (N + 2)) f, hf.coeFn_toLp] with
          x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; congr 1
        exact Finset.sum_bij (fun (j : ℕ) _ => (j : ℤ) - 1)
          (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun k hk => ⟨(k + 1).toNat, Finset.mem_range.mpr (by
            have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
          (fun _ _ => rfl)
      rw [← eLpNorm_congr_ae hae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  simp_rw [heq]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hnorm

/-! ### Part 5: Bessel potential space `H^{k,p}(𝕋ⁿ) ≃ W^{k,p}(𝕋ⁿ)` -/

/-- Extension of `periodicMultiplier m` to `Lp ℂ p volume` (`1 < p < ∞`), satisfying the
`L^p` norm bound `mhStrongConst n p * M` and the exact Fourier multiplier law on all of `L^p`. -/
theorem exists_mhMultiplier_lp {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p)
    (hp_top : p < ⊤) :
    ∃ T : Lp ℂ p (volume : Measure (Torus n)) → Lp ℂ p (volume : Measure (Torus n)),
      (∀ f : Lp ℂ p volume,
        eLpNorm (T f : Torus n → ℂ) p volume ≤
          ENNReal.ofReal (mhStrongConst n p * M) * eLpNorm (f : Torus n → ℂ) p volume) ∧
      (∀ (f : Lp ℂ p volume) (k : Freq n),
        torusFourierCoeff n (T f : Torus n → ℂ) k =
          m (freqToEuc k) * torusFourierCoeff n (f : Torus n → ℂ) k) := by
  have hst := periodicMultiplier_strongType hm hm0 hp₁ hp_top
  set C : ℝ := mhStrongConst n p * M
  have hC0 : 0 ≤ C := mul_nonneg (mhStrongConst_pos n hp₁ hp_top).le hm.nonneg
  let T2 := periodicMultiplierL2 (fun k => m (freqToEuc k)) M (norm_mihlin_on_freq hm hm0)
  have hT2_bd : ∀ (g : Torus n → ℂ) (hg : MemLp g ⊤ volume),
      eLpNorm (T2 ((hg.mono_exponent le_top).toLp g) : Torus n → ℂ) p volume ≤
        ENNReal.ofReal C * eLpNorm g p volume := fun g hg => by
    rw [eLpNorm_congr_ae (periodicMultiplier_ae_eq_L2 hm hm0 (hg.mono_exponent le_top)).symm]
    exact hst.2 g (hg.mono_exponent le_top)
  have hT2_memLp : ∀ (g : Torus n → ℂ) (hg : MemLp g ⊤ volume),
      MemLp (T2 ((hg.mono_exponent le_top).toLp g) : Torus n → ℂ) p volume := fun g hg =>
    (hT2_bd g hg).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg.mono_exponent le_top).eLpNorm_lt_top)
  let Ttop : ∀ (g : Torus n → ℂ), MemLp g ⊤ volume → Lp ℂ p (volume : Measure (Torus n)) :=
    fun g hg => MemLp.toLp (T2 ((hg.mono_exponent le_top).toLp g)) (hT2_memLp g hg)
  have hTtop_sub : ∀ (g₁ g₂ : Torus n → ℂ) (h₁ : MemLp g₁ ⊤ volume) (h₂ : MemLp g₂ ⊤ volume),
      ‖Ttop g₁ h₁ - Ttop g₂ h₂‖ ≤
        C * (eLpNorm (fun x => g₁ x - g₂ x) p volume).toReal := fun g₁ g₂ h₁ h₂ => by
    have hdiff : MemLp (fun x => g₁ x - g₂ x) ⊤ volume := h₁.sub h₂
    have heq2 : (h₁.mono_exponent (p := 2) le_top).toLp g₁ -
          (h₂.mono_exponent (p := 2) le_top).toLp g₂ =
        (hdiff.mono_exponent (p := 2) le_top).toLp (fun x => g₁ x - g₂ x) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((h₁.mono_exponent (p := 2) le_top).toLp g₁)
          ((h₂.mono_exponent (p := 2) le_top).toLp g₂),
        (h₁.mono_exponent (p := 2) le_top).coeFn_toLp,
        (h₂.mono_exponent (p := 2) le_top).coeFn_toLp,
        (hdiff.mono_exponent (p := 2) le_top).coeFn_toLp] with x hx1 hx2 hx3 hx4
      rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
    have hae : ((Ttop g₁ h₁ - Ttop g₂ h₂ : Lp ℂ p volume) : Torus n → ℂ) =ᵐ[volume]
        (T2 ((hdiff.mono_exponent (p := 2) le_top).toLp (fun x => g₁ x - g₂ x)) :
          Torus n → ℂ) := by
      filter_upwards [Lp.coeFn_sub (Ttop g₁ h₁) (Ttop g₂ h₂),
        MemLp.coeFn_toLp (hT2_memLp g₁ h₁), MemLp.coeFn_toLp (hT2_memLp g₂ h₂),
        Lp.coeFn_sub (T2 ((h₁.mono_exponent (p := 2) le_top).toLp g₁))
          (T2 ((h₂.mono_exponent (p := 2) le_top).toLp g₂))] with x hx1 hx2 hx3 hx4
      rw [hx1, Pi.sub_apply, hx2, hx3, ← Pi.sub_apply, ← hx4, ← map_sub, heq2]
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    have hbd := hT2_bd (fun x => g₁ x - g₂ x) hdiff
    have hne : ENNReal.ofReal C * eLpNorm (fun x => g₁ x - g₂ x) p volume ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hdiff.mono_exponent (p := p) le_top).eLpNorm_lt_top).ne
    exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne hbd) hne).mpr hbd).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0])
  let seq : Lp ℂ p (volume : Measure (Torus n)) → ℕ → Lp ℂ p (volume : Measure (Torus n)) :=
    fun f N => Ttop (czTrunc (f : Torus n → ℂ) N)
      (czTrunc_memLp_top (Lp.aestronglyMeasurable f) N)
  have hcauchy : ∀ f : Lp ℂ p (volume : Measure (Torus n)), CauchySeq (seq f) := fun f => by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have ht_real : Tendsto (fun N : ℕ =>
        (eLpNorm (fun x => czTrunc (f : Torus n → ℂ) N x - (f : Torus n → ℂ) x)
          p volume).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          (tendsto_eLpNorm_czTrunc_sub hp₁ hp_top (Lp.memLp f))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht_real (ε / (2 * (C + 1))) (by positivity)
    refine ⟨N₀, fun a ha b hb => ?_⟩
    have htri : (eLpNorm (fun x => czTrunc (f : Torus n → ℂ) a x -
          czTrunc (f : Torus n → ℂ) b x) p volume).toReal ≤
        (eLpNorm (fun x => czTrunc (f : Torus n → ℂ) a x - (f : Torus n → ℂ) x) p volume).toReal +
        (eLpNorm (fun x => czTrunc (f : Torus n → ℂ) b x - (f : Torus n → ℂ) x)
          p volume).toReal := by
      have h1 : (fun x => czTrunc (f : Torus n → ℂ) a x - czTrunc (f : Torus n → ℂ) b x) =
          (fun x => czTrunc (f : Torus n → ℂ) a x - (f : Torus n → ℂ) x) +
          -(fun x => czTrunc (f : Torus n → ℂ) b x - (f : Torus n → ℂ) x) := by
        ext x; simp [Pi.add_apply, Pi.neg_apply]
      have hle : eLpNorm (fun x => czTrunc (f : Torus n → ℂ) a x -
            czTrunc (f : Torus n → ℂ) b x) p volume ≤
          eLpNorm (fun x => czTrunc (f : Torus n → ℂ) a x - (f : Torus n → ℂ) x) p volume +
          eLpNorm (fun x => czTrunc (f : Torus n → ℂ) b x - (f : Torus n → ℂ) x) p volume := by
        rw [h1]; exact (eLpNorm_add_le hp₁.le).trans_eq (by rw [eLpNorm_neg])
      have hfa : MemLp (fun x => czTrunc (f : Torus n → ℂ) a x - (f : Torus n → ℂ) x) p volume :=
        ((czTrunc_memLp_top (Lp.aestronglyMeasurable f) a).mono_exponent (p := p) le_top).sub
          (Lp.memLp f)
      have hfb : MemLp (fun x => czTrunc (f : Torus n → ℂ) b x - (f : Torus n → ℂ) x) p volume :=
        ((czTrunc_memLp_top (Lp.aestronglyMeasurable f) b).mono_exponent (p := p) le_top).sub
          (Lp.memLp f)
      have hne := ENNReal.add_ne_top.mpr ⟨hfa.eLpNorm_lt_top.ne, hfb.eLpNorm_lt_top.ne⟩
      exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne hle) hne).mpr hle).trans_eq
        (ENNReal.toReal_add hfa.eLpNorm_lt_top.ne hfb.eLpNorm_lt_top.ne)
    have ha' := hN₀ a ha; have hb' := hN₀ b hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at ha' hb'
    rw [dist_eq_norm]
    calc ‖seq f a - seq f b‖
        ≤ C * (eLpNorm (fun x => czTrunc (f : Torus n → ℂ) a x -
            czTrunc (f : Torus n → ℂ) b x) p volume).toReal :=
          hTtop_sub _ _ (czTrunc_memLp_top (Lp.aestronglyMeasurable f) a)
            (czTrunc_memLp_top (Lp.aestronglyMeasurable f) b)
      _ ≤ C * (ε / (2 * (C + 1)) + ε / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add ha'.le hb'.le)) hC0
      _ = C / (C + 1) * ε := by field_simp; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
      _ = ε := one_mul ε
  let T : Lp ℂ p (volume : Measure (Torus n)) → Lp ℂ p (volume : Measure (Torus n)) :=
    fun f => limUnder atTop (seq f)
  have hT_tend : ∀ f : Lp ℂ p (volume : Measure (Torus n)), Tendsto (seq f) atTop (𝓝 (T f)) :=
    fun f => by
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy f)
      rwa [show T f = L from hL.limUnder_eq]
  refine ⟨T, fun f => ?_, fun f k => ?_⟩
  · have hnorm_le : ∀ N : ℕ, ‖seq f N‖ ≤ C * ‖f‖ := fun N => by
      have htopN := czTrunc_memLp_top (Lp.aestronglyMeasurable f) N
      have hbd := (hT2_bd (czTrunc (f : Torus n → ℂ) N) htopN).trans
        (mul_le_mul' le_rfl (eLpNorm_mono htopN.aestronglyMeasurable
          (czTrunc_norm_le_self (f : Torus n → ℂ) N)))
      dsimp only [seq, Ttop]
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hT2_memLp _ htopN))]
      have hne : ENNReal.ofReal C * eLpNorm (f : Torus n → ℂ) p volume ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top).ne
      exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne hbd) hne).mpr hbd).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0])
    have hlim : ‖T f‖ ≤ C * ‖f‖ :=
      le_of_tendsto ((continuous_norm.tendsto _).comp (hT_tend f)) (Eventually.of_forall hnorm_le)
    rw [← ENNReal.ofReal_toReal (Lp.memLp (T f)).eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Lp.norm_def] using hlim)
  · have ht1 := ((continuous_torusFourierCoeff_Lp hp₁ k).tendsto (T f)).comp (hT_tend f)
    have hseq_fc : ∀ N : ℕ, torusFourierCoeff n (seq f N : Torus n → ℂ) k =
        m (freqToEuc k) * torusFourierCoeff n (czTrunc (f : Torus n → ℂ) N) k := fun N => by
      have htopN := czTrunc_memLp_top (Lp.aestronglyMeasurable f) N
      have h1 : torusFourierCoeff n (seq f N : Torus n → ℂ) k =
          torusFourierCoeff n (T2 ((htopN.mono_exponent (p := 2) le_top).toLp
            (czTrunc (f : Torus n → ℂ) N)) : Torus n → ℂ) k := by
        dsimp only [seq, Ttop]; simp only [torusFourierCoeff, torusMeasure]
        exact integral_congr_ae ((MemLp.coeFn_toLp (hT2_memLp _ htopN)).mono
          fun _ hx => by dsimp only; rw [hx])
      have h2 : torusFourierCoeff n (((htopN.mono_exponent (p := 2) le_top).toLp
            (czTrunc (f : Torus n → ℂ) N)) : Torus n → ℂ) k =
          torusFourierCoeff n (czTrunc (f : Torus n → ℂ) N) k := by
        simp only [torusFourierCoeff, torusMeasure]
        exact integral_congr_ae ((MemLp.coeFn_toLp (htopN.mono_exponent (p := 2) le_top)).mono
          fun _ hx => by dsimp only; rw [hx])
      rw [h1, torusFourierCoeff_periodicMultiplierL2, h2]
    have ht2 : Tendsto (fun N : ℕ =>
        m (freqToEuc k) * torusFourierCoeff n (czTrunc (f : Torus n → ℂ) N) k) atTop
        (𝓝 (m (freqToEuc k) * torusFourierCoeff n (f : Torus n → ℂ) k)) := by
      refine tendsto_const_nhds.mul ?_
      have hf1 : Integrable (f : Torus n → ℂ) volume :=
        memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent hp₁.le)
      refine tendsto_integral_of_dominated_convergence (fun x => ‖(f : Torus n → ℂ) x‖)
        (fun N => ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable).smul
          (czTrunc_memLp_top (Lp.aestronglyMeasurable f) N).aestronglyMeasurable)
        hf1.norm (fun N => Eventually.of_forall fun x => by
          rw [norm_smul, show ‖UnitAddTorus.mFourier (-k) x‖ = 1 by
            simp [UnitAddTorus.mFourier, fourier_apply], one_mul]
          exact czTrunc_norm_le_self (f : Torus n → ℂ) N x)
        (Eventually.of_forall fun x => by
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖(f : Torus n → ℂ) x‖
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
          have hlt : ‖(f : Torus n → ℂ) x‖ ≤ (N : ℝ) :=
            le_of_lt (hN₀.trans_le (by exact_mod_cast hN))
          dsimp only [czTrunc]; simp only [hlt, ↓reduceIte])
    simp_rw [Function.comp_def, hseq_fc] at ht1
    exact tendsto_nhds_unique ht1 ht2

/-- Bessel potential weight `(1 + (2π)² ‖m‖²)^{σ/2}` on `Freq n`. -/
def besselWeightSF {n : ℕ} (σ : ℝ) (m : Freq n) : ℝ :=
  (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (σ / 2)

theorem besselWeightSF_pos {n : ℕ} (σ : ℝ) (m : Freq n) : 0 < besselWeightSF σ m := by
  have := freqNormSq_nonneg m; exact Real.rpow_pos_of_pos (by positivity) _

/-- Bessel potential operator `J^σ = (1 - Δ)^{σ/2} : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)` multiplying
Fourier coefficients by `(1 + (2π)² ‖m‖²)^{σ/2}`. -/
def besselPotentialDist {n : ℕ} (σ : ℝ) : PeriodicDist n →ₗ[ℂ] PeriodicDist n :=
  let mult : TempSeq n →ₗ[ℂ] TempSeq n :=
    { toFun := fun c =>
        ⟨fun m => (besselWeightSF σ m : ℂ) * c m, by
          obtain ⟨M, C, hC, hc⟩ := c.growth'
          let B : ℝ := 1 + (2 * Real.pi) ^ 2
          have hB_ge : 1 ≤ B := by dsimp only [B]; linarith [sq_nonneg (2 * Real.pi)]
          have hB_pos : 0 < B := by linarith
          refine ⟨M + Nat.ceil (max 0 σ), B ^ (|σ| / 2) * C, by positivity, fun m => ?_⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (besselWeightSF_pos σ m).le]
          have hbr_ge : 1 ≤ freqBracket m := by
            have := freqNormSq_nonneg m
            exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
          have hbase_le : 1 + (2 * Real.pi) ^ 2 * freqNormSq m ≤ B * (freqBracket m) ^ 2 := by
            have hsq : (freqBracket m) ^ 2 = 1 + freqNormSq m :=
              Real.sq_sqrt (by linarith [freqNormSq_nonneg m])
            rw [hsq]; dsimp only [B]; nlinarith [freqNormSq_nonneg m, sq_nonneg (2 * Real.pi)]
          have hbw : besselWeightSF σ m ≤
              B ^ (|σ| / 2) * (freqBracket m) ^ (Nat.ceil (max 0 σ)) := by
            by_cases hσ : 0 ≤ σ
            · rw [abs_of_nonneg hσ, max_eq_right hσ]
              calc besselWeightSF σ m
                  ≤ (B * (freqBracket m) ^ 2) ^ (σ / 2) :=
                    Real.rpow_le_rpow (by have := freqNormSq_nonneg m; positivity)
                      hbase_le (by linarith)
                _ = B ^ (σ / 2) * (freqBracket m) ^ σ := by
                    rw [Real.mul_rpow hB_pos.le (by positivity),
                      ← Real.rpow_natCast (freqBracket m) 2, ← Real.rpow_mul (by positivity)]
                    congr 2; ring
                _ ≤ B ^ (σ / 2) * (freqBracket m) ^ (Nat.ceil σ) := by
                    gcongr
                    rw [← Real.rpow_natCast]
                    exact Real.rpow_le_rpow_of_exponent_le hbr_ge (Nat.le_ceil σ)
            · push Not at hσ
              have hle1 : besselWeightSF σ m ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos
                  (by linarith [mul_nonneg (sq_nonneg (2 * Real.pi)) (freqNormSq_nonneg m)])
                  (by linarith)
              have h1 : (1 : ℝ) ≤ B ^ (|σ| / 2) := Real.one_le_rpow hB_ge (by positivity)
              have h2 : (1 : ℝ) ≤ (freqBracket m) ^ (Nat.ceil (max 0 σ)) := one_le_pow₀ hbr_ge
              nlinarith
          calc besselWeightSF σ m * ‖c m‖
              ≤ (B ^ (|σ| / 2) * (freqBracket m) ^ (Nat.ceil (max 0 σ))) *
                  (C * (freqBracket m) ^ M) :=
                mul_le_mul hbw (hc m) (norm_nonneg _) (by positivity)
            _ = B ^ (|σ| / 2) * C * (freqBracket m) ^ (M + Nat.ceil (max 0 σ)) := by
                rw [pow_add]; ring⟩
      map_add' := fun _ _ => by ext m; exact mul_add _ _ _
      map_smul' := fun c x => by
        ext m; change (besselWeightSF σ m : ℂ) * (c * x m) = c * ((besselWeightSF σ m : ℂ) * x m)
        ring }
  ((PeriodicDist.ofTempSeq n).comp mult).comp (PeriodicDist.fourierCoeff n)

theorem fourierCoeff_besselPotentialDist {n : ℕ} (σ : ℝ) (u : PeriodicDist n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (besselPotentialDist σ u) m =
      (besselWeightSF σ m : ℂ) * PeriodicDist.fourierCoeff n u m := by
  change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) m = _
  rw [PeriodicDist.fourierCoeff_ofTempSeq]; rfl

/-- Membership of a periodic distribution `u ∈ 𝒟'(𝕋ⁿ)` in `L^p(𝕋ⁿ)` (`1 ≤ p ≤ ∞`). -/
def IsLpDist {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : Prop :=
  ∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = u

/-- Canonical `L^p` norm `‖u‖_{L^p}` of a distribution `u ∈ 𝒟'(𝕋ⁿ)` (`∞` if `u ∉ L^p`). -/
def distLpNorm {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : ℝ≥0∞ := by
  classical
  exact if h : ∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = u then
    eLpNorm ((Classical.choose h : Lp ℂ p (torusMeasure n)) : Torus n → ℂ) p volume
  else ⊤

theorem distLpNorm_lpToDist {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p (torusMeasure n)) :
    distLpNorm p (lpToDist n p f) = eLpNorm (f : Torus n → ℂ) p volume := by
  classical
  have h : ∃ g : Lp ℂ p (torusMeasure n), lpToDist n p g = lpToDist n p f := ⟨f, rfl⟩
  simp only [distLpNorm, h, ↓reduceDIte]
  rw [lpToDist_injective n p (Classical.choose_spec h)]

theorem isLpDist_iff_distLpNorm_lt_top {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) :
    IsLpDist p u ↔ distLpNorm p u < ⊤ := by
  classical
  by_cases h : ∃ f : Lp ℂ p (torusMeasure n), lpToDist n p f = u
  · simp only [IsLpDist, h, true_iff, distLpNorm, ↓reduceDIte]
    exact (Lp.memLp (Classical.choose h)).eLpNorm_lt_top
  · simp [IsLpDist, distLpNorm, h]

/-- Membership in the Bessel potential space `H^{k,p}(𝕋ⁿ) = {u ∈ 𝒟'(𝕋ⁿ) : J^k u ∈ L^p(𝕋ⁿ)}`. -/
def IsBesselPotential {n : ℕ} (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : Prop :=
  IsLpDist p (besselPotentialDist (k : ℝ) u)

/-- Bessel potential norm `‖u‖_{H^{k,p}} := ‖J^k u‖_{L^p}`. -/
def besselPotentialNorm {n : ℕ} (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : ℝ≥0∞ :=
  distLpNorm p (besselPotentialDist (k : ℝ) u)

/-- Membership in the classical Sobolev space `W^{k,p}(𝕋ⁿ) = {u : ∀ |α| ≤ k, ∂^α u ∈ L^p}`. -/
def IsSobolev {n : ℕ} (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : Prop :=
  ∀ α : MultiIndex n, multiIndexAbs α ≤ k → IsLpDist p (PeriodicDist.distDeriv α u)

/-- Classical Sobolev norm `‖u‖_{W^{k,p}} := ∑_{|α| ≤ k} ‖∂^α u‖_{L^p}`. -/
def sobolevNorm {n : ℕ} (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : ℝ≥0∞ :=
  ∑ α ∈ multiIndexBall n k, distLpNorm p (PeriodicDist.distDeriv α u)

/-- Bessel–derivative multiplier symbol
`m_{k,α}(ξ) = (∏ j, (2π i ξ_j)^{α_j}) (1 + (2π)² ‖ξ‖²)^{-k/2}`. -/
def besselDerivSymbol {n : ℕ} (k : ℕ) (α : MultiIndex n) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (∏ j : Fin n, (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ (α j)) *
    (((1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)

/-- Mihlin–Hörmander bound for `besselDerivSymbol k α` (`|α| ≤ k`) by homogeneous extension to
`ℝ^{n+1}` and restriction via `isMihlinHormander_of_homogeneous_zero`. -/
theorem exists_isMihlinHormander_besselDerivSymbol {n : ℕ} {k : ℕ} {α : MultiIndex n}
    (hα : multiIndexAbs α ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ‖besselDerivSymbol k α 0‖ ≤ M ∧
      IsMihlinHormander n (besselDerivSymbol k α) M := by
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun v =>
    if v = 0 then 0 else
      (∏ j : Fin n, (2 * Real.pi * Complex.I * (v j.castSucc : ℂ)) ^ (α j)) *
        ((v (Fin.last n) : ℂ) ^ (k - multiIndexAbs α)) *
        ((((v (Fin.last n)) ^ 2 + (2 * Real.pi) ^ 2 *
          ∑ j : Fin n, (v j.castSucc) ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)
  have hQ_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 →
      0 < (v (Fin.last n)) ^ 2 + (2 * Real.pi) ^ 2 * ∑ j : Fin n, (v j.castSucc) ^ 2 :=
    fun v hv => by
      have hne : ∃ i : Fin (n + 1), v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (by ext i; exact hall i)
      obtain ⟨i, hi⟩ := hne
      revert hi; refine i.lastCases ?_ (fun j => ?_)
      · intro hlast
        have h1 : 0 < (v (Fin.last n)) ^ 2 := sq_pos_of_ne_zero hlast
        have h2 : 0 ≤ (2 * Real.pi) ^ 2 * ∑ j : Fin n, (v j.castSucc) ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      · intro hj
        have h1 : 0 < (v j.castSucc) ^ 2 := sq_pos_of_ne_zero hj
        have h2 : (v j.castSucc) ^ 2 ≤ ∑ r : Fin n, (v r.castSucc) ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin n => (v r.castSucc) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hpi : 0 < (2 * Real.pi) ^ 2 := by positivity
        nlinarith [sq_nonneg (v (Fin.last n))]
  have hF_smooth : ContDiffOn ℝ (hormanderOrder (n + 1)) F ({0}ᶜ) := by
    have hraw : ContDiffOn ℝ (hormanderOrder (n + 1))
        (fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
          (∏ j : Fin n, (2 * Real.pi * Complex.I * (v j.castSucc : ℂ)) ^ (α j)) *
            ((v (Fin.last n) : ℂ) ^ (k - multiIndexAbs α)) *
            ((((v (Fin.last n)) ^ 2 + (2 * Real.pi) ^ 2 *
              ∑ j : Fin n, (v j.castSucc) ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) ({0}ᶜ) := by
      intro v hv
      have hv_ne : v ≠ 0 := hv
      have hcoord : ∀ i : Fin (n + 1), ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w i) := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      have hprod_cd : ∀ s : Finset (Fin n), ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
            ∏ j ∈ s, (2 * Real.pi * Complex.I * (w j.castSucc : ℂ)) ^ (α j)) := fun s => by
        classical
        induction s using Finset.induction with
        | empty => simpa only [Finset.prod_empty] using contDiff_const
        | @insert a t ha ih =>
          have hstep := ((contDiff_const (c := (2 * Real.pi * Complex.I : ℂ)).mul
            (Complex.ofRealCLM.contDiff.comp (hcoord a.castSucc))).pow (α a)).mul ih
          simpa only [Finset.prod_insert ha, Function.comp_def, Complex.ofRealCLM_apply] using hstep
      have h1 : ContDiffAt ℝ (hormanderOrder (n + 1))
          (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
            ∏ j : Fin n, (2 * Real.pi * Complex.I * (w j.castSucc : ℂ)) ^ (α j)) v :=
        ((hprod_cd Finset.univ).of_le (by simp)).contDiffAt
      have h2 : ContDiffAt ℝ (hormanderOrder (n + 1))
          (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
            (w (Fin.last n) : ℂ) ^ (k - multiIndexAbs α)) v :=
        (((Complex.ofRealCLM.contDiff.comp (hcoord (Fin.last n))).pow
          (k - multiIndexAbs α)).of_le (by simp)).contDiffAt
      have hQ_cd : ContDiffAt ℝ (hormanderOrder (n + 1))
          (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
            (w (Fin.last n)) ^ 2 + (2 * Real.pi) ^ 2 * ∑ j : Fin n, (w j.castSucc) ^ 2) v :=
        ((((hcoord (Fin.last n)).pow 2).add (contDiff_const.mul
          (ContDiff.sum fun j _ => (hcoord j.castSucc).pow 2))).of_le (by simp)).contDiffAt
      have h3 : ContDiffAt ℝ (hormanderOrder (n + 1))
          (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
            ((((w (Fin.last n)) ^ 2 + (2 * Real.pi) ^ 2 *
              ∑ j : Fin n, (w j.castSucc) ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) v :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp v
          (hQ_cd.rpow_const_of_ne (hQ_pos v hv_ne).ne')
      exact ((h1.mul h2).mul h3).contDiffWithinAt
    exact hraw.congr fun v hv => by simp [F, show v ≠ 0 from hv]
  have hF_hom : ∀ (t : ℝ), 0 < t → ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 →
      F (t • v) = F v := fun t ht v hv => by
    have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
    simp only [F, htv, hv, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have hprod : ∏ j : Fin n, (2 * Real.pi * Complex.I * ((t : ℂ) * (v j.castSucc : ℂ))) ^ (α j) =
        (t : ℂ) ^ (multiIndexAbs α) *
          ∏ j : Fin n, (2 * Real.pi * Complex.I * (v j.castSucc : ℂ)) ^ (α j) := by
      have : ∀ j : Fin n,
          (2 * Real.pi * Complex.I * ((t : ℂ) * (v j.castSucc : ℂ))) ^ (α j) =
            (t : ℂ) ^ (α j) * (2 * Real.pi * Complex.I * (v j.castSucc : ℂ)) ^ (α j) := fun j => by
        rw [← mul_pow]; congr 1; ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
    have hQ : (t * v (Fin.last n)) ^ 2 + (2 * Real.pi) ^ 2 * ∑ j : Fin n, (t * v j.castSucc) ^ 2 =
        t ^ 2 * ((v (Fin.last n)) ^ 2 + (2 * Real.pi) ^ 2 * ∑ j : Fin n, (v j.castSucc) ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum]; ring
    have hpow_Q : (t ^ 2 * ((v (Fin.last n)) ^ 2 +
          (2 * Real.pi) ^ 2 * ∑ j : Fin n, (v j.castSucc) ^ 2)) ^ (-(k : ℝ) / 2) =
        t ^ (-(k : ℝ)) * ((v (Fin.last n)) ^ 2 +
          (2 * Real.pi) ^ 2 * ∑ j : Fin n, (v j.castSucc) ^ 2) ^ (-(k : ℝ) / 2) := by
      rw [Real.mul_rpow (sq_nonneg t) (hQ_pos v hv).le, ← Real.rpow_natCast t 2,
        ← Real.rpow_mul ht.le]
      congr 2; ring
    rw [hprod, mul_pow, hQ, hpow_Q, Complex.ofReal_mul]
    have htc : (t : ℂ) ^ multiIndexAbs α * (t : ℂ) ^ (k - multiIndexAbs α) *
        ((t ^ (-(k : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hα, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Real.rpow_natCast t k, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    calc (t : ℂ) ^ multiIndexAbs α *
            (∏ j : Fin n, (2 * Real.pi * Complex.I * (v j.castSucc : ℂ)) ^ (α j)) *
          ((t : ℂ) ^ (k - multiIndexAbs α) * (v (Fin.last n) : ℂ) ^ (k - multiIndexAbs α)) *
          (((t ^ (-(k : ℝ)) : ℝ) : ℂ) * (((v (Fin.last n)) ^ 2 +
            (2 * Real.pi) ^ 2 * ∑ j : Fin n, (v j.castSucc) ^ 2) ^ (-(k : ℝ) / 2) : ℝ))
        = ((t : ℂ) ^ multiIndexAbs α * (t : ℂ) ^ (k - multiIndexAbs α) *
            ((t ^ (-(k : ℝ)) : ℝ) : ℂ)) *
          ((∏ j : Fin n, (2 * Real.pi * Complex.I * (v j.castSucc : ℂ)) ^ (α j)) *
            (v (Fin.last n) : ℂ) ^ (k - multiIndexAbs α) *
            ((((v (Fin.last n)) ^ 2 + (2 * Real.pi) ^ 2 *
              ∑ j : Fin n, (v j.castSucc) ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [htc, one_mul]
  obtain ⟨M, _, _, hMH⟩ := isMihlinHormander_of_homogeneous_zero hF_smooth hF_hom
  let emb : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearMap.mkContinuous
      { toFun := fun ξ => WithLp.toLp 2 (Fin.snoc (fun j => ξ j) (0 : ℝ))
        map_add' := fun x y => by
          ext i; refine i.lastCases ?_ (fun j => ?_) <;> simp [Fin.snoc]
        map_smul' := fun c x => by
          ext i; refine i.lastCases ?_ (fun j => ?_) <;> simp [Fin.snoc] }
      1 fun ξ => by
        rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (le_of_eq ?_)
        rw [Fin.sum_univ_castSucc]; simp [Fin.snoc]
  have hemb_norm : ‖emb‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    have h1 : ‖emb ξ‖ = ‖ξ‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      rw [Fin.sum_univ_castSucc]; simp [emb, Fin.snoc]
    rw [h1, one_mul]
  let a : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ)
  have hcomp_eq : besselDerivSymbol k α = fun ξ => F (emb ξ + a) := by
    ext ξ
    have hne : emb ξ + a ≠ 0 := fun h0 => by
      have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (Fin.last n)) h0
      simp [emb, a, Fin.snoc] at hlast
    simp only [F, hne, ↓reduceIte, besselDerivSymbol]
    have hlast : (emb ξ + a) (Fin.last n) = 1 := by simp [emb, a, Fin.snoc]
    have hcast : ∀ j : Fin n, (emb ξ + a) j.castSucc = ξ j := fun j => by
      simp [emb, a, Fin.snoc, Fin.castSucc_ne_last]
    simp_rw [hlast, hcast, Complex.ofReal_one, one_pow, mul_one]
    congr 2; rw [EuclideanSpace.norm_sq_eq]; congr 3
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hL_le : hormanderOrder n ≤ hormanderOrder (n + 1) := by unfold hormanderOrder; omega
  have hF1_cd : ContDiff ℝ (hormanderOrder n) (fun ξ => F (emb ξ + a)) := by
    rw [contDiff_iff_contDiffAt]; intro ξ
    have hne : emb ξ + a ≠ 0 := fun h0 => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (Fin.last n)) h0
      simp [emb, a, Fin.snoc] at this
    exact ((hF_smooth.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hL_le))).contDiffAt
      (isOpen_compl_singleton.mem_nhds hne)).comp ξ (emb.contDiff.contDiffAt.add contDiffAt_const)
  let M' : ℝ := max ‖besselDerivSymbol k α 0‖ ((2 : ℝ) ^ hormanderOrder n * M)
  have hM'_nn : 0 ≤ M' := (norm_nonneg _).trans (le_max_left _ _)
  refine ⟨M', hM'_nn, le_max_left _ _, hM'_nn, hcomp_eq ▸ hF1_cd.contDiffOn,
    fun r hr R hR ξ hξ_lo _ => ?_⟩
  have hne : emb ξ + a ≠ 0 := fun h0 => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (Fin.last n)) h0
    simp [emb, a, Fin.snoc] at this
  have hnorm_le : ‖ξ‖ ≤ ‖emb ξ + a‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ j : Fin n, ‖(emb ξ + a) j.castSucc‖ ^ 2 = ‖ξ j‖ ^ 2 := fun j => by
      simp [emb, a, Fin.snoc, Fin.castSucc_ne_last]
    simp_rw [hcast]; linarith [sq_nonneg ‖(emb ξ + a) (Fin.last n)‖]
  have hiter_le : ‖iteratedFDeriv ℝ r (besselDerivSymbol k α) ξ‖ ≤
      ‖iteratedFDeriv ℝ r F (emb ξ + a)‖ := by
    rw [hcomp_eq]
    let s : Set (EuclideanSpace ℝ (Fin (n + 1))) := {v | v + a ≠ 0}
    have hs_open : IsOpen s := isOpen_compl_singleton.preimage (continuous_id.add continuous_const)
    have hF_shift : ContDiffOn ℝ r (fun v => F (v + a)) s :=
      (hF_smooth.of_le (by exact_mod_cast (hr.trans hL_le))).comp
        (contDiff_id.add contDiff_const).contDiffOn fun v hv => hv
    have hpre : emb ⁻¹' s = Set.univ := by
      ext x; simp only [Set.mem_preimage, s, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (Fin.last n)) h0
      simp [emb, a, Fin.snoc] at this
    have hcomp_deriv := emb.iteratedFDerivWithin_comp_right (f := fun v => F (v + a)) (x := ξ)
      hF_shift hs_open.uniqueDiffOn (by rw [hpre]; exact uniqueDiffOn_univ)
      (by simp [s, hne]) le_rfl
    rw [hpre, iteratedFDerivWithin_univ,
      iteratedFDerivWithin_of_isOpen r hs_open (by simp [s, hne]),
      iteratedFDeriv_comp_add_right r a (emb ξ)] at hcomp_deriv
    change ‖iteratedFDeriv ℝ r ((fun v => F (v + a)) ∘ emb) ξ‖ ≤ _
    rw [hcomp_deriv]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod_le : ∏ _ : Fin r, ‖emb‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hemb_norm
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le
  have hR_le : R ^ r ≤ (2 : ℝ) ^ hormanderOrder n * ‖emb ξ + a‖ ^ r := by
    have hR2 : R ≤ 2 * ‖emb ξ + a‖ := by linarith
    calc R ^ r ≤ (2 * ‖emb ξ + a‖) ^ r := pow_le_pow_left₀ hR.le hR2 r
      _ = (2 : ℝ) ^ r * ‖emb ξ + a‖ ^ r := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ hormanderOrder n * ‖emb ξ + a‖ ^ r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
  calc R ^ r * ‖iteratedFDeriv ℝ r (besselDerivSymbol k α) ξ‖
      ≤ ((2 : ℝ) ^ hormanderOrder n * ‖emb ξ + a‖ ^ r) * ‖iteratedFDeriv ℝ r F (emb ξ + a)‖ :=
        mul_le_mul hR_le hiter_le (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ hormanderOrder n * (‖emb ξ + a‖ ^ r * ‖iteratedFDeriv ℝ r F (emb ξ + a)‖) := by
        ring
    _ ≤ (2 : ℝ) ^ hormanderOrder n * M :=
        mul_le_mul_of_nonneg_left (hMH.pointwise_bound (hr.trans hL_le) hne) (by positivity)
    _ ≤ M' := le_max_right _ _

private theorem bessel_pow_expansion (n k : ℕ) :
    ∃ c : MultiIndex n → ℝ, ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ k =
        ∑ α ∈ multiIndexBall n k, c α * ∏ j : Fin n, (2 * Real.pi * ξ j) ^ (2 * α j) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun ξ => ?_⟩
    have hB0 : multiIndexBall n 0 = {0} := by
      ext α; simp only [mem_multiIndexBall_iff, Finset.mem_singleton, Nat.le_zero]
      constructor
      · intro h; ext i
        have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h0 : ∑ j : Fin n, α j = 0 := h
        simp only [Pi.zero_apply]; omega
      · rintro rfl; simp [multiIndexAbs]
    simp [hB0]
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    classical
    let c' : MultiIndex n → ℝ := fun β =>
      (if β ∈ multiIndexBall n k then c β else 0) +
        ∑ j : Fin n, ∑ α ∈ multiIndexBall n k, if α + Pi.single j 1 = β then c α else 0
    refine ⟨c', fun ξ => ?_⟩
    have hnorm : (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 = ∑ j : Fin n, (2 * Real.pi * ξ j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]; ring
    have hsub : multiIndexBall n k ⊆ multiIndexBall n (k + 1) := fun α hα =>
      mem_multiIndexBall_iff.mpr ((mem_multiIndexBall_iff.mp hα).trans (Nat.le_succ k))
    have hstep_mem : ∀ (j : Fin n) (α : MultiIndex n), α ∈ multiIndexBall n k →
        α + Pi.single j 1 ∈ multiIndexBall n (k + 1) := fun j α hα => by
      rw [mem_multiIndexBall_iff] at hα ⊢
      have hord : multiIndexAbs (α + Pi.single j 1) = multiIndexAbs α + 1 := by
        simp [multiIndexAbs, Finset.sum_add_distrib]
      omega
    rw [pow_succ, hc ξ, hnorm, mul_add, mul_one, Finset.mul_sum]
    have h1 : ∑ α ∈ multiIndexBall n k, c α * ∏ j : Fin n, (2 * Real.pi * ξ j) ^ (2 * α j) =
        ∑ β ∈ multiIndexBall n (k + 1),
          (if β ∈ multiIndexBall n k then c β else 0) *
            ∏ j : Fin n, (2 * Real.pi * ξ j) ^ (2 * β j) := by
      rw [← Finset.sum_subset hsub (fun β _ hnot => by simp [hnot])]
      exact Finset.sum_congr rfl fun α hα => by simp [hα]
    have h2 : ∑ j : Fin n, (∑ α ∈ multiIndexBall n k,
          c α * ∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * α i)) * (2 * Real.pi * ξ j) ^ 2 =
        ∑ β ∈ multiIndexBall n (k + 1),
          (∑ j : Fin n, ∑ α ∈ multiIndexBall n k, if α + Pi.single j 1 = β then c α else 0) *
            ∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * β i) := by
      simp_rw [Finset.sum_mul]
      have hterm : ∀ (j : Fin n) (α : MultiIndex n), α ∈ multiIndexBall n k →
          c α * (∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * α i)) * (2 * Real.pi * ξ j) ^ 2 =
            ∑ β ∈ multiIndexBall n (k + 1),
              (if α + Pi.single j 1 = β then c α else 0) *
                ∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * β i) := fun j α hα => by
        rw [Finset.sum_eq_single (α + Pi.single j 1) (fun β _ hne => by simp [Ne.symm hne])
          (fun hnot => absurd (hstep_mem j α hα) hnot)]
        simp only [↓reduceIte]; rw [mul_assoc]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have herase : ∏ i ∈ Finset.univ.erase j, (2 * Real.pi * ξ i) ^ (2 * α i) =
            ∏ i ∈ Finset.univ.erase j,
              (2 * Real.pi * ξ i) ^ (2 * ((α + Pi.single j 1 : MultiIndex n) i)) :=
          Finset.prod_congr rfl fun i hi => by
            simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
        rw [herase, Pi.add_apply, Pi.single_eq_same, mul_add, pow_add, mul_one]; ring
      calc ∑ j : Fin n, ∑ α ∈ multiIndexBall n k,
              c α * (∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * α i)) * (2 * Real.pi * ξ j) ^ 2
          = ∑ j : Fin n, ∑ α ∈ multiIndexBall n k, ∑ β ∈ multiIndexBall n (k + 1),
              (if α + Pi.single j 1 = β then c α else 0) *
                ∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * β i) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α hα => hterm j α hα
        _ = ∑ β ∈ multiIndexBall n (k + 1), ∑ j : Fin n, ∑ α ∈ multiIndexBall n k,
              (if α + Pi.single j 1 = β then c α else 0) *
                ∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * β i) := by
            have hswap : ∀ j : Fin n,
                ∑ α ∈ multiIndexBall n k, ∑ β ∈ multiIndexBall n (k + 1),
                  (if α + Pi.single j 1 = β then c α else 0) *
                    ∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * β i) =
                ∑ β ∈ multiIndexBall n (k + 1), ∑ α ∈ multiIndexBall n k,
                  (if α + Pi.single j 1 = β then c α else 0) *
                    ∏ i : Fin n, (2 * Real.pi * ξ i) ^ (2 * β i) := fun _ => Finset.sum_comm
            simp_rw [hswap]; exact Finset.sum_comm
    rw [h2, h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by dsimp only [c']; ring

/-- **Theorem 1.4, Step 3b (Equivalence `H^{k,p}(𝕋ⁿ) = W^{k,p}(𝕋ⁿ)`):**
For every `k : ℕ` and `1 < p < ∞`, a periodic distribution `u ∈ 𝒟'(𝕋ⁿ)` belongs to the Bessel
potential space `H^{k,p}(𝕋ⁿ)` if and only if it belongs to the classical Sobolev space
`W^{k,p}(𝕋ⁿ)`, with two-sided equivalent norms. -/
theorem besselPotential_iff_sobolev {n : ℕ} (k : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp_top : p < ⊤) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : PeriodicDist n,
      (IsBesselPotential k p u ↔ IsSobolev k p u) ∧
      ENNReal.ofReal c * sobolevNorm k p u ≤ besselPotentialNorm k p u ∧
      besselPotentialNorm k p u ≤ ENNReal.ofReal C * sobolevNorm k p u := by
  classical
  have hT_ex : ∀ α : MultiIndex n, multiIndexAbs α ≤ k →
      ∃ Cα : ℝ, 0 < Cα ∧
        ∃ T : Lp ℂ p (torusMeasure n) → Lp ℂ p (torusMeasure n),
          (∀ f, eLpNorm (T f : Torus n → ℂ) p volume ≤
            ENNReal.ofReal Cα * eLpNorm (f : Torus n → ℂ) p volume) ∧
          (∀ f m, torusFourierCoeff n (T f : Torus n → ℂ) m =
            besselDerivSymbol k α (freqToEuc m) * torusFourierCoeff n (f : Torus n → ℂ) m) :=
    fun α hα => by
      obtain ⟨M, _, hm0, hm⟩ := exists_isMihlinHormander_besselDerivSymbol (n := n) hα
      have hm1 : IsMihlinHormander n (besselDerivSymbol k α) (M + 1) :=
        ⟨by linarith [hm.nonneg], hm.smooth, fun r hr R hR ξ hlo hhi =>
          (hm.annulus_bound r hr R hR ξ hlo hhi).trans (by linarith)⟩
      obtain ⟨T, hT_bd, hT_fc⟩ := exists_mhMultiplier_lp hm1 (hm0.trans (by linarith)) hp₁ hp_top
      exact ⟨mhStrongConst n p * (M + 1),
        mul_pos (mhStrongConst_pos n hp₁ hp_top) (by linarith [hm.nonneg]), T, hT_bd, hT_fc⟩
  let Cα : MultiIndex n → ℝ := fun α =>
    if h : multiIndexAbs α ≤ k then Classical.choose (hT_ex α h) else 1
  have hCα_pos : ∀ α, 0 < Cα α := fun α => by
    dsimp only [Cα]; split_ifs with h
    · exact (Classical.choose_spec (hT_ex α h)).1
    · exact zero_lt_one
  obtain ⟨c_exp, hc_exp⟩ := bessel_pow_expansion n k
  let C_fwd : ℝ := 1 + ∑ α ∈ multiIndexBall n k, Cα α
  let C_bwd : ℝ := 1 + ∑ α ∈ multiIndexBall n k, |c_exp α| * Cα α
  have hCfwd_pos : 0 < C_fwd := by
    have : 0 ≤ ∑ α ∈ multiIndexBall n k, Cα α := Finset.sum_nonneg fun α _ => (hCα_pos α).le
    linarith
  have hCbwd_pos : 0 < C_bwd := by
    have : 0 ≤ ∑ α ∈ multiIndexBall n k, |c_exp α| * Cα α :=
      Finset.sum_nonneg fun α _ => mul_nonneg (abs_nonneg _) (hCα_pos α).le
    linarith
  have hfwd : ∀ u : PeriodicDist n,
      sobolevNorm k p u ≤ ENNReal.ofReal C_fwd * besselPotentialNorm k p u := fun u => by
    by_cases hu : IsBesselPotential k p u
    · obtain ⟨f, hf⟩ := hu
      have hJu : besselPotentialNorm k p u = eLpNorm (f : Torus n → ℂ) p volume := by
        rw [besselPotentialNorm, ← hf, distLpNorm_lpToDist]
      rw [hJu]; unfold sobolevNorm
      have hterm : ∀ α ∈ multiIndexBall n k,
          distLpNorm p (PeriodicDist.distDeriv α u) ≤
            ENNReal.ofReal (Cα α) * eLpNorm (f : Torus n → ℂ) p volume := fun α hα_mem => by
        have hα : multiIndexAbs α ≤ k := mem_multiIndexBall_iff.mp hα_mem
        obtain ⟨T, hT_bd, hT_fc⟩ := (Classical.choose_spec (hT_ex α hα)).2
        have hCeq : Classical.choose (hT_ex α hα) = Cα α := by dsimp only [Cα]; simp [hα]
        rw [hCeq] at hT_bd
        have hdist : lpToDist n p (T f) = PeriodicDist.distDeriv α u := by
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n (lpToDist n p (T f)) m =
            PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α u) m
          rw [fourierCoeff_lpToDist, hT_fc f m, PeriodicDist.fourierCoeff_distDeriv]
          have hfm : torusFourierCoeff n (f : Torus n → ℂ) m =
              (besselWeightSF (k : ℝ) m : ℂ) * PeriodicDist.fourierCoeff n u m := by
            rw [← fourierCoeff_lpToDist, hf, fourierCoeff_besselPotentialDist]
          rw [hfm, besselDerivSymbol, fourierDerivSymbol]
          have hnorm_sq : ‖freqToEuc m‖ ^ 2 = freqNormSq m := by
            rw [← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m)]
          have hpos_b : 0 < 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
            have := freqNormSq_nonneg m; positivity
          have hcancel : (((1 + (2 * Real.pi) ^ 2 * ‖freqToEuc m‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
              (besselWeightSF (k : ℝ) m : ℂ) = 1 := by
            rw [besselWeightSF, hnorm_sq, ← Complex.ofReal_mul, ← Real.rpow_add hpos_b]
            have : -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 := by ring
            rw [this, Real.rpow_zero, Complex.ofReal_one]
          have hprod_eq : (∏ j : Fin n, (2 * Real.pi * Complex.I * (freqToEuc m j : ℂ)) ^ (α j)) =
              ∏ j : Fin n, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ (α j) :=
            Finset.prod_congr rfl fun j _ => by simp [freqToEuc, freqToReal]
          rw [hprod_eq, mul_assoc, ← mul_assoc _ (besselWeightSF (k : ℝ) m : ℂ), hcancel, one_mul]
        rw [← hdist, distLpNorm_lpToDist]; exact hT_bd f
      calc ∑ α ∈ multiIndexBall n k, distLpNorm p (PeriodicDist.distDeriv α u)
          ≤ ∑ α ∈ multiIndexBall n k, ENNReal.ofReal (Cα α) * eLpNorm (f : Torus n → ℂ) p volume :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (∑ α ∈ multiIndexBall n k, Cα α) *
              eLpNorm (f : Torus n → ℂ) p volume := by
            rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun α _ => (hCα_pos α).le]
        _ ≤ ENNReal.ofReal C_fwd * eLpNorm (f : Torus n → ℂ) p volume := by
            gcongr; dsimp only [C_fwd]; linarith
    · have htop : besselPotentialNorm k p u = ⊤ := by
        by_contra hne
        exact hu ((isLpDist_iff_distLpNorm_lt_top p _).mpr (lt_top_iff_ne_top.mpr hne))
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCfwd_pos).ne']; exact le_top
  have hbwd : ∀ u : PeriodicDist n,
      besselPotentialNorm k p u ≤ ENNReal.ofReal C_bwd * sobolevNorm k p u := fun u => by
    by_cases hu : IsSobolev k p u
    · let fα : MultiIndex n → Lp ℂ p (torusMeasure n) := fun α =>
        if h : multiIndexAbs α ≤ k then Classical.choose (hu α h) else 0
      have hfα_eq : ∀ α ∈ multiIndexBall n k, lpToDist n p (fα α) = PeriodicDist.distDeriv α u :=
        fun α hα_mem => by
          have hα : multiIndexAbs α ≤ k := mem_multiIndexBall_iff.mp hα_mem
          dsimp only [fα]; simp only [hα, ↓reduceDIte]; exact Classical.choose_spec (hu α hα)
      let Tα : MultiIndex n → Lp ℂ p (torusMeasure n) → Lp ℂ p (torusMeasure n) := fun α =>
        if h : multiIndexAbs α ≤ k then
          Classical.choose (Classical.choose_spec (hT_ex α h)).2
        else id
      have hTα_bd : ∀ α ∈ multiIndexBall n k, ∀ g,
          eLpNorm (Tα α g : Torus n → ℂ) p volume ≤
            ENNReal.ofReal (Cα α) * eLpNorm (g : Torus n → ℂ) p volume := fun α hα_mem g => by
        have hα : multiIndexAbs α ≤ k := mem_multiIndexBall_iff.mp hα_mem
        dsimp only [Tα, Cα]; simp only [hα, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hT_ex α hα)).2).1 g
      have hTα_fc : ∀ α ∈ multiIndexBall n k, ∀ g m,
          torusFourierCoeff n (Tα α g : Torus n → ℂ) m =
            besselDerivSymbol k α (freqToEuc m) * torusFourierCoeff n (g : Torus n → ℂ) m :=
        fun α hα_mem g m => by
          have hα : multiIndexAbs α ≤ k := mem_multiIndexBall_iff.mp hα_mem
          dsimp only [Tα]; simp only [hα, ↓reduceDIte]
          exact (Classical.choose_spec (Classical.choose_spec (hT_ex α hα)).2).2 g m
      let coeff : MultiIndex n → ℂ := fun α => (c_exp α : ℂ) * (-1 : ℂ) ^ multiIndexAbs α
      let F_lp : Lp ℂ p (torusMeasure n) := ∑ α ∈ multiIndexBall n k, coeff α • Tα α (fα α)
      have hF_dist : lpToDist n p F_lp = besselPotentialDist (k : ℝ) u := by
        apply (PeriodicDist.distFourierEquiv n).injective; ext m
        change PeriodicDist.fourierCoeff n (lpToDist n p F_lp) m =
          PeriodicDist.fourierCoeff n (besselPotentialDist (k : ℝ) u) m
        rw [map_sum, fourierCoeff_besselPotentialDist]
        have hsum_fc : PeriodicDist.fourierCoeff n
              (∑ α ∈ multiIndexBall n k, lpToDist n p (coeff α • Tα α (fα α))) m =
            ∑ α ∈ multiIndexBall n k,
              coeff α * (besselDerivSymbol k α (freqToEuc m) *
                PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α u) m) := by
          rw [map_sum]
          change (∑ α ∈ multiIndexBall n k,
            PeriodicDist.fourierCoeff n (lpToDist n p (coeff α • Tα α (fα α)))) m = _
          have heval : ∀ (s : Finset (MultiIndex n)) (g : MultiIndex n → TempSeq n),
              (∑ α ∈ s, g α) m = ∑ α ∈ s, g α m := fun s g => by
            induction s using Finset.induction with
            | empty => rfl
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, TempSeq.add_apply, ih]
          rw [heval]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [map_smul, map_smul, TempSeq.smul_apply, fourierCoeff_lpToDist,
            hTα_fc α hα (fα α) m, ← fourierCoeff_lpToDist, hfα_eq α hα]
        rw [hsum_fc]
        have hprod_id : ∀ α : MultiIndex n,
            ((-1 : ℂ) ^ multiIndexAbs α) *
              (∏ j : Fin n, (2 * Real.pi * Complex.I * (freqToEuc m j : ℂ)) ^ (α j)) *
              (∏ j : Fin n, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ (α j)) =
              ((∏ j : Fin n, (2 * Real.pi * freqToEuc m j) ^ (2 * α j) : ℝ) : ℂ) := fun α => by
          have h1 : (-1 : ℂ) ^ multiIndexAbs α = ∏ j : Fin n, (-1 : ℂ) ^ (α j) :=
            (Finset.prod_pow_eq_pow_sum Finset.univ α (-1 : ℂ)).symm
          rw [h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hmj : (freqToEuc m j : ℂ) = (m j : ℂ) := by simp [freqToEuc, freqToReal]
          rw [← mul_pow, ← mul_pow, Complex.ofReal_pow, pow_mul]
          congr 1; push_cast; simp_rw [hmj]
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (-4 * (Real.pi : ℂ) ^ 2 * (m j : ℂ) ^ 2) * hI
        have hnorm_sq : ‖freqToEuc m‖ ^ 2 = freqNormSq m := by
          rw [← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m)]
        have hpos_b : 0 < 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
          have := freqNormSq_nonneg m; positivity
        have hterm : ∀ α ∈ multiIndexBall n k,
            coeff α * (besselDerivSymbol k α (freqToEuc m) *
              PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α u) m) =
              ((c_exp α * ∏ j : Fin n, (2 * Real.pi * freqToEuc m j) ^ (2 * α j) : ℝ) : ℂ) *
                (((1 + (2 * Real.pi) ^ 2 * ‖freqToEuc m‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
                PeriodicDist.fourierCoeff n u m := fun α _ => by
          rw [PeriodicDist.fourierCoeff_distDeriv, fourierDerivSymbol, besselDerivSymbol]
          dsimp only [coeff]
          have hp := hprod_id α
          calc (c_exp α : ℂ) * (-1 : ℂ) ^ multiIndexAbs α *
                ((∏ j, (2 * Real.pi * Complex.I * (freqToEuc m j : ℂ)) ^ α j) *
                  (((1 + (2 * Real.pi) ^ 2 * ‖freqToEuc m‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
                  ((∏ j, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ α j) *
                    PeriodicDist.fourierCoeff n u m))
              = (c_exp α : ℂ) * (((-1 : ℂ) ^ multiIndexAbs α) *
                  (∏ j, (2 * Real.pi * Complex.I * (freqToEuc m j : ℂ)) ^ α j) *
                  (∏ j, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ α j)) *
                (((1 + (2 * Real.pi) ^ 2 * ‖freqToEuc m‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
                PeriodicDist.fourierCoeff n u m := by ring
            _ = _ := by rw [hp, ← Complex.ofReal_mul]
        rw [Finset.sum_congr rfl hterm]
        simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← hc_exp (freqToEuc m)]
        congr 1; rw [besselWeightSF, hnorm_sq, ← Complex.ofReal_mul]
        congr 1; rw [← Real.rpow_natCast _ k, ← Real.rpow_add hpos_b]; congr 1; ring
      rw [besselPotentialNorm, ← hF_dist, distLpNorm_lpToDist]
      have htri : eLpNorm (F_lp : Torus n → ℂ) p volume ≤
          ∑ α ∈ multiIndexBall n k,
            ENNReal.ofReal (|c_exp α| * Cα α) * eLpNorm (fα α : Torus n → ℂ) p volume := by
        have hF_norm : eLpNorm (F_lp : Torus n → ℂ) p volume = ENNReal.ofReal ‖F_lp‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp F_lp).eLpNorm_lt_top.ne]
        rw [hF_norm]
        refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        refine Finset.sum_le_sum fun α hα => ?_
        rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg _),
          Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
        have hcoeff_norm : ‖coeff α‖ = |c_exp α| := by
          dsimp only [coeff]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
            norm_neg, norm_one, one_pow, mul_one]
        rw [hcoeff_norm, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
        have hT := hTα_bd α hα (fα α); gcongr
      refine htri.trans ?_
      have hterm_le : ∀ α ∈ multiIndexBall n k,
          ENNReal.ofReal (|c_exp α| * Cα α) * eLpNorm (fα α : Torus n → ℂ) p volume ≤
            ENNReal.ofReal (|c_exp α| * Cα α) * sobolevNorm k p u := fun α hα => by
        have hle_sob : eLpNorm (fα α : Torus n → ℂ) p volume ≤ sobolevNorm k p u := by
          rw [← distLpNorm_lpToDist p (fα α), hfα_eq α hα]
          exact Finset.single_le_sum
            (f := fun β => distLpNorm p (PeriodicDist.distDeriv β u)) (fun _ _ => zero_le) hα
        gcongr
      calc ∑ α ∈ multiIndexBall n k,
              ENNReal.ofReal (|c_exp α| * Cα α) * eLpNorm (fα α : Torus n → ℂ) p volume
          ≤ ∑ α ∈ multiIndexBall n k, ENNReal.ofReal (|c_exp α| * Cα α) * sobolevNorm k p u :=
            Finset.sum_le_sum hterm_le
        _ = ENNReal.ofReal (∑ α ∈ multiIndexBall n k, |c_exp α| * Cα α) * sobolevNorm k p u := by
            rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun α _ =>
              mul_nonneg (abs_nonneg _) (hCα_pos α).le]
        _ ≤ ENNReal.ofReal C_bwd * sobolevNorm k p u := by gcongr; dsimp only [C_bwd]; linarith
    · have htop : sobolevNorm k p u = ⊤ := by
        unfold IsSobolev at hu; push Not at hu
        obtain ⟨α, hα, hnot⟩ := hu
        have hα_top : distLpNorm p (PeriodicDist.distDeriv α u) = ⊤ := by
          by_contra hne; exact hnot ((isLpDist_iff_distLpNorm_lt_top p _).mpr
            (lt_top_iff_ne_top.mpr hne))
        exact top_le_iff.mp (hα_top ▸ Finset.single_le_sum
          (f := fun β => distLpNorm p (PeriodicDist.distDeriv β u)) (fun _ _ => zero_le)
          (mem_multiIndexBall_iff.mpr hα))
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCbwd_pos).ne']; exact le_top
  refine ⟨C_fwd⁻¹, C_bwd, inv_pos.mpr hCfwd_pos, hCbwd_pos, fun u => ?_⟩
  have hfwd' : ENNReal.ofReal C_fwd⁻¹ * sobolevNorm k p u ≤ besselPotentialNorm k p u := by
    calc ENNReal.ofReal C_fwd⁻¹ * sobolevNorm k p u
        ≤ ENNReal.ofReal C_fwd⁻¹ * (ENNReal.ofReal C_fwd * besselPotentialNorm k p u) := by
          have := hfwd u; gcongr
      _ = besselPotentialNorm k p u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCfwd_pos.le),
            inv_mul_cancel₀ hCfwd_pos.ne', ENNReal.ofReal_one, one_mul]
  refine ⟨?_, hfwd', hbwd u⟩
  constructor
  · intro hu α hα
    have hfin : besselPotentialNorm k p u < ⊤ := (isLpDist_iff_distLpNorm_lt_top p _).mp hu
    have hsob_lt : sobolevNorm k p u < ⊤ :=
      (hfwd u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
    exact (isLpDist_iff_distLpNorm_lt_top p _).mpr
      ((Finset.single_le_sum (f := fun β => distLpNorm p (PeriodicDist.distDeriv β u))
        (fun _ _ => zero_le) (mem_multiIndexBall_iff.mpr hα)).trans_lt hsob_lt)
  · intro hu
    have hsob_lt : sobolevNorm k p u < ⊤ :=
      ENNReal.sum_lt_top.mpr fun α hα =>
        (isLpDist_iff_distLpNorm_lt_top p _).mp (hu α (mem_multiIndexBall_iff.mp hα))
    exact (isLpDist_iff_distLpNorm_lt_top p _).mpr
      ((hbwd u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsob_lt))

/-! ### Part 6: Combined Theorem 1.4 (`thm:book-square-function`) -/

/-- **Theorem 1.4 (Littlewood–Paley Square-Function Equivalence and `H^{k,p} ≃ W^{k,p}`):**
For every `1 < p < ∞`:
1. `0 < c_{n,p} ≤ C_{n,p}` with `c_{n,p} ‖f‖_{L^p} ≤ ‖S f‖_{L^p} ≤ C_{n,p} ‖f‖_{L^p}` for `f ∈ L^p`.
2. For all `f ∈ L^p(𝕋ⁿ)`, `∑_{j ≥ -1} Δ_j f` converges unconditionally to `f` in `L^p(𝕋ⁿ)`
   (and partial sums `∑_{j=-1}^N Δ_j f → f` in `L^p(𝕋ⁿ)`).
3. For every `k : ℕ`, the Bessel potential space `H^{k,p}(𝕋ⁿ)` coincides with the classical Sobolev
   space `W^{k,p}(𝕋ⁿ)` with two-sided equivalent norms. -/
theorem thm_littlewood_paley_square_function {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp_top : p < ⊤) :
    (0 < lpSquareLowerConst n p ∧ lpSquareLowerConst n p ≤ lpSquareUpperConst n p ∧
      ∀ (f : Torus n → ℂ), MemLp f p volume →
        ENNReal.ofReal (lpSquareLowerConst n p) * eLpNorm f p volume ≤
          eLpNorm (lpSquare f) p volume ∧
        eLpNorm (lpSquare f) p volume ≤
          ENNReal.ofReal (lpSquareUpperConst n p) * eLpNorm f p volume) ∧
    (∀ (f : Torus n → ℂ) (hf : MemLp f p volume),
      HasSum (fun j : ℕ => lpBlockLp p ((j : ℤ) - 1) f) (hf.toLp f) ∧
      Tendsto (fun N : ℕ =>
        eLpNorm (fun x => (∑ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), lpBlockFn j f x) - f x) p volume)
        atTop (𝓝 0)) ∧
    (∀ k : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : PeriodicDist n,
      (IsBesselPotential k p u ↔ IsSobolev k p u) ∧
      ENNReal.ofReal c * sobolevNorm k p u ≤ besselPotentialNorm k p u ∧
      besselPotentialNorm k p u ≤ ENNReal.ofReal C * sobolevNorm k p u) :=
  ⟨⟨lpSquareLowerConst_pos n hp₁ hp_top, lpSquareLowerConst_le_upper n p, fun _ hf =>
      ⟨eLpNorm_le_lpSquare hp₁ hp_top hf, (eLpNorm_lpSquare_le hp₁ hp_top hf).2⟩⟩,
   fun _ hf => ⟨hasSum_lpBlockLp hp₁ hp_top hf, tendsto_lpLow_eLpNorm hp₁ hp_top hf⟩,
   fun k => besselPotential_iff_sobolev k hp₁ hp_top⟩

end BotgeAnalysis3Lean.LittlewoodPaley
