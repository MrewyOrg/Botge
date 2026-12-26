/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.Khintchine
public import BotgeAnalysis3Lean.LittlewoodPaley.Bernstein
public import BotgeAnalysis3Lean.LittlewoodPaley.RieszTransforms

/-!
# Littlewood–Paley Square-Function Equivalence Core on `𝕋ⁿ`

Formalizes Parts 1–3 of Theorem 1.4 (`thm:book-square-function`) of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`), publicly imported by `SquareFunction.lean`:

* `lpBlockFn`, `lpBlockTildeFn`: Littlewood–Paley dyadic blocks `Δ_j f` and fattened blocks
  `Δ̃_j f = Δ_{j-1} f + Δ_j f + Δ_{j+1} f` as continuous trigonometric polynomials on `𝕋ⁿ`.
* `randSymbol`, `isMihlinHormander_randSymbol`, `eLpNorm_randSum_le`: uniform-in-`F`-and-`ε`
  Mihlin–Hörmander and `L^p` bounds for randomized dyadic sums `∑_{j ∈ F} ε_j Δ_j f`.
* `lpSquare`, `lpSquareTrunc`, `eLpNorm_lpSquare_le`: Khintchine + Mihlin–Hörmander square-function
  upper bound `‖S f‖_{L^p} ≤ C_{n,p} ‖f‖_{L^p}` (`1 < p < ∞`).
* `eLpNorm_finset_lpBlock_le_square`, `eLpNorm_le_lpSquare`: Parseval + explicit dualizer
  finite-subset bound and two-sided lower bound `c_{n,p} ‖f‖_{L^p} ≤ ‖S f‖_{L^p}` (`1 < p < ∞`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology ComplexConjugate
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core

namespace BotgeAnalysis3Lean.LittlewoodPaley

/-! ### Shared internal helpers -/

/-- Continuity of a finite sum of continuous functions. -/
theorem continuous_finset_sum_sf {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Integrability of `φ * conj g` on `𝕋ⁿ` for continuous `φ` and integrable `g`. -/
theorem integrable_mul_conj_sf {n : ℕ} {φ g : Torus n → ℂ} (hφ : Continuous φ)
    (hg : Integrable g volume) : Integrable (fun x : Torus n => φ x * conj (g x)) volume := by
  have hgc : Integrable (fun x : Torus n => conj (g x)) volume :=
    hg.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hg.1)
      (Eventually.of_forall fun x => by simp)
  exact (hgc.bdd_mul (c := ‖ContinuousMap.mk φ hφ‖) hφ.aestronglyMeasurable
    (Eventually.of_forall fun x => (ContinuousMap.mk φ hφ).norm_coe_le_norm x)).congr
    (Eventually.of_forall fun _ => by simp)

/-- Limit of a finite sum of convergent sequences. -/
theorem tendsto_finset_sum_sf {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Integrability of `e_{-k} • g` on `𝕋ⁿ` for integrable `g`. -/
theorem integrable_mFourier_smul_sf {n : ℕ} {g : Torus n → ℂ} (hg : Integrable g volume)
    (k : Freq n) : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-k) t • g t) volume :=
  (hg.bdd_mul (c := 1) (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun t => le_of_eq (by
      simp [UnitAddTorus.mFourier, fourier_apply]))).congr
    (Eventually.of_forall fun _ => by simp)

/-- Sum of `dyadicBump (j - 1)` over `j ∈ Finset.range N` equals `dyadicLowBump (N - 1)`. -/
theorem sum_dyadicBump_range_eq {n : ℕ} (N : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ j ∈ Finset.range N, dyadicBump ((j : ℤ) - 1) ξ = dyadicLowBump ((N : ℤ) - 1) ξ := by
  cases N with
  | zero => simp [dyadicLowBump]
  | succ M =>
    have hbij : ∑ j ∈ Finset.range (M + 1), dyadicBump ((j : ℤ) - 1) ξ =
        ∑ k ∈ Finset.Ico (-1 : ℤ) (M : ℤ), dyadicBump k ξ :=
      Finset.sum_bij (fun (j : ℕ) _ => (j : ℤ) - 1)
        (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨(k + 1).toNat, Finset.mem_range.mpr (by
          have := Finset.mem_Ico.mp hk; omega), by have := Finset.mem_Ico.mp hk; omega⟩)
        (fun _ _ => rfl)
    rw [hbij, sum_dyadicBump_Ico]; congr 1; push_cast; ring

/-- `dyadicLowBump (N - 1) (freqToEuc m)` is eventually `1` as `N → ∞`. -/
theorem eventually_dyadicLowBump_eq_one {n : ℕ} (m : Freq n) :
    ∀ᶠ N : ℕ in atTop, dyadicLowBump ((N : ℤ) - 1) (freqToEuc m) = 1 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖freqToEuc m‖)
  refine eventually_atTop.mpr ⟨N₀ + 1, fun N hN => ?_⟩
  have hnot : ¬((N : ℤ) - 1 ≤ -1) := by omega
  simp only [dyadicLowBump, hnot, ↓reduceIte]
  refine chi_eq_one_of_norm_le ?_
  rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
    zpow_neg, inv_mul_le_iff₀ (zpow_pos (by norm_num) _)]
  have hpow : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ ((N : ℤ) - 1) := by
    rw [show ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hN0_lt : (N₀ : ℝ) < (2 : ℝ) ^ N₀ := by exact_mod_cast Nat.lt_two_pow_self
  linarith

/-- Truncations `czTrunc f N` converge to `f` in `L^p(𝕋ⁿ)` for `1 < p < ∞`. -/
theorem tendsto_eLpNorm_czTrunc_sub {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    {f : Torus n → ℂ} (hf : MemLp f p volume) :
    Tendsto (fun N : ℕ => eLpNorm (fun x => czTrunc f N x - f x) p volume) atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  have hint_tend : Tendsto (fun N : ℕ => ∫ x : Torus n, ‖czTrunc f N x - f x‖ ^ p.toReal)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Torus n, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun x => (2 : ℝ) ^ p.toReal * ‖f x‖ ^ p.toReal)
      (fun N => (continuous_id.rpow_const fun _ => Or.inr hp_pos.le).comp_aestronglyMeasurable
        ((czTrunc_memLp_top hf.aestronglyMeasurable N).aestronglyMeasurable.sub
          hf.aestronglyMeasurable).norm)
      ((hf.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne).const_mul _)
      (fun N => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [czTrunc_norm_le_self f N x])) hp_pos.le)
      (Eventually.of_forall fun x => by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖f x‖
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
        have hlt : ‖f x‖ ≤ (N : ℝ) := le_of_lt (hN₀.trans_le (by exact_mod_cast hN))
        simp [czTrunc, hlt, Real.zero_rpow hp_pos.ne'])
  have heq_N : ∀ N : ℕ, eLpNorm (fun x => czTrunc f N x - f x) p volume =
      (ENNReal.ofReal (∫ x : Torus n, ‖czTrunc f N x - f x‖ ^ p.toReal)) ^ (1 / p.toReal) :=
    fun N => by
      have hmem : MemLp (fun x => czTrunc f N x - f x) p volume :=
        ((czTrunc_memLp_top hf.aestronglyMeasurable N).mono_exponent le_top).sub hf
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
          hmem.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal
          (hmem.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne)
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1; refine lintegral_congr fun x => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  simp_rw [heq_N]
  have hof0 : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (∫ x : Torus n, ‖czTrunc f N x - f x‖ ^ p.toReal)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp hint_tend
  rw [← ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)]
  exact ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hof0

/-- Continuity of the `m`-th Fourier coefficient functional on `Lp ℂ p volume` (`1 < p`). -/
theorem continuous_torusFourierCoeff_Lp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p)
    (m : Freq n) :
    Continuous (fun u : Lp ℂ p (volume : Measure (Torus n)) =>
      torusFourierCoeff n (u : Torus n → ℂ) m) := by
  have hlin : IsBoundedLinearMap ℂ (fun u : Lp ℂ p (volume : Measure (Torus n)) =>
      torusFourierCoeff n (u : Torus n → ℂ) m) := by
    refine ⟨⟨fun u v => ?_, fun c u => ?_⟩, 1, zero_lt_one, fun u => ?_⟩
    · have hi : ∀ w : Lp ℂ p volume, Integrable (fun t : Torus n =>
          UnitAddTorus.mFourier (-m) t • (w : Torus n → ℂ) t) volume := fun w =>
        integrable_mFourier_smul_sf (memLp_one_iff_integrable.mp
          ((Lp.memLp w).mono_exponent hp₁.le)) m
      simp only [torusFourierCoeff, torusMeasure]
      exact (integral_congr_ae ((Lp.coeFn_add u v).mono fun t ht => by
        rw [ht, Pi.add_apply, smul_add])).trans (integral_add (hi u) (hi v))
    · simp only [torusFourierCoeff, torusMeasure]
      exact (integral_congr_ae ((Lp.coeFn_smul c u).mono fun t ht => by
        simp only [ht, Pi.smul_apply, smul_eq_mul]; ring)).trans
        (integral_const_mul c _)
    · rw [one_mul]
      refine (norm_torusFourierCoeff_le_integral n (u : Torus n → ℂ) m).trans ?_
      have h1 := eLpNorm_le_eLpNorm_of_exponent_le (f := (u : Torus n → ℂ))
        (μ := (volume : Measure (Torus n))) hp₁.le
      have hu1 : Integrable (u : Torus n → ℂ) volume :=
        memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent hp₁.le)
      rw [eLpNorm_one_eq_lintegral_eNorm hu1.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hu1] at h1
      rw [Lp.norm_def]
      exact ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
        (Lp.memLp u).eLpNorm_lt_top.ne).mpr h1).trans_eq'
        (ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _))
  exact hlin.continuous

/-! ### Part 1: Littlewood–Paley blocks and uniform randomized multiplier bounds -/

/-- Smooth Littlewood–Paley dyadic block `Δ_j f` of a function `f : 𝕋ⁿ → ℂ` as a finite
trigonometric polynomial. -/
def lpBlockFn {n : ℕ} (j : ℤ) (f : Torus n → ℂ) (x : Torus n) : ℂ :=
  ∑ m ∈ freqBox n (lpFreqBound j),
    ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) * UnitAddTorus.mFourier m x

/-- Fattened dyadic block `Δ̃_j f = Δ_{j-1} f + Δ_j f + Δ_{j+1} f`. -/
def lpBlockTildeFn {n : ℕ} (j : ℤ) (f : Torus n → ℂ) (x : Torus n) : ℂ :=
  lpBlockFn (j - 1) f x + lpBlockFn j f x + lpBlockFn (j + 1) f x

theorem lpBlockFn_continuous {n : ℕ} (j : ℤ) (f : Torus n → ℂ) : Continuous (lpBlockFn j f) :=
  continuous_finset_sum_sf _ fun m _ => continuous_const.mul (UnitAddTorus.mFourier m).continuous

theorem lpBlockFn_memLp {n : ℕ} (j : ℤ) (f : Torus n → ℂ) (p : ℝ≥0∞) :
    MemLp (lpBlockFn j f) p volume :=
  (lpBlockFn_continuous j f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem lpBlockFn_eq_zero_of_lt {n : ℕ} {j : ℤ} (hj : j < -1) (f : Torus n → ℂ) (x : Torus n) :
    lpBlockFn j f x = 0 :=
  Finset.sum_eq_zero fun m _ => by simp [dyadicBump, hj]

theorem lpBlockFn_eq_smooth {n : ℕ} (j : ℤ) (f : Torus n → ℂ) :
    lpBlockFn j f = (∑ m ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) •
        SmoothPeriodic.fourierChar m).onTorus := by
  ext x
  have hsum : ∀ (s : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ m ∈ s, g m).onTorus x = ∑ m ∈ s, (g m).onTorus x := fun s g => by
    classical
    induction s using Finset.induction with
    | empty => obtain ⟨y, rfl⟩ := torusMk_surjective n x; simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add,
        ContinuousMap.add_apply, ih]
  rw [hsum]; unfold lpBlockFn
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, SmoothPeriodic.fourierChar_onTorus,
    smul_eq_mul]

theorem torusFourierCoeff_lpBlockFn {n : ℕ} (j : ℤ) (f : Torus n → ℂ) (m : Freq n) :
    torusFourierCoeff n (lpBlockFn j f) m =
      (dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m := by
  rw [lpBlockFn_eq_smooth]
  change (∑ k ∈ freqBox n (lpFreqBound j),
    ((dyadicBump j (freqToEuc k) : ℂ) * torusFourierCoeff n f k) •
      SmoothPeriodic.fourierChar k).fourierCoeff m = _
  rw [fourierCoeff_finset_sum_fourierChar]
  by_cases hm : m ∈ freqBox n (lpFreqBound j)
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have h0 : dyadicBump j (freqToEuc m) = 0 := by
      by_contra hne; exact hm (mem_freqBox_of_dyadicBump_ne_zero hne)
    simp [h0]

theorem lpBlockFn_eq_lpBlockSmooth {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ)
    (f : Lp ℂ p (torusMeasure n)) :
    lpBlockFn j (f : Torus n → ℂ) = (lpBlockSmooth j (lpToDist n p f)).onTorus := by
  rw [lpBlockFn_eq_smooth]; congr 1
  simp only [lpBlockSmooth, LinearMap.coe_mk, AddHom.coe_mk, fourierCoeff_lpToDist]

theorem lpBlockFn_sub {n : ℕ} (j : ℤ) {f g : Torus n → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (x : Torus n) :
    lpBlockFn j (fun y => f y - g y) x = lpBlockFn j f x - lpBlockFn j g x := by
  unfold lpBlockFn; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfc : torusFourierCoeff n (fun y => f y - g y) m =
      torusFourierCoeff n f m - torusFourierCoeff n g m := by
    simp only [torusFourierCoeff, torusMeasure, smul_sub]
    exact integral_sub (integrable_mFourier_smul_sf hf m) (integrable_mFourier_smul_sf hg m)
  rw [hfc]; ring

/-- Uniform derivative bound for the low-frequency cutoff `chi : ℝⁿ → ℂ` up to order
`hormanderOrder n`. -/
def chiBumpBound (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (hormanderOrder n + 1),
    ⨆ ξ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k (fun z => (chi z : ℂ)) ξ‖

private theorem chiBumpBound_nonneg (n : ℕ) : 0 ≤ chiBumpBound n :=
  Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _

private theorem norm_iteratedFDeriv_chi_le (n : ℕ) {k : ℕ} (hk : k ≤ hormanderOrder n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (fun z => (chi z : ℂ)) ξ‖ ≤ chiBumpBound n := by
  have hcont : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => (chi z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_chi n)
  have hbdd : BddAbove (Set.range fun z : EuclideanSpace ℝ (Fin n) =>
      ‖iteratedFDeriv ℝ k (fun w => (chi w : ℂ)) z‖) := by
    have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hcont.continuous_iteratedFDeriv (m := k)
        (by simp : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).norm.continuousOn)
    refine ⟨max C 0, ?_⟩; rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2
    · have hle := hC z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hle; exact hle.trans (le_max_left C 0)
    · have hgt : (4 / 3 : ℝ) < ‖z‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; linarith
      have hopen : {w : EuclideanSpace ℝ (Fin n) | (4 / 3 : ℝ) < ‖w‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      have hev : (fun w : EuclideanSpace ℝ (Fin n) => (chi w : ℂ)) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hopen] with w hw
        simp [chi_eq_zero_of_norm_ge (le_of_lt (Set.mem_ofPred_eq.mp hw))]
      have h0 : iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin n) => (chi w : ℂ)) z =
          iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → ℂ) z :=
        (hev.iteratedFDeriv ℝ k).eq_of_nhds
      dsimp only; rw [h0]
      rcases k with _ | k
      · simp
      · rw [show (0 : EuclideanSpace ℝ (Fin n) → ℂ) = fun _ => (0 : ℂ) from rfl,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
  refine (le_ciSup hbdd ξ).trans ?_
  exact Finset.single_le_sum (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Randomized finite dyadic multiplier symbol `m_ε(ξ) = ∑_{j ∈ F} ε_j dyadicBump j ξ`. -/
def randSymbol {n : ℕ} (F : Finset ℤ) (ε : ℤ → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ j ∈ F, (ε j : ℂ) * (dyadicBump j ξ : ℂ)

/-- Uniform Mihlin–Hörmander constant `M_n > 0` for `randSymbol F ε`, independent of `F` and `ε`. -/
def randSymbolMHConst (n : ℕ) : ℝ :=
  (8 / 3 : ℝ) ^ hormanderOrder n * chiBumpBound n +
    2 * (16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n + 1

theorem randSymbolMHConst_pos (n : ℕ) : 0 < randSymbolMHConst n := by
  unfold randSymbolMHConst
  have := chiBumpBound_nonneg n; have := (isDyadicBump_phi n).nonneg; positivity

private theorem norm_iteratedFDeriv_comp_smul_sf {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    ∀ (i : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E → F} {x : E}, ContDiffAt ℝ i f (r • x) →
      ‖iteratedFDeriv ℝ i (fun y => f (r • y)) x‖ = r ^ i * ‖iteratedFDeriv ℝ i f (r • x)‖
  | 0, _, _, _, f, x, _ => by simp [norm_iteratedFDeriv_zero]
  | i + 1, F, _, _, f, x, hf => by
    have hcont_smul : Continuous (fun y : E => r • y) := continuous_const.smul continuous_id
    have hev_cd : ∀ᶠ z in 𝓝 (r • x), ContDiffAt ℝ (i + 1) f z := hf.eventually (by simp)
    have hev_fderiv : fderiv ℝ (fun y => f (r • y)) =ᶠ[𝓝 x]
        fun y => r • fderiv ℝ f (r • y) := by
      filter_upwards [hcont_smul.continuousAt.preimage_mem_nhds hev_cd] with y hy
      have hy' : ContDiffAt ℝ (i + 1) f (r • y) := hy
      have hdiff : DifferentiableAt ℝ f (r • y) := hy'.differentiableAt (by simp)
      have hsmul : HasFDerivAt (fun z : E => r • z) (r • ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).const_smul r
      have hcomp : HasFDerivAt (fun z : E => f (r • z))
          ((fderiv ℝ f (r • y)).comp (r • ContinuousLinearMap.id ℝ E)) y :=
        hdiff.hasFDerivAt.comp y hsmul
      rw [hcomp.fderiv]; ext v; simp
    have hfd_cd : ContDiffAt ℝ i (fderiv ℝ f) (r • x) :=
      hf.fderiv_right (by exact_mod_cast le_rfl)
    have hsmul_apply :
        iteratedFDeriv ℝ i (fun y => r • fderiv ℝ f (r • y)) x =
          r • iteratedFDeriv ℝ i (fun y => fderiv ℝ f (r • y)) x := by
      simpa only [Pi.smul_def] using iteratedFDeriv_const_smul_apply (a := r)
        (f := fun y => fderiv ℝ f (r • y))
        ((hfd_cd.comp x (contDiffAt_const.smul contDiffAt_id)).of_le le_rfl)
    have hih := norm_iteratedFDeriv_comp_smul_sf hr i hfd_cd
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      (hev_fderiv.iteratedFDeriv ℝ i).eq_of_nhds, hsmul_apply,
      norm_smul, Real.norm_of_nonneg hr.le, hih]
    ring

private theorem contDiff_dyadicBump_complex (n : ℕ) (j : ℤ) :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) => (dyadicBump j ξ : ℂ)) := by
  by_cases hj_lt : j < -1
  · have h0 : (fun ξ : EuclideanSpace ℝ (Fin n) => (dyadicBump j ξ : ℂ)) = 0 := by
      ext ξ; simp [dyadicBump, hj_lt]
    rw [h0]; exact contDiff_const
  · by_cases hj_m1 : j = -1
    · subst hj_m1
      have h1 : (fun ξ : EuclideanSpace ℝ (Fin n) => (dyadicBump (-1) ξ : ℂ)) =
          fun ξ => (chi ξ : ℂ) := by ext ξ; simp [dyadicBump]
      rw [h1]; exact Complex.ofRealCLM.contDiff.comp (contDiff_chi n)
    · have h2 : (fun ξ : EuclideanSpace ℝ (Fin n) => (dyadicBump j ξ : ℂ)) =
          fun ξ => (phi ((2 : ℝ) ^ (-j) • ξ) : ℂ) := by ext ξ; simp [dyadicBump, hj_lt, hj_m1]
      rw [h2]
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_phi n)).comp
        (((2 : ℝ) ^ (-j) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff)

/-- Uniform-in-`F`-and-`ε` Mihlin–Hörmander bound for `randSymbol F ε` whenever `|ε j| ≤ 1`. -/
theorem isMihlinHormander_randSymbol {n : ℕ} (F : Finset ℤ) {ε : ℤ → ℝ} (hε : ∀ j, |ε j| ≤ 1) :
    ‖randSymbol (n := n) F ε 0‖ ≤ randSymbolMHConst n ∧
    IsMihlinHormander n (randSymbol F ε) (randSymbolMHConst n) := by
  have hsmooth_all : ContDiff ℝ ∞ (randSymbol (n := n) F ε) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_dyadicBump_complex n j)
  have hm0 : ‖randSymbol (n := n) F ε 0‖ ≤ randSymbolMHConst n := by
    have h0_le : ‖randSymbol (n := n) F ε 0‖ ≤ 1 := by
      unfold randSymbol
      have hterm : ∀ j : ℤ, j ≠ -1 →
          (ε j : ℂ) * (dyadicBump j (0 : EuclideanSpace ℝ (Fin n)) : ℂ) = 0 := fun j hj => by
        by_cases hlt : j < -1
        · simp [dyadicBump, hlt]
        · have hphi0 : phi (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
            phi_eq_zero_of_norm_le (by norm_num)
          simp [dyadicBump, hlt, hj, hphi0]
      by_cases hm1 : (-1 : ℤ) ∈ F
      · rw [Finset.sum_eq_single (-1 : ℤ) (fun j _ hj => hterm j hj) (fun h => absurd hm1 h)]
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (dyadicBump_nonneg _ _)]
        exact (mul_le_mul_of_nonneg_right (hε (-1)) (dyadicBump_nonneg _ _)).trans
          (by simpa using dyadicBump_le_one (-1 : ℤ) (0 : EuclideanSpace ℝ (Fin n)))
      · rw [Finset.sum_eq_zero fun j hj => hterm j (fun h => hm1 (h ▸ hj))]; simp
    unfold randSymbolMHConst
    have := chiBumpBound_nonneg n; have := (isDyadicBump_phi n).nonneg
    linarith [h0_le, show 0 ≤ (8 / 3 : ℝ) ^ hormanderOrder n * chiBumpBound n +
      2 * (16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n by positivity]
  refine ⟨hm0, (randSymbolMHConst_pos n).le, (hsmooth_all.of_le (by simp)).contDiffOn,
    fun k hk R hR ξ hξ_lo _ => ?_⟩
  have hderiv_sum : iteratedFDeriv ℝ k (randSymbol F ε) ξ =
      ∑ j ∈ F, (ε j : ℂ) • iteratedFDeriv ℝ k (fun z => (dyadicBump j z : ℂ)) ξ := by
    have h1 : iteratedFDeriv ℝ k (randSymbol F ε) =
        ∑ j ∈ F, iteratedFDeriv ℝ k (fun z => (ε j : ℂ) * (dyadicBump j z : ℂ)) :=
      iteratedFDeriv_sum fun j _ =>
        (contDiff_const.mul (contDiff_dyadicBump_complex n j)).of_le (by simp)
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      change iteratedFDeriv ℝ k ((ε j : ℂ) • fun z => (dyadicBump j z : ℂ)) ξ = _
      exact iteratedFDeriv_const_smul_apply (a := (ε j : ℂ))
        ((contDiff_dyadicBump_complex n j).of_le (by simp)).contDiffAt
  have hnorm_sum : ‖iteratedFDeriv ℝ k (randSymbol F ε) ξ‖ ≤
      ∑ j ∈ F, ‖iteratedFDeriv ℝ k (fun z => (dyadicBump j z : ℂ)) ξ‖ := by
    rw [hderiv_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hε j)
  have hvanish : ∀ (j : ℤ), (∀ᶠ z in 𝓝 ξ, dyadicBump j z = 0) →
      ‖iteratedFDeriv ℝ k (fun z => (dyadicBump j z : ℂ)) ξ‖ = 0 := fun j hev => by
    have hevC : (fun z => (dyadicBump j z : ℂ)) =ᶠ[𝓝 ξ] 0 := hev.mono fun z hz => by simp [hz]
    rw [(hevC.iteratedFDeriv ℝ k).eq_of_nhds]
    rcases k with _ | k
    · simp
    · rw [show (0 : EuclideanSpace ℝ (Fin n) → ℂ) = fun _ => (0 : ℂ) from rfl,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
  let A : Finset ℤ := F.filter (fun j =>
    0 ≤ j ∧ (3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j)
  have hA_card : A.card ≤ 2 := by
    by_cases hne : A.Nonempty
    · let j₀ := A.min' hne
      have hj₀_hi : ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j₀ :=
        (Finset.mem_filter.mp (Finset.min'_mem A hne)).2.2.2
      have hsub : A ⊆ {j₀, j₀ + 1} := fun j hj => by
        have hle : j₀ ≤ j := Finset.min'_le A j hj
        have hj_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖ξ‖ := (Finset.mem_filter.mp hj).2.2.1
        have hlt2 : j ≤ j₀ + 1 := by
          by_contra hge; push Not at hge
          have hpow : (4 : ℝ) * (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ j := by
            calc (4 : ℝ) * (2 : ℝ) ^ j₀ = (2 : ℝ) ^ (j₀ + 2) := by
                  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
              _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have hpos : (0 : ℝ) < (2 : ℝ) ^ j₀ := zpow_pos (by norm_num) j₀
          linarith
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hterm_m1 : R ^ k * ‖iteratedFDeriv ℝ k (fun z => (dyadicBump (-1 : ℤ) z : ℂ)) ξ‖ ≤
      (8 / 3 : ℝ) ^ hormanderOrder n * chiBumpBound n := by
    by_cases hξ43 : ‖ξ‖ ≤ 4 / 3
    · have hpow : R ^ k ≤ (8 / 3 : ℝ) ^ hormanderOrder n :=
        (pow_le_pow_left₀ hR.le (by linarith) k).trans (pow_le_pow_right₀ (by norm_num) hk)
      have heq : (fun z : EuclideanSpace ℝ (Fin n) => (dyadicBump (-1 : ℤ) z : ℂ)) =
          fun z => (chi z : ℂ) := by ext z; simp [dyadicBump]
      rw [heq]
      exact mul_le_mul hpow (norm_iteratedFDeriv_chi_le n hk ξ) (norm_nonneg _) (by positivity)
    · push Not at hξ43
      have h0 : ‖iteratedFDeriv ℝ k (fun z => (dyadicBump (-1 : ℤ) z : ℂ)) ξ‖ = 0 :=
        hvanish (-1) (by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ43] with z hz
          simp [dyadicBump, chi_eq_zero_of_norm_ge (le_of_lt (Set.mem_ofPred_eq.mp hz))])
      rw [h0, mul_zero]; have := chiBumpBound_nonneg n; positivity
  have hterm_pos : ∀ j ∈ F, j ≠ -1 →
      R ^ k * ‖iteratedFDeriv ℝ k (fun z => (dyadicBump j z : ℂ)) ξ‖ ≤
        if j ∈ A then (16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n else 0 :=
    fun j hjF hjm1 => by
      by_cases hjA : j ∈ A
      · simp only [hjA, ↓reduceIte]
        have hj_spec := (Finset.mem_filter.mp hjA).2
        have hj0 : 0 ≤ j := hj_spec.1
        have hj_hi : ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := hj_spec.2.2
        have heq : (fun z : EuclideanSpace ℝ (Fin n) => (dyadicBump j z : ℂ)) =
            fun z => (phi ((2 : ℝ) ^ (-j) • z) : ℂ) := by
          ext z; simp [dyadicBump, show ¬(j < -1) by omega, hjm1]
        rw [heq]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-j) := zpow_pos (by norm_num) (-j)
        have hphi_cd : ContDiffAt ℝ k (fun w : EuclideanSpace ℝ (Fin n) => (phi w : ℂ))
            ((2 : ℝ) ^ (-j) • ξ) :=
          ((Complex.ofRealCLM.contDiff.comp (contDiff_phi n)).of_le (by simp)).contDiffAt
        rw [norm_iteratedFDeriv_comp_smul_sf hpos k hphi_cd]
        have hR2j : R * (2 : ℝ) ^ (-j) ≤ 16 / 3 := by
          rw [zpow_neg, mul_inv_le_iff₀ (zpow_pos (by norm_num) j)]; linarith
        have hpow : (R * (2 : ℝ) ^ (-j)) ^ k ≤ (16 / 3 : ℝ) ^ hormanderOrder n :=
          (pow_le_pow_left₀ (by positivity) hR2j k).trans (pow_le_pow_right₀ (by norm_num) hk)
        calc R ^ k * (((2 : ℝ) ^ (-j)) ^ k * ‖iteratedFDeriv ℝ k (fun w => (phi w : ℂ))
                ((2 : ℝ) ^ (-j) • ξ)‖)
            = (R * (2 : ℝ) ^ (-j)) ^ k * ‖iteratedFDeriv ℝ k (fun w => (phi w : ℂ))
                ((2 : ℝ) ^ (-j) • ξ)‖ := by rw [mul_pow, mul_assoc]
          _ ≤ (16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n :=
              mul_le_mul hpow ((isDyadicBump_phi n).deriv_bound k hk _) (norm_nonneg _)
                (by positivity)
      · simp only [hjA, ↓reduceIte]
        have h0 : ‖iteratedFDeriv ℝ k (fun z => (dyadicBump j z : ℂ)) ξ‖ = 0 := by
          by_cases hlt : j < -1
          · exact hvanish j (Eventually.of_forall fun z => by simp [dyadicBump, hlt])
          · have hj0 : 0 ≤ j := by omega
            have hnot : ¬((3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j) :=
              fun h => hjA (Finset.mem_filter.mpr ⟨hjF, hj0, h⟩)
            rw [not_and_or, not_le, not_le] at hnot
            rcases hnot with hlo | hhi
            · exact hvanish j (by
                filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlo] with z hz
                exact dyadicBump_eq_zero_of_norm_le hj0 (le_of_lt (Set.mem_ofPred_eq.mp hz)))
            · exact hvanish j (by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hhi] with z hz
                exact dyadicBump_eq_zero_of_norm_ge hj0 (le_of_lt (Set.mem_ofPred_eq.mp hz)))
        rw [h0, mul_zero]
  calc R ^ k * ‖iteratedFDeriv ℝ k (randSymbol F ε) ξ‖
      ≤ R ^ k * ∑ j ∈ F, ‖iteratedFDeriv ℝ k (fun z => (dyadicBump j z : ℂ)) ξ‖ :=
        mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = ∑ j ∈ F, R ^ k * ‖iteratedFDeriv ℝ k (fun z => (dyadicBump j z : ℂ)) ξ‖ := Finset.mul_sum ..
    _ ≤ (8 / 3 : ℝ) ^ hormanderOrder n * chiBumpBound n +
          ∑ j ∈ F.erase (-1), (if j ∈ A then (16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n
            else 0) := by
        by_cases hm1 : (-1 : ℤ) ∈ F
        · rw [← Finset.add_sum_erase F _ hm1]
          exact add_le_add hterm_m1 (Finset.sum_le_sum fun j hj =>
            hterm_pos j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
        · rw [Finset.erase_eq_of_notMem hm1]
          have hchi_nn : 0 ≤ (8 / 3 : ℝ) ^ hormanderOrder n * chiBumpBound n := by
            have := chiBumpBound_nonneg n; positivity
          exact le_add_of_nonneg_of_le hchi_nn (Finset.sum_le_sum fun j hj =>
            hterm_pos j hj (fun h => hm1 (h ▸ hj)))
    _ ≤ (8 / 3 : ℝ) ^ hormanderOrder n * chiBumpBound n +
          2 * (16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n := by
        have hsum_A : ∑ j ∈ F.erase (-1),
            (if j ∈ A then (16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n else 0) ≤
            (A.card : ℝ) * ((16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n) := by
          rw [← Finset.sum_filter]
          have hsub : (F.erase (-1)).filter (· ∈ A) ⊆ A := fun j hj => (Finset.mem_filter.mp hj).2
          rw [Finset.sum_const, nsmul_eq_mul]
          have := (isDyadicBump_phi n).nonneg
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        have hcard : (A.card : ℝ) ≤ 2 := by exact_mod_cast hA_card
        have := (isDyadicBump_phi n).nonneg
        linarith [hsum_A, mul_le_mul_of_nonneg_right hcard
          (show 0 ≤ (16 / 3 : ℝ) ^ hormanderOrder n * phiBumpBound n by positivity)]
    _ ≤ randSymbolMHConst n := by unfold randSymbolMHConst; linarith

/-- Uniform-in-`F`-and-`ε` `L^p` bound for randomized dyadic sums `∑_{j ∈ F} ε_j Δ_j f`
(`1 < p < ∞`, `|ε j| ≤ 1`). -/
theorem eLpNorm_randSum_le {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    (F : Finset ℤ) {ε : ℤ → ℝ} (hε : ∀ j, |ε j| ≤ 1)
    {f : Torus n → ℂ} (hf : MemLp f p volume) :
    eLpNorm (fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j f x) p volume ≤
      ENNReal.ofReal (mhStrongConst n p * randSymbolMHConst n) * eLpNorm f p volume := by
  obtain ⟨hm0, hm⟩ := isMihlinHormander_randSymbol (n := n) F hε
  have hst := periodicMultiplier_strongType hm hm0 hp₁ hp_top
  have hL2 : ∀ g : Torus n → ℂ, MemLp g 2 volume → MemLp g p volume →
      eLpNorm (fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j g x) p volume ≤
        ENNReal.ofReal (mhStrongConst n p * randSymbolMHConst n) * eLpNorm g p volume :=
    fun g hg2 hgp => by
      have hae : periodicMultiplier (randSymbol F ε) g =ᵐ[volume]
          fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j g x := by
        have hT2 : MemLp (periodicMultiplier (randSymbol F ε) g) 2 volume := by
          have hst2 := periodicMultiplier_strongType hm hm0 (by norm_num : (1 : ℝ≥0∞) < 2)
            ENNReal.ofNat_ne_top.lt_top
          exact (hst2.2 g hg2).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg2.eLpNorm_lt_top)
        have hsum_cont : Continuous (fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j g x) :=
          continuous_finset_sum_sf _ fun j _ => continuous_const.mul (lpBlockFn_continuous j g)
        have hdiff1 : Integrable (fun x =>
            periodicMultiplier (randSymbol F ε) g x -
              ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j g x) volume :=
          (memLp_one_iff_integrable.mp (hT2.mono_exponent one_le_two)).sub
            (hsum_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have hzero : ∀ k : Freq n, torusFourierCoeff n (fun x =>
            periodicMultiplier (randSymbol F ε) g x -
              ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j g x) k = 0 := fun k => by
          have hi1 := integrable_mFourier_smul_sf
            (memLp_one_iff_integrable.mp (hT2.mono_exponent one_le_two)) k
          have hi2 := integrable_mFourier_smul_sf
            (hsum_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) k
          have hsub : torusFourierCoeff n (fun x =>
              periodicMultiplier (randSymbol F ε) g x -
                ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j g x) k =
              torusFourierCoeff n (periodicMultiplier (randSymbol F ε) g) k -
                torusFourierCoeff n (fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j g x) k := by
            simp only [torusFourierCoeff, torusMeasure, smul_sub]
            exact integral_sub hi1 hi2
          have hsum_fc : torusFourierCoeff n (fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j g x) k =
              ∑ j ∈ F, (ε j : ℂ) * torusFourierCoeff n (lpBlockFn j g) k := by
            have hint_F : ∀ j ∈ F, Integrable (fun t : Torus n =>
                UnitAddTorus.mFourier (-k) t • ((ε j : ℂ) * lpBlockFn j g t)) volume := fun j _ =>
              ((UnitAddTorus.mFourier (-k)).continuous.smul
                (continuous_const.mul (lpBlockFn_continuous j g))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            simp only [torusFourierCoeff, torusMeasure, Finset.smul_sum]
            rw [integral_finsetSum F hint_F]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hpt : (fun t : Torus n =>
                UnitAddTorus.mFourier (-k) t • ((ε j : ℂ) * lpBlockFn j g t)) =
                fun t => (ε j : ℂ) * (UnitAddTorus.mFourier (-k) t • lpBlockFn j g t) := by
              ext t; simp [smul_eq_mul]; ring
            rw [hpt, integral_const_mul]
          rw [hsub, torusFourierCoeff_periodicMultiplier hm hm0 hg2 k, hsum_fc]
          simp_rw [torusFourierCoeff_lpBlockFn, ← mul_assoc, ← Finset.sum_mul, randSymbol]
          exact sub_self _
        filter_upwards [ae_eq_zero_of_torusFourierCoeff_eq_zero hdiff1 hzero] with x hx
        exact sub_eq_zero.mp hx
      rw [← eLpNorm_congr_ae hae]; exact hst.2 g hgp
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent hp₁.le)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  have hfc_tend : ∀ m : Freq n,
      Tendsto (fun N : ℕ => torusFourierCoeff n (czTrunc f N) m) atTop
        (𝓝 (torusFourierCoeff n f m)) := fun m =>
    tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun N => ((UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable).smul
        (czTrunc_memLp_top hf.aestronglyMeasurable N).aestronglyMeasurable)
      hf1.norm (fun N => Eventually.of_forall fun x => by
        rw [norm_smul, show ‖UnitAddTorus.mFourier (-m) x‖ = 1 by
          simp [UnitAddTorus.mFourier, fourier_apply], one_mul]
        exact czTrunc_norm_le_self f N x)
      (Eventually.of_forall fun x => by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖f x‖
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
        have hlt : ‖f x‖ ≤ (N : ℝ) := le_of_lt (hN₀.trans_le (by exact_mod_cast hN))
        simp [czTrunc, hlt])
  have hpt_tend : ∀ x : Torus n,
      Tendsto (fun N : ℕ => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j (czTrunc f N) x)
        atTop (𝓝 (∑ j ∈ F, (ε j : ℂ) * lpBlockFn j f x)) := fun x =>
    tendsto_finset_sum_sf F fun j _ => tendsto_const_nhds.mul
      (tendsto_finset_sum_sf _ fun m _ =>
        (tendsto_const_nhds.mul (hfc_tend m)).mul tendsto_const_nhds)
  have hcont_f : Continuous (fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j f x) :=
    continuous_finset_sum_sf _ fun j _ => continuous_const.mul (lpBlockFn_continuous j f)
  have hcont_N : ∀ N : ℕ, Continuous (fun x =>
      ∑ j ∈ F, (ε j : ℂ) * lpBlockFn j (czTrunc f N) x) := fun N =>
    continuous_finset_sum_sf _ fun j _ => continuous_const.mul (lpBlockFn_continuous j _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
    hcont_f.aestronglyMeasurable]
  have hfatou : ∫⁻ x, ‖∑ j ∈ F, (ε j : ℂ) * lpBlockFn j f x‖ₑ ^ p.toReal ≤
      liminf (fun N : ℕ => ∫⁻ x, ‖∑ j ∈ F, (ε j : ℂ) * lpBlockFn j (czTrunc f N) x‖ₑ ^
        p.toReal) atTop := by
    have hpt_lim : ∀ x : Torus n, ‖∑ j ∈ F, (ε j : ℂ) * lpBlockFn j f x‖ₑ ^ p.toReal =
        liminf (fun N : ℕ => ‖∑ j ∈ F, (ε j : ℂ) * lpBlockFn j (czTrunc f N) x‖ₑ ^
          p.toReal) atTop := fun x =>
      ((((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp (hpt_tend x))).liminf_eq).symm
    simp_rw [hpt_lim]
    exact lintegral_liminf_le fun N => (hcont_N N).measurable.eNorm.pow_const p.toReal
  have hbd_N : ∀ N : ℕ, ∫⁻ x, ‖∑ j ∈ F, (ε j : ℂ) * lpBlockFn j (czTrunc f N) x‖ₑ ^ p.toReal ≤
      (ENNReal.ofReal (mhStrongConst n p * randSymbolMHConst n) *
        eLpNorm f p volume) ^ p.toReal := fun N => by
    have htop := czTrunc_memLp_top hf.aestronglyMeasurable N
    have hle := (hL2 (czTrunc f N) (htop.mono_exponent le_top)
      (htop.mono_exponent le_top)).trans
      (mul_le_mul' le_rfl (eLpNorm_mono htop.aestronglyMeasurable (czTrunc_norm_le_self f N)))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
      (hcont_N N).aestronglyMeasurable] at hle
    have hpow := ENNReal.rpow_le_rpow hle hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
  have hlim_le : ∫⁻ x, ‖∑ j ∈ F, (ε j : ℂ) * lpBlockFn j f x‖ₑ ^ p.toReal ≤
      (ENNReal.ofReal (mhStrongConst n p * randSymbolMHConst n) *
        eLpNorm f p volume) ^ p.toReal :=
    hfatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbd_N))
  calc (∫⁻ x, ‖∑ j ∈ F, (ε j : ℂ) * lpBlockFn j f x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ ((ENNReal.ofReal (mhStrongConst n p * randSymbolMHConst n) *
          eLpNorm f p volume) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hlim_le (one_div_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal (mhStrongConst n p * randSymbolMHConst n) * eLpNorm f p volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-! ### Part 2: Littlewood–Paley square function `S f` and upper bound -/

/-- Truncated Littlewood–Paley square function `S_N f(x) = (∑_{j=-1}^{N-2} |Δ_j f(x)|²)^{1/2}`. -/
def lpSquareTrunc {n : ℕ} (N : ℕ) (f : Torus n → ℂ) (x : Torus n) : ℝ :=
  Real.sqrt (∑ r : Fin N, ‖lpBlockFn ((r : ℤ) - 1) f x‖ ^ 2)

/-- `ℝ≥0∞`-valued square function `S_∞ f(x) = (∑' j : ℕ, |Δ_{j-1} f(x)|²)^{1/2}`. -/
def lpSquareENN {n : ℕ} (f : Torus n → ℂ) (x : Torus n) : ℝ≥0∞ :=
  (∑' j : ℕ, ‖lpBlockFn ((j : ℤ) - 1) f x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)

/-- Real-valued Littlewood–Paley square function `S f(x) = (∑' j : ℕ, |Δ_{j-1} f(x)|²)^{1/2}`. -/
def lpSquare {n : ℕ} (f : Torus n → ℂ) (x : Torus n) : ℝ :=
  Real.sqrt (∑' j : ℕ, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)

/-- Explicit upper constant `C_{n,p} > 0` in the Littlewood–Paley square-function bound. -/
def lpSquareUpperConst (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  mhStrongConst n p * randSymbolMHConst n / khintchineLowerConst p.toReal

theorem lpSquareUpperConst_pos (n : ℕ) {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤) :
    0 < lpSquareUpperConst n p := by
  unfold lpSquareUpperConst
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  have := mhStrongConst_pos n hp₁ hp_top
  have := randSymbolMHConst_pos n
  have := khintchineLowerConst_pos hp_pos
  positivity

theorem lpSquareTrunc_continuous {n : ℕ} (N : ℕ) (f : Torus n → ℂ) :
    Continuous (lpSquareTrunc N f) :=
  Real.continuous_sqrt.comp (continuous_finset_sum_sf _ fun r _ =>
    ((lpBlockFn_continuous ((r : ℤ) - 1) f).norm).pow 2)

private theorem lpSquareENN_eq_iSup {n : ℕ} (f : Torus n → ℂ) (x : Torus n) :
    lpSquareENN f x = ⨆ N : ℕ, ENNReal.ofReal (lpSquareTrunc N f x) := by
  unfold lpSquareENN lpSquareTrunc
  have htsum : ∑' j : ℕ, ‖lpBlockFn ((j : ℤ) - 1) f x‖ₑ ^ (2 : ℝ) =
      ⨆ N : ℕ, ∑ r : Fin N, ‖lpBlockFn ((r : ℤ) - 1) f x‖ₑ ^ (2 : ℝ) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun N => ?_
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 1) f x‖ₑ ^ (2 : ℝ)) N]
  rw [htsum, ENNReal.iSup_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine iSup_congr fun N => ?_
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

private theorem lpSquareTrunc_mono {n : ℕ} (f : Torus n → ℂ) (x : Torus n) :
    Monotone (fun N : ℕ => lpSquareTrunc N f x) := fun N₁ N₂ hN => by
  unfold lpSquareTrunc; refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2) N₁,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2) N₂]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ => sq_nonneg _

/-- Upper bound for the truncated square function `S_N f` via `MihlinHormander` + Khintchine. -/
theorem eLpNorm_lpSquareTrunc_le {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    (N : ℕ) {f : Torus n → ℂ} (hf : MemLp f p volume) :
    eLpNorm (lpSquareTrunc N f) p volume ≤
      ENNReal.ofReal (lpSquareUpperConst n p) * eLpNorm f p volume := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  set q : ℝ := p.toReal
  have hA_pos : 0 < khintchineLowerConst q := khintchineLowerConst_pos hp_pos
  have hpt : ∀ x : Torus n,
      (khintchineLowerConst q) ^ q * (lpSquareTrunc N f x) ^ q ≤
        rademacherAvg (fun ε : Fin N → Bool =>
          ‖rademacherSum (fun r : Fin N => lpBlockFn ((r : ℤ) - 1) f x) ε‖ ^ q) := fun x => by
    have hk := khintchine_lower hp_pos (fun r : Fin N => lpBlockFn ((r : ℤ) - 1) f x)
    have hpow := Real.rpow_le_rpow
      (mul_nonneg hA_pos.le (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))
      hk hp_pos.le
    rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
      ← Real.rpow_mul (rademacherAvg_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    simpa [lpSquareTrunc, Real.sqrt_eq_rpow] using hpow
  have hrad_int : ∀ ε : Fin N → Bool,
      Integrable (fun x : Torus n =>
        ‖rademacherSum (fun r : Fin N => lpBlockFn ((r : ℤ) - 1) f x) ε‖ ^ q) volume := fun ε => by
    have hcont : Continuous (fun x : Torus n =>
        rademacherSum (fun r : Fin N => lpBlockFn ((r : ℤ) - 1) f x) ε) :=
      continuous_finset_sum_sf Finset.univ fun r _ =>
        continuous_const.mul (lpBlockFn_continuous ((r : ℤ) - 1) f)
    exact (hcont.norm.rpow_const fun _ => Or.inr hp_pos.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htr_int : Integrable (fun x : Torus n => (lpSquareTrunc N f x) ^ q) volume :=
    ((lpSquareTrunc_continuous N f).rpow_const fun _ =>
      Or.inr hp_pos.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_rpow : Integrable (fun x : Torus n => ‖f x‖ ^ q) volume :=
    hf.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  have hlint_f : ∫⁻ x : Torus n, ‖f x‖ₑ ^ q = ENNReal.ofReal (∫ x : Torus n, ‖f x‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_rpow
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hrad_bd : ∀ ε : Fin N → Bool,
      ∫ x : Torus n, ‖rademacherSum (fun r : Fin N => lpBlockFn ((r : ℤ) - 1) f x) ε‖ ^ q ≤
        (mhStrongConst n p * randSymbolMHConst n) ^ q * ∫ x : Torus n, ‖f x‖ ^ q := fun ε => by
    let F : Finset ℤ := Finset.Ico (-1 : ℤ) ((N : ℤ) - 1)
    let ε' : ℤ → ℝ := fun j =>
      if h : 0 ≤ j + 1 ∧ (j + 1).toNat < N then rademacherSign (ε ⟨(j + 1).toNat, h.2⟩) else 0
    have hε' : ∀ j, |ε' j| ≤ 1 := fun j => by
      dsimp only [ε']; split_ifs with h
      · cases ε ⟨(j + 1).toNat, h.2⟩ <;> norm_num [rademacherSign]
      · norm_num
    have hsum_eq : ∀ x : Torus n,
        rademacherSum (fun r : Fin N => lpBlockFn ((r : ℤ) - 1) f x) ε =
          ∑ j ∈ F, (ε' j : ℂ) * lpBlockFn j f x := fun x => by
      unfold rademacherSum
      refine (Finset.sum_bij (fun (r : Fin N) _ => (r : ℤ) - 1)
        (fun r _ => Finset.mem_Ico.mpr ⟨by omega, by have := r.isLt; omega⟩)
        (fun r₁ _ r₂ _ h => Fin.ext (by omega))
        (fun j hj => by
          have hj1 : -1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hj2 : j < (N : ℤ) - 1 := (Finset.mem_Ico.mp hj).2
          have hto : ((j + 1).toNat : ℤ) = j + 1 := Int.toNat_of_nonneg (by omega)
          exact ⟨⟨(j + 1).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
        (fun r _ => ?_))
      have hr : (r : ℕ) < N := r.isLt
      have hto : (((r : ℤ) - 1 + 1).toNat : ℕ) = (r : ℕ) := by
        rw [sub_add_cancel]; exact Int.toNat_natCast (r : ℕ)
      have hcond : 0 ≤ (r : ℤ) - 1 + 1 ∧ ((r : ℤ) - 1 + 1).toNat < N := ⟨by omega, by omega⟩
      dsimp only [ε']; simp only [hcond, and_self, ↓reduceDIte]
      have hfin : (⟨((r : ℤ) - 1 + 1).toNat, hcond.2⟩ : Fin N) = r := Fin.ext hto
      rw [hfin]
    have hlp := eLpNorm_randSum_le hp₁ hp_top F hε' hf
    simp_rw [hsum_eq]
    have hC_nn : 0 ≤ mhStrongConst n p * randSymbolMHConst n :=
      mul_nonneg (mhStrongConst_pos n hp₁ hp_top).le (randSymbolMHConst_pos n).le
    have hpow := ENNReal.rpow_le_rpow hlp hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hC_nn hp_pos.le] at hpow
    have hcont_s : Continuous (fun x : Torus n => ∑ j ∈ F, (ε' j : ℂ) * lpBlockFn j f x) :=
      continuous_finset_sum_sf _ fun j _ => continuous_const.mul (lpBlockFn_continuous j f)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        hcont_s.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        hf.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    have hlint_l : ∫⁻ x : Torus n, ‖∑ j ∈ F, (ε' j : ℂ) * lpBlockFn j f x‖ₑ ^ q =
        ENNReal.ofReal (∫ x : Torus n, ‖∑ j ∈ F, (ε' j : ℂ) * lpBlockFn j f x‖ ^ q) := by
      have hi : Integrable (fun x : Torus n => ‖∑ j ∈ F, (ε' j : ℂ) * lpBlockFn j f x‖ ^ q)
          volume := by simpa [hsum_eq] using hrad_int ε
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [hlint_l, hlint_f, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_nn q)] at hpow
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hC_nn q)
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _))).mp hpow
  have hint_le : (khintchineLowerConst q) ^ q * ∫ x : Torus n, (lpSquareTrunc N f x) ^ q ≤
      (mhStrongConst n p * randSymbolMHConst n) ^ q * ∫ x : Torus n, ‖f x‖ ^ q := by
    calc (khintchineLowerConst q) ^ q * ∫ x : Torus n, (lpSquareTrunc N f x) ^ q
        = ∫ x : Torus n, (khintchineLowerConst q) ^ q * (lpSquareTrunc N f x) ^ q :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ x : Torus n, rademacherAvg (fun ε : Fin N → Bool =>
            ‖rademacherSum (fun r : Fin N => lpBlockFn ((r : ℤ) - 1) f x) ε‖ ^ q) :=
          integral_mono (htr_int.const_mul _)
            ((integrable_finsetSum Finset.univ fun ε _ => hrad_int ε).const_mul _) hpt
      _ = rademacherAvg (fun ε : Fin N → Bool => ∫ x : Torus n,
            ‖rademacherSum (fun r : Fin N => lpBlockFn ((r : ℤ) - 1) f x) ε‖ ^ q) := by
          unfold rademacherAvg
          rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ => hrad_int ε]
      _ ≤ rademacherAvg (fun _ : Fin N → Bool =>
            (mhStrongConst n p * randSymbolMHConst n) ^ q * ∫ x : Torus n, ‖f x‖ ^ q) :=
          rademacherAvg_mono hrad_bd
      _ = (mhStrongConst n p * randSymbolMHConst n) ^ q * ∫ x : Torus n, ‖f x‖ ^ q :=
          rademacherAvg_const _
  have hdiv : ∫ x : Torus n, (lpSquareTrunc N f x) ^ q ≤
      (lpSquareUpperConst n p) ^ q * ∫ x : Torus n, ‖f x‖ ^ q := by
    have hAq : 0 < (khintchineLowerConst q) ^ q := Real.rpow_pos_of_pos hA_pos q
    have hdiv_pow : (lpSquareUpperConst n p) ^ q =
        (mhStrongConst n p * randSymbolMHConst n) ^ q / (khintchineLowerConst q) ^ q := by
      unfold lpSquareUpperConst
      exact Real.div_rpow (mul_nonneg (mhStrongConst_pos n hp₁ hp_top).le
        (randSymbolMHConst_pos n).le) hA_pos.le q
    rw [hdiv_pow, div_mul_eq_mul_div, le_div_iff₀ hAq, mul_comm]; exact hint_le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
      (lpSquareTrunc_continuous N f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
      hf.aestronglyMeasurable]
  have hlint_l : ∫⁻ x : Torus n, ‖lpSquareTrunc N f x‖ₑ ^ q =
      ENNReal.ofReal (∫ x : Torus n, (lpSquareTrunc N f x) ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal htr_int
      (Eventually.of_forall fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    unfold lpSquareTrunc
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp_pos.le]
  rw [hlint_l, hlint_f]
  have hof : ENNReal.ofReal (∫ x : Torus n, (lpSquareTrunc N f x) ^ q) ≤
      ENNReal.ofReal ((lpSquareUpperConst n p) ^ q) *
        ENNReal.ofReal (∫ x : Torus n, ‖f x‖ ^ q) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (lpSquareUpperConst_pos n hp₁ hp_top).le q)]
    exact ENNReal.ofReal_le_ofReal hdiv
  calc (ENNReal.ofReal (∫ x : Torus n, (lpSquareTrunc N f x) ^ q)) ^ (1 / q)
      ≤ (ENNReal.ofReal ((lpSquareUpperConst n p) ^ q) *
          ENNReal.ofReal (∫ x : Torus n, ‖f x‖ ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hof (one_div_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal (lpSquareUpperConst n p) *
          (ENNReal.ofReal (∫ x : Torus n, ‖f x‖ ^ q)) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ← ENNReal.ofReal_rpow_of_nonneg (lpSquareUpperConst_pos n hp₁ hp_top).le hp_pos.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **Theorem 1.4, Step 1 (Square-function upper bound):**
For `1 < p < ∞` and `f ∈ L^p(𝕋ⁿ)`, `‖S f‖_{L^p} ≤ C_{n,p} ‖f‖_{L^p}` and `∑_j |Δ_j f(x)|² < ∞`
almost everywhere. -/
theorem eLpNorm_lpSquare_le {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    {f : Torus n → ℂ} (hf : MemLp f p volume) :
    (∀ᵐ x : Torus n, Summable fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2) ∧
    eLpNorm (lpSquare f) p volume ≤
      ENNReal.ofReal (lpSquareUpperConst n p) * eLpNorm f p volume := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  have hmono : Monotone fun N : ℕ => fun x : Torus n =>
      (ENNReal.ofReal (lpSquareTrunc N f x)) ^ p.toReal := fun N₁ N₂ hN x =>
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (lpSquareTrunc_mono f x hN)) hp_pos.le
  have hsup_eq : ∫⁻ x : Torus n, (lpSquareENN f x) ^ p.toReal =
      ⨆ N : ℕ, ∫⁻ x : Torus n, (ENNReal.ofReal (lpSquareTrunc N f x)) ^ p.toReal := by
    have hm_N : ∀ N : ℕ, Measurable (fun x : Torus n =>
        (ENNReal.ofReal (lpSquareTrunc N f x)) ^ p.toReal) := fun N =>
      (ENNReal.continuous_ofReal.comp (lpSquareTrunc_continuous N f)).measurable.pow_const _
    rw [← lintegral_iSup hm_N hmono]
    refine lintegral_congr fun x => by
      rw [lpSquareENN_eq_iSup, ENNReal.iSup_rpow_of_nonneg hp_pos.le]
  have hbd_N : ∀ N : ℕ, ∫⁻ x : Torus n, (ENNReal.ofReal (lpSquareTrunc N f x)) ^ p.toReal ≤
      (ENNReal.ofReal (lpSquareUpperConst n p) * eLpNorm f p volume) ^ p.toReal := fun N => by
    have hle := eLpNorm_lpSquareTrunc_le hp₁ hp_top N hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
      (lpSquareTrunc_continuous N f).aestronglyMeasurable] at hle
    have hpow := ENNReal.rpow_le_rpow hle hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hpow
    unfold lpSquareTrunc
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hlint_le : ∫⁻ x : Torus n, (lpSquareENN f x) ^ p.toReal ≤
      (ENNReal.ofReal (lpSquareUpperConst n p) * eLpNorm f p volume) ^ p.toReal :=
    hsup_eq ▸ iSup_le hbd_N
  have hlint_lt : ∫⁻ x : Torus n, (lpSquareENN f x) ^ p.toReal < ⊤ :=
    hlint_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top).ne)
  have hmeas_sq : Measurable (lpSquareENN f) := by
    have : lpSquareENN f = fun x => ⨆ N : ℕ, ENNReal.ofReal (lpSquareTrunc N f x) :=
      funext (lpSquareENN_eq_iSup f)
    rw [this]
    exact Measurable.iSup fun N => (ENNReal.continuous_ofReal.comp
      (lpSquareTrunc_continuous N f)).measurable
  have hae_fin : ∀ᵐ x : Torus n, lpSquareENN f x < ⊤ := by
    filter_upwards [ae_lt_top (hmeas_sq.pow_const p.toReal) hlint_lt.ne] with x hx
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx; exact lt_irrefl ⊤ hx
  have hae_sum : ∀ᵐ x : Torus n, Summable fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 := by
    filter_upwards [hae_fin] with x hx
    have hsum_lt : (∑' j : ℕ, ENNReal.ofReal (‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) ≠ ⊤ := by
      have heq : ∑' j : ℕ, ENNReal.ofReal (‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2) =
          ∑' j : ℕ, ‖lpBlockFn ((j : ℤ) - 1) f x‖ₑ ^ (2 : ℝ) :=
        tsum_congr fun j => by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [heq]; intro htop
      unfold lpSquareENN at hx; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
      exact lt_irrefl ⊤ hx
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hsum_lt
  have hae_eq : ∀ᵐ x : Torus n, ‖lpSquare f x‖ₑ = lpSquareENN f x := by
    filter_upwards [hae_sum] with x hx
    unfold lpSquare lpSquareENN
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by norm_num),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hx]
    congr 1; refine tsum_congr fun j => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  have hmeas : AEStronglyMeasurable (lpSquare f) volume := by
    have hlim : ∀ᵐ x : Torus n, Tendsto (fun N : ℕ => lpSquareTrunc N f x) atTop
        (𝓝 (lpSquare f x)) := by
      filter_upwards [hae_sum] with x hx
      unfold lpSquareTrunc lpSquare
      refine (Real.continuous_sqrt.tendsto _).comp ?_
      have heq : (fun N : ℕ => ∑ r : Fin N, ‖lpBlockFn ((r : ℤ) - 1) f x‖ ^ 2) =
          fun N : ℕ => ∑ j ∈ Finset.range N, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2 :=
        funext fun N => Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2) N
      rw [heq]; exact hx.hasSum.tendsto_sum_nat
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (lpSquareTrunc_continuous N f).aestronglyMeasurable) hlim
  refine ⟨hae_sum, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne hmeas,
    lintegral_congr_ae (hae_eq.mono fun x hx => by rw [hx])]
  calc (∫⁻ x : Torus n, (lpSquareENN f x) ^ p.toReal) ^ (1 / p.toReal)
      ≤ ((ENNReal.ofReal (lpSquareUpperConst n p) * eLpNorm f p volume) ^ p.toReal) ^
          (1 / p.toReal) := ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal (lpSquareUpperConst n p) * eLpNorm f p volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-! ### Part 3: Duality lower bound and finite-subset square-function bound -/

/-- Explicit lower constant `c_{n,p} > 0` in Theorem 1.4 (`c_{n,p} ≤ C_{n,p}`). -/
def lpSquareLowerConst (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  min (lpSquareUpperConst n p)
    (3 * lpSquareUpperConst n (ENNReal.ofReal p.toReal.conjExponent))⁻¹

theorem lpSquareLowerConst_pos (n : ℕ) {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤) :
    0 < lpSquareLowerConst n p := by
  unfold lpSquareLowerConst
  have hq : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top.ne hp₁
  have hconj := Real.HolderConjugate.conjExponent hq
  have hp'₁ : 1 < ENNReal.ofReal p.toReal.conjExponent := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hconj.symm.pos).mpr hconj.symm.lt
  have h1 := lpSquareUpperConst_pos n hp₁ hp_top
  have h2 := lpSquareUpperConst_pos n hp'₁ ENNReal.ofReal_lt_top
  exact lt_min h1 (by positivity)

theorem lpSquareLowerConst_le_upper (n : ℕ) (p : ℝ≥0∞) :
    lpSquareLowerConst n p ≤ lpSquareUpperConst n p := min_le_left _ _

private theorem dyadicBump_mul_tilde {n : ℕ} (j : ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dyadicBump j ξ * (dyadicBump (j - 1) ξ + dyadicBump j ξ + dyadicBump (j + 1) ξ) =
      dyadicBump j ξ := by
  by_cases hj : j < -1
  · simp [dyadicBump, hj]
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, j + 2 ≤ (N : ℤ) ∧ (4 / 3 : ℝ) * ‖ξ‖ < (2 : ℝ) ^ N := by
      obtain ⟨M, hM⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖ξ‖)
      refine ⟨max M (j + 2).toNat, by omega, ?_⟩
      exact hM.trans ((Nat.cast_le.mpr (le_max_left _ _)).trans_lt
        (by exact_mod_cast Nat.lt_two_pow_self))
    have hN1 := hN.1
    have hlow1 : dyadicLowBump (N : ℤ) ξ = 1 := by
      have hnot : ¬((N : ℤ) ≤ -1) := by omega
      simp only [dyadicLowBump, hnot, ↓reduceIte]
      refine chi_eq_one_of_norm_le ?_
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
        zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
      linarith [hN.2]
    have hsum : ∑ k ∈ Finset.Ico (-1 : ℤ) (N : ℤ), dyadicBump k ξ = 1 := by
      rw [sum_dyadicBump_Ico, hlow1]
    have hmul : dyadicBump j ξ * ∑ k ∈ Finset.Ico (-1 : ℤ) (N : ℤ), dyadicBump k ξ =
        dyadicBump j ξ * (dyadicBump (j - 1) ξ + dyadicBump j ξ + dyadicBump (j + 1) ξ) := by
      rw [Finset.mul_sum]
      by_cases hjm1 : j = -1
      · subst hjm1
        have hsplit : ∑ k ∈ Finset.Ico (-1 : ℤ) (N : ℤ), dyadicBump (-1) ξ * dyadicBump k ξ =
            ∑ k ∈ ({-1, 0} : Finset ℤ), dyadicBump (-1) ξ * dyadicBump k ξ := by
          symm
          refine Finset.sum_subset_zero_on_sdiff (fun k hk => ?_) (fun k hk => ?_) (fun _ _ => rfl)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · exact dyadicBump_mul_eq_zero (by
              simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_insert,
                Finset.mem_singleton, not_or] at hk
              rw [abs_of_nonpos (by omega)]; omega) ξ
        rw [hsplit, Finset.sum_insert (by norm_num : (-1 : ℤ) ∉ ({0} : Finset ℤ)),
          Finset.sum_singleton]
        have hm2 : dyadicBump ((-1 : ℤ) - 1) ξ = 0 := by simp [dyadicBump]
        rw [hm2, zero_add]; ring
      · have hsplit : ∑ k ∈ Finset.Ico (-1 : ℤ) (N : ℤ), dyadicBump j ξ * dyadicBump k ξ =
            ∑ k ∈ ({j - 1, j, j + 1} : Finset ℤ), dyadicBump j ξ * dyadicBump k ξ := by
          symm
          refine Finset.sum_subset_zero_on_sdiff (fun k hk => ?_) (fun k hk => ?_) (fun _ _ => rfl)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · exact dyadicBump_mul_eq_zero (by
              simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_insert,
                Finset.mem_singleton, not_or] at hk
              rcases le_or_gt j k with hle | hgt
              · rw [abs_of_nonpos (by omega)]; omega
              · rw [abs_of_pos (by omega)]; omega) ξ
        rw [hsplit]
        have h1 : (j - 1 : ℤ) ∉ ({j, j + 1} : Finset ℤ) := by simp; omega
        have h2 : (j : ℤ) ∉ ({j + 1} : Finset ℤ) := by simp
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
    rw [← hmul, hsum, mul_one]

/-- Parseval pairing `∫ (Δ_j f) conj(Δ̃_j g) = ∑_m φ_j(m) f̂(m) conj(ĝ(m))`. -/
theorem integral_lpBlockFn_mul_conj_tilde {n : ℕ} (j : ℤ) (f g : Torus n → ℂ) :
    ∫ x : Torus n, lpBlockFn j f x * conj (lpBlockTildeFn j g x) =
      ∑ m ∈ freqBox n (lpFreqBound j),
        (dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m *
          conj (torusFourierCoeff n g m) := by
  have htilde_cont : Continuous (lpBlockTildeFn j g) :=
    ((lpBlockFn_continuous (j - 1) g).add (lpBlockFn_continuous j g)).add
      (lpBlockFn_continuous (j + 1) g)
  have htilde_fc : ∀ m : Freq n,
      torusFourierCoeff n (lpBlockTildeFn j g) m =
        ((dyadicBump (j - 1) (freqToEuc m) + dyadicBump j (freqToEuc m) +
          dyadicBump (j + 1) (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n g m := fun m => by
    have hi : ∀ k : ℤ, Integrable (fun t : Torus n =>
        UnitAddTorus.mFourier (-m) t • lpBlockFn k g t) volume := fun k =>
      integrable_mFourier_smul_sf ((lpBlockFn_continuous k g).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) m
    have hadd : torusFourierCoeff n (lpBlockTildeFn j g) m =
        torusFourierCoeff n (lpBlockFn (j - 1) g) m +
          torusFourierCoeff n (lpBlockFn j g) m +
          torusFourierCoeff n (lpBlockFn (j + 1) g) m := by
      have ha1 : Integrable (fun t : Torus n =>
          UnitAddTorus.mFourier (-m) t • lpBlockFn (j - 1) g t +
            UnitAddTorus.mFourier (-m) t • lpBlockFn j g t) volume :=
        (hi (j - 1)).add (hi j)
      simp only [lpBlockTildeFn, torusFourierCoeff, torusMeasure, smul_add]
      rw [integral_add ha1 (hi (j + 1)), integral_add (hi (j - 1)) (hi j)]
    rw [hadd, torusFourierCoeff_lpBlockFn, torusFourierCoeff_lpBlockFn,
      torusFourierCoeff_lpBlockFn]
    push_cast; ring
  have hint_m : ∀ m ∈ freqBox n (lpFreqBound j),
      Integrable (fun x : Torus n =>
        ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) *
          UnitAddTorus.mFourier m x * conj (lpBlockTildeFn j g x)) volume := fun m _ =>
    (((continuous_const.mul (UnitAddTorus.mFourier m).continuous).mul
      (Complex.continuous_conj.comp htilde_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  unfold lpBlockFn; simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ hint_m]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpt : (fun x : Torus n =>
      ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) * UnitAddTorus.mFourier m x *
        conj (lpBlockTildeFn j g x)) =
      fun x => ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) *
        conj (UnitAddTorus.mFourier (-m) x • lpBlockTildeFn j g x) := by
    ext x; rw [UnitAddTorus.mFourier_neg, smul_eq_mul, map_mul, starRingEnd_self_apply]; ring
  rw [hpt, integral_const_mul, integral_conj]
  change ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) *
      conj (torusFourierCoeff n (lpBlockTildeFn j g) m) = _
  rw [htilde_fc m, map_mul, Complex.conj_ofReal]
  have hbm := dyadicBump_mul_tilde j (freqToEuc m)
  calc (dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m *
        (((dyadicBump (j - 1) (freqToEuc m) + dyadicBump j (freqToEuc m) +
          dyadicBump (j + 1) (freqToEuc m) : ℝ) : ℂ) * conj (torusFourierCoeff n g m))
      = ((dyadicBump j (freqToEuc m) * (dyadicBump (j - 1) (freqToEuc m) +
          dyadicBump j (freqToEuc m) + dyadicBump (j + 1) (freqToEuc m)) : ℝ) : ℂ) *
          torusFourierCoeff n f m * conj (torusFourierCoeff n g m) := by push_cast; ring
    _ = (dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m *
          conj (torusFourierCoeff n g m) := by rw [hbm]

/-- Self-adjointness of `Δ_j` with `Δ̃_j`: `∫ (Δ_j f) conj g = ∫ (Δ_j f) conj(Δ̃_j g)`. -/
theorem integral_lpBlockFn_mul_conj {n : ℕ} (j : ℤ) (f : Torus n → ℂ)
    {g : Torus n → ℂ} (hg1 : Integrable g volume) :
    ∫ x : Torus n, lpBlockFn j f x * conj (g x) =
      ∫ x : Torus n, lpBlockFn j f x * conj (lpBlockTildeFn j g x) := by
  rw [integral_lpBlockFn_mul_conj_tilde]
  have hint_m : ∀ m ∈ freqBox n (lpFreqBound j),
      Integrable (fun x : Torus n =>
        ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) *
          UnitAddTorus.mFourier m x * conj (g x)) volume := fun m _ =>
    integrable_mul_conj_sf (continuous_const.mul (UnitAddTorus.mFourier m).continuous) hg1
  unfold lpBlockFn; simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ hint_m]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpt : (fun x : Torus n =>
      ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) * UnitAddTorus.mFourier m x *
        conj (g x)) =
      fun x => ((dyadicBump j (freqToEuc m) : ℂ) * torusFourierCoeff n f m) *
        conj (UnitAddTorus.mFourier (-m) x • g x) := by
    ext x; rw [UnitAddTorus.mFourier_neg, smul_eq_mul, map_mul, starRingEnd_self_apply]; ring
  rw [hpt, integral_const_mul, integral_conj]; rfl

private theorem sum_norm_sq_lpBlockTilde_le {n : ℕ} (N : ℕ) (g : Torus n → ℂ) (x : Torus n) :
    ∑ r : Fin N, ‖lpBlockTildeFn ((r : ℤ) - 1) g x‖ ^ 2 ≤
      9 * ∑ r : Fin (N + 1), ‖lpBlockFn ((r : ℤ) - 1) g x‖ ^ 2 := by
  have hpt : ∀ r : Fin N, ‖lpBlockTildeFn ((r : ℤ) - 1) g x‖ ^ 2 ≤
      3 * (‖lpBlockFn ((r : ℤ) - 2) g x‖ ^ 2 + ‖lpBlockFn ((r : ℤ) - 1) g x‖ ^ 2 +
        ‖lpBlockFn (r : ℤ) g x‖ ^ 2) := fun r => by
    unfold lpBlockTildeFn
    have h1 : ((r : ℤ) - 1 - 1) = (r : ℤ) - 2 := by ring
    have h2 : ((r : ℤ) - 1 + 1) = (r : ℤ) := by ring
    rw [h1, h2]
    have htri : ‖lpBlockFn ((r : ℤ) - 2) g x + lpBlockFn ((r : ℤ) - 1) g x +
        lpBlockFn (r : ℤ) g x‖ ≤
        ‖lpBlockFn ((r : ℤ) - 2) g x‖ + ‖lpBlockFn ((r : ℤ) - 1) g x‖ +
          ‖lpBlockFn (r : ℤ) g x‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (h3 _ _ _)
  let a : ℕ → ℝ := fun j => ‖lpBlockFn ((j : ℤ) - 1) g x‖ ^ 2
  have ha_nn : ∀ j, 0 ≤ a j := fun _ => sq_nonneg _
  have h1 : ∑ r : Fin N, ‖lpBlockFn ((r : ℤ) - 2) g x‖ ^ 2 ≤ ∑ j ∈ Finset.range (N + 1), a j := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖lpBlockFn ((j : ℤ) - 2) g x‖ ^ 2) N]
    cases N with
    | zero => simp [ha_nn 0]
    | succ M =>
      rw [Finset.sum_range_succ']
      have h0 : lpBlockFn (((0 : ℕ) : ℤ) - 2) g x = 0 := lpBlockFn_eq_zero_of_lt (by omega) g x
      rw [h0, norm_zero, zero_pow two_ne_zero, add_zero]
      have hshift : ∀ k : ℕ, ‖lpBlockFn (((k + 1 : ℕ) : ℤ) - 2) g x‖ ^ 2 = a k := fun k => by
        dsimp only [a]; congr 2; push_cast; ring
      simp_rw [hshift]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ => ha_nn _
  have h2 : ∑ r : Fin N, ‖lpBlockFn ((r : ℤ) - 1) g x‖ ^ 2 ≤ ∑ j ∈ Finset.range (N + 1), a j := by
    rw [Fin.sum_univ_eq_sum_range a N]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => ha_nn _
  have h3 : ∑ r : Fin N, ‖lpBlockFn (r : ℤ) g x‖ ^ 2 ≤ ∑ j ∈ Finset.range (N + 1), a j := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖lpBlockFn (j : ℤ) g x‖ ^ 2) N]
    have hshift : ∑ j ∈ Finset.range N, ‖lpBlockFn (j : ℤ) g x‖ ^ 2 =
        ∑ j ∈ Finset.range N, a (j + 1) :=
      Finset.sum_congr rfl fun j _ => by dsimp only [a]; congr 2; push_cast; ring
    rw [hshift, Finset.sum_range_succ' a N]; linarith [ha_nn 0]
  calc ∑ r : Fin N, ‖lpBlockTildeFn ((r : ℤ) - 1) g x‖ ^ 2
      ≤ ∑ r : Fin N, 3 * (‖lpBlockFn ((r : ℤ) - 2) g x‖ ^ 2 +
          ‖lpBlockFn ((r : ℤ) - 1) g x‖ ^ 2 + ‖lpBlockFn (r : ℤ) g x‖ ^ 2) :=
        Finset.sum_le_sum fun r _ => hpt r
    _ = 3 * (∑ r : Fin N, ‖lpBlockFn ((r : ℤ) - 2) g x‖ ^ 2 +
          ∑ r : Fin N, ‖lpBlockFn ((r : ℤ) - 1) g x‖ ^ 2 +
          ∑ r : Fin N, ‖lpBlockFn (r : ℤ) g x‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 * (∑ j ∈ Finset.range (N + 1), a j + ∑ j ∈ Finset.range (N + 1), a j +
          ∑ j ∈ Finset.range (N + 1), a j) := by linarith
    _ = 9 * ∑ r : Fin (N + 1), ‖lpBlockFn ((r : ℤ) - 1) g x‖ ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range a (N + 1)]; ring

/-- Explicit dualizer recovery of `‖h‖_{L^p}` for `h ∈ L^∞(𝕋ⁿ)`, `1 < p < ∞`. -/
theorem eLpNorm_le_of_dual_pair {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    {h : Torus n → ℂ} (hh : MemLp h ⊤ volume) {B : ℝ≥0∞}
    (hpair : ∀ g : Torus n → ℂ, MemLp g ⊤ volume →
      ENNReal.ofReal ‖∫ x : Torus n, h x * conj (g x)‖ ≤
        B * eLpNorm g (ENNReal.ofReal p.toReal.conjExponent) volume) :
    eLpNorm h p volume ≤ B := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  have hq1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top.ne hp₁
  have hconj := Real.HolderConjugate.conjExponent hq1
  set q : ℝ := p.toReal
  set q' : ℝ := q.conjExponent
  set p' : ℝ≥0∞ := ENNReal.ofReal q'
  have hq'_pos : 0 < q' := hconj.symm.pos
  have hp_mem : MemLp h p volume := hh.mono_exponent le_top
  by_cases h0 : eLpNorm h p volume = 0
  · rw [h0]; exact zero_le
  let g : Torus n → ℂ := fun x =>
    if h x = 0 then 0 else ((‖h x‖ ^ (q - 2) : ℝ) : ℂ) * h x
  have hg_norm : ∀ x : Torus n, ‖g x‖ = ‖h x‖ ^ (q - 1) := fun x => by
    dsimp only [g]; split_ifs with hx
    · rw [hx, norm_zero, Real.zero_rpow (by linarith)]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_add_one (norm_pos_iff.mpr hx).ne']; congr 1; ring
  have hg_pair : ∀ x : Torus n, h x * conj (g x) = ((‖h x‖ ^ q : ℝ) : ℂ) := fun x => by
    dsimp only [g]; split_ifs with hx
    · rw [hx, norm_zero, Real.zero_rpow hp_pos.ne', Complex.ofReal_zero, map_zero, mul_zero]
    · rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast ‖h x‖ 2,
        ← Real.rpow_add (norm_pos_iff.mpr hx)]
      congr 2; push_cast; ring
  have hg_meas : AEStronglyMeasurable g volume := by
    have hcont : Continuous (fun z : ℂ =>
        if z = 0 then (0 : ℂ) else ((‖z‖ ^ (q - 2) : ℝ) : ℂ) * z) := by
      rw [continuous_iff_continuousAt]; intro z
      by_cases hz : z = 0
      · subst hz; rw [ContinuousAt, Metric.tendsto_nhds_nhds]
        intro ε hε
        refine ⟨ε ^ (1 / (q - 1)), Real.rpow_pos_of_pos hε _, fun w hw => ?_⟩
        rw [dist_zero_right] at hw; simp only [↓reduceIte, dist_zero_right]
        by_cases hw0 : w = 0
        · simp [hw0, hε]
        · simp only [hw0, ↓reduceIte]
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_add_one (norm_pos_iff.mpr hw0).ne',
            show q - 2 + 1 = q - 1 by ring]
          calc ‖w‖ ^ (q - 1) < (ε ^ (1 / (q - 1))) ^ (q - 1) :=
                Real.rpow_lt_rpow (norm_nonneg _) hw (by linarith)
            _ = ε := by
                rw [← Real.rpow_mul hε.le, one_div_mul_cancel (by linarith), Real.rpow_one]
      · have hev : (fun w : ℂ => if w = 0 then (0 : ℂ) else ((‖w‖ ^ (q - 2) : ℝ) : ℂ) * w) =ᶠ[𝓝 z]
            fun w => ((‖w‖ ^ (q - 2) : ℝ) : ℂ) * w := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
          have hw' : w ≠ 0 := hw; simp [hw']
        refine ContinuousAt.congr ?_ hev.symm
        have hrp : ContinuousAt (fun w : ℂ => ‖w‖ ^ (q - 2)) z :=
          continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz))
        exact (Complex.continuous_ofReal.continuousAt.comp hrp).mul continuousAt_id
    exact hcont.comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hg_top : MemLp g ⊤ volume := by
    have hbd : ∀ᵐ x : Torus n, ‖g x‖ ≤ (eLpNormEssSup h volume).toReal ^ (q - 1) := by
      filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := (volume : Measure (Torus n)))] with x hx
      rw [hg_norm x]
      have hfin : eLpNormEssSup h volume ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hh.aestronglyMeasurable]; exact hh.eLpNorm_lt_top.ne
      have hx' : ‖h x‖ ≤ (eLpNormEssSup h volume).toReal :=
        (ENNReal.toReal_le_toReal eNorm_ne_top hfin).mpr hx
      exact Real.rpow_le_rpow (norm_nonneg _) hx' (by linarith)
    exact memLp_top_of_bound hg_meas ((eLpNormEssSup h volume).toReal ^ (q - 1)) hbd
  have hg_p' : eLpNorm g p' volume = (eLpNorm h p volume) ^ (q - 1) := by
    have hinv : q⁻¹ + q'⁻¹ = 1 := hconj.inv_add_inv_eq_one
    have hmul_exp : (q - 1) * q' = q := by
      have hne1 : q ≠ 0 := hp_pos.ne'; have hne2 : q' ≠ 0 := hq'_pos.ne'
      field_simp at hinv; linarith
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_pos.mpr hq'_pos).ne' ENNReal.ofReal_lt_top.ne hg_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        hh.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq'_pos.le, ← ENNReal.rpow_mul]
    have hlint : ∫⁻ x : Torus n, ‖g x‖ₑ ^ q' = ∫⁻ x : Torus n, ‖h x‖ₑ ^ q := by
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, hg_norm x, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
        ← ENNReal.rpow_mul, hmul_exp, ofReal_norm]
    rw [hlint]; congr 1
    have hne1 : q ≠ 0 := hp_pos.ne'; have hne2 : q' ≠ 0 := hq'_pos.ne'
    have h1 : 1 / q' = 1 - 1 / q := by rw [one_div, one_div]; linarith
    change 1 / q' = 1 / q * (q - 1); rw [h1]; field_simp
  have hlhs : ENNReal.ofReal ‖∫ x : Torus n, h x * conj (g x)‖ = (eLpNorm h p volume) ^ q := by
    have h_int : Integrable (fun x : Torus n => ‖h x‖ ^ q) volume :=
      hp_mem.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne
    have hpair_int : ∫ x : Torus n, h x * conj (g x) = ((∫ x : Torus n, ‖h x‖ ^ q : ℝ) : ℂ) := by
      simp_rw [hg_pair]; exact integral_ofReal
    rw [hpair_int, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      ofReal_integral_eq_lintegral_ofReal h_int
        (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        hh.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hineq := hpair g hg_top
  rw [hlhs, hg_p'] at hineq
  have hpow_split : (eLpNorm h p volume) ^ q =
      eLpNorm h p volume * (eLpNorm h p volume) ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [ENNReal.rpow_add 1 (q - 1) h0 hp_mem.eLpNorm_lt_top.ne, ENNReal.rpow_one]
  rw [hpow_split] at hineq
  have hfac_ne0 : (eLpNorm h p volume) ^ (q - 1) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hp_mem.eLpNorm_lt_top.ne).ne'
  have hfac_ne_top : (eLpNorm h p volume) ^ (q - 1) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hp_mem.eLpNorm_lt_top.ne).ne
  exact (ENNReal.mul_le_mul_iff_left hfac_ne0 hfac_ne_top).mp hineq

/-- Finite-subset square-function bound: for any finite `F : Finset ℕ`, signs `|ε j| ≤ 1`,
`1 < p < ∞`, and `f : 𝕋ⁿ → ℂ`,
`‖∑_{j ∈ F} ε_j Δ_{j-1} f‖_{L^p} ≤ 3 C_{n,p'} ‖(∑_{j ∈ F} |Δ_{j-1} f|²)^{1/2}‖_{L^p}`. -/
theorem eLpNorm_finset_lpBlock_le_square {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    (F : Finset ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) (f : Torus n → ℂ) :
    eLpNorm (fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn ((j : ℤ) - 1) f x) p volume ≤
      ENNReal.ofReal (3 * lpSquareUpperConst n (ENNReal.ofReal p.toReal.conjExponent)) *
        eLpNorm (fun x => Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)) p volume := by
  have hq1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top.ne hp₁
  have hconj := Real.HolderConjugate.conjExponent hq1
  set q : ℝ := p.toReal
  set q' : ℝ := q.conjExponent
  set p' : ℝ≥0∞ := ENNReal.ofReal q'
  have hp'₁ : 1 < p' := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hconj.symm.pos).mpr hconj.symm.lt
  have hp'_top : p' < ⊤ := ENNReal.ofReal_lt_top
  let h : Torus n → ℂ := fun x => ∑ j ∈ F, (ε j : ℂ) * lpBlockFn ((j : ℤ) - 1) f x
  let SF : Torus n → ℝ := fun x => Real.sqrt (∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ ^ 2)
  have hh_cont : Continuous h :=
    continuous_finset_sum_sf _ fun j _ => continuous_const.mul (lpBlockFn_continuous _ f)
  have hSF_cont : Continuous SF :=
    Real.continuous_sqrt.comp (continuous_finset_sum_sf _ fun j _ =>
      ((lpBlockFn_continuous _ f).norm).pow 2)
  refine eLpNorm_le_of_dual_pair hp₁ hp_top
    (hh_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun g hg => ?_
  have hg1 : Integrable g volume := memLp_one_iff_integrable.mp (hg.mono_exponent le_top)
  have hgp' : MemLp g p' volume := hg.mono_exponent le_top
  let N : ℕ := F.sup id + 1
  have hF_sub : ∀ j ∈ F, j < N := fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  have htilde_cont : ∀ j : ℕ, Continuous (lpBlockTildeFn ((j : ℤ) - 1) g) := fun j =>
    ((lpBlockFn_continuous _ g).add (lpBlockFn_continuous _ g)).add (lpBlockFn_continuous _ g)
  have hpair_eq : ∫ x : Torus n, h x * conj (g x) =
      ∫ x : Torus n, ∑ j ∈ F, (ε j : ℂ) *
        (lpBlockFn ((j : ℤ) - 1) f x * conj (lpBlockTildeFn ((j : ℤ) - 1) g x)) := by
    have h1 : ∫ x : Torus n, h x * conj (g x) =
        ∑ j ∈ F, (ε j : ℂ) * ∫ x : Torus n, lpBlockFn ((j : ℤ) - 1) f x * conj (g x) := by
      have hint1 : ∀ j ∈ F, Integrable (fun x : Torus n =>
          (ε j : ℂ) * lpBlockFn ((j : ℤ) - 1) f x * conj (g x)) volume := fun j _ =>
        integrable_mul_conj_sf (continuous_const.mul (lpBlockFn_continuous _ f)) hg1
      dsimp only [h]; simp_rw [Finset.sum_mul]; rw [integral_finsetSum F hint1]
      exact Finset.sum_congr rfl fun j _ => by simp_rw [mul_assoc]; exact integral_const_mul _ _
    have h2 : ∑ j ∈ F, (ε j : ℂ) * ∫ x : Torus n, lpBlockFn ((j : ℤ) - 1) f x * conj (g x) =
        ∑ j ∈ F, (ε j : ℂ) *
          ∫ x : Torus n, lpBlockFn ((j : ℤ) - 1) f x * conj (lpBlockTildeFn ((j : ℤ) - 1) g x) :=
      Finset.sum_congr rfl fun j _ => by rw [integral_lpBlockFn_mul_conj _ f hg1]
    have hint2 : ∀ j ∈ F, Integrable (fun x : Torus n => (ε j : ℂ) *
        (lpBlockFn ((j : ℤ) - 1) f x * conj (lpBlockTildeFn ((j : ℤ) - 1) g x))) volume :=
      fun j _ => (continuous_const.mul ((lpBlockFn_continuous _ f).mul
        (Complex.continuous_conj.comp (htilde_cont j)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [h1, h2, integral_finsetSum F hint2]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  have hcs : ∀ x : Torus n,
      ‖∑ j ∈ F, (ε j : ℂ) *
          (lpBlockFn ((j : ℤ) - 1) f x * conj (lpBlockTildeFn ((j : ℤ) - 1) g x))‖ ≤
        SF x * (3 * lpSquareTrunc (N + 1) g x) := fun x => by
    have h1 : ‖∑ j ∈ F, (ε j : ℂ) *
          (lpBlockFn ((j : ℤ) - 1) f x * conj (lpBlockTildeFn ((j : ℤ) - 1) g x))‖ ≤
        ∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ * ‖lpBlockTildeFn ((j : ℤ) - 1) g x‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
        exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hε j))
    have h2 : ∑ j ∈ F, ‖lpBlockFn ((j : ℤ) - 1) f x‖ * ‖lpBlockTildeFn ((j : ℤ) - 1) g x‖ ≤
        SF x * Real.sqrt (∑ j ∈ F, ‖lpBlockTildeFn ((j : ℤ) - 1) g x‖ ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq F
        (fun j => ‖lpBlockFn ((j : ℤ) - 1) f x‖)
        (fun j => ‖lpBlockTildeFn ((j : ℤ) - 1) g x‖)
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hsq
    have h3 : Real.sqrt (∑ j ∈ F, ‖lpBlockTildeFn ((j : ℤ) - 1) g x‖ ^ 2) ≤
        3 * lpSquareTrunc (N + 1) g x := by
      have hsub : ∑ j ∈ F, ‖lpBlockTildeFn ((j : ℤ) - 1) g x‖ ^ 2 ≤
          ∑ r : Fin N, ‖lpBlockTildeFn ((r : ℤ) - 1) g x‖ ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖lpBlockTildeFn ((j : ℤ) - 1) g x‖ ^ 2) N]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr (hF_sub j hj)) fun _ _ _ => sq_nonneg _
      calc Real.sqrt (∑ j ∈ F, ‖lpBlockTildeFn ((j : ℤ) - 1) g x‖ ^ 2)
          ≤ Real.sqrt (9 * ∑ r : Fin (N + 1), ‖lpBlockFn ((r : ℤ) - 1) g x‖ ^ 2) :=
            Real.sqrt_le_sqrt (hsub.trans (sum_norm_sq_lpBlockTilde_le N g x))
        _ = 3 * lpSquareTrunc (N + 1) g x := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; rfl
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)))
  have hholder : ENNReal.ofReal ‖∫ x : Torus n, h x * conj (g x)‖ ≤
      ENNReal.ofReal 3 * eLpNorm SF p volume * eLpNorm (lpSquareTrunc (N + 1) g) p' volume := by
    rw [hpair_eq]
    have hdom_int : Integrable (fun x : Torus n => SF x * (3 * lpSquareTrunc (N + 1) g x))
        volume :=
      (hSF_cont.mul (continuous_const.mul
        (lpSquareTrunc_continuous (N + 1) g))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum_int : Integrable (fun x : Torus n => ‖∑ j ∈ F, (ε j : ℂ) *
        (lpBlockFn ((j : ℤ) - 1) f x * conj (lpBlockTildeFn ((j : ℤ) - 1) g x))‖) volume :=
      ((continuous_finset_sum_sf _ fun j _ => continuous_const.mul ((lpBlockFn_continuous _ f).mul
        (Complex.continuous_conj.comp (htilde_cont j)))).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_le : ‖∫ x : Torus n, ∑ j ∈ F, (ε j : ℂ) *
          (lpBlockFn ((j : ℤ) - 1) f x * conj (lpBlockTildeFn ((j : ℤ) - 1) g x))‖ ≤
        ∫ x : Torus n, SF x * (3 * lpSquareTrunc (N + 1) g x) :=
      (norm_integral_le_integral_norm _).trans (integral_mono hsum_int hdom_int hcs)
    have hSF_m : Measurable fun x : Torus n => ENNReal.ofReal (SF x) :=
      (ENNReal.continuous_ofReal.comp hSF_cont).measurable
    have hSg_m : Measurable fun x : Torus n => ENNReal.ofReal (lpSquareTrunc (N + 1) g x) :=
      (ENNReal.continuous_ofReal.comp (lpSquareTrunc_continuous (N + 1) g)).measurable
    calc ENNReal.ofReal ‖∫ x : Torus n, ∑ j ∈ F, (ε j : ℂ) *
            (lpBlockFn ((j : ℤ) - 1) f x * conj (lpBlockTildeFn ((j : ℤ) - 1) g x))‖
        ≤ ENNReal.ofReal (∫ x : Torus n, SF x * (3 * lpSquareTrunc (N + 1) g x)) :=
          ENNReal.ofReal_le_ofReal hint_le
      _ = ENNReal.ofReal 3 * ∫⁻ x : Torus n,
            ENNReal.ofReal (SF x) * ENNReal.ofReal (lpSquareTrunc (N + 1) g x) := by
          have hmul_m : Measurable fun x : Torus n =>
              ENNReal.ofReal (SF x) * ENNReal.ofReal (lpSquareTrunc (N + 1) g x) := hSF_m.mul hSg_m
          rw [ofReal_integral_eq_lintegral_ofReal hdom_int
              (Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _)
                (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))),
            ← lintegral_const_mul _ hmul_m]
          refine lintegral_congr fun x => by
            rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (by norm_num)]; ring
      _ ≤ ENNReal.ofReal 3 *
            ((∫⁻ x : Torus n, (ENNReal.ofReal (SF x)) ^ q) ^ (1 / q) *
              (∫⁻ x : Torus n, (ENNReal.ofReal (lpSquareTrunc (N + 1) g x)) ^ q') ^ (1 / q')) := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
            hSF_m.aemeasurable hSg_m.aemeasurable
      _ = ENNReal.ofReal 3 * eLpNorm SF p volume * eLpNorm (lpSquareTrunc (N + 1) g) p' volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
              hSF_cont.aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp'₁).ne' hp'_top.ne
              (lpSquareTrunc_continuous (N + 1) g).aestronglyMeasurable,
            ENNReal.toReal_ofReal hconj.symm.pos.le, mul_assoc]
          congr 2
          · congr 1; refine lintegral_congr fun x => by
              dsimp only [SF]; rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          · congr 1; refine lintegral_congr fun x => by
              unfold lpSquareTrunc; rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ENNReal.ofReal ‖∫ x : Torus n, h x * conj (g x)‖
      ≤ ENNReal.ofReal 3 * eLpNorm SF p volume * eLpNorm (lpSquareTrunc (N + 1) g) p' volume :=
        hholder
    _ ≤ ENNReal.ofReal 3 * eLpNorm SF p volume *
          (ENNReal.ofReal (lpSquareUpperConst n p') * eLpNorm g p' volume) := by
        have hS := eLpNorm_lpSquareTrunc_le hp'₁ hp'_top (N + 1) hgp'
        gcongr
    _ = ENNReal.ofReal (3 * lpSquareUpperConst n p') * eLpNorm SF p volume *
          eLpNorm g p' volume := by
        rw [ENNReal.ofReal_mul (by norm_num)]; ring

end BotgeAnalysis3Lean.LittlewoodPaley
