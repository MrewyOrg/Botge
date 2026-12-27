/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.LittlewoodPaley.PeriodicDistributions
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Multidimensional Poisson Summation and Periodization on `𝕋ⁿ`

Formalizes Part (2) of Theorem 1.1 (`thm:book-periodic-distributions` in the monograph):

* Lattice tiling of `ℝⁿ` by unit cubes `shiftedCube (freqToReal k)` (`k ∈ ℤⁿ`).
* Periodization `periodize n : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] SmoothPeriodic n`, defined
  by `(periodize n ψ) x = ∑' k : ℤⁿ, ψ (x + k)`.
* Smoothness on `𝕋ⁿ` via local `ContDiffBump` cutoffs and `contDiff_tsum`.
* Poisson Fourier coefficient identity: `(periodize n ψ).fourierCoeff m = 𝓕 ψ (freqToEuc m)`.
* Uniform `L¹` contraction bound `∫ t, ‖(periodize n ψ).onTorus t‖ ∂(torusMeasure n) ≤ ∫ y, ‖ψ y‖`
  and `L^∞` scaling bound for dilated Schwartz kernels (`λ ≥ 1`).
* Combined Theorem 1.1 `BotgeAnalysis3Lean.LittlewoodPaley.thm_periodic_distributions_poisson`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open Filter Topology MeasureTheory
open BotgeAnalysis3Lean.Core (torusMeasure)

namespace BotgeAnalysis3Lean.LittlewoodPaley

/-! ### Euclidean / coordinate bridges and Schwartz decay bounds -/

/-- Continuous linear equivalence between `Fin n → ℝ` and `EuclideanSpace ℝ (Fin n)`. -/
def piToEucCLE (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv

theorem piToEucCLE_apply {n : ℕ} (x : Fin n → ℝ) :
    piToEucCLE n x = WithLp.toLp 2 x := rfl

theorem inner_toLp_freqToEuc {n : ℕ} (x : Fin n → ℝ) (m : Freq n) :
    ⟪WithLp.toLp 2 x, freqToEuc m⟫ = ∑ j : Fin n, (m j : ℝ) * x j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [freqToEuc, freqToReal, mul_comm]

theorem freqBracket_le_one_add_norm_freqToEuc {n : ℕ} (k : Freq n) :
    freqBracket k ≤ 1 + ‖freqToEuc k‖ := by
  have h1 : (freqBracket k) ^ 2 ≤ (1 + ‖freqToEuc k‖) ^ 2 := by
    rw [freqBracket_sq, ← Real.sq_sqrt (freqNormSq_nonneg k), ← freqNorm,
      freqNorm_eq_norm_freqToEuc]
    nlinarith [norm_nonneg (freqToEuc k)]
  nlinarith [freqBracket_pos k, norm_nonneg (freqToEuc k)]

theorem freqBracket_le_const_mul_one_add_shift {n : ℕ} {y₀ y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.closedBall y₀ 2) (k : Freq n) :
    freqBracket k ≤ (3 + ‖y₀‖) * (1 + ‖y + freqToEuc k‖) := by
  have hy_norm : ‖y‖ ≤ ‖y₀‖ + 2 := by
    have hd : ‖y - y₀‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - y₀) + y₀‖ := by abel_nf
      _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ ≤ ‖y₀‖ + 2 := by linarith
  have hk_norm : ‖freqToEuc k‖ ≤ ‖y + freqToEuc k‖ + ‖y‖ := by
    calc ‖freqToEuc k‖ = ‖(y + freqToEuc k) - y‖ := by abel_nf
      _ ≤ ‖y + freqToEuc k‖ + ‖y‖ := norm_sub_le _ _
  have hbr := freqBracket_le_one_add_norm_freqToEuc k
  nlinarith [norm_nonneg y₀, norm_nonneg (y + freqToEuc k)]

/-- `(1 + ‖z‖)^k ‖D^m ψ(z)‖` is uniformly bounded for any Schwartz function `ψ`. -/
theorem schwartz_one_add_norm_pow_mul_iteratedFDeriv_le {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin n),
      (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) z‖ ≤ C := by
  obtain ⟨C0, h0⟩ := ψ.decay' 0 m
  obtain ⟨Ck, hk⟩ := ψ.decay' k m
  refine ⟨(2 : ℝ) ^ k * (max C0 0 + max Ck 0), by positivity, fun z => ?_⟩
  have hpow : (1 + ‖z‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) := by
    have hmax : 1 + ‖z‖ ≤ 2 * max (1 : ℝ) ‖z‖ := by
      linarith [le_max_left (1 : ℝ) ‖z‖, le_max_right (1 : ℝ) ‖z‖]
    have h1 := (pow_le_pow_left₀ (by positivity) hmax k).trans_eq (mul_pow _ _ _)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases max_choice (1 : ℝ) ‖z‖ with h | h
    · rw [h, one_pow]; linarith [pow_nonneg (norm_nonneg z) k]
    · rw [h]; linarith
  have h0' : ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) z‖ ≤ max C0 0 := by
    have hz := h0 z; simp only [pow_zero, one_mul] at hz; exact hz.trans (le_max_left C0 0)
  have hk' : ‖z‖ ^ k * ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) z‖ ≤ max Ck 0 :=
    (hk z).trans (le_max_left Ck 0)
  calc (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) z‖
      ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) *
          ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) z‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ k * (‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) z‖ +
          ‖z‖ ^ k * ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) z‖) := by ring
    _ ≤ (2 : ℝ) ^ k * (max C0 0 + max Ck 0) :=
        mul_le_mul_of_nonneg_left (add_le_add h0' hk') (by positivity)

/-- Uniform lattice decay of `D^m ψ(y + k)` for `y ∈ closedBall y₀ 2`. -/
theorem schwartz_shift_iteratedFDeriv_le {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall y₀ 2, ∀ k : Freq n,
      ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (y + freqToEuc k)‖ ≤
        C * ((freqBracket k) ^ (n + 1))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := schwartz_one_add_norm_pow_mul_iteratedFDeriv_le ψ (n + 1) m
  refine ⟨C * (3 + ‖y₀‖) ^ (n + 1), by positivity, fun y hy k => ?_⟩
  have hbr := freqBracket_le_const_mul_one_add_shift hy k
  have hpos : 0 < (freqBracket k) ^ (n + 1) := pow_pos (freqBracket_pos k) _
  have hpow : (freqBracket k) ^ (n + 1) ≤
      (3 + ‖y₀‖) ^ (n + 1) * (1 + ‖y + freqToEuc k‖) ^ (n + 1) :=
    (pow_le_pow_left₀ (freqBracket_pos k).le hbr (n + 1)).trans_eq (mul_pow _ _ _)
  rw [le_mul_inv_iff₀ hpos]
  calc ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (y + freqToEuc k)‖ *
        (freqBracket k) ^ (n + 1)
      ≤ ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (y + freqToEuc k)‖ *
          ((3 + ‖y₀‖) ^ (n + 1) * (1 + ‖y + freqToEuc k‖) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ((1 + ‖y + freqToEuc k‖) ^ (n + 1) *
          ‖iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (y + freqToEuc k)‖) *
          (3 + ‖y₀‖) ^ (n + 1) := by ring
    _ ≤ C * (3 + ‖y₀‖) ^ (n + 1) := mul_le_mul_of_nonneg_right (hC _) (by positivity)

private theorem iteratedFDeriv_comp_add_right_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : E) (m : ℕ) :
    iteratedFDeriv ℝ m (fun z => f (z + a)) = fun y => iteratedFDeriv ℝ m f (y + a) := by
  induction m with
  | zero =>
    ext y v; simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    ext y v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, ih]
    have hcomp := congrArg
      (fun L : E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F => L (v 0) (Fin.tail v))
      (fderiv_comp_add_right (f := iteratedFDeriv ℝ m f) (x := y) a)
    exact hcomp

/-! ### Periodization of Schwartz functions and smoothness -/

/-- Periodization of `ψ ∈ 𝓢(ℝⁿ)` evaluated on `EuclideanSpace ℝ (Fin n)`. -/
def periodizeEucFun {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑' k : Freq n, ψ (y + freqToEuc k)

/-- Periodization of `ψ ∈ 𝓢(ℝⁿ)` evaluated on `Fin n → ℝ`. -/
def periodizeFun {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : Fin n → ℝ) : ℂ :=
  periodizeEucFun ψ (WithLp.toLp 2 x)

theorem summable_norm_schwartz_shift {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k : Freq n => ‖ψ (y + freqToEuc k)‖) := by
  obtain ⟨C, _, hC⟩ := schwartz_shift_iteratedFDeriv_le ψ y 0
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_freqBracket_inv_pow_succ n).mul_left C)
  simpa only [norm_iteratedFDeriv_zero] using hC y (Metric.mem_closedBall_self (by norm_num)) k

theorem summable_schwartz_shift {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k : Freq n => ψ (y + freqToEuc k)) :=
  Summable.of_norm (summable_norm_schwartz_shift ψ y)

theorem contDiff_periodizeEucFun {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ContDiff ℝ ∞ (periodizeEucFun ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  let b : ContDiffBump y₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : Freq n → EuclideanSpace ℝ (Fin n) → ℂ := fun k y => b y • ψ (y + freqToEuc k)
  have htsum_smooth : ContDiff ℝ ∞ (fun y => ∑' k : Freq n, g k y) := by
    have hbound : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Freq n, ∀ y : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ m (g k) y‖ ≤ C * ((freqBracket k) ^ (n + 1))⁻¹ := by
      intro m
      have hb_bdd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall y₀ 2,
          ‖iteratedFDeriv ℝ i (b : EuclideanSpace ℝ (Fin n) → ℝ) y‖ ≤ M := fun i => by
        have hcont : Continuous (fun y =>
            ‖iteratedFDeriv ℝ i (b : EuclideanSpace ℝ (Fin n) → ℝ) y‖) :=
          (b.contDiff.continuous_iteratedFDeriv (n := i) (by simp)).norm
        obtain ⟨M, hM⟩ :=
          (isCompact_closedBall y₀ 2).exists_bound_of_continuousOn hcont.continuousOn
        exact ⟨max M 0, le_max_right _ _, fun y hy => by
          have hmy := hM y hy
          rw [Real.norm_of_nonneg (norm_nonneg _)] at hmy
          exact hmy.trans (le_max_left _ _)⟩
      choose Mb hMb0 hMb using hb_bdd
      choose Cψ hCψ0 hCψ using fun r => schwartz_shift_iteratedFDeriv_le ψ y₀ r
      refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Mb i * Cψ (m - i),
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMb0 i)) (hCψ0 (m - i)), fun k y => ?_⟩
      by_cases hy : y ∈ Metric.closedBall y₀ 2
      · have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞))
          (f := (b : EuclideanSpace ℝ (Fin n) → ℝ)) (g := fun z => ψ (z + freqToEuc k))
          b.contDiff ((ψ.smooth ⊤).comp (contDiff_id.add contDiff_const)) y (n := m)
          (by simp)
        refine hle.trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [iteratedFDeriv_comp_add_right_eq]
        have h1 : ‖iteratedFDeriv ℝ i (b : EuclideanSpace ℝ (Fin n) → ℝ) y‖ ≤ Mb i := hMb i y hy
        have h2 : ‖iteratedFDeriv ℝ (m - i) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
            (y + freqToEuc k)‖ ≤ Cψ (m - i) * ((freqBracket k) ^ (n + 1))⁻¹ := hCψ (m - i) y hy k
        calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (b : EuclideanSpace ℝ (Fin n) → ℝ) y‖ *
              ‖iteratedFDeriv ℝ (m - i) (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (y + freqToEuc k)‖
            ≤ (m.choose i : ℝ) * Mb i * (Cψ (m - i) * ((freqBracket k) ^ (n + 1))⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (hMb0 i))
          _ = (m.choose i : ℝ) * Mb i * Cψ (m - i) * ((freqBracket k) ^ (n + 1))⁻¹ := by ring
      · have hopen : (Metric.closedBall y₀ 2)ᶜ ∈ 𝓝 y :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy
        have hzero : g k =ᶠ[𝓝 y] (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℂ)) := by
          filter_upwards [hopen] with z hz
          have hdist : (2 : ℝ) ≤ dist z y₀ := by
            simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hz; exact hz.le
          simp [g, b.zero_of_le_dist hdist]
        have hder0 : ‖iteratedFDeriv ℝ m (g k) y‖ = 0 := by
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hzero m).eq_of_nhds]
          rcases m with _ | m
          · simp
          · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; simp
        rw [hder0]
        exact mul_nonneg (Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMb0 i)) (hCψ0 (m - i)))
          (inv_nonneg.mpr (pow_nonneg (freqBracket_pos k).le _))
    choose Cm _ hCm using hbound
    exact contDiff_tsum (v := fun m k => Cm m * ((freqBracket k) ^ (n + 1))⁻¹)
      (fun k => b.contDiff.smul ((ψ.smooth ⊤).comp (contDiff_id.add contDiff_const)))
      (fun m _ => (summable_freqBracket_inv_pow_succ n).mul_left (Cm m))
      (fun m k y _ => hCm m k y)
  refine htsum_smooth.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
  have hb1 : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  simp only [periodizeEucFun, g, hb1, one_smul]

/-- Periodization map `𝓢(ℝⁿ) →ₗ[ℂ] C^∞(𝕋ⁿ)`: `ψ ↦ (x ↦ ∑_{k ∈ ℤⁿ} ψ(x + k))`. -/
def periodize (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] SmoothPeriodic n where
  toFun ψ :=
    { toFun := periodizeFun ψ
      smooth' := (contDiff_periodizeEucFun ψ).comp (piToEucCLE n).contDiff
      periodic' := fun x m => by
        change ∑' k : Freq n, ψ (WithLp.toLp 2 (x + freqToReal m + freqToReal k)) =
          ∑' k : Freq n, ψ (WithLp.toLp 2 (x + freqToReal k))
        have hsum : ∀ k : Freq n,
            WithLp.toLp 2 (x + freqToReal m + freqToReal k) =
              WithLp.toLp 2 (x + freqToReal (m + k)) := fun k => by
          rw [add_assoc, ← freqToReal_add]
        simp_rw [hsum]
        exact (Equiv.addLeft m).tsum_eq fun k => ψ (WithLp.toLp 2 (x + freqToReal k)) }
  map_add' ψ₁ ψ₂ := by
    ext x
    change ∑' k : Freq n, (ψ₁ (WithLp.toLp 2 x + freqToEuc k) +
        ψ₂ (WithLp.toLp 2 x + freqToEuc k)) =
      (∑' k : Freq n, ψ₁ (WithLp.toLp 2 x + freqToEuc k)) +
        (∑' k : Freq n, ψ₂ (WithLp.toLp 2 x + freqToEuc k))
    exact (summable_schwartz_shift ψ₁ _).tsum_add (summable_schwartz_shift ψ₂ _)
  map_smul' c ψ := by
    ext x
    change ∑' k : Freq n, c * ψ (WithLp.toLp 2 x + freqToEuc k) =
      c * ∑' k : Freq n, ψ (WithLp.toLp 2 x + freqToEuc k)
    exact tsum_mul_left

theorem periodize_apply {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : Fin n → ℝ) :
    periodize n ψ x = ∑' k : Freq n, ψ (WithLp.toLp 2 (x + freqToReal k)) := rfl

/-! ### Cube tiling of `ℝⁿ`, Poisson Fourier identity, and `L¹`/`L^∞` bounds -/

/-- Lattice cube index `k ∈ ℤⁿ` such that `x ∈ shiftedCube (freqToReal k)`. -/
def cubeIndex {n : ℕ} (x : Fin n → ℝ) : Freq n := fun j => ⌈x j⌉ - 1

theorem mem_shiftedCube_iff_cubeIndex {n : ℕ} (x : Fin n → ℝ) (k : Freq n) :
    x ∈ shiftedCube (freqToReal k) ↔ cubeIndex x = k := by
  simp only [shiftedCube, Set.mem_ofPred_eq, Set.mem_Ioc, freqToReal, cubeIndex, funext_iff]
  refine forall_congr' fun j => ?_
  have hceil : ⌈x j⌉ = k j + 1 ↔ ((k j + 1 : ℤ) : ℝ) - 1 < x j ∧ x j ≤ ((k j + 1 : ℤ) : ℝ) :=
    Int.ceil_eq_iff
  push_cast at hceil
  constructor
  · intro ⟨h1, h2⟩
    have h3 : ⌈x j⌉ = k j + 1 := hceil.mpr ⟨by linarith, h2⟩
    omega
  · intro h
    have h3 : ⌈x j⌉ = k j + 1 := by omega
    obtain ⟨h1, h2⟩ := hceil.mp h3
    exact ⟨by linarith, h2⟩

theorem pairwise_disjoint_shiftedCube (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun k : Freq n => shiftedCube (freqToReal k)) :=
  fun k₁ k₂ hne =>
    Set.disjoint_left.mpr fun x hx₁ hx₂ => hne <|
      ((mem_shiftedCube_iff_cubeIndex x k₁).mp hx₁).symm.trans
        ((mem_shiftedCube_iff_cubeIndex x k₂).mp hx₂)

theorem iUnion_shiftedCube_eq_univ (n : ℕ) :
    (⋃ k : Freq n, shiftedCube (freqToReal k)) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x =>
    Set.mem_iUnion.mpr ⟨cubeIndex x, (mem_shiftedCube_iff_cubeIndex x (cubeIndex x)).mpr rfl⟩

theorem setLIntegral_shiftedCube_translate {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) (k : Freq n) :
    ∫⁻ x in shiftedCube (0 : Fin n → ℝ), f (x + freqToReal k) =
      ∫⁻ x in shiftedCube (freqToReal k), f x := by
  have hpre : (fun x : Fin n → ℝ => x + freqToReal k) ⁻¹' shiftedCube (freqToReal k) =
      shiftedCube (0 : Fin n → ℝ) := by
    ext x; simp only [Set.mem_preimage, shiftedCube, Set.mem_ofPred_eq, Set.mem_Ioc,
      Pi.add_apply, Pi.zero_apply, zero_add]
    exact forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  exact (measurePreserving_add_right volume (freqToReal k)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight (freqToReal k)) f (shiftedCube (freqToReal k))

theorem setIntegral_shiftedCube_translate {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin n → ℝ) → E) (k : Freq n) :
    ∫ x in shiftedCube (0 : Fin n → ℝ), f (x + freqToReal k) =
      ∫ x in shiftedCube (freqToReal k), f x := by
  have hpre : (fun x : Fin n → ℝ => x + freqToReal k) ⁻¹' shiftedCube (freqToReal k) =
      shiftedCube (0 : Fin n → ℝ) := by
    ext x; simp only [Set.mem_preimage, shiftedCube, Set.mem_ofPred_eq, Set.mem_Ioc,
      Pi.add_apply, Pi.zero_apply, zero_add]
    exact forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  exact (measurePreserving_add_right volume (freqToReal k)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (freqToReal k)) f (shiftedCube (freqToReal k))

theorem tsum_setLIntegral_shiftedCube {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) :
    (∑' k : Freq n, ∫⁻ x in shiftedCube (0 : Fin n → ℝ), f (x + freqToReal k)) =
      ∫⁻ x : Fin n → ℝ, f x := by
  simp_rw [setLIntegral_shiftedCube_translate]
  rw [← lintegral_iUnion (fun k => shiftedCube_measurableSet (freqToReal k))
    (pairwise_disjoint_shiftedCube n), iUnion_shiftedCube_eq_univ, Measure.restrict_univ]

/-- Multidimensional Poisson Fourier coefficient identity: `(K_ψ)^(m) = ψ̂(m)`. -/
theorem fourierCoeff_periodize {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (m : Freq n) :
    (periodize n ψ).fourierCoeff m =
      𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (freqToEuc m) := by
  rw [SmoothPeriodic.fourierCoeff, torusFourierCoeff_eq_integral_cube _ _ _ 0]
  have hon : ∀ x : Fin n → ℝ, (periodize n ψ).onTorus (torusMk x) =
      ∑' k : Freq n, ψ (WithLp.toLp 2 (x + freqToReal k)) := fun x => by
    rw [SmoothPeriodic.onTorus_torusMk]; rfl
  simp_rw [hon, ← tsum_mul_left]
  have hmp_to : MeasurePreserving (WithLp.toLp (p := 2) (V := Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have hlint_fin : (∑' k : Freq n, ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
      ‖Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ))) *
        ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ) ≠ (∞ : ℝ≥0∞) := by
    have heq : ∀ k : Freq n, (∫⁻ x in shiftedCube (0 : Fin n → ℝ),
        ‖Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ))) *
          ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ) =
        ∫⁻ x in shiftedCube (0 : Fin n → ℝ), ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ := fun k =>
      lintegral_congr fun x => by
        rw [eNorm_mul, ← ofReal_norm,
          show ‖Complex.exp (-(2 * Real.pi * Complex.I *
            ∑ j : Fin n, (m j : ℂ) * (x j : ℂ)))‖ = 1 by
            rw [show -(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ)) =
              ((-(2 * Real.pi * ∑ j : Fin n, (m j : ℝ) * x j) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I],
          ENNReal.ofReal_one, one_mul]
    simp_rw [heq]
    rw [tsum_setLIntegral_shiftedCube (fun x => ‖ψ (WithLp.toLp 2 x)‖ₑ),
      hmp_to.lintegral_comp_emb (piToEucCLE n).toHomeomorph.measurableEmbedding (fun y => ‖ψ y‖ₑ)]
    exact ψ.integrable.2.ne
  have hmeas : ∀ k : Freq n, AEStronglyMeasurable (fun x : Fin n → ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ))) *
        ψ (WithLp.toLp 2 (x + freqToReal k)))
      (volume.restrict (shiftedCube (0 : Fin n → ℝ))) := fun k =>
    ((by fun_prop : Continuous fun x : Fin n → ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ)))).mul
      (ψ.continuous.comp ((piToEucCLE n).continuous.comp
        (continuous_id.add continuous_const)))).aestronglyMeasurable
  rw [integral_tsum hmeas hlint_fin]
  have hshift : ∀ k : Freq n,
      (∫ x in shiftedCube (0 : Fin n → ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ))) *
          ψ (WithLp.toLp 2 (x + freqToReal k))) =
      ∫ x in shiftedCube (freqToReal k),
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ))) *
          ψ (WithLp.toLp 2 x) := fun k => by
    rw [← setIntegral_shiftedCube_translate]
    refine setIntegral_congr_fun (shiftedCube_measurableSet 0) fun x _ => ?_
    congr 1
    have hsum : ∑ j : Fin n, (m j : ℂ) * ((x j + (k j : ℝ) : ℝ) : ℂ) =
        (∑ j : Fin n, (m j : ℂ) * (x j : ℂ)) + ((∑ j : Fin n, m j * k j : ℤ) : ℂ) := by
      push_cast; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change Complex.exp _ = Complex.exp (-(2 * Real.pi * Complex.I *
      ∑ j : Fin n, (m j : ℂ) * ((x j + (k j : ℝ) : ℝ) : ℂ)))
    rw [hsum, mul_add, neg_add, Complex.exp_add,
      show -(2 * Real.pi * Complex.I * ((∑ j : Fin n, m j * k j : ℤ) : ℂ)) =
        ((-(∑ j : Fin n, m j * k j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hshift]
  have hint_full : Integrable (fun x : Fin n → ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ))) *
        ψ (WithLp.toLp 2 x)) volume := by
    have hψ_pi : Integrable (fun x : Fin n → ℝ => ψ (WithLp.toLp 2 x)) volume :=
      (hmp_to.integrable_comp_emb (piToEucCLE n).toHomeomorph.measurableEmbedding).mpr ψ.integrable
    refine hψ_pi.bdd_mul (c := 1) (by fun_prop : Continuous fun x : Fin n → ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I *
        ∑ j : Fin n, (m j : ℂ) * (x j : ℂ)))).aestronglyMeasurable
      (Eventually.of_forall fun x => le_of_eq ?_)
    rw [show -(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ)) =
        ((-(2 * Real.pi * ∑ j : Fin n, (m j : ℝ) * x j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [← integral_iUnion (fun k => shiftedCube_measurableSet (freqToReal k))
      (pairwise_disjoint_shiftedCube n) hint_full.integrableOn,
    iUnion_shiftedCube_eq_univ, Measure.restrict_univ, Real.fourier_eq']
  have hchg := hmp_to.integral_comp (piToEucCLE n).toHomeomorph.measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (↑(-2 * Real.pi * ⟪y, freqToEuc m⟫) * Complex.I) • ψ y)
  rw [← hchg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [inner_toLp_freqToEuc, smul_eq_mul]; congr 2; push_cast; ring

/-- `L¹` contraction bound for periodization: `‖K_ψ‖_{L¹(𝕋ⁿ)} ≤ ‖ψ‖_{L¹(ℝⁿ)}`. -/
theorem lintegral_enorm_periodize_le {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫⁻ t : Torus n, ‖(periodize n ψ).onTorus t‖ₑ ∂(torusMeasure n)) ≤
      ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖ₑ := by
  rw [torus_lintegral_eq_shiftedCube _ 0]
  have hpt : ∀ x : Fin n → ℝ, ‖(periodize n ψ).onTorus (torusMk x)‖ₑ ≤
      ∑' k : Freq n, ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ := fun x => by
    rw [SmoothPeriodic.onTorus_torusMk, periodize_apply, ← ofReal_norm]
    have hs := summable_norm_schwartz_shift ψ (WithLp.toLp 2 x)
    calc ENNReal.ofReal ‖∑' k : Freq n, ψ (WithLp.toLp 2 (x + freqToReal k))‖
        ≤ ENNReal.ofReal (∑' k : Freq n, ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
      _ = ∑' k : Freq n, ENNReal.ofReal ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs
      _ = ∑' k : Freq n, ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ :=
          tsum_congr fun _ => ofReal_norm _
  calc (∫⁻ x in shiftedCube (0 : Fin n → ℝ), ‖(periodize n ψ).onTorus (torusMk x)‖ₑ)
      ≤ ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
          ∑' k : Freq n, ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ := lintegral_mono hpt
    _ = ∑' k : Freq n, ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
          ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ :=
        lintegral_tsum fun k => (ψ.continuous.comp ((piToEucCLE n).continuous.comp
          (continuous_id.add continuous_const))).eNorm.aemeasurable
    _ = ∫⁻ x : Fin n → ℝ, ‖ψ (WithLp.toLp 2 x)‖ₑ :=
        tsum_setLIntegral_shiftedCube (fun x => ‖ψ (WithLp.toLp 2 x)‖ₑ)
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖ₑ :=
        (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp_emb
          (piToEucCLE n).toHomeomorph.measurableEmbedding (fun y => ‖ψ y‖ₑ)

/-- Bochner `L¹` contraction bound for periodization: `∫_{𝕋ⁿ} ‖K_ψ‖ ≤ ∫_{ℝⁿ} ‖ψ‖`. -/
theorem integral_norm_periodize_le {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ t : Torus n, ‖(periodize n ψ).onTorus t‖ ∂(torusMeasure n)) ≤
      ∫ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖ := by
  have h1 : (∫ t : Torus n, ‖(periodize n ψ).onTorus t‖ ∂(torusMeasure n)) =
      (∫⁻ t : Torus n, ‖(periodize n ψ).onTorus t‖ₑ ∂(torusMeasure n)).toReal :=
    integral_norm_eq_lintegral_eNorm (periodize n ψ).onTorus.continuous.aestronglyMeasurable
  have h2 : (∫ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖) =
      (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖ₑ).toReal :=
    integral_norm_eq_lintegral_eNorm ψ.continuous.aestronglyMeasurable
  rw [h1, h2]
  exact ENNReal.toReal_mono ψ.integrable.2.ne (lintegral_enorm_periodize_le ψ)

/-- `eLpNorm` `L¹` contraction bound for periodization: `‖K_ψ‖_{L¹(𝕋ⁿ)} ≤ ‖ψ‖_{L¹(ℝⁿ)}`. -/
theorem eLpNorm_one_periodize_le {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (periodize n ψ).onTorus 1 (torusMeasure n) ≤ eLpNorm (ψ : _ → ℂ) 1 volume := by
  rw [eLpNorm_one_eq_lintegral_eNorm (periodize n ψ).onTorus.continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm ψ.continuous.aestronglyMeasurable]
  exact lintegral_enorm_periodize_le ψ

/-- Uniform `L^∞` scaling bound for periodized dilated Schwartz kernels (`λ ≥ 1`). -/
theorem norm_periodize_dilated_le {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ), 1 ≤ lam → ∀ x : Fin n → ℝ,
      ‖∑' k : Freq n, (lam ^ n : ℝ) • ψ (lam • WithLp.toLp 2 (x + freqToReal k))‖ ≤
        C * lam ^ n := by
  obtain ⟨C0, hC0, hC⟩ := schwartz_one_add_norm_pow_mul_iteratedFDeriv_le ψ (n + 1) 0
  set R : ℝ := Real.sqrt (n : ℝ) + 1
  set S : ℝ := ∑' k : Freq n, ((freqBracket k) ^ (n + 1))⁻¹
  have hS0 : 0 ≤ S := tsum_nonneg fun k => inv_nonneg.mpr (pow_nonneg (freqBracket_pos k).le _)
  refine ⟨C0 * R ^ (n + 1) * S, by positivity, fun lam hlam x => ?_⟩
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let x₀ : Fin n → ℝ := x - freqToReal (cubeIndex x)
  have hx₀_mem : x₀ ∈ shiftedCube (0 : Fin n → ℝ) := by
    have hx := (mem_shiftedCube_iff_cubeIndex x (cubeIndex x)).mpr rfl
    intro j; have hj := hx j
    simp only [x₀, Pi.sub_apply, Set.mem_Ioc, Pi.zero_apply, zero_add] at hj ⊢
    exact ⟨by linarith, by linarith⟩
  have hx₀_norm : ‖WithLp.toLp 2 x₀‖ ≤ Real.sqrt (n : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin n, ‖x₀ j‖ ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by
            have hj := hx₀_mem j
            simp only [Set.mem_Ioc, Pi.zero_apply, zero_add] at hj
            rw [Real.norm_of_nonneg hj.1.le]; nlinarith
      _ = (n : ℝ) := by simp
  have htsum_eq : (∑' k : Freq n, (lam ^ n : ℝ) • ψ (lam • WithLp.toLp 2 (x + freqToReal k))) =
      (lam ^ n : ℝ) • ∑' k : Freq n, ψ (lam • WithLp.toLp 2 (x₀ + freqToReal k)) := by
    simp_rw [Complex.real_smul]
    rw [tsum_mul_left]
    congr 1
    have hshift : ∀ k : Freq n, x + freqToReal k = x₀ + freqToReal (cubeIndex x + k) := fun k => by
      rw [freqToReal_add]; ext j; simp [x₀]; ring
    simp_rw [hshift]
    exact (Equiv.addLeft (cubeIndex x)).tsum_eq fun k => ψ (lam • WithLp.toLp 2 (x₀ + freqToReal k))
  rw [htsum_eq, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0.le n)]
  have hterm : ∀ k : Freq n, ‖ψ (lam • WithLp.toLp 2 (x₀ + freqToReal k))‖ ≤
      C0 * R ^ (n + 1) * ((freqBracket k) ^ (n + 1))⁻¹ := fun k => by
    have hbr : freqBracket k ≤ R * (1 + ‖lam • WithLp.toLp 2 (x₀ + freqToReal k)‖) := by
      have h1 : ‖WithLp.toLp 2 (x₀ + freqToReal k)‖ ≤
          ‖lam • WithLp.toLp 2 (x₀ + freqToReal k)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam0.le]
        exact le_mul_of_one_le_left (norm_nonneg _) hlam
      have h2 : ‖freqToEuc k‖ ≤ ‖WithLp.toLp 2 (x₀ + freqToReal k)‖ + ‖WithLp.toLp 2 x₀‖ := by
        have heq : freqToEuc k = WithLp.toLp 2 (x₀ + freqToReal k) - WithLp.toLp 2 x₀ := by
          ext j; simp [freqToEuc]
        rw [heq]; exact norm_sub_le _ _
      have h3 := freqBracket_le_one_add_norm_freqToEuc k
      have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg (n : ℝ)]
      nlinarith [norm_nonneg (lam • WithLp.toLp 2 (x₀ + freqToReal k))]
    have hpos : 0 < (freqBracket k) ^ (n + 1) := pow_pos (freqBracket_pos k) _
    have hpow : (freqBracket k) ^ (n + 1) ≤
        R ^ (n + 1) * (1 + ‖lam • WithLp.toLp 2 (x₀ + freqToReal k)‖) ^ (n + 1) :=
      (pow_le_pow_left₀ (freqBracket_pos k).le hbr (n + 1)).trans_eq (mul_pow _ _ _)
    rw [le_mul_inv_iff₀ hpos]
    have hCk := hC (lam • WithLp.toLp 2 (x₀ + freqToReal k))
    rw [norm_iteratedFDeriv_zero] at hCk
    calc ‖ψ (lam • WithLp.toLp 2 (x₀ + freqToReal k))‖ * (freqBracket k) ^ (n + 1)
        ≤ ‖ψ (lam • WithLp.toLp 2 (x₀ + freqToReal k))‖ *
            (R ^ (n + 1) * (1 + ‖lam • WithLp.toLp 2 (x₀ + freqToReal k)‖) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = ((1 + ‖lam • WithLp.toLp 2 (x₀ + freqToReal k)‖) ^ (n + 1) *
            ‖ψ (lam • WithLp.toLp 2 (x₀ + freqToReal k))‖) * R ^ (n + 1) := by ring
      _ ≤ C0 * R ^ (n + 1) := mul_le_mul_of_nonneg_right hCk (by positivity)
  have hs_maj : Summable (fun k : Freq n => C0 * R ^ (n + 1) * ((freqBracket k) ^ (n + 1))⁻¹) :=
    (summable_freqBracket_inv_pow_succ n).mul_left _
  have hs_norm : Summable (fun k : Freq n => ‖ψ (lam • WithLp.toLp 2 (x₀ + freqToReal k))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_maj
  calc lam ^ n * ‖∑' k : Freq n, ψ (lam • WithLp.toLp 2 (x₀ + freqToReal k))‖
      ≤ lam ^ n * (∑' k : Freq n, C0 * R ^ (n + 1) * ((freqBracket k) ^ (n + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hs_norm).trans
          (hs_norm.tsum_le_tsum hterm hs_maj)) (pow_nonneg hlam0.le n)
    _ = C0 * R ^ (n + 1) * S * lam ^ n := by rw [tsum_mul_left]; ring

/-! ### Theorem 1.1: Periodic Distributions and Multidimensional Poisson Summation -/

/-- **Theorem 1.1 (Periodic distributions and multidimensional Poisson summation).**
Packages the complete Fréchet/Fourier description of `C^∞(𝕋ⁿ)`, `𝒟'(𝕋ⁿ)`, canonical embeddings
`C^∞(𝕋ⁿ) ↪ L^p(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)` (`1 ≤ p ≤ ∞`), and multidimensional Poisson periodization of
Schwartz functions. -/
theorem thm_periodic_distributions_poisson (n : ℕ) :
    (∀ N : ℕ, ∀ φ : SmoothPeriodic n,
        (smoothFourierEquiv n φ).seminorm N ≤
          ((n + 1 : ℝ) ^ N) * (1 + (n : ℝ)) * φ.smoothSeminorm N) ∧
    (∀ N : ℕ, ∀ c : SchwSeq n,
        ((smoothFourierEquiv n).symm c).smoothSeminorm N ≤
          (2 * Real.pi) ^ N * (∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹) *
            c.seminorm (N + n + 1)) ∧
    (∀ (u : PeriodicDist n) (φ : SmoothPeriodic n),
        u φ = ∑' m : Freq n, PeriodicDist.distFourierEquiv n u m * φ.fourierCoeff (-m)) ∧
    (∀ (α : MultiIndex n) (u : PeriodicDist n) (m : Freq n),
        PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α u) m =
          fourierDerivSymbol α m * PeriodicDist.fourierCoeff n u m) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        Function.Injective (smoothToLp n p) ∧ Function.Injective (lpToDist n p) ∧
        (∀ φ : SmoothPeriodic n, ‖smoothToLp n p φ‖ ≤ φ.smoothSeminorm 0) ∧
        (∀ (f : Lp ℂ p (torusMeasure n)) (φ : SmoothPeriodic n),
          ‖lpToDist n p f φ‖ ≤ ‖f‖ * φ.smoothSeminorm 0)) ∧
    (∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        (∀ m : Freq n,
          (periodize n ψ).fourierCoeff m =
            𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (freqToEuc m)) ∧
        (∫ t : Torus n, ‖(periodize n ψ).onTorus t‖ ∂(torusMeasure n)) ≤
          ∫ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖) :=
  ⟨fun N φ => smoothToSchw_seminorm_le n N φ,
   fun N c => schwToSmooth_seminorm_le n N c,
   fun u φ => PeriodicDist.apply_eq_tsum u φ,
   fun α u m => PeriodicDist.fourierCoeff_distDeriv α u m,
   fun p _ => ⟨smoothToLp_injective n p, lpToDist_injective n p,
     smoothToLp_norm_le n p, lpToDist_norm_le n p⟩,
   fun ψ => ⟨fun m => fourierCoeff_periodize ψ m, integral_norm_periodize_le ψ⟩⟩

end BotgeAnalysis3Lean.LittlewoodPaley
