/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module
public import BotgeAnalysis3Lean.Core.CalderonZygmund
public import BotgeAnalysis3Lean.LittlewoodPaley.DyadicPartition
public import BotgeAnalysis3Lean.LittlewoodPaley.HormanderKernel
public import Mathlib.Analysis.Fourier.Inversion
/-! # Sharp Mihlin–Hörmander Multiplier Theorem on `𝕋ⁿ`
Formalizes Theorem 1.3 (`thm:book-mihlin-hormander`) of Analysis Book Three on `𝕋ⁿ`:
`torusFourierBasis`, `periodicMultiplierL2`, `isDyadicBump_phi`, uniform-in-`J` `HormanderData`
`mhTruncHormanderData`, and `thm_mihlin_hormander_torus` at sharp order `L = ⌊n/2⌋ + 1`. -/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal FourierTransform RealInnerProductSpace Topology ComplexConjugate
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core
namespace BotgeAnalysis3Lean.LittlewoodPaley
/-! ### Part 1: Global-measure `L²` Fourier basis and periodic `L²` multipliers -/
private theorem borel_cantelli_geom {n : ℕ} {E : ℕ → Set (Torus n)} {c r : ℝ}
    (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hE : ∀ k : ℕ, volume (E k) ≤ ENNReal.ofReal (c * r ^ k)) :
    ∀ᵐ x : Torus n, ∀ᶠ k in Filter.atTop, x ∉ E k := by
  have hsum : ∑' k : ℕ, volume (E k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left c)]; exact tsum_le_tsum hE)
  rw [ae_iff]; refine measure_mono_null (fun x hx => ?_) (measure_limsup_atTop_eq_zero hsum)
  rw [Filter.limsup_eq_iInf_iSup_of_nat]; simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion]; intro N; by_contra hnot; push Not at hnot
  exact hx (Filter.eventually_atTop.mpr ⟨N, fun k hk => hnot k hk⟩)
private theorem integrable_mFourier_smul {n : ℕ} {f : Torus n → ℂ} (hf : Integrable f volume)
    (k : Freq n) : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-k) t • f t) volume :=
  (hf.bdd_mul (c := 1) (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun t => le_of_eq (by simp [UnitAddTorus.mFourier, fourier_apply]))).congr
    (Eventually.of_forall fun _ => by simp [mul_comm])
private theorem integrable_comp_sub_right {G E : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd₂ G] [NormedAddCommGroup E] {μ : Measure G}
    [μ.IsAddRightInvariant] {f : G → E} (hf : Integrable f μ) (y : G) :
    Integrable (fun x => f (x - y)) μ :=
  ((measurePreserving_sub_right μ y).integrable_comp_emb
    (MeasurableEquiv.subRight y).measurableEmbedding).mpr hf
private theorem continuous_finset_sum' {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private theorem integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
  integrable_finsetSum s hf
private theorem integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  integral_finsetSum s hf
private theorem intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t :=
  intervalIntegral.integral_finsetSum hf
/-- Multivariate Fourier character `e_k` viewed in `L²(𝕋ⁿ, volume)` (global `MeasureSpace`). -/
def torusFourierLp (n : ℕ) (k : Freq n) : Lp ℂ 2 (volume : Measure (Torus n)) :=
  ContinuousMap.toLp 2 (volume : Measure (Torus n)) ℂ (UnitAddTorus.mFourier k)
theorem coeFn_torusFourierLp (n : ℕ) (k : Freq n) :
    (torusFourierLp n k : Torus n → ℂ) =ᵐ[volume] UnitAddTorus.mFourier k :=
  ContinuousMap.coeFn_toLp (volume : Measure (Torus n)) (UnitAddTorus.mFourier k)
theorem orthonormal_torusFourierLp (n : ℕ) : Orthonormal ℂ (torusFourierLp n) := by
  rw [orthonormal_iff_ite]; intro k m
  have hinner : inner ℂ (torusFourierLp n k) (torusFourierLp n m) =
      (SmoothPeriodic.fourierChar m).fourierCoeff k := by
    rw [L2.inner_def, SmoothPeriodic.fourierCoeff, torusFourierCoeff,
      SmoothPeriodic.fourierChar_onTorus]; refine integral_congr_ae ?_
    filter_upwards [coeFn_torusFourierLp n k, coeFn_torusFourierLp n m] with t hk hm
    rw [hk, hm, RCLike.inner_apply, UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]
  rw [hinner, SmoothPeriodic.fourierCoeff_fourierChar]; by_cases hkm : k = m <;> simp [hkm, Ne.symm]
/-- Orthonormal Hilbert basis of multivariate Fourier characters on `L²(𝕋ⁿ, volume)`. -/
def torusFourierBasis (n : ℕ) :
    HilbertBasis (Freq n) ℂ (Lp ℂ 2 (volume : Measure (Torus n))) :=
  HilbertBasis.mk (orthonormal_torusFourierLp n) (by
    rw [top_le_iff]; let K := (Submodule.span ℂ (Set.range (torusFourierLp n))).topologicalClosure
    have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    refine K.orthogonal_eq_bot_iff.mp ?_; rw [Submodule.eq_bot_iff]; intro f hf
    have hcoeff : ∀ k : Freq n, torusFourierCoeff n (f : Torus n → ℂ) k = 0 := fun k => by
      have h0 : inner ℂ (torusFourierLp n k) f = 0 :=
        hf (torusFourierLp n k) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
      rw [L2.inner_def] at h0; rw [torusFourierCoeff, show torusMeasure n = volume from rfl]
      refine (integral_congr_ae ?_).trans h0; filter_upwards [coeFn_torusFourierLp n k] with t ht
      rw [ht, RCLike.inner_apply, UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]
    exact Lp.ext ((ae_eq_zero_of_torusFourierCoeff_eq_zero
      (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)) hcoeff).trans
      (Lp.coeFn_zero ℂ 2 volume).symm))
theorem coe_torusFourierBasis (n : ℕ) : ⇑(torusFourierBasis n) = torusFourierLp n :=
  HilbertBasis.coe_mk _ _
theorem torusFourierBasis_repr {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Torus n))) (k : Freq n) :
    (torusFourierBasis n).repr f k = torusFourierCoeff n (f : Torus n → ℂ) k := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, coe_torusFourierBasis, torusFourierCoeff]
  refine integral_congr_ae ?_; filter_upwards [coeFn_torusFourierLp n k] with t ht
  rw [ht, RCLike.inner_apply, UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]
theorem hasSum_sq_torusFourierCoeff {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Torus n))) :
    HasSum (fun k : Freq n => ‖torusFourierCoeff n (f : Torus n → ℂ) k‖ ^ 2)
      (∫ t : Torus n, ‖(f : Torus n → ℂ) t‖ ^ 2) := by
  have hre := RCLike.hasSum_re ℂ ((torusFourierBasis n).hasSum_inner_mul_inner f f)
  have hinner : RCLike.re (inner ℂ f f) = ∫ t : Torus n, ‖(f : Torus n → ℂ) t‖ ^ 2 := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner f f)]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      dsimp only; rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp)
  rw [hinner] at hre; exact hre.congr_fun fun k => by
    rw [← inner_conj_symm (torusFourierBasis n k) f, Complex.mul_conj', norm_inner_symm,
      ← HilbertBasis.repr_apply_apply, torusFourierBasis_repr, sq, sq]; simp
/-- Diagonal multiplication operator `x ↦ (σ k * x k)` on `ℓ²(ℤⁿ, ℂ)`. -/
def lpMulCLM {n : ℕ} (σ : Freq n → ℂ) (M : ℝ) (hM : ∀ k, ‖σ k‖ ≤ M) :
    lp (fun _ : Freq n => ℂ) 2 →L[ℂ] lp (fun _ : Freq n => ℂ) 2 :=
  let L : lp (fun _ : Freq n => ℂ) 2 →ₗ[ℂ] lp (fun _ : Freq n => ℂ) 2 :=
    { toFun := fun x => ⟨fun k => σ k * x k, by
        change Memℓp (fun k => σ k * x k) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
          (((lp.memℓp x).summable (by norm_num)).mul_left ((max M 0) ^ (2 : ℝ)))
        rw [ENNReal.toReal_ofNat, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
          ((hM k).trans (le_max_left M 0)) (by norm_num)) (by positivity)⟩
      map_add' := fun _ _ => by ext k; exact mul_add _ _ _
      map_smul' := fun _ _ => by ext k; simp [mul_left_comm] }
  L.mkContinuous (max M 0) fun x => by
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have hle : ‖L x‖ ≤ ‖(max M 0) • x‖ := lp.norm_mono (by norm_num) fun k => by
      change ‖σ k * x k‖ ≤ ‖(max M 0) • x k‖; rw [norm_mul, norm_smul, Real.norm_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right ((hM k).trans (le_max_left M 0)) (norm_nonneg _)
    simpa [norm_smul, Real.norm_of_nonneg hM0] using hle
/-- Bounded `L²(𝕋ⁿ) → L²(𝕋ⁿ)` periodic Fourier multiplier operator with symbol `σ : ℤⁿ → ℂ`. -/
def periodicMultiplierL2 {n : ℕ} (σ : Freq n → ℂ) (M : ℝ) (hM : ∀ k, ‖σ k‖ ≤ M) :
    Lp ℂ 2 (volume : Measure (Torus n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus n)) :=
  ((torusFourierBasis n).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (lpMulCLM σ M hM)).comp
    (torusFourierBasis n).repr.toContinuousLinearEquiv.toContinuousLinearMap
/-- Parseval `L² → L²` operator norm bound: `‖T_σ‖_{L² → L²} ≤ M`. -/
theorem norm_periodicMultiplierL2_le {n : ℕ} {σ : Freq n → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k, ‖σ k‖ ≤ M) : ‖periodicMultiplierL2 σ M hM‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun f => ?_
  change ‖(torusFourierBasis n).repr.symm (lpMulCLM σ M hM ((torusFourierBasis n).repr f))‖ ≤
    M * ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  calc ‖lpMulCLM σ M hM ((torusFourierBasis n).repr f)‖
      ≤ ‖M • (torusFourierBasis n).repr f‖ := lp.norm_mono (by norm_num) fun k => by
          change ‖σ k * (torusFourierBasis n).repr f k‖ ≤ ‖M • (torusFourierBasis n).repr f k‖
          rw [norm_mul, norm_smul, Real.norm_of_nonneg hM0]
          exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)
    _ = M * ‖f‖ := by rw [norm_smul, Real.norm_of_nonneg hM0, LinearIsometryEquiv.norm_map]
/-- Fourier coefficient law for `periodicMultiplierL2`: `widehat(T_σ f)(k) = σ(k) f̂(k)`. -/
theorem torusFourierCoeff_periodicMultiplierL2 {n : ℕ} (σ : Freq n → ℂ) (M : ℝ)
    (hM : ∀ k, ‖σ k‖ ≤ M) (f : Lp ℂ 2 (volume : Measure (Torus n))) (k : Freq n) :
    torusFourierCoeff n (periodicMultiplierL2 σ M hM f : Torus n → ℂ) k =
      σ k * torusFourierCoeff n (f : Torus n → ℂ) k := by
  rw [← torusFourierBasis_repr, ← torusFourierBasis_repr]
  change ((torusFourierBasis n).repr ((torusFourierBasis n).repr.symm
    (lpMulCLM σ M hM ((torusFourierBasis n).repr f)))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl
/-- `periodicMultiplierL2` is independent of the choice of upper bound `M`. -/
theorem periodicMultiplierL2_congr {n : ℕ} {σ₁ σ₂ : Freq n → ℂ} {M₁ M₂ : ℝ}
    (hM₁ : ∀ k, ‖σ₁ k‖ ≤ M₁) (hM₂ : ∀ k, ‖σ₂ k‖ ≤ M₂) (hσ : ∀ k, σ₁ k = σ₂ k) :
    periodicMultiplierL2 σ₁ M₁ hM₁ = periodicMultiplierL2 σ₂ M₂ hM₂ := by
  ext1 f; apply (torusFourierBasis n).repr.injective; ext k
  rw [torusFourierBasis_repr, torusFourierBasis_repr,
    torusFourierCoeff_periodicMultiplierL2, torusFourierCoeff_periodicMultiplierL2, hσ k]
/-- Convolution representation: if `K : C(𝕋ⁿ, ℂ)` has `torusFourierCoeff n K k = σ k`, then
`T_σ f(x) = ∫ y, f y * K (x - y)` a.e. for all `f ∈ L^∞(𝕋ⁿ)`. -/
theorem periodicMultiplierL2_ae_eq_conv {n : ℕ} {σ : Freq n → ℂ} {M : ℝ} (hM : ∀ k, ‖σ k‖ ≤ M)
    (K : C(Torus n, ℂ)) (hK : ∀ k, torusFourierCoeff n K k = σ k)
    {f : Torus n → ℂ} (hf : MemLp f ⊤ volume) :
    (periodicMultiplierL2 σ M hM
      ((hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).toLp f) : Torus n → ℂ) =ᵐ[volume]
      fun x => ∫ y, f y * K (x - y) := by
  let hf2 : MemLp f 2 volume := hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  let hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent le_top)
  let g : Torus n → ℂ := fun x => ∫ y, f y * K (x - y)
  have hprod_int : Integrable (fun p : Torus n × Torus n => f p.2 * K (p.1 - p.2))
      ((volume : Measure (Torus n)).prod volume) :=
    ((hf1.comp_snd (μ := (volume : Measure (Torus n)))).bdd_mul (c := ‖K‖)
      (K.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => K.norm_coe_le_norm (p.1 - p.2))).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  have hg_int : Integrable g volume := hprod_int.integral_prod_left
  have hT_int : Integrable (periodicMultiplierL2 σ M hM (hf2.toLp f) : Torus n → ℂ) volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent one_le_two)
  suffices h0 : (fun x => (periodicMultiplierL2 σ M hM (hf2.toLp f) : Torus n → ℂ) x - g x)
      =ᵐ[volume] 0 by filter_upwards [h0] with x hx; exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_torusFourierCoeff_eq_zero (hT_int.sub hg_int) fun k => ?_
  have hsub : torusFourierCoeff n
      (fun x => (periodicMultiplierL2 σ M hM (hf2.toLp f) : Torus n → ℂ) x - g x) k =
      torusFourierCoeff n (periodicMultiplierL2 σ M hM (hf2.toLp f) : Torus n → ℂ) k -
        torusFourierCoeff n g k := by
    simp only [torusFourierCoeff, torusMeasure, smul_sub]
    exact integral_sub (integrable_mFourier_smul hT_int k) (integrable_mFourier_smul hg_int k)
  rw [hsub, torusFourierCoeff_periodicMultiplierL2, sub_eq_zero]
  have hf_coeff : torusFourierCoeff n (hf2.toLp f : Torus n → ℂ) k = torusFourierCoeff n f k :=
    integral_congr_ae (hf2.coeFn_toLp.mono fun _ ht => by dsimp only; rw [ht])
  have hprod_k : Integrable (fun p : Torus n × Torus n =>
      UnitAddTorus.mFourier (-k) p.1 • (f p.2 * K (p.1 - p.2)))
      ((volume : Measure (Torus n)).prod volume) :=
    (hprod_int.bdd_mul (c := 1)
      ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun _ =>
        le_of_eq (by simp [UnitAddTorus.mFourier, fourier_apply]))).congr
      (Eventually.of_forall fun _ => by simp)
  have hg_coeff : torusFourierCoeff n g k = torusFourierCoeff n K k * torusFourierCoeff n f k := by
    calc torusFourierCoeff n g k
        = ∫ x, ∫ y, UnitAddTorus.mFourier (-k) x • (f y * K (x - y)) :=
          integral_congr_ae (Eventually.of_forall fun x => (integral_smul _ _).symm)
      _ = ∫ y, ∫ x, UnitAddTorus.mFourier (-k) x • (f y * K (x - y)) :=
          integral_integral_swap hprod_k
      _ = ∫ y, (torusFourierCoeff n K k) * (UnitAddTorus.mFourier (-k) y • f y) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_); dsimp only
          rw [← integral_add_right_eq_self
            (fun x => UnitAddTorus.mFourier (-k) x • (f y * K (x - y))) y]
          have hpt : ∀ z : Torus n,
              UnitAddTorus.mFourier (-k) (z + y) • (f y * K (z + y - y)) =
                (UnitAddTorus.mFourier (-k) z • K z) * (UnitAddTorus.mFourier (-k) y • f y) :=
            fun z => by
              have hadd : UnitAddTorus.mFourier (-k) (z + y) =
                  UnitAddTorus.mFourier (-k) z * UnitAddTorus.mFourier (-k) y := by
                obtain ⟨a, rfl⟩ := torusMk_surjective n z; obtain ⟨b, rfl⟩ := torusMk_surjective n y
                have hmk : torusMk a + torusMk b = torusMk (a + b) :=
                  funext fun j => (map_add (QuotientAddGroup.mk'
                    (AddSubgroup.zmultiples (1 : ℝ))) (a j) (b j)).symm
                rw [hmk, mFourier_torusMk, mFourier_torusMk, mFourier_torusMk, ← Complex.exp_add]
                congr 1; simp only [Pi.add_apply, Complex.ofReal_add, mul_add,
                  Finset.sum_add_distrib]
              rw [add_sub_cancel_right, hadd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
          simp_rw [hpt, integral_mul_const]; rfl
      _ = torusFourierCoeff n K k * torusFourierCoeff n f k := integral_const_mul _ _
  rw [hf_coeff, hg_coeff, hK k]
/-! ### Part 2: Dyadic bump bound, `L¹` periodization, and uniform Hörmander kernel bound -/
/-- Uniform derivative bound `B` for `phi : ℝⁿ → ℂ` up to order `hormanderOrder n`. -/
def phiBumpBound (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (hormanderOrder n + 1),
    ⨆ ξ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k (fun z => (phi z : ℂ)) ξ‖
private theorem phi_iteratedFDeriv_bddAbove (n k : ℕ) :
    BddAbove (Set.range fun ξ : EuclideanSpace ℝ (Fin n) =>
      ‖iteratedFDeriv ℝ k (fun z => (phi z : ℂ)) ξ‖) := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
      ‖iteratedFDeriv ℝ k (fun z => (phi z : ℂ)) ξ‖) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_phi n)).continuous_iteratedFDeriv
      (m := k) (by simp)).norm
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 3).exists_bound_of_continuousOn
      hcont.continuousOn
  refine ⟨max C 0, ?_⟩; rintro _ ⟨ξ, rfl⟩; dsimp only
  by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 3
  · have h := hC ξ hξ; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  · have hev : (fun z : EuclideanSpace ℝ (Fin n) => (phi z : ℂ)) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hξ] with z hz
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      simp [phi_eq_zero_of_norm_ge (by linarith : (8 / 3 : ℝ) ≤ ‖z‖)]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]; rcases k with _ | k
    · simp
    · change ‖iteratedFDeriv ℝ (k + 1) (fun _ => (0 : ℂ)) ξ‖ ≤ _
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
/-- The canonical dyadic cutoff `phi` from `DyadicPartition` satisfies `IsDyadicBump`. -/
theorem isDyadicBump_phi (n : ℕ) :
    IsDyadicBump n (fun ξ => (phi ξ : ℂ)) (phiBumpBound n) := by
  refine ⟨Finset.sum_nonneg fun k _ => Real.iSup_nonneg fun _ => norm_nonneg _,
    (Complex.ofRealCLM.contDiff.comp (contDiff_phi n)).of_le (by simp), fun ξ hξ => ?_,
    fun k hk ξ => ?_⟩
  · exact ⟨by by_contra h; exact hξ (by simp [phi_eq_zero_of_norm_le (not_le.mp h).le]),
      by by_contra h; exact hξ (by simp [phi_eq_zero_of_norm_ge (not_le.mp h).le])⟩
  · exact (le_ciSup (phi_iteratedFDeriv_bddAbove n k) ξ).trans
      (Finset.single_le_sum (f := fun i => ⨆ z, ‖iteratedFDeriv ℝ i (fun w => (phi w : ℂ)) z‖)
        (fun i _ => Real.iSup_nonneg fun _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
private def l1Periodize {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (t : Torus n) : ℂ :=
  ∑' k : Freq n, ψ (WithLp.toLp 2 ((fun j => (AddCircle.equivIoc 1 0 (t j)).1) + freqToReal k))
private theorem equivIoc_torusMk_eq {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ shiftedCube (0 : Fin n → ℝ)) :
    (fun j => (AddCircle.equivIoc 1 0 (torusMk x j)).1) = x := funext fun j =>
  congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := 0) (hx j))
private theorem l1Periodize_integrable_and_fourierCoeff {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℂ} (hψ : Integrable ψ volume) :
    Integrable (l1Periodize ψ) volume ∧
      ∀ m : Freq n, torusFourierCoeff n (l1Periodize ψ) m = 𝓕 ψ (freqToEuc m) := by
  have hmp_to := PiLp.volume_preserving_toLp (Fin n)
  have hψ_pi : Integrable (fun x : Fin n → ℝ => ψ (WithLp.toLp 2 x)) volume :=
    (hmp_to.integrable_comp_emb (piToEucCLE n).toHomeomorph.measurableEmbedding).mpr hψ
  have hsum_lint : (∑' k : Freq n, ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
      ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ) = ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖ₑ := by
    rw [tsum_setLIntegral_shiftedCube (fun x => ‖ψ (WithLp.toLp 2 x)‖ₑ),
      hmp_to.lintegral_comp_emb (piToEucCLE n).toHomeomorph.measurableEmbedding (fun y => ‖ψ y‖ₑ)]
  have hcube_eq : ∀ x ∈ shiftedCube (0 : Fin n → ℝ),
      l1Periodize ψ (torusMk x) = ∑' k : Freq n, ψ (WithLp.toLp 2 (x + freqToReal k)) :=
    fun x hx => by simp only [l1Periodize, equivIoc_torusMk_eq hx]
  have hterm_meas : ∀ k : Freq n, AEStronglyMeasurable
      (fun x : Fin n → ℝ => ψ (WithLp.toLp 2 (x + freqToReal k)))
      (volume.restrict (shiftedCube (0 : Fin n → ℝ))) := fun k =>
    (hψ_pi.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (freqToReal k)).quasiMeasurePreserving).restrict
  have hP_meas : AEStronglyMeasurable (l1Periodize ψ) volume := by
    have hm0 : Measurable (fun t : Torus n => fun j => (AddCircle.equivIoc 1 0 (t j)).1) :=
      Measurable.of_eval fun j => (measurable_subtype_coe.comp
        (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable).comp (measurable_pi_apply j)
    have hmp0 : MeasurePreserving (fun t : Torus n => fun j => (AddCircle.equivIoc 1 0 (t j)).1)
        (volume : Measure (Torus n)) (volume.restrict (shiftedCube (0 : Fin n → ℝ))) :=
      ⟨hm0, Measure.ext fun s hs => by
        rw [Measure.map_apply hm0 hs, ← lintegral_indicator_one (hs.preimage hm0),
          show (volume : Measure (Torus n)) = torusMeasure n from rfl,
          torus_lintegral_eq_shiftedCube _ 0, ← lintegral_indicator_one hs]
        exact setLIntegral_congr_fun (shiftedCube_measurableSet 0) fun x hx => by
          classical
          simp only [Set.indicator_apply, Set.mem_preimage, equivIoc_torusMk_eq hx, Pi.one_apply]⟩
    refine AEStronglyMeasurable.tsum fun k =>
      hψ_pi.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
        ((MeasurePreserving.mk (measurable_add_const (freqToReal k)) (Measure.ext fun s hs => by
          rw [Measure.map_apply (measurable_add_const (freqToReal k)) hs,
            Measure.restrict_apply (hs.preimage (measurable_add_const (freqToReal k))),
            Measure.restrict_apply hs,
            ← (measurePreserving_add_right volume (freqToReal k)).measure_preimage
              (hs.inter (shiftedCube_measurableSet (freqToReal k))).nullMeasurableSet]
          congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, shiftedCube,
            Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply, Pi.zero_apply, zero_add]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j => ⟨by linarith [(h2 j).1], by linarith [(h2 j).2]⟩⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun j => ⟨by linarith [(h2 j).1], by linarith [(h2 j).2]⟩⟩⟩)).comp
          hmp0).quasiMeasurePreserving
  have hP_int : Integrable (l1Periodize ψ) volume := by
    refine ⟨hP_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, show (volume : Measure (Torus n)) = torusMeasure n from rfl,
      torus_lintegral_eq_shiftedCube _ 0]
    refine (?_ : _ ≤ ∑' k : Freq n, ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
      ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ).trans_lt (hsum_lint.trans_lt hψ.2)
    rw [← lintegral_tsum fun k => (hterm_meas k).eNorm]
    refine setLIntegral_mono_ae' (shiftedCube_measurableSet 0) (Eventually.of_forall fun x hx => ?_)
    rw [hcube_eq x hx]
    by_cases hsum : Summable (fun k : Freq n => ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖)
    · rw [← ofReal_norm]; refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum)).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
      exact (tsum_congr fun _ => ofReal_norm _).le
    · have htop : (∑' k : Freq n, ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ) = ⊤ := by
        by_contra hne; exact hsum ((ENNReal.summable_toReal hne).congr fun _ => toReal_eNorm _)
      rw [htop]; exact le_top
  refine ⟨hP_int, fun m => ?_⟩
  let efun : (Fin n → ℝ) → ℂ := fun x =>
    Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ)))
  have hefun_norm : ∀ x, ‖efun x‖ = 1 := fun x => by
    dsimp [efun]; rw [show -(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ)) =
      ((-(2 * Real.pi * ∑ j : Fin n, (m j : ℝ) * x j) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hefun_cont : Continuous efun := by dsimp [efun]; fun_prop
  have hlint_fin : (∑' k : Freq n, ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
      ‖efun x * ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ) ≠ (⊤ : ℝ≥0∞) := by
    have heq : ∀ k : Freq n, (∫⁻ x in shiftedCube (0 : Fin n → ℝ),
        ‖efun x * ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ) =
        ∫⁻ x in shiftedCube (0 : Fin n → ℝ), ‖ψ (WithLp.toLp 2 (x + freqToReal k))‖ₑ := fun k =>
      lintegral_congr fun x => by
        rw [eNorm_mul, ← ofReal_norm, hefun_norm, ENNReal.ofReal_one, one_mul]
    simp_rw [heq]; rw [hsum_lint]; exact hψ.2.ne
  rw [torusFourierCoeff_eq_integral_cube _ _ _ 0]
  change ∫ x in shiftedCube (0 : Fin n → ℝ), efun x * l1Periodize ψ (torusMk x) = _
  rw [setIntegral_congr_fun (shiftedCube_measurableSet 0) (fun x hx => by
        rw [hcube_eq x hx, ← tsum_mul_left] : ∀ x ∈ shiftedCube (0 : Fin n → ℝ),
          efun x * l1Periodize ψ (torusMk x) =
            ∑' k : Freq n, efun x * ψ (WithLp.toLp 2 (x + freqToReal k))),
    integral_tsum (f := fun k x => efun x * ψ (WithLp.toLp 2 (x + freqToReal k)))
      (fun k => hefun_cont.aestronglyMeasurable.restrict.mul (hterm_meas k)) hlint_fin]
  have hshift : ∀ k : Freq n,
      (∫ x in shiftedCube (0 : Fin n → ℝ), efun x * ψ (WithLp.toLp 2 (x + freqToReal k))) =
      ∫ x in shiftedCube (freqToReal k), efun x * ψ (WithLp.toLp 2 x) := fun k => by
    rw [← setIntegral_shiftedCube_translate]
    refine setIntegral_congr_fun (shiftedCube_measurableSet 0) fun x _ => ?_; congr 1
    have hsum : ∑ j : Fin n, (m j : ℂ) * ((x j + (k j : ℝ) : ℝ) : ℂ) =
        (∑ j : Fin n, (m j : ℂ) * (x j : ℂ)) + ((∑ j : Fin n, m j * k j : ℤ) : ℂ) := by
      push_cast; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp [efun]; change Complex.exp _ = Complex.exp (-(2 * Real.pi * Complex.I *
      ∑ j : Fin n, (m j : ℂ) * ((x j + (k j : ℝ) : ℝ) : ℂ)))
    rw [hsum, mul_add, neg_add, Complex.exp_add,
      show -(2 * Real.pi * Complex.I * ((∑ j : Fin n, m j * k j : ℤ) : ℂ)) =
        ((-(∑ j : Fin n, m j * k j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hshift]
  have hint_full := hψ_pi.bdd_mul (c := 1) hefun_cont.aestronglyMeasurable
    (Eventually.of_forall fun x => (hefun_norm x).le)
  rw [← integral_iUnion (fun k => shiftedCube_measurableSet (freqToReal k))
      (pairwise_disjoint_shiftedCube n) hint_full.integrableOn,
    iUnion_shiftedCube_eq_univ, Measure.restrict_univ, Real.fourier_eq',
    ← hmp_to.integral_comp (piToEucCLE n).toHomeomorph.measurableEmbedding
      (fun y : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (↑(-2 * Real.pi * ⟪y, freqToEuc m⟫) * Complex.I) • ψ y)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only [efun]; rw [inner_toLp_freqToEuc, smul_eq_mul]; congr 2; push_cast; ring)
private theorem l1Periodize_hormander_le {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hψ : Integrable ψ volume) (y : Torus n) :
    ∃ y₀ : EuclideanSpace ℝ (Fin n), ‖y₀‖ = torusDist y 0 ∧
      ∫ x in {x : Torus n | 2 * torusDist y 0 ≤ torusDist x 0},
        ‖l1Periodize ψ (x - y) - l1Periodize ψ x‖ ≤
        ∫ z in {z : EuclideanSpace ℝ (Fin n) | 2 * ‖y₀‖ ≤ ‖z‖}, ‖ψ (z - y₀) - ψ z‖ := by
  let y' : Fin n → ℝ := fun i => (AddCircle.equivIoc 1 0 (y i)).1
  let y₀pi : Fin n → ℝ := fun i => y' i - round (y' i)
  let y₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y₀pi
  have hy₀_mk : torusMk y₀pi = y := by
    ext i; change ((y' i - (round (y' i) : ℝ) : ℝ) : UnitAddCircle) = y i
    have h1 := Function.Periodic.int_mul (fun t : ℝ => AddCircle.coe_add_period 1 t)
      (-round (y' i)) (y' i)
    simp only [Int.cast_neg, mul_one, ← sub_eq_add_neg] at h1; exact h1.trans AddCircle.coe_equivIoc
  have hy₀_norm : ‖y₀‖ = torusDist y 0 := by
    rw [torusDist_zero_right, torusNorm, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoe : (y' i : UnitAddCircle) = y i := AddCircle.coe_equivIoc
    rw [← hcoe, UnitAddCircle.norm_eq]; simp [y₀, y₀pi]
  refine ⟨y₀, hy₀_norm, ?_⟩
  have hmp_to := PiLp.volume_preserving_toLp (Fin n)
  have hψ_pi : Integrable (fun x : Fin n → ℝ => ψ (WithLp.toLp 2 x)) volume :=
    (hmp_to.integrable_comp_emb (piToEucCLE n).toHomeomorph.measurableEmbedding).mpr hψ
  have hP_int := (l1Periodize_integrable_and_fourierCoeff hψ).1
  have hdiff_t : Integrable (fun x : Torus n => l1Periodize ψ (x - y) - l1Periodize ψ x) volume :=
    (integrable_comp_sub_right hP_int y).sub hP_int
  have hdiff_e : Integrable (fun z : EuclideanSpace ℝ (Fin n) => ψ (z - y₀) - ψ z) volume :=
    (integrable_comp_sub_right hψ y₀).sub hψ
  have hsum_shift : ∀ a : Fin n → ℝ,
      ∀ᵐ x ∂(volume.restrict (shiftedCube (0 : Fin n → ℝ))),
        Summable (fun k : Freq n => ‖ψ (WithLp.toLp 2 (x - a + freqToReal k))‖) := fun a => by
    have hsh := integrable_comp_sub_right hψ_pi a
    have hmeas : ∀ k : Freq n, AEMeasurable
        (fun x : Fin n → ℝ => ‖ψ (WithLp.toLp 2 (x + freqToReal k - a))‖ₑ)
        (volume.restrict (shiftedCube (0 : Fin n → ℝ))) := fun k =>
      (hsh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume (freqToReal k)).quasiMeasurePreserving).eNorm.restrict
    have hfin : ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
        ∑' k : Freq n, ‖ψ (WithLp.toLp 2 (x + freqToReal k - a))‖ₑ < ⊤ := by
      rw [lintegral_tsum hmeas,
        tsum_setLIntegral_shiftedCube (fun x => ‖ψ (WithLp.toLp 2 (x - a))‖ₑ)]; exact hsh.2
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hfin.ne] with x hx
    exact (ENNReal.summable_toReal hx.ne).congr fun k => by
      rw [show x + freqToReal k - a = x - a + freqToReal k by abel, toReal_eNorm]
  let S_t : Set (Torus n) := {x | 2 * torusDist y 0 ≤ torusDist x 0}
  let S_e : Set (EuclideanSpace ℝ (Fin n)) := {z | 2 * ‖y₀‖ ≤ ‖z‖}
  have hS_t : MeasurableSet S_t := (isClosed_le continuous_const ((continuous_torusNorm n).comp
    (continuous_id.sub continuous_const))).measurableSet
  have hS_e : MeasurableSet S_e := (isClosed_le continuous_const continuous_norm).measurableSet
  rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
      norm_nonneg _)), ofReal_integral_norm_eq_lintegral_eNorm hdiff_t.integrableOn,
    ofReal_integral_norm_eq_lintegral_eNorm hdiff_e.integrableOn, ← lintegral_indicator hS_t,
    ← lintegral_indicator hS_e, show (volume : Measure (Torus n)) = torusMeasure n from rfl,
    torus_lintegral_eq_shiftedCube _ 0]
  have hpt : ∀ᵐ x ∂(volume.restrict (shiftedCube (0 : Fin n → ℝ))),
      S_t.indicator (fun t => ‖l1Periodize ψ (t - y) - l1Periodize ψ t‖ₑ) (torusMk x) ≤
        ∑' k : Freq n, S_e.indicator (fun z => ‖ψ (z - y₀) - ψ z‖ₑ)
          (WithLp.toLp 2 (x + freqToReal k)) := by
    filter_upwards [ae_restrict_mem (shiftedCube_measurableSet 0), hsum_shift 0,
      hsum_shift y₀pi] with x hx h1 h2
    simp only [sub_zero] at h1
    by_cases hxS : torusMk x ∈ S_t
    · have heq1 : l1Periodize ψ (torusMk x) =
          ∑' k : Freq n, ψ (WithLp.toLp 2 (x + freqToReal k)) := by
        simp only [l1Periodize, equivIoc_torusMk_eq hx]
      have heq2 : l1Periodize ψ (torusMk x - y) =
          ∑' k : Freq n, ψ (WithLp.toLp 2 (x - y₀pi + freqToReal k)) := by
        rw [show torusMk x - y = torusMk (x - y₀pi) by
          rw [← hy₀_mk]; ext j; simp [torusMk, QuotientAddGroup.mk_sub]]; simp only [l1Periodize]
        have hdiff : ∀ j : Fin n, ∃ m : ℤ,
            (AddCircle.equivIoc 1 0 (torusMk (x - y₀pi) j)).1 = (x - y₀pi) j + (m : ℝ) :=
          fun j => by
          rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp
            (AddCircle.coe_equivIoc : ((AddCircle.equivIoc 1 0 (torusMk (x - y₀pi) j)).1 :
              UnitAddCircle) = ((x - y₀pi) j : UnitAddCircle))) with ⟨m, hm⟩
          exact ⟨-m, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢; linarith⟩
        choose m hm using hdiff
        simp_rw [show ∀ k : Freq n, (fun j => (AddCircle.equivIoc 1 0 (torusMk (x - y₀pi) j)).1) +
            freqToReal k = x - y₀pi + freqToReal (m + k) from fun k => funext fun j => by
          simp [hm j, freqToReal]; ring]
        exact (Equiv.addLeft m).tsum_eq fun k => ψ (WithLp.toLp 2 (x - y₀pi + freqToReal k))
      rw [Set.indicator_of_mem hxS, heq1, heq2,
        ← (Summable.of_norm h2).tsum_sub (Summable.of_norm h1), ← ofReal_norm]
      have hsub := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_sub_le _ _) (h2.add h1)
      refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsub)).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsub]
      refine tsum_le_tsum fun k => ?_
      have hkS : WithLp.toLp 2 (x + freqToReal k) ∈ S_e := by
        simp only [S_e, Set.mem_ofPred_eq, hy₀_norm]
        refine (show 2 * torusDist y 0 ≤ torusDist (torusMk x) 0 from hxS).trans ?_
        have h0 : torusProj (0 : Fin n → ℝ) = (0 : Torus n) := by ext i; simp [torusProj]
        rw [show torusMk x = torusProj x from rfl, ← h0, torusDist_eq_iInf]
        refine (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩ k).trans_eq ?_
        rw [EuclideanSpace.norm_eq]; congr 1
        exact Finset.sum_congr rfl fun i _ => by simp [freqToReal]
      rw [Set.indicator_of_mem hkS, ofReal_norm,
        show WithLp.toLp 2 (x + freqToReal k) - y₀ = WithLp.toLp 2 (x - y₀pi + freqToReal k) by
          ext i; simp [y₀]; ring]
    · rw [Set.indicator_of_notMem hxS]; exact bot_le
  calc ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
          S_t.indicator (fun t => ‖l1Periodize ψ (t - y) - l1Periodize ψ t‖ₑ) (torusMk x)
      ≤ ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
          ∑' k : Freq n, S_e.indicator (fun z => ‖ψ (z - y₀) - ψ z‖ₑ)
            (WithLp.toLp 2 (x + freqToReal k)) := lintegral_mono_ae hpt
    _ = ∑' k : Freq n, ∫⁻ x in shiftedCube (0 : Fin n → ℝ),
          S_e.indicator (fun z => ‖ψ (z - y₀) - ψ z‖ₑ) (WithLp.toLp 2 (x + freqToReal k)) :=
        lintegral_tsum fun k =>
          ((hdiff_e.aestronglyMeasurable.eNorm.indicator hS_e).comp_quasiMeasurePreserving
            (hmp_to.comp
              (measurePreserving_add_right volume (freqToReal k))).quasiMeasurePreserving).restrict
    _ = ∫⁻ x : Fin n → ℝ, S_e.indicator (fun z => ‖ψ (z - y₀) - ψ z‖ₑ) (WithLp.toLp 2 x) :=
        tsum_setLIntegral_shiftedCube
          (fun x => S_e.indicator (fun z => ‖ψ (z - y₀) - ψ z‖ₑ) (WithLp.toLp 2 x))
    _ = ∫⁻ z : EuclideanSpace ℝ (Fin n), S_e.indicator (fun z => ‖ψ (z - y₀) - ψ z‖ₑ) z :=
        hmp_to.lintegral_comp_emb (piToEucCLE n).toHomeomorph.measurableEmbedding _
private theorem integral_norm_fourierInv_sub_le {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M)
    (h : EuclideanSpace ℝ (Fin n)) :
    ∫ w : EuclideanSpace ℝ (Fin n), ‖𝓕⁻ m₀ (w - h) - 𝓕⁻ m₀ w‖ ≤
      (n : ℝ) * hormanderGradConst n * M * ‖h‖ := by
  let K₀ : EuclideanSpace ℝ (Fin n) → ℂ := 𝓕⁻ m₀
  let g : Fin n → EuclideanSpace ℝ (Fin n) → ℂ := fun j =>
    𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) * m₀ ξ)
  have hg_cont : ∀ j, Continuous (g j) := fun j => by
    rw [show g j = fun x => 𝓕 (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) * m₀ ξ) (-x) from
      funext (fourierInv_eq_fourier_neg _)]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hormanderSymbol_coord_mul hm j).integrable).comp continuous_neg
  have hg_int : ∀ j, Integrable (g j) volume := fun j =>
    integrable_fourierInv_of_hormanderSymbol (hormanderSymbol_coord_mul hm j)
  have hg_bound : ∀ j, ∫ w, ‖g j w‖ ≤ hormanderGradConst n * M := fun j => by
    simpa [fderiv_fourierInv_single hm j] using (integral_norm_fderiv_fourierInv_single_le hm j).2
  have hK₀_int := integrable_fourierInv_of_hormanderSymbol hm
  have hdiff_int := (integrable_comp_sub_right hK₀_int h).sub hK₀_int
  have hpt : ∀ w : EuclideanSpace ℝ (Fin n),
      ‖K₀ (w - h) - K₀ w‖ ≤ ‖h‖ * ∑ j : Fin n, ∫ t in Set.Icc (0 : ℝ) 1, ‖g j (w - t • h)‖ := by
    intro w; let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => w - t • h
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => K₀ (γ s)) (-(∑ j : Fin n, (h j : ℝ) • g j (γ t))) t := fun t _ => by
      have hγ : HasDerivAt γ (-h) t := by
        simpa [one_smul] using ((hasDerivAt_id t).smul_const h).const_sub w
      refine ((differentiable_fourierInv_of_hormanderSymbol hm (γ t)).hasFDerivAt.comp_hasDerivAt
        t hγ).congr_deriv ?_
      have hh : h = ∑ j : Fin n, h j • EuclideanSpace.single j (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      rw [map_neg]; congr 1; conv_lhs => rw [hh, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, fderiv_fourierInv_single hm j]
    have hcont_d : Continuous (fun t : ℝ => -(∑ j : Fin n, (h j : ℝ) • g j (γ t))) :=
      continuous_neg.comp (continuous_finset_sum' Finset.univ fun j _ => by
        dsimp only [γ]; have := hg_cont j; fun_prop)
    rw [show K₀ (w - h) - K₀ w = ∫ t in (0 : ℝ)..1, -(∑ j : Fin n, (h j : ℝ) • g j (γ t)) by
      simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_d.intervalIntegrable 0 1)).symm]
    calc ‖∫ t in (0 : ℝ)..1, -(∑ j : Fin n, (h j : ℝ) • g j (γ t))‖
        ≤ ∫ t in (0 : ℝ)..1, ‖-(∑ j : Fin n, (h j : ℝ) • g j (γ t))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ∑ j : Fin n, ‖h‖ * ‖g j (γ t)‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one (hcont_d.norm.intervalIntegrable 0 1)
            ((continuous_finset_sum' Finset.univ fun j _ => by
              dsimp only [γ]; have := hg_cont j; fun_prop).intervalIntegrable 0 1) fun t _ => ?_
          rw [norm_neg]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le h j) (norm_nonneg _))
      _ = ∑ j : Fin n, ‖h‖ * ∫ t in (0 : ℝ)..1, ‖g j (γ t)‖ := by
          rw [intervalIntegral_finset_sum' _ fun j _ =>
            (by dsimp only [γ]; have := hg_cont j; fun_prop :
              Continuous (fun t : ℝ => ‖h‖ * ‖g j (γ t)‖)).intervalIntegrable 0 1]
          exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      _ = ‖h‖ * ∑ j : Fin n, ∫ t in Set.Icc (0 : ℝ) 1, ‖g j (w - t • h)‖ := by
          rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_of_le zero_le_one,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hprod_int : ∀ j : Fin n, Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ‖g j (p.1 - p.2 • h)‖)
      (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := fun j => by
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ‖g j (p.1 - p.2 • h)‖)
        (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      ((hg_cont j).comp (continuous_fst.sub
        (continuous_snd.smul continuous_const))).norm.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩; rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas.eNorm]
    have hslice : ∀ t : ℝ, ∫⁻ w, ‖‖g j (w - t • h)‖‖ₑ = ∫⁻ w, ‖g j w‖ₑ := fun t => by
      simp_rw [eNorm_norm]
      exact (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (t • h)).lintegral_comp_emb (MeasurableEquiv.subRight (t • h)).measurableEmbedding
        (fun w => ‖g j w‖ₑ)
    simp_rw [hslice, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    exact (hg_int j).2
  have hswap : ∀ j : Fin n, ∫ w : EuclideanSpace ℝ (Fin n),
      (∫ t in Set.Icc (0 : ℝ) 1, ‖g j (w - t • h)‖) = ∫ w, ‖g j w‖ := fun j => by
    rw [integral_integral_swap (hprod_int j)]
    have hslice' : ∀ t : ℝ, ∫ w, ‖g j (w - t • h)‖ = ∫ w, ‖g j w‖ := fun t =>
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (t • h)).integral_comp (MeasurableEquiv.subRight (t • h)).measurableEmbedding
        (fun w => ‖g j w‖)
    simp_rw [hslice', setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  calc ∫ w, ‖K₀ (w - h) - K₀ w‖
      ≤ ∫ w, ‖h‖ * ∑ j : Fin n, ∫ t in Set.Icc (0 : ℝ) 1, ‖g j (w - t • h)‖ :=
        integral_mono hdiff_int.norm ((integrable_finset_sum' Finset.univ fun j _ =>
          (hprod_int j).integral_prod_left).const_mul ‖h‖) hpt
    _ = ‖h‖ * ∑ j : Fin n, ∫ w, ‖g j w‖ := by
        rw [integral_const_mul, integral_finset_sum' _ fun j _ => (hprod_int j).integral_prod_left]
        congr 1; exact Finset.sum_congr rfl fun j _ => hswap j
    _ ≤ ‖h‖ * ∑ _j : Fin n, hormanderGradConst n * M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hg_bound j) (norm_nonneg _)
    _ = (n : ℝ) * hormanderGradConst n * M * ‖h‖ := by simp [Finset.sum_const]; ring
private theorem setIntegral_norm_fourierInv_sub_tail_le {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M)
    {h : EuclideanSpace ℝ (Fin n)} (hh : 0 < ‖h‖) :
    ∫ w in {w : EuclideanSpace ℝ (Fin n) | 2 * ‖h‖ ≤ ‖w‖}, ‖𝓕⁻ m₀ (w - h) - 𝓕⁻ m₀ w‖ ≤
      2 * hormanderKernelConst n * M * ‖h‖ ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2)) := by
  let K₀ : EuclideanSpace ℝ (Fin n) → ℂ := 𝓕⁻ m₀
  let S2 : Set (EuclideanSpace ℝ (Fin n)) := {w | 2 * ‖h‖ ≤ ‖w‖}
  let S1 : Set (EuclideanSpace ℝ (Fin n)) := {w | ‖h‖ ≤ ‖w‖}
  have hK₀_int := integrable_fourierInv_of_hormanderSymbol hm
  have hK₀_shift := integrable_comp_sub_right hK₀_int h
  have htri : ∫ w in S2, ‖K₀ (w - h) - K₀ w‖ ≤
      (∫ w in S2, ‖K₀ (w - h)‖) + ∫ w in S2, ‖K₀ w‖ := by
    rw [← integral_add hK₀_shift.norm.integrableOn hK₀_int.norm.integrableOn]
    exact integral_mono (hK₀_shift.sub hK₀_int).norm.integrableOn
      (hK₀_shift.norm.add hK₀_int.norm).integrableOn fun w => norm_sub_le _ _
  have h2 : ∫ w in S2, ‖K₀ w‖ ≤
      hormanderKernelConst n * M * ‖h‖ ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2)) :=
    (setIntegral_mono_set hK₀_int.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun w hw => by
        simp only [S2, Set.mem_ofPred_eq] at hw ⊢; linarith)).trans
      (setIntegral_norm_fourierInv_tail_le hm hh)
  have h1 : ∫ w in S2, ‖K₀ (w - h)‖ ≤
      hormanderKernelConst n * M * ‖h‖ ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2)) := by
    have hsub : (fun w => w - h) '' S2 ⊆ S1 := by
      rintro _ ⟨w, hw, rfl⟩; simp only [S2, S1, Set.mem_ofPred_eq] at hw ⊢
      linarith [norm_sub_norm_le w h]
    have hpre : (fun w => w - h) ⁻¹' ((fun w => w - h) '' S2) = S2 := by
      ext w; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨z, hz, hzw⟩ => by rwa [← show z = w by simpa using congrArg (· + h) hzw],
        fun hw => ⟨w, hw, rfl⟩⟩
    have hchg := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
      h).setIntegral_preimage_emb (MeasurableEquiv.subRight h).measurableEmbedding
      (fun u => ‖K₀ u‖) ((fun w => w - h) '' S2)
    rw [hpre] at hchg; rw [hchg]
    exact (setIntegral_mono_set hK₀_int.norm.integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub)).trans
      (setIntegral_norm_fourierInv_tail_le hm hh)
  linarith
/-- Uniform Hörmander integral factor `B_n > 0` for Mihlin–Hörmander multipliers on `𝕋ⁿ`. -/
def mhHormanderFactor (n : ℕ) : ℝ :=
  let δ : ℝ := (hormanderOrder n : ℝ) - (n : ℝ) / 2
  rescaledCutoffFactor n (phiBumpBound n) *
    (2 * (n : ℝ) * hormanderGradConst n + 2 * hormanderKernelConst n * (1 - (2 : ℝ) ^ (-δ))⁻¹) + 1
theorem mhHormanderFactor_pos (n : ℕ) : 0 < mhHormanderFactor n := by
  unfold mhHormanderFactor
  have h1 : 0 < 1 - (2 : ℝ) ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_lt_zero.mpr (hormanderOrder_sub_half_pos n)))
  have hB : 0 ≤ phiBumpBound n := (isDyadicBump_phi n).nonneg
  have hF : 0 ≤ rescaledCutoffFactor n (phiBumpBound n) := mul_nonneg (by positivity) hB
  have := (hormanderKernelConst_pos n).le; have := (hormanderGradConst_pos n).le; positivity
/-- Finite dyadic piece `m_j(k) = m(k) φ(2^{-j} k)` on `ℤⁿ`. -/
def mhPieceSymbol {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (j : ℤ) (k : Freq n) : ℂ :=
  m (freqToEuc k) * (phi ((2 : ℝ) ^ (-j) • freqToEuc k) : ℂ)
/-- Finite dyadic truncation `m^{(J)}(k) = ∑_{j = -1}^J m_j(k)` on `ℤⁿ`. -/
def mhTruncSymbol {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (J : ℕ) (k : Freq n) : ℂ :=
  ∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), mhPieceSymbol m j k
/-- Continuous trigonometric-polynomial kernel `K_j` of the `j`-th dyadic piece `m_j`. -/
def mhPieceKernel {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (j : ℤ) : C(Torus n, ℂ) :=
  ∑ k ∈ freqBox n (lpFreqBound j), mhPieceSymbol m j k • UnitAddTorus.mFourier k
/-- Continuous trigonometric-polynomial kernel `K^{(J)} = ∑_{j=-1}^J K_j` of `m^{(J)}`. -/
def mhTruncKernel {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (J : ℕ) : C(Torus n, ℂ) :=
  ∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), mhPieceKernel m j
private theorem mhTruncSymbol_eq_chi_mul {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (J : ℕ)
    {k : Freq n} (hk : k ≠ 0) :
    mhTruncSymbol m J k =
      m (freqToEuc k) * (chi ((2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ)) • freqToEuc k) : ℂ) := by
  have hξ_ge1 : 1 ≤ ‖freqToEuc k‖ := by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, k i ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    exact (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans
      (by simpa [freqToEuc, freqToReal] using PiLp.norm_apply_le (freqToEuc k) i)
  have hIcc : Finset.Icc (-1 : ℤ) (J : ℤ) =
      insert (-1 : ℤ) ((Finset.range (J + 1)).map ⟨Nat.cast, Nat.cast_injective⟩) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ => if hjm1 : j = -1 then Or.inl hjm1 else
      Or.inr ⟨j.toNat, by omega, by omega⟩, by rintro (rfl | ⟨r, hr, rfl⟩) <;> omega⟩
  unfold mhTruncSymbol mhPieceSymbol
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, hIcc, Finset.sum_insert (by simp), Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hchi0 : chi ((2 : ℝ) • freqToEuc k) = 0 := chi_eq_zero_of_norm_ge (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)
  have hm1 : phi ((2 : ℝ) ^ (-(-1 : ℤ)) • freqToEuc k) = chi (freqToEuc k) := by
    rw [neg_neg, zpow_one, phi, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, hchi0, sub_zero]
  rw [hm1, chi_add_sum_phi]
private theorem mhTruncSymbol_zero {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (J : ℕ) :
    mhTruncSymbol m J 0 = 0 := by
  unfold mhTruncSymbol mhPieceSymbol; refine Finset.sum_eq_zero fun j _ => ?_
  have hξ0 : freqToEuc (0 : Freq n) = 0 := by ext i; simp [freqToEuc, freqToReal]
  rw [hξ0, smul_zero, phi_eq_zero_of_norm_le (by rw [norm_zero]; norm_num)]; simp
private theorem mhPieceSymbol_eq_zero_of_notMem {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    {j : ℤ} (hj : -1 ≤ j) {k : Freq n} (hk : k ∉ freqBox n (lpFreqBound j)) :
    mhPieceSymbol m j k = 0 := by
  unfold mhPieceSymbol; suffices h : phi ((2 : ℝ) ^ (-j) • freqToEuc k) = 0 by rw [h]; simp
  by_cases hj0 : 0 ≤ j
  · have hnot : dyadicBump j (freqToEuc k) = 0 := by
      by_contra hne; exact hk (mem_freqBox_of_dyadicBump_ne_zero hne)
    simpa [dyadicBump, show ¬(j < -1) by omega, show j ≠ -1 by omega] using hnot
  · have hjm1 : j = -1 := by omega
    subst hjm1; by_contra hne
    have hlt : ‖(2 : ℝ) ^ (-(-1 : ℤ)) • freqToEuc k‖ < 8 / 3 := by
      by_contra hge; exact hne (phi_eq_zero_of_norm_ge (not_lt.mp hge))
    rw [neg_neg, zpow_one, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hlt
    exact hk (mem_freqBox_iff.mpr fun i => by
      have hi : |(k i : ℝ)| ≤ ‖freqToEuc k‖ := by
        simpa [freqToEuc, freqToReal] using PiLp.norm_apply_le (freqToEuc k) i
      have : |k i| ≤ (2 : ℤ) := by exact_mod_cast (by linarith : |(k i : ℝ)| ≤ 2)
      simpa [lpFreqBound] using this)
private theorem torusFourierCoeff_mhPieceKernel {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    {j : ℤ} (hj : -1 ≤ j) (k : Freq n) :
    torusFourierCoeff n (mhPieceKernel m j) k = mhPieceSymbol m j k := by
  have hsum : (mhPieceKernel m j : Torus n → ℂ) = (∑ r ∈ freqBox n (lpFreqBound j),
      mhPieceSymbol m j r • SmoothPeriodic.fourierChar r).onTorus := by
    ext t; simp only [mhPieceKernel, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply]
    have hfin : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
        (∑ r ∈ S, g r).onTorus t = ∑ r ∈ S, (g r).onTorus t := fun S g => by
      classical induction S using Finset.induction with
      | empty => obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
          SmoothPeriodic.onTorus_add, ContinuousMap.add_apply, ih]
    rw [hfin]; exact Finset.sum_congr rfl fun r _ => by
      rw [SmoothPeriodic.onTorus_smul, SmoothPeriodic.fourierChar_onTorus]; rfl
  rw [hsum]; change (∑ r ∈ freqBox n (lpFreqBound j),
    mhPieceSymbol m j r • SmoothPeriodic.fourierChar r).fourierCoeff k = _
  rw [fourierCoeff_finset_sum_fourierChar]
  by_cases hk : k ∈ freqBox n (lpFreqBound j) <;> simp [hk, mhPieceSymbol_eq_zero_of_notMem m hj]
private theorem torusFourierCoeff_mhTruncKernel {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (J : ℕ) (k : Freq n) : torusFourierCoeff n (mhTruncKernel m J) k = mhTruncSymbol m J k := by
  rw [mhTruncKernel, mhTruncSymbol, torusFourierCoeff]
  simp_rw [ContinuousMap.coe_sum, Finset.sum_apply, Finset.smul_sum]
  rw [integral_finset_sum' (f := fun j t => UnitAddTorus.mFourier (-k) t • mhPieceKernel m j t)
    _ fun j _ => ((UnitAddTorus.mFourier (-k)).continuous.smul
      (mhPieceKernel m j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  exact Finset.sum_congr rfl fun j hj =>
    torusFourierCoeff_mhPieceKernel m (Finset.mem_Icc.mp hj).1 k
private theorem mhPieceKernel_ae_eq_l1Periodize {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) {j : ℤ} (hj : -1 ≤ j) :
    let g := rescaledCutoff m (fun ξ => (phi ξ : ℂ)) j
    let ψ : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun z => (((2 : ℝ) ^ j) ^ n : ℝ) • 𝓕⁻ g ((2 : ℝ) ^ j • z)
    Integrable ψ volume ∧ (mhPieceKernel m j : Torus n → ℂ) =ᵐ[volume] l1Periodize ψ := by
  intro g ψ; have hsym := hormanderSymbol_rescaledCutoff hm (isDyadicBump_phi n) j
  have hK₀_int := integrable_fourierInv_of_hormanderSymbol hsym
  have hr : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hψ_int : Integrable ψ volume := (hK₀_int.comp_smul hr.ne').smul (((2 : ℝ) ^ j) ^ n)
  refine ⟨hψ_int, ?_⟩; have hP := l1Periodize_integrable_and_fourierCoeff hψ_int
  have hK_int : Integrable (mhPieceKernel m j : Torus n → ℂ) volume :=
    (mhPieceKernel m j).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  suffices h0 : (fun t : Torus n => (mhPieceKernel m j : Torus n → ℂ) t - l1Periodize ψ t)
      =ᵐ[volume] 0 by filter_upwards [h0] with t ht; exact sub_eq_zero.mp ht
  refine ae_eq_zero_of_torusFourierCoeff_eq_zero (hK_int.sub hP.1) fun k => ?_
  have hsub : torusFourierCoeff n (fun t => (mhPieceKernel m j : Torus n → ℂ) t -
      l1Periodize ψ t) k =
      torusFourierCoeff n (mhPieceKernel m j) k - torusFourierCoeff n (l1Periodize ψ) k := by
    simp only [torusFourierCoeff, torusMeasure, smul_sub]
    exact integral_sub (integrable_mFourier_smul hK_int k) (integrable_mFourier_smul hP.1 k)
  rw [hsub, torusFourierCoeff_mhPieceKernel m hj k, hP.2 k, sub_eq_zero]
  have hF_ψ : 𝓕 ψ (freqToEuc k) = g ((2 : ℝ) ^ (-j) • freqToEuc k) := by
    rw [Real.fourier_eq']
    have hsmul : ∀ z : EuclideanSpace ℝ (Fin n),
        Complex.exp (↑(-2 * Real.pi * ⟪z, freqToEuc k⟫) * Complex.I) • ψ z =
          (((2 : ℝ) ^ j) ^ n : ℝ) •
            (Complex.exp (↑(-2 * Real.pi * ⟪(2 : ℝ) ^ j • z, (2 : ℝ) ^ (-j) • freqToEuc k⟫) *
              Complex.I) • 𝓕⁻ g ((2 : ℝ) ^ j • z)) := fun z => by
      dsimp only [ψ]
      rw [show ⟪(2 : ℝ) ^ j • z, (2 : ℝ) ^ (-j) • freqToEuc k⟫ = ⟪z, freqToEuc k⟫ by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul], smul_comm]
    simp_rw [hsmul, integral_smul]
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun w : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (↑(-2 * Real.pi * ⟪w, (2 : ℝ) ^ (-j) • freqToEuc k⟫) * Complex.I) • 𝓕⁻ g w)
      ((2 : ℝ) ^ j) (hR := hr.le), finrank_euclideanSpace_fin, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero n hr.ne'), one_smul, ← Real.fourier_eq']
    have hFg_int : Integrable (𝓕 g) volume := by
      rw [show 𝓕 g = fun x => 𝓕⁻ g (-x) from funext fun x => by
        rw [fourierInv_eq_fourier_neg, neg_neg]]; exact hK₀_int.comp_neg
    exact congrFun (hsym.smooth.continuous.fourier_fourierInv_eq hsym.integrable hFg_int) _
  rw [hF_ψ]; dsimp only [g, rescaledCutoff, mhPieceSymbol]
  rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_smul]
/-- Uniform-in-`J` and uniform-in-`y` Hörmander integral bound for `mhTruncKernel m J`. -/
theorem mhTruncKernel_hormander_le {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (J : ℕ) (y : Torus n) (hy : y ≠ 0) :
    ∫ x in {x : Torus n | 2 * torusDist y 0 ≤ torusDist x 0},
      ‖mhTruncKernel m J (x - y) - mhTruncKernel m J x‖ ≤ mhHormanderFactor n * M := by
  let S : Set (Torus n) := {x | 2 * torusDist y 0 ≤ torusDist x 0}
  have hρ_pos : 0 < torusDist y 0 :=
    lt_of_le_of_ne (torusDist_nonneg y 0) (fun h => hy (torusDist_eq_zero.mp h.symm))
  have hpiece_int : ∀ j : ℤ, IntegrableOn (fun x : Torus n =>
      ‖mhPieceKernel m j (x - y) - mhPieceKernel m j x‖) S volume := fun j =>
    ((((mhPieceKernel m j).continuous.comp (continuous_id.sub continuous_const)).sub
      (mhPieceKernel m j).continuous).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hsum_le : ∫ x in S, ‖mhTruncKernel m J (x - y) - mhTruncKernel m J x‖ ≤
      ∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ),
        ∫ x in S, ‖mhPieceKernel m j (x - y) - mhPieceKernel m j x‖ := by
    rw [← integral_finset_sum' _ fun j _ => hpiece_int j]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_finset_sum' _ fun j _ => hpiece_int j) (Eventually.of_forall fun x => ?_)
    simp only [mhTruncKernel, ContinuousMap.coe_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  let M' : ℝ := rescaledCutoffFactor n (phiBumpBound n) * M
  let δ : ℝ := (hormanderOrder n : ℝ) - (n : ℝ) / 2
  have hδ : 0 < δ := hormanderOrder_sub_half_pos n
  have hpiece : ∀ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ),
      ∫ x in S, ‖mhPieceKernel m j (x - y) - mhPieceKernel m j x‖ ≤
        min ((n : ℝ) * hormanderGradConst n * M' * ((2 : ℝ) ^ j * torusDist y 0))
          (2 * hormanderKernelConst n * M' * ((2 : ℝ) ^ j * torusDist y 0) ^ (-δ)) := by
    intro j hj; have hj1 : -1 ≤ j := (Finset.mem_Icc.mp hj).1
    let g := rescaledCutoff m (fun ξ => (phi ξ : ℂ)) j
    have hsym : HormanderSymbol n g M' := hormanderSymbol_rescaledCutoff hm (isDyadicBump_phi n) j
    let ψ : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun z => (((2 : ℝ) ^ j) ^ n : ℝ) • 𝓕⁻ g ((2 : ℝ) ^ j • z)
    obtain ⟨hψ_int, hae⟩ := mhPieceKernel_ae_eq_l1Periodize hm hj1
    obtain ⟨y₀, hy₀_norm, hper_le⟩ := l1Periodize_hormander_le hψ_int y
    have hcongr : ∀ᵐ x ∂(volume.restrict S),
        ‖mhPieceKernel m j (x - y) - mhPieceKernel m j x‖ =
          ‖l1Periodize ψ (x - y) - l1Periodize ψ x‖ := by
      filter_upwards [ae_restrict_of_ae hae,
        ae_restrict_of_ae ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae hae)]
        with x h1 h2; rw [h1, h2]
    rw [integral_congr_ae hcongr]
    refine hper_le.trans ?_; have hr : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
    let h : EuclideanSpace ℝ (Fin n) := (2 : ℝ) ^ j • y₀
    have hh_norm : ‖h‖ = (2 : ℝ) ^ j * torusDist y 0 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, hy₀_norm]
    have hscale : ∫ z in {z : EuclideanSpace ℝ (Fin n) | 2 * ‖y₀‖ ≤ ‖z‖}, ‖ψ (z - y₀) - ψ z‖ =
        ∫ w in {w : EuclideanSpace ℝ (Fin n) | 2 * ‖h‖ ≤ ‖w‖}, ‖𝓕⁻ g (w - h) - 𝓕⁻ g w‖ := by
      have hpt : ∀ z : EuclideanSpace ℝ (Fin n), ‖ψ (z - y₀) - ψ z‖ =
          ((2 : ℝ) ^ j) ^ n * ‖𝓕⁻ g ((2 : ℝ) ^ j • z - h) - 𝓕⁻ g ((2 : ℝ) ^ j • z)‖ := fun z => by
        dsimp only [ψ, h]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le n), smul_sub]
      simp_rw [hpt, integral_const_mul]
      rw [Measure.setIntegral_comp_smul (μ := volume)
        (fun w => ‖𝓕⁻ g (w - h) - 𝓕⁻ g w‖) {z | 2 * ‖y₀‖ ≤ ‖z‖} hr.ne',
        finrank_euclideanSpace_fin, smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le n)),
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr.ne'), one_mul]
      congr 2; ext w; simp only [Set.mem_smul_set, Set.mem_ofPred_eq]
      refine ⟨?_, fun hw => ⟨((2 : ℝ) ^ j)⁻¹ • w, ?_, smul_inv_smul₀ hr.ne' w⟩⟩
      · rintro ⟨z, hz, rfl⟩
        rw [hh_norm, norm_smul, Real.norm_of_nonneg hr.le]; rw [hy₀_norm] at hz; nlinarith
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hy₀_norm]
        rw [hh_norm] at hw; rw [le_inv_mul_iff₀ hr]; linarith
    rw [hscale]
    refine le_min ?_ ((setIntegral_norm_fourierInv_sub_tail_le hsym
      (by rw [hh_norm]; positivity)).trans_eq (by rw [hh_norm]))
    have hK₀_int := integrable_fourierInv_of_hormanderSymbol hsym
    exact ((setIntegral_le_integral ((integrable_comp_sub_right hK₀_int h).sub hK₀_int).norm
      (Eventually.of_forall fun _ => norm_nonneg _)).trans
      (integral_norm_fourierInv_sub_le hsym h)).trans_eq (by rw [hh_norm])
  let j₀ : ℤ := ⌊-(Real.log (torusDist y 0) / Real.log 2)⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hj₀_le : (2 : ℝ) ^ j₀ * torusDist y 0 ≤ 1 := by
    have h2 := Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le (-(Real.log (torusDist y 0)
      / Real.log 2)))
    rw [Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, mul_neg, mul_div_cancel₀ _ hlog2.ne',
      Real.exp_neg, Real.exp_log hρ_pos] at h2
    exact (mul_le_mul_of_nonneg_right h2 hρ_pos.le).trans_eq (inv_mul_cancel₀ hρ_pos.ne')
  have hj₀_gt : 1 < (2 : ℝ) ^ (j₀ + 1) * torusDist y 0 := by
    have h2 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (Int.lt_floor_add_one (-(Real.log (torusDist y 0) / Real.log 2)))
    rw [show (j₀ : ℝ) + 1 = ((j₀ + 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      Real.rpow_def_of_pos zero_lt_two, mul_neg, mul_div_cancel₀ _ hlog2.ne', Real.exp_neg,
      Real.exp_log hρ_pos] at h2
    exact (inv_mul_cancel₀ hρ_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_right h2 hρ_pos)
  classical
  let Slow := (Finset.Icc (-1 : ℤ) (J : ℤ)).filter fun j => j ≤ j₀
  let Shigh := (Finset.Icc (-1 : ℤ) (J : ℤ)).filter fun j => ¬(j ≤ j₀)
  have hM'_nn : 0 ≤ M' := by
    unfold M' rescaledCutoffFactor; have := (isDyadicBump_phi n).nonneg; positivity [hm.nonneg]
  have hlow : ∑ j ∈ Slow, ∫ x in S, ‖mhPieceKernel m j (x - y) - mhPieceKernel m j x‖ ≤
      2 * (n : ℝ) * hormanderGradConst n * M' := by
    calc ∑ j ∈ Slow, ∫ x in S, ‖mhPieceKernel m j (x - y) - mhPieceKernel m j x‖
        ≤ ∑ j ∈ Slow, (n : ℝ) * hormanderGradConst n * M' * (2 : ℝ)⁻¹ ^ (j₀ - j).toNat := by
          refine Finset.sum_le_sum fun j hj =>
            ((hpiece j (Finset.mem_filter.mp hj).1).trans (min_le_left _ _)).trans
              (mul_le_mul_of_nonneg_left ?_ (by have := (hormanderGradConst_pos n).le; positivity))
          have hjj₀ : j ≤ j₀ := (Finset.mem_filter.mp hj).2
          conv_lhs => rw [show j = j₀ - ((j₀ - j).toNat : ℤ) by omega]
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, mul_assoc,
            mul_comm ((2 : ℝ) ^ (j₀ - j).toNat)⁻¹, ← mul_assoc, ← inv_pow]
          exact mul_le_of_le_one_left (by positivity) hj₀_le
      _ ≤ (n : ℝ) * hormanderGradConst n * M' * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k := by
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_
            (by have := (hormanderGradConst_pos n).le; positivity)
          have hinj : Set.InjOn (fun j : ℤ => (j₀ - j).toNat) Slow := fun a ha b hb h => by
            have ha' : a ≤ j₀ := (Finset.mem_filter.mp ha).2
            have hb' : b ≤ j₀ := (Finset.mem_filter.mp hb).2; dsimp only at h; omega
          rw [← Finset.sum_image hinj]
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
            (fun _ _ => by positivity)
      _ = 2 * (n : ℝ) * hormanderGradConst n * M' := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hhigh : ∑ j ∈ Shigh, ∫ x in S, ‖mhPieceKernel m j (x - y) - mhPieceKernel m j x‖ ≤
      2 * hormanderKernelConst n * M' * (1 - (2 : ℝ) ^ (-δ))⁻¹ := by
    let r : ℝ := (2 : ℝ) ^ (-δ); have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
    calc ∑ j ∈ Shigh, ∫ x in S, ‖mhPieceKernel m j (x - y) - mhPieceKernel m j x‖
        ≤ ∑ j ∈ Shigh, 2 * hormanderKernelConst n * M' * r ^ (j - (j₀ + 1)).toNat := by
          refine Finset.sum_le_sum fun j hj =>
            ((hpiece j (Finset.mem_filter.mp hj).1).trans (min_le_right _ _)).trans
              (mul_le_mul_of_nonneg_left ?_
                (by have := (hormanderKernelConst_pos n).le; positivity))
          have hjgt : j₀ + 1 ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
          have hge : (2 : ℝ) ^ (j - (j₀ + 1)).toNat ≤ (2 : ℝ) ^ j * torusDist y 0 := by
            conv_rhs => rw [show j = (j₀ + 1) + ((j - (j₀ + 1)).toNat : ℤ) by omega]
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_right_comm]
            exact le_mul_of_one_le_left (by positivity) hj₀_gt.le
          exact (Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr hδ.le)).trans_eq
            (by rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, mul_comm,
              Real.rpow_mul zero_le_two, Real.rpow_natCast])
      _ ≤ 2 * hormanderKernelConst n * M' * ∑' k : ℕ, r ^ k := by
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_
            (by have := (hormanderKernelConst_pos n).le; positivity)
          have hinj : Set.InjOn (fun j : ℤ => (j - (j₀ + 1)).toNat) Shigh := fun a ha b hb h => by
            have ha' : ¬(a ≤ j₀) := (Finset.mem_filter.mp ha).2
            have hb' : ¬(b ≤ j₀) := (Finset.mem_filter.mp hb).2; dsimp only at h; omega
          rw [← Finset.sum_image hinj]
          exact (summable_geometric_of_lt_one hr_nn hr_lt).sum_le_tsum _
            (fun _ _ => pow_nonneg hr_nn _)
      _ = 2 * hormanderKernelConst n * M' * (1 - (2 : ℝ) ^ (-δ))⁻¹ := by
          rw [tsum_geometric_of_lt_one hr_nn hr_lt]
  have htot := hsum_le.trans (((Finset.sum_filter_add_sum_filter_not _ _ _).symm).le.trans
    (add_le_add hlow hhigh))
  refine htot.trans ?_; unfold mhHormanderFactor M'; nlinarith [hm.nonneg]
theorem norm_mhTruncSymbol_le {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (J : ℕ) (k : Freq n) : ‖mhTruncSymbol m J k‖ ≤ M := by
  by_cases hk : k = 0
  · subst hk; rw [mhTruncSymbol_zero, norm_zero]; exact hm.nonneg
  · have hξ : freqToEuc k ≠ 0 := fun h0 => hk <| funext fun i => by
      simpa [freqToEuc, freqToReal] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h0
    have hm_le : ‖m (freqToEuc k)‖ ≤ M := by
      simpa [norm_iteratedFDeriv_zero] using hm.pointwise_bound (Nat.zero_le _) hξ
    rw [mhTruncSymbol_eq_chi_mul m J hk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (chi_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (chi_le_one _) (norm_nonneg _)).trans (by simpa using hm_le)
/-- `HormanderData n ℂ` for the finite dyadic truncation `m^{(J)}` with `L²` bound `M` and
uniform-in-`J` Hörmander bound `mhHormanderFactor n * M`. -/
def mhTruncHormanderData {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (J : ℕ) : HormanderData n ℂ where
  op := periodicMultiplierL2 (mhTruncSymbol m J) M (norm_mhTruncSymbol_le hm J)
  kernel := mhTruncKernel m J; A := M; B := mhHormanderFactor n * M
  hA := hm.nonneg; hB := mul_nonneg (mhHormanderFactor_pos n).le hm.nonneg
  op_norm_le := norm_periodicMultiplierL2_le hm.nonneg (norm_mhTruncSymbol_le hm J)
  kernel_meas := (mhTruncKernel m J).continuous.aestronglyMeasurable
  kernel_loc_int := fun _ _ =>
    ((mhTruncKernel m J).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  kernel_repr := fun f hf => ae_restrict_of_ae (by
    filter_upwards [periodicMultiplierL2_ae_eq_conv (norm_mhTruncSymbol_le hm J)
      (mhTruncKernel m J) (torusFourierCoeff_mhTruncKernel m J) hf] with x hx
    simpa [smul_eq_mul] using hx)
  hormander_cond := fun y hy => mhTruncKernel_hormander_le hm J y hy
/-! ### Part 3: Full Mihlin–Hörmander operator and Theorem 1.3 -/
/-- Explicit weak-type `(1, 1)` constant `C_n > 0` in Theorem 1.3. -/
def mhWeakConst (n : ℕ) : ℝ := 2 * czWeakConst n * (1 + mhHormanderFactor n) + 2
/-- Explicit strong-type `(p, p)` constant `C_{n,p} > 0` in Theorem 1.3 (`1 < p < ∞`). -/
def mhStrongConst (n : ℕ) (p : ℝ≥0∞) : ℝ := czStrongConst n p * (1 + mhHormanderFactor n) + 1
theorem mhWeakConst_pos (n : ℕ) : 0 < mhWeakConst n :=
  by unfold mhWeakConst; have := czWeakConst_pos n; have := mhHormanderFactor_pos n; positivity
theorem mhStrongConst_pos (n : ℕ) {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤) :
    0 < mhStrongConst n p := by
  unfold mhStrongConst; have := czStrongConst_pos n hp₁ hp_top; have := mhHormanderFactor_pos n
  positivity
/-- Canonical periodic Fourier multiplier operator `T_m : L¹(𝕋ⁿ) → L^{1,∞}(𝕋ⁿ)` associated to
any symbol `m : ℝⁿ → ℂ` bounded on `ℤⁿ`. -/
def periodicMultiplier {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (f : UnitAddTorus (Fin n) → ℂ) : UnitAddTorus (Fin n) → ℂ := by
  classical
  exact if h : (∃ M : ℝ, ∀ k : Freq n, ‖m (freqToEuc k)‖ ≤ M) ∧ Integrable f volume then
    let T := periodicMultiplierL2 (fun k => m (freqToEuc k))
      (Classical.choose h.1) (Classical.choose_spec h.1)
    let idx := Classical.choose (czTrunc_fast_seq h.2)
    fun x => limUnder Filter.atTop fun r : ℕ =>
      (T (((czTrunc_memLp_top h.2.aestronglyMeasurable (idx r)).mono_exponent
        (le_top : (2 : ℝ≥0∞) ≤ ⊤)).toLp (czTrunc f (idx r))) : Torus n → ℂ) x
  else 0
theorem norm_mihlin_on_freq {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M) (k : Freq n) : ‖m (freqToEuc k)‖ ≤ M := by
  by_cases hk : k = 0
  · subst hk; rwa [show freqToEuc (0 : Freq n) = 0 by ext i; simp [freqToEuc, freqToReal]]
  · have hξ : freqToEuc k ≠ 0 := fun h0 => hk <| funext fun i => by
      simpa [freqToEuc, freqToReal] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h0
    simpa [norm_iteratedFDeriv_zero] using hm.pointwise_bound (Nat.zero_le _) hξ
private theorem lp_two_norm_sq {n : ℕ} (u : Lp ℂ 2 (volume : Measure (Torus n))) :
    ‖u‖ ^ 2 = ∫ t : Torus n, ‖(u : Torus n → ℂ) t‖ ^ 2 := by
  rw [Lp.norm_def, MeasureTheory.toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (integral_nonneg fun _ => by positivity), Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one]; simp_rw [Real.rpow_two]
private theorem fatou_distFunc_le {n : ℕ} {u : ℕ → Torus n → ℂ} {v : Torus n → ℂ}
    {lam : ℝ} {B : ℝ≥0∞} (hu : ∀ r, AEStronglyMeasurable (u r) volume)
    (hv : AEStronglyMeasurable v volume)
    (htend : ∀ᵐ x : Torus n, Filter.Tendsto (fun r => u r x) Filter.atTop (𝓝 (v x)))
    (hbd : ∀ r, distFunc volume (u r) lam ≤ B) : distFunc volume v lam ≤ B := by
  let u' : ℕ → Torus n → ℂ := fun r => (hu r).mk (u r); let v' : Torus n → ℂ := hv.mk v
  have hm_u : ∀ r, MeasurableSet {x : Torus n | lam < ‖u' r x‖} := fun r =>
    measurableSet_Ioi.preimage (hu r).stronglyMeasurable_mk.norm.measurable
  have hm_v : MeasurableSet {x : Torus n | lam < ‖v' x‖} :=
    measurableSet_Ioi.preimage hv.stronglyMeasurable_mk.norm.measurable
  rw [distFunc_congr_ae hv.ae_eq_mk, distFunc, ← lintegral_indicator_one hm_v]
  have hle_ae : ∀ᵐ x : Torus n, {x | lam < ‖v' x‖}.indicator (1 : Torus n → ℝ≥0∞) x ≤
      Filter.liminf (fun r => {x | lam < ‖u' r x‖}.indicator (1 : Torus n → ℝ≥0∞) x)
        Filter.atTop := by
    filter_upwards [htend, hv.ae_eq_mk, ae_all_iff.mpr fun r => (hu r).ae_eq_mk] with x hx hvx hux
    by_cases h : lam < ‖v' x‖
    · rw [Set.indicator_of_mem h, Pi.one_apply]; rw [hvx] at hx
      exact (tendsto_const_nhds.congr' (by
        filter_upwards [((hx.congr fun r => hux r).norm).eventually (Ioi_mem_nhds h)] with r hr
        exact (Set.indicator_of_mem hr (1 : Torus n → ℝ≥0∞)).symm)).liminf_eq.ge
    · rw [Set.indicator_of_notMem h]; exact bot_le
  refine (lintegral_mono_ae hle_ae).trans ((lintegral_liminf_le fun r =>
    measurable_const.indicator (hm_u r)).trans
    (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun r => ?_)))
  change ∫⁻ a, {x : Torus n | lam < ‖u' r x‖}.indicator (1 : Torus n → ℝ≥0∞) a ≤ B
  rw [lintegral_indicator_one (hm_u r)]
  exact (distFunc_congr_ae (hu r).ae_eq_mk.symm lam).trans_le (hbd r)
private theorem fatou_eLpNorm_le {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    {u : ℕ → Torus n → ℂ} {v : Torus n → ℂ} {B : ℝ≥0∞}
    (hu : ∀ r, AEStronglyMeasurable (u r) volume) (hv : AEStronglyMeasurable v volume)
    (htend : ∀ᵐ x : Torus n, Filter.Tendsto (fun r => u r x) Filter.atTop (𝓝 (v x)))
    (hbd : ∀ r, eLpNorm (u r) p volume ≤ B) : eLpNorm v p volume ≤ B := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp₁).ne' hp_top.ne
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne hv]
  have hfatou : ∫⁻ x, ‖v x‖ₑ ^ p.toReal ≤
      Filter.liminf (fun r => ∫⁻ x, ‖u r x‖ₑ ^ p.toReal) Filter.atTop := by
    rw [lintegral_congr_ae (htend.mono fun x hx => ((ENNReal.continuous_rpow_const.tendsto _).comp
      (continuous_eNorm.tendsto _ |>.comp hx)).liminf_eq.symm)]
    exact lintegral_liminf_le' fun r => (hu r).eNorm.pow_const p.toReal
  have hlim : Filter.liminf (fun r => ∫⁻ x, ‖u r x‖ₑ ^ p.toReal) Filter.atTop ≤ B ^ p.toReal :=
    Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun r => by
      have hr := hbd r
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne (hu r)]
        at hr
      have h2 := ENNReal.rpow_le_rpow hr hp_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h2)
  exact (ENNReal.rpow_le_rpow (hfatou.trans hlim) (by positivity)).trans_eq (by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one])
private theorem distFunc_le_L2_sq {n : ℕ} (u : Lp ℂ 2 (volume : Measure (Torus n)))
    {ε : ℝ} (hε : 0 < ε) :
    distFunc volume (u : Torus n → ℂ) ε ≤ ENNReal.ofReal ((‖u‖ / ε) ^ 2) := by
  refine (distFunc_le_chebyshev (p := 2) (by norm_num) (by norm_num) hε
    (f := (u : Torus n → ℂ)) (μ := volume)).trans_eq ?_
  rw [ENNReal.toReal_ofNat, Lp.norm_def, ENNReal.rpow_two,
    ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg hε.le),
    ENNReal.ofReal_div_of_pos hε, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
private theorem exists_subseq_ae_tendsto_of_tendsto_L2 {n : ℕ}
    {u : ℕ → Lp ℂ 2 (volume : Measure (Torus n))} {v : Lp ℂ 2 (volume : Measure (Torus n))}
    (htend : Filter.Tendsto u Filter.atTop (𝓝 v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x : Torus n,
      Filter.Tendsto (fun r => (u (φ r) : Torus n → ℂ) x) Filter.atTop
        (𝓝 ((v : Torus n → ℂ) x)) := by
  have hex : ∀ k N : ℕ, ∃ m ≥ N, ‖u m - v‖ ≤ (2 : ℝ)⁻¹ ^ (2 * k) := fun k N => by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ((2 : ℝ)⁻¹ ^ (2 * k)) (by positivity)
    exact ⟨max M N, le_max_right _ _, by simpa [dist_eq_norm] using (hM _ (le_max_left _ _)).le⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0)) fun k prev =>
    Classical.choose (hex (k + 1) (prev + 1))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (Classical.choose_spec (hex (k + 1) (φ k + 1))).1
  have hnorm : ∀ k : ℕ, ‖u (φ k) - v‖ ≤ (2 : ℝ)⁻¹ ^ (2 * k) := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ k => exact (Classical.choose_spec (hex (k + 1) (φ k + 1))).2
  let E : ℕ → Set (Torus n) := fun r =>
    {x | (2 : ℝ)⁻¹ ^ r < ‖(u (φ r) : Torus n → ℂ) x - (v : Torus n → ℂ) x‖}
  have hvol_E : ∀ r : ℕ, volume (E r) ≤ ENNReal.ofReal (1 * ((4 : ℝ)⁻¹) ^ r) := fun r => by
    rw [one_mul, show volume (E r) = distFunc volume ((u (φ r) - v : Lp ℂ 2 volume) : Torus n → ℂ)
      ((2 : ℝ)⁻¹ ^ r) from distFunc_congr_ae (Lp.coeFn_sub (u (φ r)) v).symm _]
    calc distFunc volume _ ((2 : ℝ)⁻¹ ^ r)
        ≤ ENNReal.ofReal ((‖u (φ r) - v‖ / (2 : ℝ)⁻¹ ^ r) ^ 2) :=
          distFunc_le_L2_sq _ (by positivity)
      _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (2 * r) / (2 : ℝ)⁻¹ ^ r) ^ 2) :=
          ENNReal.ofReal_le_ofReal (by gcongr; exact hnorm r)
      _ = ENNReal.ofReal (((4 : ℝ)⁻¹) ^ r) := by
          congr 1; rw [show (2 : ℝ)⁻¹ ^ (2 * r) = (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ r by
            rw [← pow_add, two_mul], mul_div_cancel_right₀ _ (by positivity), ← pow_mul,
            mul_comm, pow_mul]; norm_num
  refine ⟨φ, hmono, ?_⟩
  filter_upwards [borel_cantelli_geom zero_le_one (by norm_num) (by norm_num) hvol_E] with x hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hx.mono fun r hr => not_lt.mp hr)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
private theorem mhTrunc_tendsto_L2 {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : m 0 = 0)
    (f : Lp ℂ 2 (volume : Measure (Torus n))) :
    Filter.Tendsto (fun J : ℕ =>
      periodicMultiplierL2 (mhTruncSymbol m J) M (norm_mhTruncSymbol_le hm J) f)
      Filter.atTop (𝓝 (periodicMultiplierL2 (fun k => m (freqToEuc k)) M
        (norm_mihlin_on_freq hm (by simp [hm0, hm.nonneg])) f)) := by
  let T := periodicMultiplierL2 (fun k => m (freqToEuc k)) M
    (norm_mihlin_on_freq hm (by simp [hm0, hm.nonneg]))
  let TJ : ℕ → Lp ℂ 2 volume := fun J =>
    periodicMultiplierL2 (mhTruncSymbol m J) M (norm_mhTruncSymbol_le hm J) f
  rw [Metric.tendsto_atTop]; intro ε hε
  have hnorm_diff : ∀ J : ℕ, ‖TJ J - T f‖ ^ 2 = ∑' k : Freq n,
      ‖(mhTruncSymbol m J k - m (freqToEuc k)) * torusFourierCoeff n (f : Torus n → ℂ) k‖ ^ 2 :=
    fun J => by
      rw [lp_two_norm_sq, ← (hasSum_sq_torusFourierCoeff (TJ J - T f)).tsum_eq]
      refine tsum_congr fun k => ?_; congr 2
      rw [← torusFourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply, torusFourierBasis_repr,
        torusFourierBasis_repr, torusFourierCoeff_periodicMultiplierL2,
        torusFourierCoeff_periodicMultiplierL2, sub_mul]
  have htend_sq : Filter.Tendsto (fun J : ℕ => ‖TJ J - T f‖ ^ 2) Filter.atTop (𝓝 0) := by
    simp_rw [hnorm_diff]
    simpa only [tsum_zero] using (tendsto_tsum_of_dominated_convergence
      ((hasSum_sq_torusFourierCoeff f).summable.mul_left ((2 * M) ^ 2)) (fun k => by
        by_cases hk : k = 0
        · subst hk; refine tendsto_atTop_of_eventually_const (i₀ := 0) fun J _ => ?_
          have hξ0 : freqToEuc (0 : Freq n) = 0 := by ext i; simp [freqToEuc, freqToReal]
          rw [mhTruncSymbol_zero, hξ0, hm0]; simp
        · obtain ⟨J₀, hJ₀'⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖freqToEuc k‖)
          have hJ₀ : (4 / 3 : ℝ) * ‖freqToEuc k‖ < (2 : ℝ) ^ J₀ :=
            hJ₀'.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := J₀)))
          refine tendsto_atTop_of_eventually_const (i₀ := J₀) fun J hJ => ?_
          rw [mhTruncSymbol_eq_chi_mul m J hk, chi_eq_one_of_norm_le ?_, Complex.ofReal_one,
            mul_one, sub_self, zero_mul, norm_zero, zero_pow two_ne_zero]
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
            zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity)]
          have : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith)
      (Eventually.of_forall fun J k => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 := norm_mhTruncSymbol_le hm J k
        have h2 := norm_mihlin_on_freq hm (by simp [hm0, hm.nonneg]) k
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2) :
      Filter.Tendsto _ Filter.atTop (𝓝 (∑' _ : Freq n, (0 : ℝ))))
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_sq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨K, fun J hJ => ?_⟩
  have h1 := hK J hJ; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [dist_eq_norm]; nlinarith [norm_nonneg (TJ J - T f)]
private theorem mh_zero_L2_bounds {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : m 0 = 0) :
    let T := periodicMultiplierL2 (fun k => m (freqToEuc k)) M
      (norm_mihlin_on_freq hm (by simp [hm0, hm.nonneg]))
    (∀ (f : Torus n → ℂ) (hf : MemLp f 2 volume) (lam : ℝ), 0 < lam →
      distFunc volume (T (hf.toLp f) : Torus n → ℂ) lam ≤
        ENNReal.ofReal (czWeakConst n * (1 + mhHormanderFactor n) * M * (∫ y, ‖f y‖) / lam)) ∧
    (∀ (p : ℝ≥0∞), 1 < p → p < ⊤ → ∀ (f : Torus n → ℂ) (hf2 : MemLp f 2 volume),
      eLpNorm (T (hf2.toLp f) : Torus n → ℂ) p volume ≤
        ENNReal.ofReal (czStrongConst n p * (1 + mhHormanderFactor n) * M) *
          eLpNorm f p volume) := by
  intro T; refine ⟨fun f hf lam hlam => ?_, fun p hp₁ hp_top f hf2 => ?_⟩
  · obtain ⟨φ, _, hae⟩ :=
      exists_subseq_ae_tendsto_of_tendsto_L2 (mhTrunc_tendsto_L2 hm hm0 (hf.toLp f))
    refine fatou_distFunc_le (fun _ => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      hae fun r => ?_
    simpa [mhTruncHormanderData, HormanderData.eval,
      show M + mhHormanderFactor n * M = (1 + mhHormanderFactor n) * M by ring, mul_assoc] using
      cz_weak_one_of_memLp_two (mhTruncHormanderData hm (φ r)) hf hlam
  · obtain ⟨φ, _, hae⟩ :=
      exists_subseq_ae_tendsto_of_tendsto_L2 (mhTrunc_tendsto_L2 hm hm0 (hf2.toLp f))
    refine fatou_eLpNorm_le hp₁ hp_top (fun _ => Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) hae fun r => ?_
    by_cases hfp : MemLp f p volume
    · have hbd :=
        ((thm_calderon_zygmund n ℂ).2.2 (mhTruncHormanderData hm (φ r)) p hp₁ hp_top).2.2 f hfp
      rw [eLpNorm_congr_ae (czExtend_ae_eq_op (mhTruncHormanderData hm (φ r)) hf2)] at hbd
      simpa [mhTruncHormanderData, HormanderData.eval,
        show M + mhHormanderFactor n * M = (1 + mhHormanderFactor n) * M by ring, mul_assoc] using
        hbd
    · have htop : eLpNorm f p volume = ⊤ := by by_contra hne; exact hfp (lt_top_iff_ne_top.mpr hne)
      by_cases hM_pos : M = 0
      · subst hM_pos
        have hop0 : (mhTruncHormanderData hm (φ r)).op = 0 := norm_le_zero_iff.mp
          (by simpa [mhTruncHormanderData] using (mhTruncHormanderData hm (φ r)).op_norm_le)
        rw [show periodicMultiplierL2 (mhTruncSymbol m (φ r)) 0 (norm_mhTruncSymbol_le hm (φ r)) =
          (mhTruncHormanderData hm (φ r)).op from rfl, hop0, zero_apply,
          eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume), eLpNorm_zero]; exact bot_le
      · have hpos : (0 : ℝ) < czStrongConst n p * (1 + mhHormanderFactor n) * M :=
          mul_pos (mul_pos (czStrongConst_pos n hp₁ hp_top) (by linarith [mhHormanderFactor_pos n]))
            (lt_of_le_of_ne hm.nonneg (Ne.symm hM_pos))
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']; exact le_top
private theorem mh_full_L2_bounds {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M) :
    let T := periodicMultiplierL2 (fun k => m (freqToEuc k)) M (norm_mihlin_on_freq hm hm0)
    (∀ (g : Torus n → ℂ) (hg : MemLp g 2 volume) {lam : ℝ}, 0 < lam →
      distFunc volume (T (hg.toLp g) : Torus n → ℂ) lam ≤
        ENNReal.ofReal (mhWeakConst n * M * (∫ y, ‖g y‖) / lam)) ∧
    (∀ {p : ℝ≥0∞}, 1 < p → p < ⊤ → ∀ (g : Torus n → ℂ) (hg : MemLp g 2 volume),
      eLpNorm (T (hg.toLp g) : Torus n → ℂ) p volume ≤
        ENNReal.ofReal (mhStrongConst n p * M) * eLpNorm g p volume) := by
  intro T; let m₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => if ξ = 0 then 0 else m ξ
  have hm₀ : IsMihlinHormander n m₀ M := by
    refine ⟨hm.nonneg, hm.smooth.congr fun ξ hξ => by
      simp [m₀, Set.mem_compl_singleton_iff.mp hξ], fun k hk R hR ξ h1 h2 => ?_⟩
    have hξ : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
    have hev : m₀ =ᶠ[𝓝 ξ] m := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with z hz
      simp [m₀, Set.mem_compl_singleton_iff.mp hz]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]; exact hm.annulus_bound k hk R hR ξ h1 h2
  have hm₀0 : m₀ 0 = 0 := by simp [m₀]
  let T₀ := periodicMultiplierL2 (fun k => m₀ (freqToEuc k)) M
    (norm_mihlin_on_freq hm₀ (by simp [hm₀0, hm.nonneg]))
  have hT_split : ∀ g : Lp ℂ 2 (volume : Measure (Torus n)),
      (T g : Torus n → ℂ) =ᵐ[volume]
        fun x => m 0 * (∫ y, (g : Torus n → ℂ) y) + (T₀ g : Torus n → ℂ) x := fun g => by
    let c : Lp ℂ 2 (volume : Measure (Torus n)) :=
      (m 0 * (∫ y, (g : Torus n → ℂ) y)) • torusFourierLp n (0 : Freq n)
    have heq_Lp : T g = c + T₀ g := by
      apply (torusFourierBasis n).repr.injective; ext k
      rw [map_add, lp.coeFn_add, Pi.add_apply, torusFourierBasis_repr, torusFourierBasis_repr,
        torusFourierBasis_repr, torusFourierCoeff_periodicMultiplierL2,
        torusFourierCoeff_periodicMultiplierL2]
      have hc : torusFourierCoeff n (c : Torus n → ℂ) k =
          if k = 0 then m 0 * (∫ y, (g : Torus n → ℂ) y) else 0 := by
        rw [← torusFourierBasis_repr]; simp only [c, map_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, ← coe_torusFourierBasis, HilbertBasis.repr_self, lp.single_apply]
        by_cases hk : k = 0 <;> simp [hk]
      rw [hc]; by_cases hk : k = 0
      · subst hk; have hξ0 : freqToEuc (0 : Freq n) = 0 := by ext i; simp [freqToEuc, freqToReal]
        have hcoeff0 : torusFourierCoeff n (g : Torus n → ℂ) 0 = ∫ y, (g : Torus n → ℂ) y := by
          simp [torusFourierCoeff, torusMeasure, UnitAddTorus.mFourier]
        simp [hξ0, hm₀0, hcoeff0]
      · have hξ : freqToEuc k ≠ 0 := fun h0 => hk <| funext fun i => by
          simpa [freqToEuc, freqToReal] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h0
        simp [hk, m₀, hξ]
    rw [heq_Lp]; filter_upwards [Lp.coeFn_add c (T₀ g), Lp.coeFn_smul (m 0 * ∫ y,
      (g : Torus n → ℂ) y) (torusFourierLp n (0 : Freq n)), coeFn_torusFourierLp n (0 : Freq n)]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul]; simp [UnitAddTorus.mFourier]
  have h0 := mh_zero_L2_bounds hm₀ hm₀0
  refine ⟨fun g hg lam hlam => ?_, fun {p} hp₁ hp_top g hg => ?_⟩
  · have hsplit : ∀ᵐ x : Torus n, ‖(T (hg.toLp g) : Torus n → ℂ) x‖ ≤
        ‖m 0 * (∫ y, (hg.toLp g : Torus n → ℂ) y)‖ + ‖(T₀ (hg.toLp g) : Torus n → ℂ) x‖ :=
      (hT_split (hg.toLp g)).mono fun _ hx => by rw [hx]; exact norm_add_le _ _
    have hconst : distFunc volume (fun _ : Torus n => m 0 * ∫ y, (hg.toLp g : Torus n → ℂ) y)
        (lam / 2) ≤ ENNReal.ofReal (2 * M * (∫ y, ‖g y‖) / lam) := by
      have hnorm_c : ‖m 0 * ∫ y, (hg.toLp g : Torus n → ℂ) y‖ ≤ M * ∫ y, ‖g y‖ := by
        rw [norm_mul, integral_congr_ae hg.coeFn_toLp]
        exact mul_le_mul hm0 (norm_integral_le_integral_norm _) (norm_nonneg _) hm.nonneg
      by_cases hgt : lam / 2 < ‖m 0 * ∫ y, (hg.toLp g : Torus n → ℂ) y‖
      · refine ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_div hlam).mpr (by linarith))
      · rw [distFunc, show {x : Torus n | lam / 2 < ‖m 0 * ∫ y, (hg.toLp g : Torus n → ℂ) y‖} = ∅
          from by ext _; simpa [Set.mem_ofPred_eq] using hgt, measure_empty]; exact bot_le
    calc distFunc volume (T (hg.toLp g) : Torus n → ℂ) lam
        ≤ ENNReal.ofReal (2 * M * (∫ y, ‖g y‖) / lam) + ENNReal.ofReal (czWeakConst n *
            (1 + mhHormanderFactor n) * M * (∫ y, ‖g y‖) / (lam / 2)) :=
          (distFunc_add_half_le hsplit lam).trans
            (add_le_add hconst (h0.1 g hg (lam / 2) (half_pos hlam)))
      _ = ENNReal.ofReal (mhWeakConst n * M * (∫ y, ‖g y‖) / lam) := by
          have := (czWeakConst_pos n).le; have := (mhHormanderFactor_pos n).le; have := hm.nonneg
          have : 0 ≤ ∫ y, ‖g y‖ := integral_nonneg fun _ => norm_nonneg _
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; unfold mhWeakConst; field_simp; ring
  · have hc_le : eLpNorm (fun _ : Torus n => m 0 * ∫ y, (hg.toLp g : Torus n → ℂ) y) p volume ≤
        ENNReal.ofReal M * eLpNorm g p volume := by
      rw [eLpNorm_const _ (lt_trans zero_lt_one hp₁).ne' (NeZero.ne volume), measure_univ,
        ENNReal.one_rpow, mul_one, ← ofReal_norm, norm_mul, integral_congr_ae hg.coeFn_toLp]
      calc ENNReal.ofReal (‖m 0‖ * ‖∫ y, g y‖)
          ≤ ENNReal.ofReal (M * ∫ y, ‖g y‖) := ENNReal.ofReal_le_ofReal
            (mul_le_mul hm0 (norm_integral_le_integral_norm _) (norm_nonneg _) hm.nonneg)
        _ = ENNReal.ofReal M * eLpNorm g 1 volume := by
            rw [ENNReal.ofReal_mul hm.nonneg, ofReal_integral_norm_eq_lintegral_eNorm
              (memLp_one_iff_integrable.mp (hg.mono_exponent one_le_two)),
              eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
        _ ≤ ENNReal.ofReal M * eLpNorm g p volume := by
            gcongr; exact eLpNorm_le_eLpNorm_of_exponent_le hp₁.le
    rw [eLpNorm_congr_ae (hT_split (hg.toLp g))]
    calc eLpNorm (fun x => m 0 * (∫ y, (hg.toLp g : Torus n → ℂ) y) +
          (T₀ (hg.toLp g) : Torus n → ℂ) x) p volume
        ≤ ENNReal.ofReal M * eLpNorm g p volume + ENNReal.ofReal (czStrongConst n p *
            (1 + mhHormanderFactor n) * M) * eLpNorm g p volume :=
          (eLpNorm_add_le hp₁.le).trans (add_le_add hc_le (h0.2 p hp₁ hp_top g hg))
      _ = ENNReal.ofReal (mhStrongConst n p * M) * eLpNorm g p volume := by
          have := (czStrongConst_pos n hp₁ hp_top).le; have := (mhHormanderFactor_pos n).le
          have := hm.nonneg; rw [← add_mul, ← ENNReal.ofReal_add hm.nonneg (by positivity)]
          congr 2; unfold mhStrongConst; ring
private theorem periodicMultiplier_ae_tendsto_trunc {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ}
    {M : ℝ} (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M)
    {f : Torus n → ℂ} (hf : Integrable f volume) :
    let T := periodicMultiplierL2 (fun k => m (freqToEuc k)) M (norm_mihlin_on_freq hm hm0)
    let idx := Classical.choose (czTrunc_fast_seq hf)
    ∀ᵐ x : Torus n, Filter.Tendsto (fun r : ℕ =>
      (T (((czTrunc_memLp_top hf.aestronglyMeasurable (idx r)).mono_exponent
        (le_top : (2 : ℝ≥0∞) ≤ ⊤)).toLp (czTrunc f (idx r))) : Torus n → ℂ) x)
      Filter.atTop (𝓝 (periodicMultiplier m f x)) := by
  classical
  have hbdd : ∃ M' : ℝ, ∀ k : Freq n, ‖m (freqToEuc k)‖ ≤ M' := ⟨M, norm_mihlin_on_freq hm hm0⟩
  let T := periodicMultiplierL2 (fun k => m (freqToEuc k)) M (norm_mihlin_on_freq hm hm0)
  let idx := Classical.choose (czTrunc_fast_seq hf)
  have hidx := Classical.choose_spec (czTrunc_fast_seq hf)
  let u : ℕ → Lp ℂ 2 (volume : Measure (Torus n)) := fun r =>
    T (((czTrunc_memLp_top hf.aestronglyMeasurable (idx r)).mono_exponent
      (le_top : (2 : ℝ≥0∞) ≤ ⊤)).toLp (czTrunc f (idx r)))
  let E : ℕ → Set (Torus n) := fun r =>
    {x | (2 : ℝ)⁻¹ ^ r < ‖(u (r + 1) : Torus n → ℂ) x - (u r : Torus n → ℂ) x‖}
  have hvol_E : ∀ r : ℕ, volume (E r) ≤ ENNReal.ofReal (2 * mhWeakConst n * M * (2 : ℝ)⁻¹ ^ r) :=
    fun r => by
      let g_r : Torus n → ℂ := czTrunc f (idx (r + 1)) - czTrunc f (idx r)
      have hg_r : MemLp g_r 2 volume := ((czTrunc_memLp_top hf.aestronglyMeasurable
        (idx (r + 1))).sub (czTrunc_memLp_top hf.aestronglyMeasurable (idx r))).mono_exponent
        (le_top : (2 : ℝ≥0∞) ≤ ⊤)
      have hae_eq : (fun x => (u (r + 1) : Torus n → ℂ) x - (u r : Torus n → ℂ) x) =ᵐ[volume]
          (T (hg_r.toLp g_r) : Torus n → ℂ) := by
        rw [← show u (r + 1) - u r = T (hg_r.toLp g_r) from by
          dsimp [u]; rw [← map_sub, ← MemLp.toLp_sub]]; exact (Lp.coeFn_sub _ _).symm
      have hg_l1 : ∫ x, ‖g_r x‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (2 * r) := by
        have hi1 : Integrable (fun x => ‖f x - czTrunc f (idx (r + 1)) x‖) volume :=
          (hf.sub (memLp_one_iff_integrable.mp
            ((czTrunc_memLp_top hf.aestronglyMeasurable (idx (r + 1))).mono_exponent le_top))).norm
        have hi2 : Integrable (fun x => ‖f x - czTrunc f (idx r) x‖) volume :=
          (hf.sub (memLp_one_iff_integrable.mp
            ((czTrunc_memLp_top hf.aestronglyMeasurable (idx r)).mono_exponent le_top))).norm
        have htri : ∫ x, ‖g_r x‖ ≤ (∫ x, ‖f x - czTrunc f (idx (r + 1)) x‖) +
            ∫ x, ‖f x - czTrunc f (idx r) x‖ := by
          rw [← integral_add hi1 hi2]
          refine integral_mono (memLp_one_iff_integrable.mp (hg_r.mono_exponent one_le_two)).norm
            (hi1.add hi2) fun x => ?_
          rw [show g_r x = (f x - czTrunc f (idx r) x) - (f x - czTrunc f (idx (r + 1)) x) by
            dsimp [g_r]; ring]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
        have hnext : (2 : ℝ)⁻¹ ^ (2 * (r + 1)) ≤ (2 : ℝ)⁻¹ ^ (2 * r) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [hidx (r + 1), hidx r]
      rw [show volume (E r) = distFunc volume (T (hg_r.toLp g_r) : Torus n → ℂ) ((2 : ℝ)⁻¹ ^ r)
        from distFunc_congr_ae hae_eq _]
      refine ((mh_full_L2_bounds hm hm0).1 g_r hg_r (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have := hm.nonneg; have := (mhWeakConst_pos n).le
      calc mhWeakConst n * M * (∫ x, ‖g_r x‖) / (2 : ℝ)⁻¹ ^ r
          ≤ mhWeakConst n * M * (2 * (2 : ℝ)⁻¹ ^ (2 * r)) / (2 : ℝ)⁻¹ ^ r := by gcongr
        _ = 2 * mhWeakConst n * M * (2 : ℝ)⁻¹ ^ r := by
            rw [show (2 : ℝ)⁻¹ ^ (2 * r) = (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ r by
              rw [← pow_add, two_mul]]
            have : (2 : ℝ)⁻¹ ^ r ≠ 0 := by positivity
            field_simp
  have hT_eq : T = periodicMultiplierL2 (fun k => m (freqToEuc k))
      (Classical.choose hbdd) (Classical.choose_spec hbdd) :=
    periodicMultiplierL2_congr _ _ fun _ => rfl
  have hbc : 0 ≤ 2 * mhWeakConst n * M := by
    have := hm.nonneg; have := (mhWeakConst_pos n).le; positivity
  filter_upwards [borel_cantelli_geom hbc (by norm_num) (by norm_num) hvol_E] with x hx
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hx
  have hcauchy : CauchySeq (fun r : ℕ => (u r : Torus n → ℂ) x) := by
    have hc_shift := cauchySeq_of_le_geometric (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ ^ K) (by norm_num)
      (f := fun r : ℕ => (u (r + K) : Torus n → ℂ) x) fun r => by
        have h : ‖(u (r + K + 1) : Torus n → ℂ) x - (u (r + K) : Torus n → ℂ) x‖ ≤
            (2 : ℝ)⁻¹ ^ (r + K) := not_lt.mp (hK (r + K) (Nat.le_add_left K r))
        rw [dist_comm, dist_eq_norm, show r + 1 + K = r + K + 1 by omega]
        simpa [pow_add, mul_comm] using h
    rw [Metric.cauchySeq_iff] at hc_shift ⊢; intro ε hε; obtain ⟨N, hN⟩ := hc_shift ε hε
    refine ⟨N + K, fun a ha b hb => ?_⟩; have h1 := hN (a - K) (by omega) (b - K) (by omega)
    rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_left K N) ha),
      Nat.sub_add_cancel (le_trans (Nat.le_add_left K N) hb)] at h1
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [show periodicMultiplier m f x = y by
    simp only [periodicMultiplier, hbdd, hf, and_self, ↓reduceDIte, ← hT_eq]; exact hy.limUnder_eq]
theorem periodicMultiplier_aestronglyMeasurable {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ}
    {M : ℝ} (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume) :
    AEStronglyMeasurable (periodicMultiplier m f) volume :=
  aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun _ => Lp.aestronglyMeasurable _)
    (periodicMultiplier_ae_tendsto_trunc hm hm0 hf)
/-- On `L²(𝕋ⁿ)`, `periodicMultiplier m f` agrees a.e. with `periodicMultiplierL2`. -/
theorem periodicMultiplier_ae_eq_L2 {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : MemLp f 2 volume) :
    periodicMultiplier m f =ᵐ[volume]
      (periodicMultiplierL2 (fun k => m (freqToEuc k)) M (norm_mihlin_on_freq hm hm0)
        (hf.toLp f) : Torus n → ℂ) := by
  classical
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)
  let T := periodicMultiplierL2 (fun k => m (freqToEuc k)) M (norm_mihlin_on_freq hm hm0)
  let idx := Classical.choose (czTrunc_fast_seq hf1)
  have hidx := Classical.choose_spec (czTrunc_fast_seq hf1)
  let gLp : ℕ → Lp ℂ 2 (volume : Measure (Torus n)) := fun r =>
    ((czTrunc_memLp_top hf1.aestronglyMeasurable (idx r)).mono_exponent
      (le_top : (2 : ℝ≥0∞) ≤ ⊤)).toLp (czTrunc f (idx r))
  have hae_g : ∀ᵐ x : Torus n, Filter.Tendsto (fun r => czTrunc f (idx r) x) Filter.atTop
      (𝓝 (f x)) := by
    let E : ℕ → Set (Torus n) := fun r => {x | (2 : ℝ)⁻¹ ^ r < ‖f x - czTrunc f (idx r) x‖}
    have hvol : ∀ r : ℕ, volume (E r) ≤ ENNReal.ofReal (1 * (2 : ℝ)⁻¹ ^ r) := fun r => by
      rw [one_mul]
      have hd := distFunc_le_chebyshev (p := 1) one_ne_zero ENNReal.one_ne_top
        (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r)
        (f := fun x => f x - czTrunc f (idx r) x) (μ := volume)
      have hint_d : Integrable (fun x => f x - czTrunc f (idx r) x) volume :=
        hf1.sub (memLp_one_iff_integrable.mp
          ((czTrunc_memLp_top hf1.aestronglyMeasurable (idx r)).mono_exponent le_top))
      calc volume (E r)
          ≤ eLpNorm (fun x => f x - czTrunc f (idx r) x) 1 volume /
              ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) := by simpa [E, distFunc] using hd
        _ = ENNReal.ofReal ((∫ x, ‖f x - czTrunc f (idx r) x‖) / (2 : ℝ)⁻¹ ^ r) := by
            rw [eLpNorm_one_eq_lintegral_eNorm hint_d.aestronglyMeasurable,
              ← ofReal_integral_norm_eq_lintegral_eNorm hint_d,
              ENNReal.ofReal_div_of_pos (by positivity)]
        _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * r) / (2 : ℝ)⁻¹ ^ r) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hidx r) (by positivity))
        _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) := by
            congr 1; rw [show (2 : ℝ)⁻¹ ^ (2 * r) = (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ r by
              rw [← pow_add, two_mul], mul_div_cancel_right₀ _ (by positivity)]
    filter_upwards [borel_cantelli_geom zero_le_one (by norm_num) (by norm_num) hvol] with x hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hx.mono fun r hr => by rw [norm_sub_rev]; exact not_lt.mp hr)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hL2 : Filter.Tendsto gLp Filter.atTop (𝓝 (hf.toLp f)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hsq_tend : Filter.Tendsto (fun r => ∫ x : Torus n, ‖czTrunc f (idx r) x - f x‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : Torus n, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f x‖ ^ 2)
        (fun r => ((czTrunc_memLp_top hf1.aestronglyMeasurable
          (idx r)).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2)
        ((hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
          (Eventually.of_forall fun x => by simp) |>.const_mul 4)
        (fun r => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : ‖czTrunc f (idx r) x - f x‖ ≤ 2 * ‖f x‖ :=
            (norm_sub_le _ _).trans (by linarith [czTrunc_norm_le_self f (idx r) x])
          nlinarith [norm_nonneg (czTrunc f (idx r) x - f x), norm_nonneg (f x)])
        (hae_g.mono fun x hx => by
          simpa using ((hx.sub (tendsto_const_nhds (x := f x))).norm).pow 2)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq_tend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun r hr => ?_⟩
    have hdist_sq : ‖gLp r - hf.toLp f‖ ^ 2 = ∫ x : Torus n, ‖czTrunc f (idx r) x - f x‖ ^ 2 := by
      rw [lp_two_norm_sq]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (gLp r) (hf.toLp f),
        ((czTrunc_memLp_top hf1.aestronglyMeasurable (idx r)).mono_exponent
          (le_top : (2 : ℝ≥0∞) ≤ ⊤)).coeFn_toLp, hf.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have h1 := hN r hr; rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
      sq_nonneg _)] at h1; rw [dist_eq_norm]; nlinarith [norm_nonneg (gLp r - hf.toLp f)]
  obtain ⟨φ, hφ, hae_T⟩ :=
    exists_subseq_ae_tendsto_of_tendsto_L2 ((T.continuous.tendsto _).comp hL2)
  filter_upwards [periodicMultiplier_ae_tendsto_trunc hm hm0 hf1, hae_T] with x h1 h2
  exact tendsto_nhds_unique (h1.comp hφ.tendsto_atTop) h2
/-- Fourier coefficient law for `periodicMultiplier m` on `L²(𝕋ⁿ)`. -/
theorem torusFourierCoeff_periodicMultiplier {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : MemLp f 2 volume) (k : Freq n) :
    torusFourierCoeff n (periodicMultiplier m f) k = m (freqToEuc k) * torusFourierCoeff n f k := by
  have h1 : torusFourierCoeff n (periodicMultiplier m f) k = torusFourierCoeff n
      (periodicMultiplierL2 (fun r => m (freqToEuc r)) M (norm_mihlin_on_freq hm hm0)
        (hf.toLp f) : Torus n → ℂ) k := integral_congr_ae
    ((periodicMultiplier_ae_eq_L2 hm hm0 hf).mono fun _ hx => by dsimp only; rw [hx])
  have h2 : torusFourierCoeff n (hf.toLp f : Torus n → ℂ) k = torusFourierCoeff n f k :=
    integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
  rw [h1, torusFourierCoeff_periodicMultiplierL2, h2]
/-- Weak-type `(1, 1)` bound for `periodicMultiplier m` on `L¹(𝕋ⁿ)` with `mhWeakConst n * M`. -/
theorem periodicMultiplier_weakType_one {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M) :
    WeakType (volume : Measure (UnitAddTorus (Fin n))) volume (periodicMultiplier m) 1
      (mhWeakConst n * M) := by
  refine weakType_one_of_integral (mul_nonneg (mhWeakConst_pos n).le hm.nonneg)
    fun f hf lam hlam => ?_
  classical
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp hf
  let idx := Classical.choose (czTrunc_fast_seq hf1)
  refine fatou_distFunc_le (fun _ => Lp.aestronglyMeasurable _)
    (periodicMultiplier_aestronglyMeasurable hm hm0 hf1)
    (periodicMultiplier_ae_tendsto_trunc hm hm0 hf1) fun r =>
      ((mh_full_L2_bounds hm hm0).1 (czTrunc f (idx r)) ((czTrunc_memLp_top
        hf1.aestronglyMeasurable (idx r)).mono_exponent le_top) hlam).trans
        (ENNReal.ofReal_le_ofReal (by
          have hmono : (∫ y : Torus n, ‖czTrunc f (idx r) y‖) ≤ ∫ y : Torus n, ‖f y‖ :=
            integral_mono (memLp_one_iff_integrable.mp ((czTrunc_memLp_top hf1.aestronglyMeasurable
              (idx r)).mono_exponent le_top)).norm hf1.norm (czTrunc_norm_le_self f (idx r))
          have := hm.nonneg; have := (mhWeakConst_pos n).le; gcongr))
/-- Strong-type `(p, p)` bound for `periodicMultiplier m` on `L^p(𝕋ⁿ)` (`1 < p < ∞`). -/
theorem periodicMultiplier_strongType {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M) {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤) :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (periodicMultiplier m) p
      (mhStrongConst n p * M) := by
  refine ⟨mul_nonneg (mhStrongConst_pos n hp₁ hp_top).le hm.nonneg, fun f hf => ?_⟩
  classical
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent hp₁.le)
  let idx := Classical.choose (czTrunc_fast_seq hf1)
  exact fatou_eLpNorm_le hp₁ hp_top (fun _ => Lp.aestronglyMeasurable _)
    (periodicMultiplier_aestronglyMeasurable hm hm0 hf1)
    (periodicMultiplier_ae_tendsto_trunc hm hm0 hf1) fun r =>
      ((mh_full_L2_bounds hm hm0).2 hp₁ hp_top (czTrunc f (idx r)) ((czTrunc_memLp_top
        hf1.aestronglyMeasurable (idx r)).mono_exponent le_top)).trans
        (mul_le_mul' le_rfl (eLpNorm_mono (czTrunc_memLp_top hf1.aestronglyMeasurable
          (idx r)).aestronglyMeasurable (czTrunc_norm_le_self f (idx r))))
/-- **Theorem 1.3 (Sharp Mihlin–Hörmander Multiplier Theorem on `𝕋ⁿ`).**
Any symbol `m` obeying `IsMihlinHormander n m M` (order `L = ⌊n/2⌋ + 1`) and `‖m 0‖ ≤ M` induces a
weak-`(1,1)` (`mhWeakConst n * M`) and strong-`(p,p)` (`mhStrongConst n p * M`, `1 < p < ∞`)
multiplier on `𝕋ⁿ`. -/
theorem thm_mihlin_hormander_torus {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) (hm0 : ‖m 0‖ ≤ M) :
    0 < mhWeakConst n ∧
    (∀ (f : UnitAddTorus (Fin n) → ℂ), MemLp f 2 volume → ∀ (k : Freq n),
      torusFourierCoeff n (periodicMultiplier m f) k =
        m (freqToEuc k) * torusFourierCoeff n f k) ∧
    WeakType (volume : Measure (UnitAddTorus (Fin n))) volume (periodicMultiplier m) 1
      (mhWeakConst n * M) ∧
    (∀ p : ℝ≥0∞, 1 < p → p < ⊤ → 0 < mhStrongConst n p ∧
      StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (periodicMultiplier m) p
        (mhStrongConst n p * M)) :=
  ⟨mhWeakConst_pos n, fun _ hf k => torusFourierCoeff_periodicMultiplier hm hm0 hf k,
   periodicMultiplier_weakType_one hm hm0, fun _ hp₁ hp_top =>
     ⟨mhStrongConst_pos n hp₁ hp_top, periodicMultiplier_strongType hm hm0 hp₁ hp_top⟩⟩
end BotgeAnalysis3Lean.LittlewoodPaley
