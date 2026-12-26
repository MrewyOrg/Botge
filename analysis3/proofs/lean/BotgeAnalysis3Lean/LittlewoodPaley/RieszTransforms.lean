/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.LittlewoodPaley.MihlinHormander

/-!
# Periodic Riesz Transforms, `L^p` Elliptic Regularity, and M. Riesz Projection

Formalizes Corollary `cor:riesz-transforms` of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`) as a direct consequence of Theorem 1.3
(`thm_mihlin_hormander_torus` in `MihlinHormander.lean`):

* `isMihlinHormander_of_homogeneous_zero`: any symbol `m : ℝⁿ → ℂ` that is `C^L`
  (`L = ⌊n/2⌋ + 1`) and positively homogeneous of degree `0` on `ℝⁿ \ {0}` satisfies
  `IsMihlinHormander n m M` for an explicit constant `M ≥ ‖m 0‖`.
* `rieszSymbol`, `rieszTransform`: periodic Riesz transforms `R_j` with symbol
  `-i k_j / ‖k‖` (`k ≠ 0`), `0` at `k = 0`, bounded on `L^p(𝕋ⁿ)` (`1 < p < ∞`) and
  weak-type `(1, 1)`.
* `laplacian`, `lp_elliptic_regularity`: `L^p` Calderón–Zygmund elliptic regularity
  `‖∂_j ∂_l u‖_{L^p(𝕋ⁿ)} ≤ C_{n,p} ‖Δ u‖_{L^p(𝕋ⁿ)}` for all `u ∈ C^∞(𝕋ⁿ)`, `1 < p < ∞`.
* `mRieszProj`, `mRieszProj_strongType`: the 1D M. Riesz projection `P_+` on `𝕋¹`
  (`widehat(P_+ f)(k) = 1_{k ≥ 0} f̂(k)`), bounded on `L^p(𝕋¹)` for `1 < p < ∞`.
* `cor_riesz_transforms`: combined export of all three parts of Corollary `cor:riesz-transforms`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core

namespace BotgeAnalysis3Lean.LittlewoodPaley

/-! ### Part 1: Degree-0 homogeneous Mihlin–Hörmander criterion -/

private theorem norm_iteratedFDeriv_comp_smul_riesz {E : Type} [NormedAddCommGroup E]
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
    have hih := norm_iteratedFDeriv_comp_smul_riesz hr i hfd_cd
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      (hev_fderiv.iteratedFDeriv ℝ i).eq_of_nhds, hsmul_apply,
      norm_smul, Real.norm_of_nonneg hr.le, hih]
    ring

/-- Any symbol `m : ℝⁿ → ℂ` that is `C^L` (`L = ⌊n/2⌋ + 1`) and positively homogeneous of
degree `0` on `ℝⁿ \ {0}` satisfies `IsMihlinHormander n m M` for some `M ≥ max 0 ‖m 0‖`. -/
theorem isMihlinHormander_of_homogeneous_zero {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ}
    (hsmooth : ContDiffOn ℝ (hormanderOrder n) m ({0}ᶜ))
    (hhom : ∀ (t : ℝ), 0 < t → ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → m (t • ξ) = m ξ) :
    ∃ M : ℝ, 0 ≤ M ∧ ‖m 0‖ ≤ M ∧ IsMihlinHormander n m M := by
  have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isOpen_compl_singleton
  have hsph_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ({0}ᶜ) := fun u hu => by
    intro h0; rw [Set.mem_singleton_iff] at h0; subst h0; simp at hu
  have hbdd : ∀ k : ℕ, k ≤ hormanderOrder n →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖iteratedFDeriv ℝ k m u‖ ≤ C := fun k hk => by
    have hcont : ContinuousOn (fun u => ‖iteratedFDeriv ℝ k m u‖)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      intro u hu
      have hu_ne : u ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := hsph_sub hu
      have hcd : ContDiffAt ℝ k m u :=
        (hsmooth.of_le (by exact_mod_cast hk)).contDiffAt (hopen.mem_nhds hu_ne)
      exact (hcd.continuousAt_iteratedFDeriv (by exact_mod_cast le_rfl)).norm.continuousWithinAt
    obtain ⟨B, hB⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).image_of_continuousOn
      hcont).bddAbove
    exact ⟨max B 0, le_max_right B 0, fun u hu => (hB ⟨u, hu, rfl⟩).trans (le_max_left B 0)⟩
  have hbdd' : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (k ≤ hormanderOrder n →
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖iteratedFDeriv ℝ k m u‖ ≤ C) :=
    fun k => by
      by_cases hk : k ≤ hormanderOrder n
      · obtain ⟨C, hC0, hC⟩ := hbdd k hk; exact ⟨C, hC0, fun _ => hC⟩
      · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose C hC_nonneg hC_le using hbdd'
  let M₀ : ℝ := max ‖m 0‖ (∑ k ∈ Finset.range (hormanderOrder n + 1), C k)
  let M : ℝ := (2 : ℝ) ^ hormanderOrder n * M₀
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg (m 0)).trans (le_max_left _ _)
  have hM_nonneg : 0 ≤ M := mul_nonneg (by positivity) hM₀_nonneg
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ hormanderOrder n :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hm0_le : ‖m 0‖ ≤ M := by
    calc ‖m 0‖ ≤ M₀ := le_max_left _ _
      _ = 1 * M₀ := (one_mul M₀).symm
      _ ≤ (2 : ℝ) ^ hormanderOrder n * M₀ := mul_le_mul_of_nonneg_right h1_le_pow hM₀_nonneg
  refine ⟨M, hM_nonneg, hm0_le, hM_nonneg, hsmooth, fun k hk R hR ξ hξ_lo _ => ?_⟩
  have hr_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (half_pos hR) hξ_lo
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  let r : ℝ := ‖ξ‖
  let u : EuclideanSpace ℝ (Fin n) := r⁻¹ • ξ
  have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [u, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hr_pos.le), r, inv_mul_cancel₀ hr_pos.ne']
  have hu_ne : u ≠ 0 := hsph_sub hu_sph
  have hru : r • u = ξ := smul_inv_smul₀ hr_pos.ne' ξ
  have hm_at : ContDiffAt ℝ k m (r • u) := by
    rw [hru]; exact (hsmooth.of_le (by exact_mod_cast hk)).contDiffAt (hopen.mem_nhds hξ_ne)
  have hev : (fun y => m (r • y)) =ᶠ[𝓝 u] m := by
    filter_upwards [hopen.mem_nhds hu_ne] with y hy
    exact hhom r hr_pos y hy
  have hscale : r ^ k * ‖iteratedFDeriv ℝ k m ξ‖ = ‖iteratedFDeriv ℝ k m u‖ := by
    rw [← hru, ← norm_iteratedFDeriv_comp_smul_riesz hr_pos k hm_at,
      (hev.iteratedFDeriv ℝ k).eq_of_nhds]
  have hR_le : R ^ k ≤ (2 : ℝ) ^ hormanderOrder n * r ^ k := by
    have hR2r : R ≤ 2 * r := by dsimp only [r]; linarith
    calc R ^ k ≤ (2 * r) ^ k := pow_le_pow_left₀ hR.le hR2r k
      _ = (2 : ℝ) ^ k * r ^ k := mul_pow 2 r k
      _ ≤ (2 : ℝ) ^ hormanderOrder n * r ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  have hCk_le : C k ≤ M₀ :=
    (Finset.single_le_sum (fun i _ => hC_nonneg i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  calc R ^ k * ‖iteratedFDeriv ℝ k m ξ‖
      ≤ ((2 : ℝ) ^ hormanderOrder n * r ^ k) * ‖iteratedFDeriv ℝ k m ξ‖ :=
        mul_le_mul_of_nonneg_right hR_le (norm_nonneg _)
    _ = (2 : ℝ) ^ hormanderOrder n * (r ^ k * ‖iteratedFDeriv ℝ k m ξ‖) := by ring
    _ = (2 : ℝ) ^ hormanderOrder n * ‖iteratedFDeriv ℝ k m u‖ := by rw [hscale]
    _ ≤ (2 : ℝ) ^ hormanderOrder n * C k :=
        mul_le_mul_of_nonneg_left (hC_le k hk u hu_sph) (by positivity)
    _ ≤ (2 : ℝ) ^ hormanderOrder n * M₀ :=
        mul_le_mul_of_nonneg_left hCk_le (by positivity)

/-! ### Part 2: Periodic Riesz transforms `R_j` -/

/-- Fourier symbol of the `j`-th periodic Riesz transform:
`m_j(ξ) = -i ξ_j / ‖ξ‖` for `ξ ≠ 0` and `0` at `ξ = 0`. -/
def rieszSymbol {n : ℕ} (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if ξ = 0 then 0 else -Complex.I * (ξ j : ℂ) / (‖ξ‖ : ℂ)

@[simp] theorem rieszSymbol_zero {n : ℕ} (j : Fin n) : rieszSymbol j 0 = 0 := by
  simp [rieszSymbol]

theorem rieszSymbol_of_ne_zero {n : ℕ} (j : Fin n) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    rieszSymbol j ξ = -Complex.I * (ξ j : ℂ) / (‖ξ‖ : ℂ) := by
  simp [rieszSymbol, hξ]

theorem rieszSymbol_smooth {n : ℕ} (j : Fin n) :
    ContDiffOn ℝ (hormanderOrder n) (rieszSymbol j) ({0}ᶜ) := by
  have hraw : ContDiffOn ℝ (hormanderOrder n)
      (fun ξ : EuclideanSpace ℝ (Fin n) =>
        -Complex.I * (ξ j : ℂ) * (((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ)) ({0}ᶜ) := by
    intro ξ hξ
    have hξ_ne : ξ ≠ 0 := hξ
    have hnum : ContDiffAt ℝ (hormanderOrder n)
        (fun z : EuclideanSpace ℝ (Fin n) => -Complex.I * (z j : ℂ)) ξ :=
      contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).contDiffAt)
    have hden_inv : ContDiffAt ℝ (hormanderOrder n)
        (fun z : EuclideanSpace ℝ (Fin n) => (((‖z‖ : ℝ)⁻¹ : ℝ) : ℂ)) ξ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
        ((contDiffAt_id.norm ℝ hξ_ne).inv (norm_ne_zero_iff.mpr hξ_ne))
    exact (hnum.mul hden_inv).contDiffWithinAt
  exact hraw.congr fun ξ hξ => by
    rw [rieszSymbol_of_ne_zero j hξ, div_eq_mul_inv, Complex.ofReal_inv]

theorem rieszSymbol_hom {n : ℕ} (j : Fin n) {t : ℝ} (ht : 0 < t)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    rieszSymbol j (t • ξ) = rieszSymbol j ξ := by
  have htξ : t • ξ ≠ 0 := smul_ne_zero ht.ne' hξ
  rw [rieszSymbol_of_ne_zero j htξ, rieszSymbol_of_ne_zero j hξ,
    norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_mul]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hξC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  field_simp

theorem exists_isMihlinHormander_rieszSymbol {n : ℕ} (j : Fin n) :
    ∃ M : ℝ, 0 ≤ M ∧ ‖rieszSymbol j 0‖ ≤ M ∧ IsMihlinHormander n (rieszSymbol j) M :=
  isMihlinHormander_of_homogeneous_zero (rieszSymbol_smooth j)
    (fun _ ht _ hξ => rieszSymbol_hom j ht hξ)

/-- The `j`-th periodic Riesz transform `R_j` on `𝕋ⁿ`, defined as the periodic Fourier multiplier
with symbol `rieszSymbol j`. -/
def rieszTransform {n : ℕ} (j : Fin n) (f : UnitAddTorus (Fin n) → ℂ) :
    UnitAddTorus (Fin n) → ℂ :=
  periodicMultiplier (rieszSymbol j) f

/-- Fourier coefficient law for the periodic Riesz transform `R_j` on `L²(𝕋ⁿ)`. -/
theorem torusFourierCoeff_rieszTransform {n : ℕ} (j : Fin n)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : MemLp f 2 volume) (k : Freq n) :
    torusFourierCoeff n (rieszTransform j f) k =
      rieszSymbol j (freqToEuc k) * torusFourierCoeff n f k := by
  obtain ⟨M, _, hm0, hm⟩ := exists_isMihlinHormander_rieszSymbol j
  exact torusFourierCoeff_periodicMultiplier hm hm0 hf k

/-- Weak-type `(1, 1)` boundedness of the periodic Riesz transform `R_j` on `L¹(𝕋ⁿ)`. -/
theorem rieszTransform_weakType_one {n : ℕ} (j : Fin n) :
    ∃ C : ℝ, 0 < C ∧ WeakType (volume : Measure (UnitAddTorus (Fin n))) volume
      (rieszTransform j) 1 C := by
  obtain ⟨M, hM, hm0, hm⟩ := exists_isMihlinHormander_rieszSymbol j
  have hM1 : IsMihlinHormander n (rieszSymbol j) (M + 1) :=
    ⟨by linarith, hm.smooth, fun k hk R hR ξ hlo hhi =>
      (hm.annulus_bound k hk R hR ξ hlo hhi).trans (by linarith)⟩
  have hm0' : ‖rieszSymbol j 0‖ ≤ M + 1 := hm0.trans (by linarith)
  exact ⟨mhWeakConst n * (M + 1), mul_pos (mhWeakConst_pos n) (by linarith),
    periodicMultiplier_weakType_one hM1 hm0'⟩

/-- Strong-type `(p, p)` boundedness of the periodic Riesz transform `R_j` on `L^p(𝕋ⁿ)`
for every `1 < p < ∞` (Corollary `cor:riesz-transforms` part 1). -/
theorem rieszTransform_strongType {n : ℕ} (j : Fin n) {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ StrongType (volume : Measure (UnitAddTorus (Fin n))) volume
      (rieszTransform j) p C := by
  obtain ⟨M, hM, hm0, hm⟩ := exists_isMihlinHormander_rieszSymbol j
  have hM1 : IsMihlinHormander n (rieszSymbol j) (M + 1) :=
    ⟨by linarith, hm.smooth, fun k hk R hR ξ hlo hhi =>
      (hm.annulus_bound k hk R hR ξ hlo hhi).trans (by linarith)⟩
  have hm0' : ‖rieszSymbol j 0‖ ≤ M + 1 := hm0.trans (by linarith)
  exact ⟨mhStrongConst n p * (M + 1), mul_pos (mhStrongConst_pos n hp₁ hp_top) (by linarith),
    periodicMultiplier_strongType hM1 hm0' hp₁ hp_top⟩

/-- `L^p` membership preservation for the periodic Riesz transform `R_j` (`1 < p < ∞`). -/
theorem rieszTransform_memLp {n : ℕ} (j : Fin n) {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : MemLp f p volume) :
    MemLp (rieszTransform j f) p volume := by
  obtain ⟨M, _, hm0, hm⟩ := exists_isMihlinHormander_rieszSymbol j
  have hst := periodicMultiplier_strongType hm hm0 hp₁ hp_top
  exact (hst.2 f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-! ### Part 3: `L^p` Calderón–Zygmund elliptic regularity -/

/-- Periodic Laplacian `Δ u = ∑_{j=1}^n ∂_j^2 u` on `C^∞(𝕋ⁿ, ℂ)`. -/
def laplacian {n : ℕ} (u : SmoothPeriodic n) : SmoothPeriodic n :=
  ∑ j : Fin n, SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv j u)

private theorem smoothPeriodic_fourierCoeff_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → SmoothPeriodic n) (k : Freq n) :
    (∑ i ∈ s, g i).fourierCoeff k = ∑ i ∈ s, (g i).fourierCoeff k := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show (0 : SmoothPeriodic n) = (0 : ℂ) • (0 : SmoothPeriodic n) from (zero_smul ℂ _).symm,
      SmoothPeriodic.fourierCoeff_smul, zero_mul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]

/-- Fourier symbol of the periodic Laplacian: `widehat(Δ u)(k) = -4π² ‖k‖² û(k)`. -/
theorem fourierCoeff_laplacian {n : ℕ} (u : SmoothPeriodic n) (k : Freq n) :
    (laplacian u).fourierCoeff k =
      (-(4 * Real.pi ^ 2 * ‖freqToEuc k‖ ^ 2 : ℝ) : ℂ) * u.fourierCoeff k := by
  rw [laplacian, smoothPeriodic_fourierCoeff_finsetSum]
  have hterm : ∀ j : Fin n,
      (SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv j u)).fourierCoeff k =
        (-(4 * Real.pi ^ 2 * (k j : ℝ) ^ 2 : ℝ) : ℂ) * u.fourierCoeff k := fun j => by
    rw [SmoothPeriodic.fourierCoeff_coordDeriv, SmoothPeriodic.fourierCoeff_coordDeriv,
      ← mul_assoc]
    congr 1; push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (k j : ℂ) ^ 2) * hI
  simp_rw [hterm]; rw [← Finset.sum_mul]
  congr 1; rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum]; congr 2
  rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  congr 1; exact Finset.sum_congr rfl fun j _ => by simp [freqToEuc, freqToReal]

/-- Operator identity `∂_j ∂_l u = - R_j (R_l (Δ u))` a.e. on `𝕋ⁿ` for `u ∈ C^∞(𝕋ⁿ)`. -/
theorem coordDeriv_coordDeriv_ae_eq_neg_riesz_laplacian {n : ℕ} (j l : Fin n)
    (u : SmoothPeriodic n) :
    ((SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).onTorus : Torus n → ℂ)
      =ᵐ[volume]
      fun x => -rieszTransform j (rieszTransform l (laplacian u).onTorus) x := by
  have hmem_cont : ∀ φ : SmoothPeriodic n, MemLp (φ.onTorus : Torus n → ℂ) 2 volume := fun φ =>
    φ.onTorus.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΔ2 : MemLp ((laplacian u).onTorus : Torus n → ℂ) 2 volume := hmem_cont (laplacian u)
  have hRl2 : MemLp (rieszTransform l (laplacian u).onTorus) 2 volume :=
    rieszTransform_memLp l (by norm_num) ENNReal.ofNat_ne_top.lt_top hΔ2
  have hRj2 : MemLp (rieszTransform j (rieszTransform l (laplacian u).onTorus)) 2 volume :=
    rieszTransform_memLp j (by norm_num) ENNReal.ofNat_ne_top.lt_top hRl2
  have hdiff1 : Integrable
      (fun x : Torus n =>
        (SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).onTorus x -
          (-rieszTransform j (rieszTransform l (laplacian u).onTorus) x)) volume :=
    (memLp_one_iff_integrable.mp
      ((hmem_cont _).mono_exponent one_le_two)).sub
      (memLp_one_iff_integrable.mp (hRj2.mono_exponent one_le_two)).neg
  have hzero : ∀ k : Freq n,
      torusFourierCoeff n
        (fun x : Torus n =>
          (SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).onTorus x -
            (-rieszTransform j (rieszTransform l (laplacian u).onTorus) x)) k = 0 := fun k => by
    have hi1 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-k) t •
        (SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).onTorus t) volume :=
      ((UnitAddTorus.mFourier (-k)).continuous.smul
        (SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).onTorus.continuous
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-k) t •
        rieszTransform j (rieszTransform l (laplacian u).onTorus) t) volume :=
      ((memLp_one_iff_integrable.mp (hRj2.mono_exponent one_le_two)).bdd_mul (c := 1)
        (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => le_of_eq (by
          simp [UnitAddTorus.mFourier, fourier_apply]))).congr
        (Eventually.of_forall fun _ => by simp)
    have hsub : torusFourierCoeff n
        (fun x : Torus n =>
          (SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).onTorus x -
            (-rieszTransform j (rieszTransform l (laplacian u).onTorus) x)) k =
        (SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).fourierCoeff k +
          torusFourierCoeff n (rieszTransform j (rieszTransform l (laplacian u).onTorus)) k := by
      simp only [torusFourierCoeff, SmoothPeriodic.fourierCoeff, sub_neg_eq_add, smul_add]
      exact integral_add hi1 hi2
    rw [hsub, torusFourierCoeff_rieszTransform j hRl2 k, torusFourierCoeff_rieszTransform l hΔ2 k,
      SmoothPeriodic.fourierCoeff_coordDeriv, SmoothPeriodic.fourierCoeff_coordDeriv,
      show torusFourierCoeff n (laplacian u).onTorus k = (laplacian u).fourierCoeff k from rfl,
      fourierCoeff_laplacian]
    by_cases hk : k = 0
    · subst hk
      have h0 : freqToEuc (0 : Freq n) = 0 := by ext i; simp [freqToEuc, freqToReal]
      simp [h0]
    · have hξ : freqToEuc k ≠ 0 := fun h0 => hk <| funext fun i => by
        simpa [freqToEuc, freqToReal] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h0
      rw [rieszSymbol_of_ne_zero j hξ, rieszSymbol_of_ne_zero l hξ]
      have hn : (‖freqToEuc k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
      have hkj : (freqToEuc k j : ℂ) = (k j : ℂ) := by simp [freqToEuc, freqToReal]
      have hkl : (freqToEuc k l : ℂ) = (k l : ℂ) := by simp [freqToEuc, freqToReal]
      rw [hkj, hkl]; push_cast
      field_simp
      rw [Complex.I_sq]; ring
  filter_upwards [ae_eq_zero_of_torusFourierCoeff_eq_zero hdiff1 hzero] with x hx
  exact sub_eq_zero.mp hx

/-- **`L^p` Calderón–Zygmund elliptic regularity** (Corollary `cor:riesz-transforms` part 2):
for every `1 < p < ∞`, there exists `C > 0` such that
`‖∂_j ∂_l u‖_{L^p(𝕋ⁿ)} ≤ C ‖Δ u‖_{L^p(𝕋ⁿ)}` for all `j, l : Fin n` and `u ∈ C^∞(𝕋ⁿ)`. -/
theorem lp_elliptic_regularity {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j l : Fin n) (u : SmoothPeriodic n),
      eLpNorm ((SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).onTorus :
          Torus n → ℂ) p volume ≤
        ENNReal.ofReal C * eLpNorm ((laplacian u).onTorus : Torus n → ℂ) p volume := by
  classical
  let Cj : Fin n → ℝ := fun j => Classical.choose (rieszTransform_strongType j hp₁ hp_top)
  have hCj_pos : ∀ j : Fin n, 0 < Cj j := fun j =>
    (Classical.choose_spec (rieszTransform_strongType j hp₁ hp_top)).1
  have hCj_st : ∀ j : Fin n,
      StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (rieszTransform j) p (Cj j) :=
    fun j => (Classical.choose_spec (rieszTransform_strongType j hp₁ hp_top)).2
  let S : ℝ := 1 + ∑ j : Fin n, Cj j
  have hS_pos : 0 < S := by
    have : 0 ≤ ∑ j : Fin n, Cj j := Finset.sum_nonneg fun j _ => (hCj_pos j).le
    linarith
  refine ⟨S ^ 2, sq_pos_of_pos hS_pos, fun j l u => ?_⟩
  have hΔp : MemLp ((laplacian u).onTorus : Torus n → ℂ) p volume :=
    (laplacian u).onTorus.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRlp : MemLp (rieszTransform l (laplacian u).onTorus) p volume :=
    rieszTransform_memLp l hp₁ hp_top hΔp
  have hCj_le : Cj j ≤ S :=
    (Finset.single_le_sum (fun i _ => (hCj_pos i).le) (Finset.mem_univ j)).trans (by linarith)
  have hCl_le : Cj l ≤ S :=
    (Finset.single_le_sum (fun i _ => (hCj_pos i).le) (Finset.mem_univ l)).trans (by linarith)
  rw [eLpNorm_congr_ae (coordDeriv_coordDeriv_ae_eq_neg_riesz_laplacian j l u),
    show (fun x => -rieszTransform j (rieszTransform l (laplacian u).onTorus) x) =
      -rieszTransform j (rieszTransform l (laplacian u).onTorus) from rfl, eLpNorm_neg]
  have hRl := (hCj_st l).2 _ hΔp
  calc eLpNorm (rieszTransform j (rieszTransform l (laplacian u).onTorus)) p volume
      ≤ ENNReal.ofReal (Cj j) * eLpNorm (rieszTransform l (laplacian u).onTorus) p volume :=
        (hCj_st j).2 _ hRlp
    _ ≤ ENNReal.ofReal (Cj j) *
          (ENNReal.ofReal (Cj l) * eLpNorm ((laplacian u).onTorus : Torus n → ℂ) p volume) := by
        gcongr
    _ = ENNReal.ofReal (Cj j * Cj l) * eLpNorm ((laplacian u).onTorus : Torus n → ℂ) p volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hCj_pos j).le]
    _ ≤ ENNReal.ofReal (S ^ 2) * eLpNorm ((laplacian u).onTorus : Torus n → ℂ) p volume := by
        have hmul : Cj j * Cj l ≤ S ^ 2 := by
          rw [sq]; exact mul_le_mul hCj_le hCl_le (hCj_pos l).le hS_pos.le
        gcongr

/-! ### Part 4: 1D M. Riesz projection `P_+` on `𝕋¹` -/

/-- The 1D M. Riesz projection `P_+ f = (1/2) (f + ∫ f + i R_0 f)` on `𝕋¹`,
whose Fourier multiplier is `1_{k ≥ 0}`. -/
def mRieszProj (f : UnitAddTorus (Fin 1) → ℂ) : UnitAddTorus (Fin 1) → ℂ :=
  fun x => (1 / 2 : ℂ) * (f x + (∫ y : UnitAddTorus (Fin 1), f y) +
    Complex.I * rieszTransform (0 : Fin 1) f x)

/-- Fourier coefficient law for the 1D M. Riesz projection on `L²(𝕋¹)`:
`widehat(P_+ f)(k) = 1_{k ≥ 0} f̂(k)`. -/
theorem torusFourierCoeff_mRieszProj {f : UnitAddTorus (Fin 1) → ℂ} (hf : MemLp f 2 volume)
    (k : Freq 1) :
    torusFourierCoeff 1 (mRieszProj f) k = if 0 ≤ k 0 then torusFourierCoeff 1 f k else 0 := by
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)
  have hR2 : MemLp (rieszTransform (0 : Fin 1) f) 2 volume :=
    rieszTransform_memLp (0 : Fin 1) (by norm_num) ENNReal.ofNat_ne_top.lt_top hf
  have hR1 : Integrable (rieszTransform (0 : Fin 1) f) volume :=
    memLp_one_iff_integrable.mp (hR2.mono_exponent one_le_two)
  have hint_m : ∀ {g : Torus 1 → ℂ}, Integrable g volume →
      Integrable (fun t : Torus 1 => UnitAddTorus.mFourier (-k) t • g t) volume := fun hg =>
    (hg.bdd_mul (c := 1) (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => le_of_eq (by
        simp [UnitAddTorus.mFourier, fourier_apply]))).congr
      (Eventually.of_forall fun _ => by simp)
  have hc_coeff : torusFourierCoeff 1 (fun _ : Torus 1 => ∫ y : Torus 1, f y) k =
      if k = 0 then torusFourierCoeff 1 f 0 else 0 := by
    have hchar : ∫ t : Torus 1, UnitAddTorus.mFourier (-k) t = if k = 0 then 1 else 0 := by
      have h := SmoothPeriodic.fourierCoeff_fourierChar (n := 1) 0 k
      rw [SmoothPeriodic.fourierCoeff, torusFourierCoeff, SmoothPeriodic.fourierChar_onTorus] at h
      have h1 : (fun t : Torus 1 => UnitAddTorus.mFourier (-k) t • UnitAddTorus.mFourier 0 t) =
          fun t => UnitAddTorus.mFourier (-k) t := by
        ext t; simp [UnitAddTorus.mFourier, fourier_apply]
      rw [h1] at h; simpa [eq_comm] using h
    have h0 : torusFourierCoeff 1 f 0 = ∫ y : Torus 1, f y := by
      simp [torusFourierCoeff, torusMeasure, UnitAddTorus.mFourier, fourier_apply]
    calc torusFourierCoeff 1 (fun _ : Torus 1 => ∫ y : Torus 1, f y) k
        = (∫ t : Torus 1, UnitAddTorus.mFourier (-k) t) * (∫ y : Torus 1, f y) := by
          simp only [torusFourierCoeff, torusMeasure, smul_eq_mul, integral_mul_const]
      _ = if k = 0 then torusFourierCoeff 1 f 0 else 0 := by
          rw [hchar, h0]; split_ifs <;> simp
  have hlin : torusFourierCoeff 1 (mRieszProj f) k =
      (1 / 2 : ℂ) * (torusFourierCoeff 1 f k +
        torusFourierCoeff 1 (fun _ : Torus 1 => ∫ y : Torus 1, f y) k +
        Complex.I * torusFourierCoeff 1 (rieszTransform (0 : Fin 1) f) k) := by
    have hpt : (fun t : Torus 1 => UnitAddTorus.mFourier (-k) t • mRieszProj f t) =
        fun t => (1 / 2 : ℂ) * ((UnitAddTorus.mFourier (-k) t • f t +
          UnitAddTorus.mFourier (-k) t • (∫ y : Torus 1, f y)) +
          Complex.I * (UnitAddTorus.mFourier (-k) t • rieszTransform (0 : Fin 1) f t)) := by
      ext t; simp only [mRieszProj, smul_eq_mul]; ring
    have ha : Integrable (fun t : Torus 1 => UnitAddTorus.mFourier (-k) t • f t +
        UnitAddTorus.mFourier (-k) t • (∫ y : Torus 1, f y)) volume :=
      (hint_m hf1).add (hint_m (integrable_const _))
    have hb : Integrable (fun t : Torus 1 =>
        Complex.I * (UnitAddTorus.mFourier (-k) t • rieszTransform (0 : Fin 1) f t)) volume :=
      (hint_m hR1).const_mul Complex.I
    simp only [torusFourierCoeff, torusMeasure]
    rw [hpt, integral_const_mul, integral_add ha hb,
      integral_add (hint_m hf1) (hint_m (integrable_const _)), integral_const_mul]
  rw [hlin, hc_coeff, torusFourierCoeff_rieszTransform (0 : Fin 1) hf k]
  have hnorm : ‖freqToEuc k‖ = |(k 0 : ℝ)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
    simp [freqToEuc, freqToReal]
  by_cases hk0 : k = 0
  · subst hk0
    have hz : freqToEuc (0 : Freq 1) = 0 := by ext i; simp [freqToEuc, freqToReal]
    simp only [↓reduceIte, hz, rieszSymbol_zero, Pi.zero_apply, le_refl, zero_mul, mul_zero,
      add_zero]
    ring
  · have hk0_ne : k 0 ≠ 0 := fun h => hk0 (funext fun i => by fin_cases i; exact h)
    have hξ_ne : freqToEuc k ≠ 0 := fun h0 => hk0_ne (by
      simpa [freqToEuc, freqToReal] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0)
    simp only [hk0, ↓reduceIte, add_zero]
    rw [rieszSymbol_of_ne_zero (0 : Fin 1) hξ_ne, hnorm]
    have hfk : (freqToEuc k 0 : ℂ) = (k 0 : ℂ) := by simp [freqToEuc, freqToReal]
    rw [hfk]
    by_cases hpos : 0 ≤ k 0
    · have hgt : (0 : ℝ) < (k 0 : ℝ) := by exact_mod_cast lt_of_le_of_ne hpos (Ne.symm hk0_ne)
      simp only [hpos, ↓reduceIte]
      rw [abs_of_pos hgt]
      have hkC : (k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt.ne'
      rw [show -Complex.I * (k 0 : ℂ) / ((k 0 : ℝ) : ℂ) = -Complex.I by
        push_cast; exact mul_div_cancel_right₀ _ hkC]
      have hI : Complex.I * -Complex.I = 1 := by
        rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
      rw [← mul_assoc, hI, one_mul]; ring
    · have hlt : (k 0 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hpos
      simp only [hpos, ↓reduceIte]
      rw [abs_of_neg hlt]
      have hkC : (k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlt.ne
      rw [show -Complex.I * (k 0 : ℂ) / ((-(k 0 : ℝ) : ℝ) : ℂ) = Complex.I by
        push_cast; rw [div_neg, mul_div_cancel_right₀ _ hkC, neg_neg]]
      have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      rw [← mul_assoc, hI]; ring

/-- Strong-type `(p, p)` boundedness of the 1D M. Riesz projection `P_+` on `L^p(𝕋¹)`
for every `1 < p < ∞` (Corollary `cor:riesz-transforms` part 3). -/
theorem mRieszProj_strongType {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧
      StrongType (volume : Measure (UnitAddTorus (Fin 1))) volume mRieszProj p C := by
  obtain ⟨C₀, hC₀_pos, hC₀_st⟩ := rieszTransform_strongType (0 : Fin 1) hp₁ hp_top
  refine ⟨1 + C₀ / 2, by linarith, by linarith, fun f hf => ?_⟩
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent hp₁.le)
  have hhalf : (‖(1 / 2 : ℂ)‖ₑ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ofReal_norm]; norm_num
  have hmean : eLpNorm (fun _ : Torus 1 => ∫ y : Torus 1, f y) p volume ≤ eLpNorm f p volume := by
    rw [eLpNorm_const _ (lt_trans zero_lt_one hp₁).ne' (NeZero.ne volume)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one]
    calc (‖∫ y : Torus 1, f y‖ₑ : ℝ≥0∞)
        ≤ ENNReal.ofReal (∫ y : Torus 1, ‖f y‖) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm f)
      _ = eLpNorm f 1 volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm hf1.aestronglyMeasurable,
            ofReal_integral_norm_eq_lintegral_eNorm hf1]
      _ ≤ eLpNorm f p volume := eLpNorm_le_eLpNorm_of_exponent_le hp₁.le
  have hI : eLpNorm (fun x : Torus 1 => Complex.I * rieszTransform (0 : Fin 1) f x) p volume =
      eLpNorm (rieszTransform (0 : Fin 1) f) p volume := by
    rw [show (fun x : Torus 1 => Complex.I * rieszTransform (0 : Fin 1) f x) =
        Complex.I • rieszTransform (0 : Fin 1) f from rfl,
      eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  have hsum : eLpNorm (fun x : Torus 1 =>
      f x + (∫ y : Torus 1, f y) + Complex.I * rieszTransform (0 : Fin 1) f x) p volume ≤
      ENNReal.ofReal (2 + C₀) * eLpNorm f p volume := by
    have h1 : eLpNorm (fun x : Torus 1 =>
        f x + (∫ y : Torus 1, f y) + Complex.I * rieszTransform (0 : Fin 1) f x) p volume ≤
        eLpNorm (fun x : Torus 1 => f x + (∫ y : Torus 1, f y)) p volume +
          eLpNorm (fun x : Torus 1 => Complex.I * rieszTransform (0 : Fin 1) f x) p volume :=
      eLpNorm_add_le (f := fun x : Torus 1 => f x + (∫ y : Torus 1, f y))
        (g := fun x : Torus 1 => Complex.I * rieszTransform (0 : Fin 1) f x) hp₁.le
    have h2 : eLpNorm (fun x : Torus 1 => f x + (∫ y : Torus 1, f y)) p volume ≤
        eLpNorm f p volume + eLpNorm (fun _ : Torus 1 => ∫ y : Torus 1, f y) p volume :=
      eLpNorm_add_le (f := f) (g := fun _ : Torus 1 => ∫ y : Torus 1, f y) hp₁.le
    have hR := hC₀_st.2 f hf
    calc eLpNorm (fun x : Torus 1 =>
            f x + (∫ y : Torus 1, f y) + Complex.I * rieszTransform (0 : Fin 1) f x) p volume
        ≤ eLpNorm (fun x : Torus 1 => f x + (∫ y : Torus 1, f y)) p volume +
            eLpNorm (fun x : Torus 1 => Complex.I * rieszTransform (0 : Fin 1) f x) p volume := h1
      _ ≤ (eLpNorm f p volume + eLpNorm (fun _ : Torus 1 => ∫ y : Torus 1, f y) p volume) +
            eLpNorm (rieszTransform (0 : Fin 1) f) p volume := by rw [hI]; gcongr
      _ ≤ (eLpNorm f p volume + eLpNorm f p volume) +
            ENNReal.ofReal C₀ * eLpNorm f p volume := by gcongr
      _ = ENNReal.ofReal (2 + C₀) * eLpNorm f p volume := by
          rw [ENNReal.ofReal_add (by norm_num) hC₀_pos.le, add_mul,
            show (ENNReal.ofReal 2 : ℝ≥0∞) = 1 + 1 by norm_num, add_mul, one_mul]
  calc eLpNorm (mRieszProj f) p volume
      = ENNReal.ofReal (1 / 2 : ℝ) * eLpNorm (fun x : Torus 1 =>
          f x + (∫ y : Torus 1, f y) + Complex.I * rieszTransform (0 : Fin 1) f x) p volume := by
        rw [show mRieszProj f = (1 / 2 : ℂ) • (fun x : Torus 1 =>
            f x + (∫ y : Torus 1, f y) + Complex.I * rieszTransform (0 : Fin 1) f x) from rfl,
          eLpNorm_const_smul, hhalf]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (2 + C₀) * eLpNorm f p volume) := by gcongr
    _ = ENNReal.ofReal (1 + C₀ / 2) * eLpNorm f p volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring

/-! ### Part 5: Combined Corollary `cor:riesz-transforms` -/

/-- **Corollary (`cor:riesz-transforms`, Periodic Riesz Transforms, `L^p` Elliptic Regularity,
and M. Riesz Projection).** For every `1 < p < ∞`:
1. Each periodic Riesz transform `R_j` (`m(k) = -i k_j / ‖k‖`, `m(0) = 0`) is bounded on `L^p(𝕋ⁿ)`.
2. For all `u ∈ C^∞(𝕋ⁿ)` and `j, l : Fin n`, `‖∂_j ∂_l u‖_{L^p(𝕋ⁿ)} ≤ C_{n,p} ‖Δ u‖_{L^p(𝕋ⁿ)}`.
3. On `𝕋¹`, the M. Riesz projection `P_+` (`widehat(P_+ f)(k) = 1_{k ≥ 0} f̂(k)`) is bounded
   on `L^p(𝕋¹)`. -/
theorem cor_riesz_transforms {n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ⊤) :
    (∀ j : Fin n, ∃ C : ℝ, 0 < C ∧
      StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (rieszTransform j) p C) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (j l : Fin n) (u : SmoothPeriodic n),
      eLpNorm ((SmoothPeriodic.coordDeriv j (SmoothPeriodic.coordDeriv l u)).onTorus :
          Torus n → ℂ) p volume ≤
        ENNReal.ofReal C * eLpNorm ((laplacian u).onTorus : Torus n → ℂ) p volume) ∧
    (∃ C : ℝ, 0 < C ∧
      StrongType (volume : Measure (UnitAddTorus (Fin 1))) volume mRieszProj p C ∧
      ∀ (f : UnitAddTorus (Fin 1) → ℂ), MemLp f 2 volume → ∀ k : Freq 1,
        torusFourierCoeff 1 (mRieszProj f) k = if 0 ≤ k 0 then torusFourierCoeff 1 f k else 0) :=
  ⟨fun j => rieszTransform_strongType j hp₁ hp_top,
   lp_elliptic_regularity hp₁ hp_top,
   let ⟨C, hC, hst⟩ := mRieszProj_strongType hp₁ hp_top
   ⟨C, hC, hst, fun _ hf k => torusFourierCoeff_mRieszProj hf k⟩⟩

end BotgeAnalysis3Lean.LittlewoodPaley
