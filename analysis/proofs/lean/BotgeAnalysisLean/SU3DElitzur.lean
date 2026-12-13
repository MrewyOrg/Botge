/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Convolution
public import BotgeAnalysisLean.SU3DLattice
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# D-Dimensional Product Haar Measure and Quantitative Elitzur Theorem (`thm:su3d-bianchi-elitzur`)

Establishes:
1. Product probability Haar measure `linkHaarD D L` on `LinkConfigD D L` and `gaugeHaarD D L` on
   `GaugeTransformD D L`, with measure preservation of local gauge transformations `gaugeActD`
   and single-site gauge rotations `siteGaugeActD`.
2. Finite-volume gauge averaging identity `su3d_gauge_averaging` and exact vanishing of open-path
   non-trivial irrep expectations `su3d_open_path_irrep_expectation_zero`.
3. Quantitative volume-uniform Elitzur theorem `elitzur_external_field_bound`:
   `‖⟨(1/3) Tr U_{x₀,μ}⟩_{Λ,β,h}‖ ≤ exp(4 D |h|) - 1 → 0` as `h → 0`, uniformly in lattice
   extents `L` and coupling `β : ℝ`.
4. Exact `ℤ₃` center vanishing of Polyakov loops `su3d_polyakov_expectation_zero`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory

/-! ### Elementary `SU(3)` Trace Bounds and Central Cube-Root Vanishing -/

theorem SU3.abs_trace_re_le_three_d (U : SU3) : |U.mat.trace.re| ≤ 3 := by
  have h1 : U.mat.trace.re ≤ 3 := U.trace_re_le_three
  have hcol : ∀ i : Fin 3, -(1 : ℝ) ≤ (U.mat i i).re := by
    intro i
    have hdiag : (U.matᴴ * U.mat) i i = 1 := by rw [U.conjTranspose_mul_self]; simp
    have hc := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
    have hsum : ∑ k : Fin 3, Complex.normSq (U.mat k i) = 1 := by
      rw [← hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq]
    have hle : Complex.normSq (U.mat i i) ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k i)) (Finset.mem_univ i)
    have hre_sq : (U.mat i i).re ^ 2 ≤ 1 := by
      have hsq : (U.mat i i).re ^ 2 ≤ Complex.normSq (U.mat i i) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (U.mat i i).im]
      linarith
    nlinarith
  have h2 : -(3 : ℝ) ≤ U.mat.trace.re := by
    have hre_sum : U.mat.trace.re = ∑ i : Fin 3, (U.mat i i).re := by
      simp [Matrix.trace, Complex.re_sum]
    rw [hre_sum]
    calc
      -(3 : ℝ) = ∑ _i : Fin 3, (-1 : ℝ) := by norm_num
      _ ≤ ∑ i : Fin 3, (U.mat i i).re := Finset.sum_le_sum fun i _ => hcol i
  exact abs_le.mpr ⟨h2, h1⟩

theorem SU3.norm_trace_le_three (U : SU3) : ‖U.mat.trace‖ ≤ 3 := by
  have hnorm : ∀ i : Fin 3, ‖U.mat i i‖ ≤ 1 := by
    intro i
    have hdiag : (U.matᴴ * U.mat) i i = 1 := by rw [U.conjTranspose_mul_self]; simp
    have hc := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
    have hsum : ∑ k : Fin 3, Complex.normSq (U.mat k i) = 1 := by
      rw [← hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq]
    have hle : Complex.normSq (U.mat i i) ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k i)) (Finset.mem_univ i)
    rw [Complex.normSq_eq_norm_sq] at hle
    nlinarith [norm_nonneg (U.mat i i)]
  have htr : U.mat.trace = ∑ i : Fin 3, U.mat i i := by simp [Matrix.trace]
  rw [htr]
  calc
    ‖∑ i : Fin 3, U.mat i i‖ ≤ ∑ i : Fin 3, ‖U.mat i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => hnorm i
    _ = 3 := by norm_num

private theorem z3_primitive_root :
    ∃ ω : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  refine ⟨Complex.exp (2 * Real.pi / 3 * Complex.I), ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have hmul : (3 : ℕ) * (2 * Real.pi / 3 * Complex.I) = (2 * Real.pi) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_two_pi_mul_I]
  · intro heq
    have hre := congrArg Complex.re heq
    rw [show (2 * Real.pi / 3 * Complex.I : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring] at hre
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hsub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith

theorem su3CenterElem_trace {ω : ℂ} (hω : ω ^ 3 = 1) (U : SU3) :
    (su3CenterElem hω * U).mat.trace = ω * U.mat.trace := by
  rw [SU3.mat_mul]
  simp [su3CenterElem, SU3.mat, Matrix.trace, Matrix.diag, Finset.mul_sum]

theorem integral_su3Haar_trace_mul_left (V : SU3) :
    ∫ G : SU3, (G * V).mat.trace ∂su3Haar = 0 := by
  obtain ⟨ω, hω, hne⟩ := z3_primitive_root
  have hmp := measurePreserving_su3Haar_mul_left (su3CenterElem hω)
  have hint : Integrable (fun G : SU3 => (G * V).mat.trace) su3Haar :=
    (SU3.continuous_trace.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift :
      (∫ G : SU3, (G * V).mat.trace ∂su3Haar) =
        ∫ G : SU3, (su3CenterElem hω * G * V).mat.trace ∂su3Haar := by
    conv_lhs =>
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hint.aestronglyMeasurable)]
  have hscale :
      (∫ G : SU3, (su3CenterElem hω * G * V).mat.trace ∂su3Haar) =
        ω * ∫ G : SU3, (G * V).mat.trace ∂su3Haar := by
    have hpt : (fun G : SU3 => (su3CenterElem hω * G * V).mat.trace) =
        fun G => ω * (G * V).mat.trace := by
      funext G
      rw [mul_assoc, su3CenterElem_trace hω (G * V)]
    rw [hpt, integral_const_mul]
  have h12 : (∫ G : SU3, (G * V).mat.trace ∂su3Haar) =
      ω * ∫ G : SU3, (G * V).mat.trace ∂su3Haar := hshift.trans hscale
  have hzero : (1 - ω) * ∫ G : SU3, (G * V).mat.trace ∂su3Haar = 0 := by
    calc
      (1 - ω) * ∫ G : SU3, (G * V).mat.trace ∂su3Haar
          = (∫ G : SU3, (G * V).mat.trace ∂su3Haar) -
              ω * ∫ G : SU3, (G * V).mat.trace ∂su3Haar := by ring
      _ = (∫ G : SU3, (G * V).mat.trace ∂su3Haar) -
            ∫ G : SU3, (G * V).mat.trace ∂su3Haar := by rw [← h12]
      _ = 0 := sub_self _
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne.symm)

theorem integral_su3Haar_irrepMat_eq_zero {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0)
    (i j : Fin (irrepDim p q)) :
    ∫ U : SU3, su3IrrepMat p q U i j ∂su3Haar = 0 := by
  have hdim00 : irrepDim 0 0 = 1 := by simp [irrepDim]
  let idx0 : Fin (irrepDim 0 0) := ⟨0, by omega⟩
  have h00 : ∀ U : SU3, su3IrrepMat 0 0 U idx0 idx0 = 1 := fun U => by
    have htr : (su3IrrepMat 0 0 U).trace = su3MatChar 0 0 U := su3IrrepMat_trace 0 0 U
    have hchar : su3MatChar 0 0 U = 1 := by
      obtain ⟨Q, a, b, hQ⟩ := SU3.exists_conj_su3Diag U
      have hconj := su3MatChar_conj 0 0 Q U
      rw [hQ, su3MatChar_su3Diag] at hconj
      rw [← hconj]
      exact su3Char_zero_zero a b
    have hsum : (su3IrrepMat 0 0 U).trace = su3IrrepMat 0 0 U idx0 idx0 := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_eq_single idx0 (fun k _ hk => absurd (Fin.ext ?_) hk)
        (fun h => absurd (Finset.mem_univ idx0) h)
      have := k.2
      omega
    rw [← hsum, htr, hchar]
  have horth := su3IrrepMat_orthogonality p q 0 0 i j idx0 idx0
  have hnot : ¬(p = 0 ∧ q = 0) := fun ⟨hp, hq⟩ => hpq.elim (fun h => h hp) (fun h => h hq)
  simp only [hnot, ↓reduceDIte] at horth
  simpa [h00] using horth

/-! ### D-Dimensional Product Haar Measures and Gauge Measure Preservation -/

/-- Product Haar probability measure on `LinkConfigD D L`. -/
noncomputable def linkHaarD (D : ℕ) (L : Fin D → ℕ) : Measure (LinkConfigD D L) :=
  Measure.pi fun _ : LinkD D L => su3Haar

/-- Product Haar probability measure on `GaugeTransformD D L`. -/
noncomputable def gaugeHaarD (D : ℕ) (L : Fin D → ℕ) : Measure (GaugeTransformD D L) :=
  Measure.pi fun _ : SiteD D L => su3Haar

instance (D : ℕ) (L : Fin D → ℕ) : IsProbabilityMeasure (linkHaarD D L) := by
  unfold linkHaarD; infer_instance

instance (D : ℕ) (L : Fin D → ℕ) : IsProbabilityMeasure (gaugeHaarD D L) := by
  unfold gaugeHaarD; infer_instance

private theorem measurePreserving_pi_su3_shift {ι : Type*} [Fintype ι]
    (a b : ι → SU3) :
    MeasurePreserving (fun U : ι → SU3 => fun i => a i * U i * b i)
      (Measure.pi fun _ : ι => su3Haar) (Measure.pi fun _ : ι => su3Haar) := by
  have hcoord : ∀ i : ι,
      MeasurePreserving (fun x : SU3 => a i * x * b i) su3Haar su3Haar := fun i =>
    (measurePreserving_su3Haar_mul_right (b i)).comp (measurePreserving_su3Haar_mul_left (a i))
  refine ⟨measurable_pi_iff.mpr fun i => (hcoord i).measurable.comp (measurable_pi_apply i), ?_⟩
  refine (Measure.pi_eq fun E hE => ?_).symm
  have hm : Measurable (fun (U : ι → SU3) (i : ι) => a i * U i * b i) :=
    measurable_pi_iff.mpr fun i => (hcoord i).measurable.comp (measurable_pi_apply i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
  have hpre : (fun (U : ι → SU3) (i : ι) => a i * U i * b i) ⁻¹' (Set.univ.pi E) =
      Set.univ.pi fun i => (fun x => a i * x * b i) ⁻¹' E i := by
    ext U; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (hcoord i).measure_preimage (hE i).nullMeasurableSet

theorem measurePreserving_gaugeActD {D : ℕ} {L : Fin D → ℕ} (g : GaugeTransformD D L) :
    MeasurePreserving (gaugeActD g) (linkHaarD D L) (linkHaarD D L) := by
  unfold linkHaarD
  have heq : (gaugeActD g : LinkConfigD D L → LinkConfigD D L) =
      fun (U : LinkConfigD D L) (e : SiteD D L × Fin D) =>
        g e.1 * U e * (g (stepSucc e.1 e.2))⁻¹ := rfl
  rw [heq]
  exact measurePreserving_pi_su3_shift
    (fun (e : SiteD D L × Fin D) => g e.1)
    (fun (e : SiteD D L × Fin D) => (g (stepSucc e.1 e.2))⁻¹)

/-- Single-site gauge transformation supported at `x₀` with value `G : SU3`. -/
noncomputable def siteGaugeD {D : ℕ} {L : Fin D → ℕ} (x₀ : SiteD D L) (G : SU3) :
    GaugeTransformD D L :=
  fun x => if x = x₀ then G else 1

/-- Single-site gauge action at `x₀` by `G : SU3`. -/
noncomputable def siteGaugeActD {D : ℕ} {L : Fin D → ℕ} (x₀ : SiteD D L) (G : SU3) :
    LinkConfigD D L → LinkConfigD D L :=
  gaugeActD (siteGaugeD x₀ G)

theorem measurePreserving_siteGaugeActD {D : ℕ} {L : Fin D → ℕ} (x₀ : SiteD D L) (G : SU3) :
    MeasurePreserving (siteGaugeActD x₀ G) (linkHaarD D L) (linkHaarD D L) :=
  measurePreserving_gaugeActD (siteGaugeD x₀ G)

theorem measurePreserving_centerSheetActDAt {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (μ : Fin D) (s : Fin (L μ)) :
    MeasurePreserving (centerSheetActDAt hω μ s) (linkHaarD D L) (linkHaarD D L) := by
  let a : LinkD D L → SU3 := fun e => if e.2 = μ ∧ e.1 μ = s then su3CenterElem hω else 1
  let b : LinkD D L → SU3 := fun _ => 1
  have heq : (centerSheetActDAt hω μ s : LinkConfigD D L → LinkConfigD D L) =
      fun U e => a e * U e * b e := by
    funext U e
    dsimp [centerSheetActDAt, a, b]
    split_ifs <;> simp
  rw [heq]
  unfold linkHaarD
  exact measurePreserving_pi_su3_shift a b

/-! ### Continuity and Partition Function Positivity -/

theorem continuous_plaquetteD {D : ℕ} {L : Fin D → ℕ} (p : PlaqD D L) :
    Continuous (fun U : LinkConfigD D L => plaquetteD U p) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, _⟩⟩
  unfold plaquetteD
  dsimp only
  exact (((continuous_apply (x, μ)).mul (continuous_apply (stepSucc x μ, ν))).mul
    (continuous_inv.comp (continuous_apply (stepSucc x ν, μ)))).mul
    (continuous_inv.comp (continuous_apply (x, ν)))

theorem continuous_wilsonActionD {D : ℕ} {L : Fin D → ℕ} (β : ℝ) :
    Continuous (wilsonActionD (D := D) (L := L) β) :=
  continuous_const.mul (continuous_finsetSum (Finset.univ : Finset (PlaqD D L)) fun p _ =>
    continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
      (SU3.continuous_trace.comp (continuous_plaquetteD p)))))

theorem continuous_magneticActionD {D : ℕ} {L : Fin D → ℕ} (β : ℝ) :
    Continuous (magneticActionD (D := D) (L := L) β) :=
  continuous_const.mul (continuous_finsetSum
    (Finset.univ.filter (fun p : PlaqD D L => 0 < p.2.1.1.1)) fun p _ =>
    continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
      (SU3.continuous_trace.comp (continuous_plaquetteD p)))))

/-- `D`-dimensional torus partition function `Z_Λ^{(D)}(β) = ∫ exp(-S_W^{(D)}(β, U)) dμ`. -/
noncomputable def su3dPartitionZ {D : ℕ} {L : Fin D → ℕ} (β : ℝ) : ℝ :=
  ∫ U : LinkConfigD D L, Real.exp (-wilsonActionD β U) ∂linkHaarD D L

theorem wilsonActionD_le {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (U : LinkConfigD D L) :
    wilsonActionD β U ≤ |β| * 2 * (Fintype.card (PlaqD D L) : ℝ) := by
  unfold wilsonActionD
  have hterm : ∀ p : PlaqD D L, |1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re| ≤ 2 := fun p => by
    have htr := (plaquetteD U p).abs_trace_re_le_three_d
    rw [abs_le] at htr ⊢
    constructor <;> linarith
  have hsum : |∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)| ≤
      2 * (Fintype.card (PlaqD D L) : ℝ) := by
    calc
      |∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)|
          ≤ ∑ p : PlaqD D L, |1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : PlaqD D L, (2 : ℝ) := Finset.sum_le_sum fun p _ => hterm p
      _ = 2 * (Fintype.card (PlaqD D L) : ℝ) := by simp; ring
  calc
    β * ∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)
        ≤ |β * ∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)| :=
          le_abs_self _
    _ = |β| * |∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)| := abs_mul _ _
    _ ≤ |β| * (2 * (Fintype.card (PlaqD D L) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg β)
    _ = |β| * 2 * (Fintype.card (PlaqD D L) : ℝ) := by ring

theorem su3dPartitionZ_pos {D : ℕ} {L : Fin D → ℕ} (β : ℝ) :
    0 < su3dPartitionZ (D := D) (L := L) β := by
  unfold su3dPartitionZ
  have hint : Integrable (fun U : LinkConfigD D L => Real.exp (-wilsonActionD β U))
      (linkHaarD D L) :=
    (Real.continuous_exp.comp (continuous_wilsonActionD β).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let c : ℝ := Real.exp (-(|β| * 2 * (Fintype.card (PlaqD D L) : ℝ)))
  have hle : c ≤ ∫ U : LinkConfigD D L, Real.exp (-wilsonActionD β U) ∂linkHaarD D L := by
    have hc : (∫ _U : LinkConfigD D L, c ∂linkHaarD D L) = c := by simp [Measure.real]
    rw [← hc]
    exact integral_mono (integrable_const _) hint fun U =>
      Real.exp_le_exp.mpr (neg_le_neg (wilsonActionD_le β U))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-! ### Gauge Averaging, Open-Path Vanishing, and Polyakov `ℤ₃` Vanishing -/

/-- Finite-volume gauge averaging identity against the `D`-dimensional Wilson measure. -/
theorem su3d_gauge_averaging {D : ℕ} {L : Fin D → ℕ} (β : ℝ)
    {F : LinkConfigD D L → ℂ} (hF : Continuous F) :
    (∫ U : LinkConfigD D L, F U * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L) =
      ∫ U : LinkConfigD D L, (∫ g : GaugeTransformD D L, F (gaugeActD g U) ∂gaugeHaarD D L) *
        (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L := by
  have hconst : ∀ g : GaugeTransformD D L,
      (∫ U : LinkConfigD D L, F (gaugeActD g U) * (Real.exp (-wilsonActionD β U) : ℂ)
        ∂linkHaarD D L) =
        ∫ U : LinkConfigD D L, F U * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L := by
    intro g
    have hmp := measurePreserving_gaugeActD (L := L) g
    have hint : Integrable (fun U : LinkConfigD D L =>
        F U * (Real.exp (-wilsonActionD β U) : ℂ)) (linkHaarD D L) :=
      (hF.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_wilsonActionD β).neg))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hact : (fun U : LinkConfigD D L =>
        F (gaugeActD g U) * (Real.exp (-wilsonActionD β U) : ℂ)) =
        fun U => F (gaugeActD g U) * (Real.exp (-wilsonActionD β (gaugeActD g U)) : ℂ) := by
      funext U; rw [wilsonActionD_gaugeActD]
    rw [hact]
    conv_rhs =>
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hint.aestronglyMeasurable)]
  have havg :
      (∫ U : LinkConfigD D L, F U * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L) =
        ∫ g : GaugeTransformD D L, ∫ U : LinkConfigD D L,
          F (gaugeActD g U) * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L
          ∂gaugeHaarD D L := by
    have hc : (∫ _g : GaugeTransformD D L,
        ∫ U : LinkConfigD D L, F U * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L
        ∂gaugeHaarD D L) =
        ∫ U : LinkConfigD D L, F U * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L := by
      simp [Measure.real]
    rw [← hc]
    exact integral_congr_ae (ae_of_all _ fun g => (hconst g).symm)
  rw [havg]
  have hcont_prod : Continuous (fun p : GaugeTransformD D L × LinkConfigD D L =>
      F (gaugeActD p.1 p.2) * (Real.exp (-wilsonActionD β p.2) : ℂ)) := by
    have hact_cont : Continuous (fun p : GaugeTransformD D L × LinkConfigD D L =>
        gaugeActD p.1 p.2) := by
      refine continuous_pi fun e => ?_
      have h1 : Continuous (fun p : GaugeTransformD D L × LinkConfigD D L => p.1 e.1) :=
        (continuous_apply e.1).comp continuous_fst
      have h2 : Continuous (fun p : GaugeTransformD D L × LinkConfigD D L => p.2 e) :=
        (continuous_apply e).comp continuous_snd
      have h3 : Continuous (fun p : GaugeTransformD D L × LinkConfigD D L =>
          (p.1 (stepSucc e.1 e.2))⁻¹) :=
        ((continuous_apply (stepSucc e.1 e.2)).comp continuous_fst).inv
      exact (h1.mul h2).mul h3
    exact (hF.comp hact_cont).mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_wilsonActionD β).comp continuous_snd).neg))
  have hint_prod : Integrable (fun p : GaugeTransformD D L × LinkConfigD D L =>
      F (gaugeActD p.1 p.2) * (Real.exp (-wilsonActionD β p.2) : ℂ))
      ((gaugeHaarD D L).prod (linkHaarD D L)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  exact integral_mul_const _ _

/-- Directed lattice step `(x, μ, fwd)` where `fwd = true` traverses `(x, μ)` forward and
`fwd = false` traverses `(stepPred x μ, μ)⁻¹` backward. -/
def pathStepEnd {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (s : Fin D × Bool) : SiteD D L :=
  if s.2 then stepSucc x s.1 else stepPred x s.1

/-- Endpoint of a lattice path `γ` starting at `x`. -/
def pathEnd {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) : List (Fin D × Bool) → SiteD D L
  | [] => x
  | s :: rest => pathEnd (pathStepEnd x s) rest

/-- Ordered `SU(3)` holonomy along a lattice path `γ` starting at `x`. -/
noncomputable def pathHolonomyD {D : ℕ} {L : Fin D → ℕ} (U : LinkConfigD D L)
    (x : SiteD D L) : List (Fin D × Bool) → SU3
  | [] => 1
  | s :: rest =>
    (if s.2 then U (x, s.1) else (U (stepPred x s.1, s.1))⁻¹) *
      pathHolonomyD U (pathStepEnd x s) rest

theorem pathHolonomyD_gaugeActD {D : ℕ} {L : Fin D → ℕ} (g : GaugeTransformD D L)
    (U : LinkConfigD D L) (x : SiteD D L) (γ : List (Fin D × Bool)) :
    pathHolonomyD (gaugeActD g U) x γ =
      g x * pathHolonomyD U x γ * (g (pathEnd x γ))⁻¹ := by
  induction γ generalizing x with
  | nil => simp [pathHolonomyD, pathEnd]
  | cons s rest ih =>
    have ih' := ih (pathStepEnd x s)
    unfold pathHolonomyD pathEnd
    rw [ih']
    cases hs : s.2
    · have hstep : pathStepEnd x s = stepPred x s.1 := by simp [pathStepEnd, hs]
      have hsucc : stepSucc (stepPred x s.1) s.1 = x := stepSucc_stepPred x s.1
      simp only [Bool.false_eq_true, ↓reduceIte, gaugeActD, _root_.mul_inv_rev, inv_inv,
        hsucc, hstep]
      simp only [mul_assoc, inv_mul_cancel_left]
    · have hstep : pathStepEnd x s = stepSucc x s.1 := by simp [pathStepEnd, hs]
      simp only [↓reduceIte, gaugeActD, hstep]
      simp only [mul_assoc, inv_mul_cancel_left]

theorem continuous_pathHolonomyD {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L)
    (γ : List (Fin D × Bool)) :
    Continuous (fun U : LinkConfigD D L => pathHolonomyD U x γ) := by
  induction γ generalizing x with
  | nil => exact continuous_const
  | cons s rest ih =>
    unfold pathHolonomyD
    have hhead : Continuous (fun U : LinkConfigD D L =>
        if s.2 then U (x, s.1) else (U (stepPred x s.1, s.1))⁻¹) := by
      cases s.2 <;> simp [continuous_apply]
    exact hhead.mul (ih (pathStepEnd x s))

/-- Vanishing of every open-path non-trivial `SU(3)` irrep expectation at any `β : ℝ`. -/
theorem su3d_open_path_irrep_expectation_zero {D : ℕ} {L : Fin D → ℕ} (β : ℝ)
    (x : SiteD D L) (γ : List (Fin D × Bool)) (hopen : pathEnd x γ ≠ x)
    {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) (i j : Fin (irrepDim p q)) :
    ∫ U : LinkConfigD D L,
      su3IrrepMat p q (pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ)
      ∂linkHaarD D L = 0 := by
  have hsingle : ∀ G : SU3,
      (∫ U : LinkConfigD D L,
        su3IrrepMat p q (pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ)
        ∂linkHaarD D L) =
      ∫ U : LinkConfigD D L,
        su3IrrepMat p q (G * pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ)
        ∂linkHaarD D L := by
    intro G
    have hmp := measurePreserving_siteGaugeActD (L := L) x G
    have hF_cont : Continuous (fun U : LinkConfigD D L =>
        su3IrrepMat p q (pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ)) :=
      ((continuous_su3IrrepMat_entry p q i j).comp (continuous_pathHolonomyD x γ)).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_wilsonActionD β).neg))
    have hint : Integrable (fun U : LinkConfigD D L =>
        su3IrrepMat p q (pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ))
        (linkHaarD D L) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ U : LinkConfigD D L,
        su3IrrepMat p q (pathHolonomyD (siteGaugeActD x G U) x γ) i j *
          (Real.exp (-wilsonActionD β (siteGaugeActD x G U)) : ℂ) =
        su3IrrepMat p q (G * pathHolonomyD U x γ) i j *
          (Real.exp (-wilsonActionD β U) : ℂ) := by
      intro U
      rw [siteGaugeActD, pathHolonomyD_gaugeActD, wilsonActionD_gaugeActD]
      simp [siteGaugeD, hopen]
    conv_lhs =>
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hint.aestronglyMeasurable)]
    exact integral_congr_ae (ae_of_all _ hpt)
  have havg :
      (∫ U : LinkConfigD D L,
        su3IrrepMat p q (pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ)
        ∂linkHaarD D L) =
      ∫ G : SU3, ∫ U : LinkConfigD D L,
        su3IrrepMat p q (G * pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ)
        ∂linkHaarD D L ∂su3Haar := by
    have hc : (∫ _G : SU3, ∫ U : LinkConfigD D L,
        su3IrrepMat p q (pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ)
        ∂linkHaarD D L ∂su3Haar) =
        ∫ U : LinkConfigD D L,
          su3IrrepMat p q (pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ)
          ∂linkHaarD D L := by
      simp [Measure.real]
    rw [← hc]
    exact integral_congr_ae (ae_of_all _ fun G => hsingle G)
  rw [havg]
  have hcont_prod : Continuous (fun p_in : SU3 × LinkConfigD D L =>
      su3IrrepMat p q (p_in.1 * pathHolonomyD p_in.2 x γ) i j *
        (Real.exp (-wilsonActionD β p_in.2) : ℂ)) :=
    ((continuous_su3IrrepMat_entry p q i j).comp
      (continuous_fst.mul ((continuous_pathHolonomyD x γ).comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_wilsonActionD β).comp continuous_snd).neg))
  have hint_prod : Integrable (fun p_in : SU3 × LinkConfigD D L =>
      su3IrrepMat p q (p_in.1 * pathHolonomyD p_in.2 x γ) i j *
        (Real.exp (-wilsonActionD β p_in.2) : ℂ)) (su3Haar.prod (linkHaarD D L)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  rw [Pi.zero_apply]
  have hexp : ∀ G : SU3,
      su3IrrepMat p q (G * pathHolonomyD U x γ) i j * (Real.exp (-wilsonActionD β U) : ℂ) =
        ∑ k : Fin (irrepDim p q),
          (su3IrrepMat p q (pathHolonomyD U x γ) k j * (Real.exp (-wilsonActionD β U) : ℂ)) *
            su3IrrepMat p q G i k := fun G => by
    rw [su3IrrepMat_mul, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum (s := Finset.univ) (f := fun k G =>
    (su3IrrepMat p q (pathHolonomyD U x γ) k j * (Real.exp (-wilsonActionD β U) : ℂ)) *
      su3IrrepMat p q G i k) fun k _ =>
    ((continuous_const.mul (continuous_su3IrrepMat_entry p q i k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, integral_su3Haar_irrepMat_eq_zero hpq i k, mul_zero]

/-- Exact `ℤ₃` center vanishing of any Polyakov loop `polyakovD x μ` for all `β : ℝ`. -/
theorem su3d_polyakov_expectation_zero {D : ℕ} {L : Fin D → ℕ} (β : ℝ)
    (x : SiteD D L) (μ : Fin D) :
    ∫ U : LinkConfigD D L, (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ)
      ∂linkHaarD D L = 0 := by
  obtain ⟨ω, hω, hne⟩ := z3_primitive_root
  let s : Fin (L μ) := ⟨0, lt_of_le_of_lt (Nat.zero_le _) (x μ).2⟩
  have hmp := measurePreserving_centerSheetActDAt (L := L) hω μ s
  have hint : Integrable (fun U : LinkConfigD D L =>
      (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ)) (linkHaarD D L) := by
    have hcont : Continuous (fun U : LinkConfigD D L => polyakovD x μ U) := by
      unfold polyakovD lineHolonomyD
      let rec go : ∀ k : ℕ, Continuous (fun U : LinkConfigD D L =>
          (List.ofFn fun i : Fin k => U (shiftSite x μ i.1, μ)).prod)
        | 0 => continuous_const
        | k + 1 => by
          have hfn : (fun U : LinkConfigD D L =>
              (List.ofFn fun i : Fin (k + 1) => U (shiftSite x μ i.1, μ)).prod) =
              fun U => (List.ofFn fun i : Fin k => U (shiftSite x μ i.castSucc.1, μ)).prod *
                U (shiftSite x μ k, μ) := by
            funext U; rw [List.ofFn_succ', List.prod_concat]; rfl
          rw [hfn]
          exact (go k).mul (continuous_apply _)
      exact go (L μ)
    exact ((SU3.continuous_trace.comp hcont).mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_wilsonActionD β).neg))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift :
      (∫ U : LinkConfigD D L, (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ)
        ∂linkHaarD D L) =
      ∫ U : LinkConfigD D L,
        (polyakovD x μ (centerSheetActDAt hω μ s U)).mat.trace *
          (Real.exp (-wilsonActionD β (centerSheetActDAt hω μ s U)) : ℂ) ∂linkHaarD D L := by
    conv_lhs =>
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hint.aestronglyMeasurable)]
  have hscale :
      (∫ U : LinkConfigD D L,
        (polyakovD x μ (centerSheetActDAt hω μ s U)).mat.trace *
          (Real.exp (-wilsonActionD β (centerSheetActDAt hω μ s U)) : ℂ) ∂linkHaarD D L) =
      ω * ∫ U : LinkConfigD D L,
        (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L := by
    have hpt : ∀ U : LinkConfigD D L,
        (polyakovD x μ (centerSheetActDAt hω μ s U)).mat.trace *
          (Real.exp (-wilsonActionD β (centerSheetActDAt hω μ s U)) : ℂ) =
        ω * ((polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ)) := by
      intro U
      rw [polyakovD_centerSheetActDAt, wilsonActionD_centerSheetActDAt, su3CenterElem_trace]
      ring
    simp_rw [hpt, integral_const_mul]
  have h12 :
      (∫ U : LinkConfigD D L, (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ)
        ∂linkHaarD D L) =
      ω * ∫ U : LinkConfigD D L,
        (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L :=
    hshift.trans hscale
  have hzero : (1 - ω) * ∫ U : LinkConfigD D L,
      (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L = 0 := by
    calc
      (1 - ω) * ∫ U : LinkConfigD D L,
          (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L
          = (∫ U : LinkConfigD D L,
              (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L) -
            ω * ∫ U : LinkConfigD D L,
              (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L := by
          ring
      _ = (∫ U : LinkConfigD D L,
              (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L) -
            (∫ U : LinkConfigD D L,
              (polyakovD x μ U).mat.trace *
                (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L) := by
          rw [← h12]
      _ = 0 := sub_self _
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne.symm)

/-! ### Quantitative Volume-Uniform Elitzur Theorem (`thm:su3d-bianchi-elitzur`) -/

/-- Local symmetry-breaking external field action `-h ∑_e (1/3) Re Tr(U_e)`. -/
noncomputable def extFieldActionD {D : ℕ} {L : Fin D → ℕ} (h : ℝ) (U : LinkConfigD D L) : ℝ :=
  -h * ∑ e : LinkD D L, (1 / 3 : ℝ) * (U e).mat.trace.re

theorem continuous_extFieldActionD {D : ℕ} {L : Fin D → ℕ} (h : ℝ) :
    Continuous (extFieldActionD (D := D) (L := L) h) :=
  continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_const.mul (Complex.continuous_re.comp
      (SU3.continuous_trace.comp (continuous_apply e))))

/-- Partition function with symmetry-breaking field `h`. -/
noncomputable def su3dFieldZ {D : ℕ} {L : Fin D → ℕ} (β h : ℝ) : ℝ :=
  ∫ U : LinkConfigD D L, Real.exp (-(wilsonActionD β U + extFieldActionD h U)) ∂linkHaarD D L

theorem su3dFieldZ_pos {D : ℕ} {L : Fin D → ℕ} (β h : ℝ) :
    0 < su3dFieldZ (D := D) (L := L) β h := by
  unfold su3dFieldZ
  have hint : Integrable (fun U : LinkConfigD D L =>
      Real.exp (-(wilsonActionD β U + extFieldActionD h U))) (linkHaarD D L) :=
    (Real.continuous_exp.comp ((continuous_wilsonActionD β).add
      (continuous_extFieldActionD h)).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hext_bd : ∀ U : LinkConfigD D L,
      extFieldActionD h U ≤ |h| * (Fintype.card (LinkD D L) : ℝ) := fun U => by
      unfold extFieldActionD
      have hterm : ∀ e : LinkD D L, |(1 / 3 : ℝ) * (U e).mat.trace.re| ≤ 1 := fun e => by
        have htr := (U e).abs_trace_re_le_three_d
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
        linarith
      calc
        -h * ∑ e : LinkD D L, (1 / 3 : ℝ) * (U e).mat.trace.re
            ≤ |-h * ∑ e : LinkD D L, (1 / 3 : ℝ) * (U e).mat.trace.re| := le_abs_self _
        _ = |h| * |∑ e : LinkD D L, (1 / 3 : ℝ) * (U e).mat.trace.re| := by
              rw [abs_mul, abs_neg]
        _ ≤ |h| * ∑ e : LinkD D L, |(1 / 3 : ℝ) * (U e).mat.trace.re| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg h)
        _ ≤ |h| * ∑ _e : LinkD D L, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hterm e) (abs_nonneg h)
        _ = |h| * (Fintype.card (LinkD D L) : ℝ) := by simp
  let c : ℝ := Real.exp (-(|β| * 2 * (Fintype.card (PlaqD D L) : ℝ) +
    |h| * (Fintype.card (LinkD D L) : ℝ)))
  have hc : (∫ _U : LinkConfigD D L, c ∂linkHaarD D L) = c := by simp [Measure.real]
  have hle : c ≤ ∫ U : LinkConfigD D L, Real.exp (-(wilsonActionD β U + extFieldActionD h U))
      ∂linkHaarD D L := by
    rw [← hc]
    exact integral_mono (integrable_const _) hint fun U =>
      Real.exp_le_exp.mpr (neg_le_neg (add_le_add (wilsonActionD_le β U) (hext_bd U)))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Normalized expectation in external symmetry-breaking field `h`. -/
noncomputable def su3dFieldExpectation {D : ℕ} {L : Fin D → ℕ} (β h : ℝ)
    (F : LinkConfigD D L → ℂ) : ℂ :=
  ((su3dFieldZ (D := D) (L := L) β h : ℝ) : ℂ)⁻¹ *
    ∫ U : LinkConfigD D L,
      F U * (Real.exp (-(wilsonActionD β U + extFieldActionD h U)) : ℂ) ∂linkHaarD D L

private theorem extFieldActionD_siteGauge_diff_le {D : ℕ} {L : Fin D → ℕ}
    (x₀ : SiteD D L) (G : SU3) (h : ℝ) (U : LinkConfigD D L) :
    |extFieldActionD h (siteGaugeActD x₀ G U) - extFieldActionD h U| ≤
      4 * (D : ℝ) * |h| := by
  let S : Finset (LinkD D L) :=
    (Finset.univ : Finset (Fin D)).image (fun ν => (x₀, ν)) ∪
      (Finset.univ : Finset (Fin D)).image (fun ν => (stepPred x₀ ν, ν))
  have hScard : S.card ≤ 2 * D := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ((Finset.univ : Finset (Fin D)).image (fun ν => (x₀, ν))).card ≤ D :=
      Finset.card_image_le.trans_eq (Finset.card_fin D)
    have h2 : ((Finset.univ : Finset (Fin D)).image (fun ν => (stepPred x₀ ν, ν))).card ≤ D :=
      Finset.card_image_le.trans_eq (Finset.card_fin D)
    omega
  have hzero_out : ∀ e : LinkD D L, e ∉ S →
      (siteGaugeActD x₀ G U e).mat.trace.re = (U e).mat.trace.re := by
    intro e he
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at he
    have hne1 : e.1 ≠ x₀ := fun h1 => he.1 e.2 (Prod.ext h1.symm rfl)
    have hne2 : stepSucc e.1 e.2 ≠ x₀ := by
      intro h2
      apply he.2 e.2
      apply Prod.ext
      · rw [← h2, stepPred_stepSucc]
      · rfl
    simp [siteGaugeActD, gaugeActD, siteGaugeD, hne1, hne2]
  have hterm : ∀ e : LinkD D L,
      |(1 / 3 : ℝ) * (siteGaugeActD x₀ G U e).mat.trace.re -
        (1 / 3 : ℝ) * (U e).mat.trace.re| ≤ if e ∈ S then 2 else 0 := by
    intro e
    split_ifs with he
    · have h1 := (siteGaugeActD x₀ G U e).abs_trace_re_le_three_d
      have h2 := (U e).abs_trace_re_le_three_d
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    · rw [hzero_out e he, sub_self, abs_zero]
  have hdiff_eq :
      extFieldActionD h (siteGaugeActD x₀ G U) - extFieldActionD h U =
        -h * ∑ e : LinkD D L, ((1 / 3 : ℝ) * (siteGaugeActD x₀ G U e).mat.trace.re -
          (1 / 3 : ℝ) * (U e).mat.trace.re) := by
    unfold extFieldActionD
    rw [Finset.sum_sub_distrib]
    ring
  rw [hdiff_eq, abs_mul, abs_neg]
  calc
    |h| * |∑ e : LinkD D L, ((1 / 3 : ℝ) * (siteGaugeActD x₀ G U e).mat.trace.re -
        (1 / 3 : ℝ) * (U e).mat.trace.re)|
        ≤ |h| * ∑ e : LinkD D L, |(1 / 3 : ℝ) * (siteGaugeActD x₀ G U e).mat.trace.re -
            (1 / 3 : ℝ) * (U e).mat.trace.re| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg h)
    _ ≤ |h| * ∑ e : LinkD D L, (if e ∈ S then (2 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hterm e) (abs_nonneg h)
    _ = |h| * (2 * (S.card : ℝ)) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ |h| * (2 * ((2 * D : ℕ) : ℝ)) := by
          gcongr
    _ = 4 * (D : ℝ) * |h| := by push_cast; ring

private theorem abs_exp_sub_one_le {t M : ℝ} (ht : |t| ≤ M) :
    |Real.exp t - 1| ≤ Real.exp M - 1 := by
  have hM : 0 ≤ M := (abs_nonneg t).trans ht
  have h1 : Real.exp t - 1 ≤ Real.exp M - 1 := by
    linarith [Real.exp_le_exp.mpr ((abs_le.mp ht).2)]
  have h2 : -(Real.exp M - 1) ≤ Real.exp t - 1 := by
    have hneg : Real.exp (-M) ≤ Real.exp t := Real.exp_le_exp.mpr ((abs_le.mp ht).1)
    have hinv : Real.exp (-M) = (Real.exp M)⁻¹ := Real.exp_neg M
    have hexp_ge1 : 1 ≤ Real.exp M := Real.one_le_exp hM
    have hexp_pos : 0 < Real.exp M := Real.exp_pos M
    have hdiv := div_nonneg (sq_nonneg (Real.exp M - 1)) hexp_pos.le
    have hmul : (Real.exp M - 1) ^ 2 / Real.exp M = Real.exp M - 2 + (Real.exp M)⁻¹ := by
      field_simp [hexp_pos.ne']
      ring
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- Quantitative volume-uniform Elitzur theorem: in `D` dimensions with `2 ≤ L μ`, any local
single-link order parameter vanishes uniformly as the symmetry-breaking field `h → 0`. -/
theorem elitzur_external_field_bound {D : ℕ} {L : Fin D → ℕ}
    (x₀ : SiteD D L) (μ : Fin D) (hL : 2 ≤ L μ) (β h : ℝ) :
    ‖su3dFieldExpectation (D := D) (L := L) β h
        (fun U => (1 / 3 : ℂ) * (U (x₀, μ)).mat.trace)‖ ≤
      Real.exp (4 * (D : ℝ) * |h|) - 1 := by
  have hstep_ne : stepSucc x₀ μ ≠ x₀ := stepSucc_ne_self x₀ μ hL
  let w : LinkConfigD D L → ℝ := fun U => Real.exp (-(wilsonActionD β U + extFieldActionD h U))
  have hw_pos : ∀ U, 0 < w U := fun U => Real.exp_pos _
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp ((continuous_wilsonActionD β).add (continuous_extFieldActionD h)).neg
  have hZ_eq : su3dFieldZ (D := D) (L := L) β h = ∫ U, w U ∂linkHaarD D L := rfl
  have hZ_pos : 0 < su3dFieldZ (D := D) (L := L) β h := su3dFieldZ_pos β h
  let F : LinkConfigD D L → ℂ := fun U => (1 / 3 : ℂ) * (U (x₀, μ)).mat.trace
  have hF_cont : Continuous F :=
    continuous_const.mul (SU3.continuous_trace.comp (continuous_apply (x₀, μ)))
  have hF_bd : ∀ U : LinkConfigD D L, ‖F U‖ ≤ 1 := fun U => by
    dsimp [F]
    rw [norm_mul, norm_div, norm_one, show ‖(3 : ℂ)‖ = 3 by norm_num]
    linarith [(U (x₀, μ)).norm_trace_le_three]
  have hshift_U : ∀ G : SU3,
      (∫ U : LinkConfigD D L, F U * (w U : ℂ) ∂linkHaarD D L) =
        ∫ U : LinkConfigD D L,
          F (siteGaugeActD x₀ G U) * (w (siteGaugeActD x₀ G U) : ℂ) ∂linkHaarD D L := by
    intro G
    have hmp := measurePreserving_siteGaugeActD (L := L) x₀ G
    have hint : Integrable (fun U : LinkConfigD D L => F U * (w U : ℂ)) (linkHaarD D L) :=
      (hF_cont.mul (Complex.continuous_ofReal.comp hw_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    conv_lhs =>
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hint.aestronglyMeasurable)]
  have hvanish_G : ∀ U : LinkConfigD D L,
      ∫ G : SU3, F (siteGaugeActD x₀ G U) * (w U : ℂ) ∂su3Haar = 0 := by
    intro U
    have hpt : (fun G : SU3 => F (siteGaugeActD x₀ G U) * (w U : ℂ)) =
        fun G => ((1 / 3 : ℂ) * (w U : ℂ)) * (G * U (x₀, μ)).mat.trace := by
      funext G
      dsimp [F, siteGaugeActD, gaugeActD, siteGaugeD]
      simp only [↓reduceIte, hstep_ne, inv_one, SU3.mat_one, mul_one]
      ring
    rw [hpt, integral_const_mul, integral_su3Haar_trace_mul_left, mul_zero]
  have hact_cont : Continuous (fun p : SU3 × LinkConfigD D L =>
      siteGaugeActD x₀ p.1 p.2) := by
    refine continuous_pi fun e => ?_
    have h1 : Continuous (fun p : SU3 × LinkConfigD D L => if e.1 = x₀ then p.1 else 1) := by
      by_cases he : e.1 = x₀
      · simp [he, continuous_fst]
      · simp [he, continuous_const]
    have h2 : Continuous (fun p : SU3 × LinkConfigD D L => p.2 e) :=
      (continuous_apply e).comp continuous_snd
    have h3 : Continuous (fun p : SU3 × LinkConfigD D L =>
        (if stepSucc e.1 e.2 = x₀ then p.1 else 1)⁻¹) := by
      by_cases he : stepSucc e.1 e.2 = x₀
      · simp only [he, ↓reduceIte]; exact continuous_inv.comp continuous_fst
      · simp [he, continuous_const]
    exact (h1.mul h2).mul h3
  have hdiff_eq :
      (∫ U : LinkConfigD D L, F U * (w U : ℂ) ∂linkHaarD D L) =
        ∫ U : LinkConfigD D L, ∫ G : SU3,
          F (siteGaugeActD x₀ G U) * ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ)
          ∂su3Haar ∂linkHaarD D L := by
    have havg :
        (∫ U : LinkConfigD D L, F U * (w U : ℂ) ∂linkHaarD D L) =
          ∫ G : SU3, ∫ U : LinkConfigD D L,
            F (siteGaugeActD x₀ G U) * (w (siteGaugeActD x₀ G U) : ℂ) ∂linkHaarD D L ∂su3Haar := by
      have hc : (∫ _G : SU3, ∫ U : LinkConfigD D L, F U * (w U : ℂ) ∂linkHaarD D L ∂su3Haar) =
          ∫ U : LinkConfigD D L, F U * (w U : ℂ) ∂linkHaarD D L := by
        simp [Measure.real]
      rw [← hc]
      exact integral_congr_ae (ae_of_all _ hshift_U)
    have hint1 : Integrable (fun p : SU3 × LinkConfigD D L =>
        F (siteGaugeActD x₀ p.1 p.2) * (w (siteGaugeActD x₀ p.1 p.2) : ℂ))
        (su3Haar.prod (linkHaarD D L)) :=
      ((hF_cont.comp hact_cont).mul
        (Complex.continuous_ofReal.comp (hw_cont.comp hact_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p : SU3 × LinkConfigD D L =>
        F (siteGaugeActD x₀ p.1 p.2) * (w p.2 : ℂ))
        (su3Haar.prod (linkHaarD D L)) :=
      ((hF_cont.comp hact_cont).mul
        (Complex.continuous_ofReal.comp
          (hw_cont.comp continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub : (∫ U : LinkConfigD D L, ∫ G : SU3,
        F (siteGaugeActD x₀ G U) * (w U : ℂ) ∂su3Haar ∂linkHaarD D L) = 0 := by
      simp_rw [hvanish_G, integral_zero]
    rw [havg, integral_integral_swap hint1,
      ← sub_zero (∫ U : LinkConfigD D L, ∫ G : SU3,
        F (siteGaugeActD x₀ G U) * (w (siteGaugeActD x₀ G U) : ℂ) ∂su3Haar ∂linkHaarD D L)]
    conv_lhs => rhs; rw [← hsub]
    rw [← integral_sub hint1.integral_prod_right hint2.integral_prod_right]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    have hi1 : Integrable (fun G : SU3 =>
        F (siteGaugeActD x₀ G U) * (w (siteGaugeActD x₀ G U) : ℂ)) su3Haar :=
      ((hF_cont.comp (hact_cont.comp (continuous_id.prodMk continuous_const))).mul
        (Complex.continuous_ofReal.comp (hw_cont.comp (hact_cont.comp
          (continuous_id.prodMk continuous_const))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun G : SU3 => F (siteGaugeActD x₀ G U) * (w U : ℂ)) su3Haar :=
      ((hF_cont.comp (hact_cont.comp (continuous_id.prodMk continuous_const))).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun G => ?_)
    push_cast; ring
  have hpt_bd : ∀ (U : LinkConfigD D L) (G : SU3),
      ‖F (siteGaugeActD x₀ G U) * ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ)‖ ≤
        w U * (Real.exp (4 * (D : ℝ) * |h|) - 1) := by
    intro U G
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hW_rat : w (siteGaugeActD x₀ G U) - w U =
        w U * (Real.exp (extFieldActionD h U - extFieldActionD h (siteGaugeActD x₀ G U)) - 1) := by
      have hact_eq : wilsonActionD β (siteGaugeActD x₀ G U) = wilsonActionD β U :=
        wilsonActionD_gaugeActD β _ U
      dsimp [w]
      rw [hact_eq, mul_sub_one, ← Real.exp_add]
      have hadd : -(wilsonActionD β U + extFieldActionD h U) +
          (extFieldActionD h U - extFieldActionD h (siteGaugeActD x₀ G U)) =
          -(wilsonActionD β U + extFieldActionD h (siteGaugeActD x₀ G U)) := by ring
      rw [hadd]
    have hdiff_abs : |extFieldActionD h U - extFieldActionD h (siteGaugeActD x₀ G U)| ≤
        4 * (D : ℝ) * |h| := by
      rw [abs_sub_comm]
      exact extFieldActionD_siteGauge_diff_le x₀ G h U
    have hsub_le := abs_exp_sub_one_le hdiff_abs
    rw [hW_rat, abs_mul, abs_of_pos (hw_pos U)]
    calc
      ‖F (siteGaugeActD x₀ G U)‖ *
          (w U * |Real.exp (extFieldActionD h U - extFieldActionD h (siteGaugeActD x₀ G U)) - 1|)
          ≤ 1 * (w U * (Real.exp (4 * (D : ℝ) * |h|) - 1)) := by
            gcongr
            exact hF_bd _
      _ = w U * (Real.exp (4 * (D : ℝ) * |h|) - 1) := one_mul _
  have hint_norm :
      ‖∫ U : LinkConfigD D L, F U * (w U : ℂ) ∂linkHaarD D L‖ ≤
        su3dFieldZ (D := D) (L := L) β h * (Real.exp (4 * (D : ℝ) * |h|) - 1) := by
    rw [hdiff_eq]
    have h1 : ‖∫ U : LinkConfigD D L, ∫ G : SU3,
          F (siteGaugeActD x₀ G U) * ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ)
          ∂su3Haar ∂linkHaarD D L‖ ≤
        ∫ U : LinkConfigD D L, ‖∫ G : SU3,
          F (siteGaugeActD x₀ G U) * ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ)
          ∂su3Haar‖ ∂linkHaarD D L :=
      norm_integral_le_integral_norm _
    have hint_diff_prod : Integrable (fun p : SU3 × LinkConfigD D L =>
        F (siteGaugeActD x₀ p.1 p.2) * ((w (siteGaugeActD x₀ p.1 p.2) - w p.2 : ℝ) : ℂ))
        (su3Haar.prod (linkHaarD D L)) :=
      ((hF_cont.comp hact_cont).mul (Complex.continuous_ofReal.comp
        ((hw_cont.comp hact_cont).sub
          (hw_cont.comp continuous_snd)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : (∫ U : LinkConfigD D L, ‖∫ G : SU3,
          F (siteGaugeActD x₀ G U) * ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ)
          ∂su3Haar‖ ∂linkHaarD D L) ≤
        ∫ U : LinkConfigD D L, w U * (Real.exp (4 * (D : ℝ) * |h|) - 1) ∂linkHaarD D L := by
      have hiL : Integrable (fun U : LinkConfigD D L => ‖∫ G : SU3,
          F (siteGaugeActD x₀ G U) * ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ)
          ∂su3Haar‖) (linkHaarD D L) :=
        hint_diff_prod.integral_prod_right.norm
      refine integral_mono hiL ((hw_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun U => ?_
      have hiG : ‖∫ G : SU3, F (siteGaugeActD x₀ G U) *
            ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ) ∂su3Haar‖ ≤
          ∫ G : SU3, ‖F (siteGaugeActD x₀ G U) *
            ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ)‖ ∂su3Haar :=
        norm_integral_le_integral_norm _
      have hG_bd : ∫ G : SU3, ‖F (siteGaugeActD x₀ G U) *
            ((w (siteGaugeActD x₀ G U) - w U : ℝ) : ℂ)‖ ∂su3Haar ≤
          w U * (Real.exp (4 * (D : ℝ) * |h|) - 1) := by
        have hconst_G : (∫ _G : SU3, w U * (Real.exp (4 * (D : ℝ) * |h|) - 1) ∂su3Haar) =
            w U * (Real.exp (4 * (D : ℝ) * |h|) - 1) := by simp [Measure.real]
        rw [← hconst_G]
        refine integral_mono ?_ (integrable_const _) (fun G => hpt_bd U G)
        exact (((hF_cont.comp (hact_cont.comp (continuous_id.prodMk continuous_const))).mul
          (Complex.continuous_ofReal.comp ((hw_cont.comp (hact_cont.comp
            (continuous_id.prodMk continuous_const))).sub
            continuous_const))).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact hiG.trans hG_bd
    rw [integral_mul_const] at h2
    exact h1.trans (h2.trans_eq (by rw [hZ_eq]))
  unfold su3dFieldExpectation
  change ‖((su3dFieldZ (D := D) (L := L) β h : ℝ) : ℂ)⁻¹ *
      ∫ U : LinkConfigD D L, F U * (w U : ℂ) ∂linkHaarD D L‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos,
    inv_mul_le_iff₀ hZ_pos]
  simpa [mul_comm] using hint_norm

end

end BotgeAnalysisLean
