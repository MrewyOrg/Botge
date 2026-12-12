/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3BesselPositivity
public import BotgeAnalysisLean.SU3FlagCoords
public import BotgeAnalysisLean.SU3Haar

import BotgeAnalysisLean.SU3AlcoveTiling
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weyl Integration Formula on `SU(3)` and Haar–Weyl Unification

Proves Weyl's integration formula on `SU(3)` from first principles using the conjugation chart
`su3ConjChart : ℝ⁸ → SU(3)` (`SU3AlcoveFlag`), its decoupled Jacobian
`|(su3ConjDeriv x).det| = ω_flag(x) · |Δ(θ₁, θ₂)|²` (`SU3FlagCoords`), local transition
inverses via `HasStrictFDerivAt.localInverse`, flat `ℝ⁸` change of variables
(`lintegral_image_eq_lintegral_abs_det_fderiv_mul`), `SecondCountableTopology` measure-zero
omitted-locus elimination, Haar uniqueness (`su3Haar_eq_of_isMulLeftInvariant`), and the `S₃`
alcove tiling (`SU3AlcoveTiling`):

  `∫ U : SU3, f U ∂su3Haar = su3WeylIntegral (fun θ₁ θ₂ => f (su3Diag θ₁ θ₂))`

for every continuous conjugation-invariant `f : SU3 → ℂ`. Deduces the exact unification of the
matrix Haar plaquette partition function, character coefficients, open-lattice rectangular
partition function, and Wilson-loop area law with the Bars–Creutz Weyl-integral formulas.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Matrix MeasureTheory Topology
open scoped ENNReal Matrix.Norms.Elementwise

/-! ### Part 1: Boundary and Omitted-Locus Measure Zero -/

private theorem volume_coord_eq_zero (k : Fin 8) (c : ℝ) :
    volume {x : Fin 8 → ℝ | x k = c} = 0 := by
  let L : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  have hL : L ≠ 0 := by
    intro h0
    have h := congrFun (congrArg DFunLike.coe h0) (Pi.single k 1)
    simp [L] at h
  exact volume_hyperplane_eq_zero volume L hL c

private theorem volume_lin01_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {x : Fin 8 → ℝ | a * x 0 + b * x 1 = c} = 0 := by
  let L : (Fin 8 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => a * x 0 + b * x 1
      map_add' := fun u v => by simp; ring
      map_smul' := fun r v => by simp; ring }
  have hL : L ≠ 0 := by
    intro h0
    rcases hab with ha | hb
    · have h := congrFun (congrArg DFunLike.coe h0) (Pi.single 0 1)
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.single_eq_same,
        mul_one, Pi.single_eq_of_ne (by decide : (1 : Fin 8) ≠ 0), mul_zero, add_zero] at h
      exact ha h
    · have h := congrFun (congrArg DFunLike.coe h0) (Pi.single 1 1)
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.single_eq_same,
        mul_one, Pi.single_eq_of_ne (by decide : (0 : Fin 8) ≠ 1), mul_zero, zero_add] at h
      exact hb h
  exact volume_hyperplane_eq_zero volume L hL c

/-- The boundary `su3ChartCompact \ su3ChartOpen` of the 8D conjugation-chart domain is covered
by 15 affine hyperplanes and therefore has Lebesgue measure zero. -/
theorem volume_su3ChartBoundary_eq_zero : volume (su3ChartCompact \ su3ChartOpen) = 0 := by
  let S : Set (Fin 8 → ℝ) :=
    {x | 1 * x 0 + (-1) * x 1 = 0} ∪
    {x | 1 * x 0 + 2 * x 1 = 0} ∪
    {x | 2 * x 0 + 1 * x 1 = -2 * Real.pi} ∪
    {x | x 2 = 0} ∪ {x | x 2 = Real.pi / 2} ∪
    {x | x 3 = 0} ∪ {x | x 3 = Real.pi / 2} ∪
    {x | x 4 = -Real.pi} ∪ {x | x 4 = Real.pi} ∪
    {x | x 5 = -Real.pi} ∪ {x | x 5 = Real.pi} ∪
    {x | x 6 = 0} ∪ {x | x 6 = Real.pi / 2} ∪
    {x | x 7 = -Real.pi} ∪ {x | x 7 = Real.pi}
  have hS0 : volume S = 0 := by
    have h01 := volume_lin01_eq_zero 1 (-1) 0 (Or.inl one_ne_zero)
    have h02 := volume_lin01_eq_zero 1 2 0 (Or.inl one_ne_zero)
    have h03 := volume_lin01_eq_zero 2 1 (-2 * Real.pi) (Or.inr one_ne_zero)
    repeat first | apply measure_union_null | exact h01 | exact h02 | exact h03 |
      exact volume_coord_eq_zero _ _
  have hsub : su3ChartCompact \ su3ChartOpen ⊆ S := by
    intro x ⟨hc, hno⟩
    rcases hc with ⟨⟨a1, a2, a3⟩, b2l, b2u, b3l, b3u, b4l, b4u, b5l, b5u, b6l, b6u, b7l, b7u⟩
    by_contra hnS
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, not_or] at hnS
    rcases hnS with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩, e11⟩, e12⟩, e13⟩, e14⟩, e15⟩
    apply hno
    refine ⟨⟨lt_of_le_of_ne a1 (fun h => e1 (by linarith)),
        lt_of_le_of_ne a2 (fun h => e2 (by linarith)),
        lt_of_le_of_ne a3 (fun h => e3 (by linarith))⟩,
      lt_of_le_of_ne b2l (Ne.symm e4), lt_of_le_of_ne b2u e5,
      lt_of_le_of_ne b3l (Ne.symm e6), lt_of_le_of_ne b3u e7,
      lt_of_le_of_ne b4l (Ne.symm e8), lt_of_le_of_ne b4u e9,
      lt_of_le_of_ne b5l (Ne.symm e10), lt_of_le_of_ne b5u e11,
      lt_of_le_of_ne b6l (Ne.symm e12), lt_of_le_of_ne b6u e13,
      lt_of_le_of_ne b7l (Ne.symm e14), lt_of_le_of_ne b7u e15⟩
  exact measure_mono_null hsub hS0

/-- Points `x ∈ su3ChartOpen` whose left-translated image `G * Φ(x)` still lies in the open chart
image `Φ(su3ChartOpen)`. -/
def su3GoodSet (G : SU3) : Set (Fin 8 → ℝ) :=
  {x ∈ su3ChartOpen | G * su3ConjChart x ∈ su3ConjChart '' su3ChartOpen}

/-- Omitted locus inside `su3ChartOpen` where `G * Φ(x)` lands on the boundary image. -/
def su3BadSet (G : SU3) : Set (Fin 8 → ℝ) :=
  {x ∈ su3ChartOpen | G * su3ConjChart x ∉ su3ConjChart '' su3ChartOpen}

private theorem continuous_su3ConjMC (v : Fin 8 → ℝ) :
    Continuous (fun x : Fin 8 → ℝ => su3ConjMC x v) := by
  have hQ : Continuous (fun x : Fin 8 → ℝ =>
      (su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)).mat) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasStrictFDerivAt_su3FlagMat x).continuousAt
  have hD : Continuous (fun x : Fin 8 → ℝ => (su3Diag (x 0) (x 1)).mat) :=
    SU3.continuous_mat.comp
      (continuous_su3Diag.comp
        ((continuous_apply (A := fun _ : Fin 8 => ℝ) 0).prodMk (continuous_apply 1)))
  have hS01 : Continuous (fun x : Fin 8 → ℝ => flagS01 (x 2)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [flagS01, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue] <;>
      fun_prop
  have hS12 : Continuous (fun x : Fin 8 → ℝ => flagS12 (x 3)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [flagS12, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue] <;>
      fun_prop
  have hT12 : Continuous (fun x : Fin 8 → ℝ => flagT12 (x 6) (x 7)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [flagT12, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue] <;>
      fun_prop
  have hD3 : Continuous (fun x : Fin 8 → ℝ => flagD3 (x 4 + x 5 + x 7)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> (dsimp [flagD3]; fun_prop)
    · simp only [flagD3, Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  have hlamT12 : Continuous (fun x : Fin 8 → ℝ => lamT12 (x 6) v) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [lamT12, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue] <;>
      fun_prop
  have hM : Continuous (fun x : Fin 8 → ℝ => omegaM x v) := by
    unfold omegaM
    have h1 := (((hS01.matrix_conjTranspose.matrix_mul hS12.matrix_conjTranspose).matrix_mul
      (continuous_const (y := lamD1 v))).matrix_mul hS12).matrix_mul hS01
    have h2 := (hS01.matrix_conjTranspose.matrix_mul
      (continuous_const (y := lamS12 v))).matrix_mul hS01
    exact (h1.add h2).add (continuous_const (y := lamS01 v))
  have homQ : Continuous (fun x : Fin 8 → ℝ => omegaQ x v) := by
    unfold omegaQ
    have h1 := ((hT12.matrix_conjTranspose.matrix_mul hM).matrix_mul hT12).add hlamT12
    exact ((hD3.matrix_conjTranspose.matrix_mul h1).matrix_mul hD3).add
      (continuous_const (y := lamD3 v))
  unfold su3ConjMC
  dsimp only
  have hinner := ((continuous_const (y := lamDiag v)).add
    ((hD.matrix_conjTranspose.matrix_mul homQ).matrix_mul hD)).sub homQ
  exact (hQ.matrix_mul hinner).matrix_mul hQ.matrix_conjTranspose

private theorem continuous_det_localChart_comp_deriv (U₀ : SU3) :
    Continuous (fun x : Fin 8 → ℝ =>
      LinearMap.det (((su3LocalChartLin U₀).comp (su3ConjChartMatDeriv x) :
        (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))) := by
  have heq : (fun x : Fin 8 → ℝ =>
      LinearMap.det (((su3LocalChartLin U₀).comp (su3ConjChartMatDeriv x) :
        (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))) =
      fun x => (Matrix.of fun i j : Fin 8 =>
        su3LocalChartLin U₀ ((su3ConjChart x).mat * su3ConjMC x (Pi.single j 1)) i).det := by
    ext x
    rw [← LinearMap.det_toMatrix']
    rfl
  rw [heq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hPhi : Continuous (fun x : Fin 8 → ℝ => (su3ConjChart x).mat) :=
    continuous_iff_continuousAt.mpr fun x => (hasStrictFDerivAt_su3ConjChartMat x).continuousAt
  exact (continuous_apply i).comp
    ((su3LocalChartLin U₀).continuous.comp (hPhi.matrix_mul (continuous_su3ConjMC _)))

/-- For every `G ∈ SU(3)`, the omitted locus `su3BadSet G` inside `su3ChartOpen` where `G * Φ(x)`
lands outside `Φ(su3ChartOpen)` has Lebesgue measure zero. -/
theorem volume_su3BadSet_eq_zero (G : SU3) : volume (su3BadSet G) = 0 := by
  have hloc : ∀ x₀ : su3ChartOpen,
      ∃ V : Set (Fin 8 → ℝ), IsOpen V ∧ x₀.1 ∈ V ∧ V ⊆ su3ChartOpen ∧
        volume (V ∩ su3BadSet G) = 0 := by
    intro ⟨x₀, hx₀⟩
    let U₀ := su3ConjChart x₀
    let F : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x => su3LocalChart U₀ (su3ConjChart x)
    let F' : (Fin 8 → ℝ) → (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
      fun x => (su3LocalChartLin U₀).comp (su3ConjChartMatDeriv x)
    have hF_deriv : ∀ x : Fin 8 → ℝ, HasStrictFDerivAt F (F' x) x := fun x =>
      (su3LocalChartLin U₀).hasStrictFDerivAt.comp x (hasStrictFDerivAt_su3ConjChartMat x)
    have hF₀ : HasStrictFDerivAt F (su3ConjDerivEquiv hx₀ : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) x₀ :=
      hasStrictFDerivAt_su3LocalChart_conj x₀
    let e := hF₀.toOpenPartialHomeomorph F
    have hx₀_e : x₀ ∈ e.source := hF₀.mem_toOpenPartialHomeomorph_source
    have hF'_eq : F' x₀ = su3ConjDeriv x₀ := by
      ext v k
      change su3LocalChartLin U₀ (U₀.mat * su3ConjMC x₀ v) k = su3LieCoord (su3ConjMC x₀ v) k
      rw [su3LocalChartLin_self_mul U₀ (su3ConjMC_mem_su3Lie x₀ v)]
    have hdet_cont : Continuous (fun x => LinearMap.det ((F' x : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)))) :=
      continuous_det_localChart_comp_deriv U₀
    have hdet_ne₀ : LinearMap.det ((F' x₀ : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))) ≠ 0 := by
      rw [hF'_eq]; exact det_su3ConjDeriv_ne_zero hx₀
    let V : Set (Fin 8 → ℝ) :=
      e.source ∩ su3ChartOpen ∩
        {x | LinearMap.det ((F' x : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))) ≠ 0}
    have hV_open : IsOpen V :=
      (e.open_source.inter isOpen_su3ChartOpen).inter (isOpen_ne.preimage hdet_cont)
    have hx₀_V : x₀ ∈ V := ⟨⟨hx₀_e, hx₀⟩, hdet_ne₀⟩
    have hV_sub : V ⊆ su3ChartOpen := fun _ hx => hx.1.2
    refine ⟨V, hV_open, hx₀_V, hV_sub, ?_⟩
    let H : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun y => su3LocalChart (G * U₀) (su3ConjChart y)
    have hF_img_sub : F '' (V ∩ su3BadSet G) ⊆ H '' (su3ChartCompact \ su3ChartOpen) := by
      rintro z ⟨x, ⟨_, hx_bad⟩, rfl⟩
      rcases surjOn_su3ConjChart_compact (Set.mem_univ (G * su3ConjChart x)) with ⟨y, hy_c, hy_eq⟩
      have hy_not : y ∉ su3ChartOpen := fun hy_o => hx_bad.2 ⟨y, hy_o, hy_eq⟩
      refine ⟨y, ⟨hy_c, hy_not⟩, ?_⟩
      change su3LocalChart (G * U₀) (su3ConjChart y) = su3LocalChart U₀ (su3ConjChart x)
      rw [hy_eq, su3LocalChart_left_mul]
    have hH_zero : volume (H '' (su3ChartCompact \ su3ChartOpen)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (differentiable_su3LocalChart_comp_conj (G * U₀)).differentiableOn
        volume_su3ChartBoundary_eq_zero
    let M : Set (Fin 8 → ℝ) := toMeasurable volume (H '' (su3ChartCompact \ su3ChartOpen))
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable volume _
    have hM_zero : volume M = 0 := by rw [measure_toMeasurable]; exact hH_zero
    let g : (Fin 8 → ℝ) → ℝ≥0∞ := M.indicator 1
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      hV_open.measurableSet (fun x _ => (hF_deriv x).hasFDerivAt.hasFDerivWithinAt)
      (e.injOn.mono fun _ hx => hx.1.1) g
    have hlint_zero : ∫⁻ x in V, ENNReal.ofReal |(F' x).det| * g (F x) = 0 := by
      rw [← hcov]
      refine le_antisymm ?_ zero_le
      calc
        ∫⁻ y in F '' V, g y ≤ ∫⁻ y in Set.univ, g y := lintegral_mono_set (Set.subset_univ _)
        _ = ∫⁻ y, g y := by rw [Measure.restrict_univ]
        _ = volume M := by
              rw [lintegral_indicator hM_meas]
              simp only [Pi.one_apply, setLIntegral_one]
        _ = 0 := hM_zero
    have hmeas_int : Measurable (fun x => ENNReal.ofReal |(F' x).det| * g (F x)) :=
      (ENNReal.continuous_ofReal.comp (continuous_abs.comp hdet_cont)).measurable.mul
        ((measurable_const.indicator hM_meas).comp
          (differentiable_su3LocalChart_comp_conj U₀).continuous.measurable)
    have hae := (lintegral_eq_zero_iff hmeas_int).mp hlint_zero
    have hsub_zero : V ∩ su3BadSet G ⊆ {x ∈ V | ENNReal.ofReal |(F' x).det| * g (F x) ≠ 0} := by
      intro x ⟨hxV, hxB⟩
      refine ⟨hxV, ?_⟩
      have hFx_M : F x ∈ M := subset_toMeasurable volume _ (hF_img_sub ⟨x, ⟨hxV, hxB⟩, rfl⟩)
      simp only [g, Set.indicator_of_mem hFx_M, Pi.one_apply, mul_one, ne_eq,
        ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.mpr hxV.2
    have hnull : volume {x ∈ V | ENNReal.ofReal |(F' x).det| * g (F x) ≠ 0} = 0 := by
      have h1 : volume.restrict V {x | ENNReal.ofReal |(F' x).det| * g (F x) ≠ 0} = 0 := hae
      rwa [Measure.restrict_apply' hV_open.measurableSet, Set.inter_comm] at h1
    exact measure_mono_null hsub_zero hnull
  choose V hV_open hV_mem hV_sub hV_zero using hloc
  obtain ⟨S, hS_count, hS_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hcover : su3BadSet G ⊆ ⋃ x₀ ∈ S, V x₀ ∩ su3BadSet G := by
    intro x hx
    have hx_u : x ∈ ⋃ x₀ : su3ChartOpen, V x₀ :=
      Set.mem_iUnion.mpr ⟨⟨x, hx.1⟩, hV_mem ⟨x, hx.1⟩⟩
    rw [← hS_eq] at hx_u
    rcases Set.mem_iUnion₂.mp hx_u with ⟨x₀, hx₀S, hxV⟩
    exact Set.mem_iUnion₂.mpr ⟨x₀, hx₀S, hxV, hx⟩
  exact measure_mono_null hcover ((measure_biUnion_null_iff hS_count).mpr fun x₀ _ => hV_zero x₀)

/-! ### Part 2: Local Inverses, Global Transition `su3LeftTrans`, and `su3PushHaar = su3Haar` -/

/-- Global transition map `Ψ_G : ℝ⁸ → ℝ⁸` satisfying `su3ConjChart (Ψ_G x) = G * su3ConjChart x`
on `su3GoodSet G`. -/
noncomputable def su3LeftTrans (G : SU3) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  by
    classical
    exact if h : x ∈ su3GoodSet G then Classical.choose h.2 else x

theorem su3LeftTrans_mem_open (G : SU3) {x : Fin 8 → ℝ} (hx : x ∈ su3GoodSet G) :
    su3LeftTrans G x ∈ su3ChartOpen := by
  classical
  simpa [su3LeftTrans, hx] using (Classical.choose_spec hx.2).1

theorem su3ConjChart_su3LeftTrans (G : SU3) {x : Fin 8 → ℝ} (hx : x ∈ su3GoodSet G) :
    su3ConjChart (su3LeftTrans G x) = G * su3ConjChart x := by
  classical
  simpa [su3LeftTrans, hx] using (Classical.choose_spec hx.2).2

theorem su3LeftTrans_mem_goodSet_inv (G : SU3) {x : Fin 8 → ℝ} (hx : x ∈ su3GoodSet G) :
    su3LeftTrans G x ∈ su3GoodSet G⁻¹ := by
  refine ⟨su3LeftTrans_mem_open G hx, ⟨x, hx.1, ?_⟩⟩
  rw [su3ConjChart_su3LeftTrans G hx, inv_mul_cancel_left]

theorem su3LeftTrans_inv_left (G : SU3) {x : Fin 8 → ℝ} (hx : x ∈ su3GoodSet G) :
    su3LeftTrans G⁻¹ (su3LeftTrans G x) = x := by
  have hy := su3LeftTrans_mem_goodSet_inv G hx
  apply injOn_su3ConjChart (su3LeftTrans_mem_open G⁻¹ hy) hx.1
  rw [su3ConjChart_su3LeftTrans G⁻¹ hy, su3ConjChart_su3LeftTrans G hx, inv_mul_cancel_left]

theorem injOn_su3LeftTrans (G : SU3) : Set.InjOn (su3LeftTrans G) (su3GoodSet G) := by
  intro x₁ hx₁ x₂ hx₂ heq
  calc
    x₁ = su3LeftTrans G⁻¹ (su3LeftTrans G x₁) := (su3LeftTrans_inv_left G hx₁).symm
    _ = su3LeftTrans G⁻¹ (su3LeftTrans G x₂) := by rw [heq]
    _ = x₂ := su3LeftTrans_inv_left G hx₂

theorem image_su3LeftTrans_goodSet (G : SU3) :
    su3LeftTrans G '' su3GoodSet G = su3GoodSet G⁻¹ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact su3LeftTrans_mem_goodSet_inv G hx
  · intro hy
    have hx : su3LeftTrans G⁻¹ y ∈ su3GoodSet G := by
      simpa using su3LeftTrans_mem_goodSet_inv G⁻¹ hy
    refine ⟨su3LeftTrans G⁻¹ y, hx, ?_⟩
    simpa using su3LeftTrans_inv_left G⁻¹ hy

/-- Explicit strict Fréchet derivative of `su3LeftTrans G` at `x ∈ su3GoodSet G`. -/
noncomputable def su3LeftTransDeriv (G : SU3) {x : Fin 8 → ℝ} (hx : x ∈ su3GoodSet G) :
    (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  (su3ConjDerivEquiv (su3LeftTrans_mem_open G hx)).symm.toContinuousLinearMap.comp (su3ConjDeriv x)

theorem abs_det_su3LeftTransDeriv (G : SU3) {x : Fin 8 → ℝ} (hx : x ∈ su3GoodSet G) :
    |LinearMap.det ((su3LeftTransDeriv G hx : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)))| =
      su3Jacobian x / su3Jacobian (su3LeftTrans G x) := by
  set y := su3LeftTrans G x
  have hy : y ∈ su3ChartOpen := su3LeftTrans_mem_open G hx
  unfold su3LeftTransDeriv
  change |LinearMap.det ((((su3ConjDerivEquiv hy).toLinearEquiv.symm :
      (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))).comp
    ((su3ConjDeriv x : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))))| = _
  rw [LinearMap.det_comp, abs_mul, LinearEquiv.det_coe_symm, abs_inv]
  have h1 := abs_det_su3ConjDeriv (su3ChartOpen_subset_compact hx.1)
  have h2 := abs_det_su3ConjDeriv (su3ChartOpen_subset_compact hy)
  change |LinearMap.det ((su3ConjDeriv y : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)))|⁻¹ *
      |LinearMap.det ((su3ConjDeriv x : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)))| = _
  rw [h1, h2, div_eq_inv_mul]

/-- Local inverse theorem in `su3LocalChart` charts: `su3GoodSet G` is a neighborhood of every
`x₀ ∈ su3GoodSet G`, and `su3LeftTrans G` has strict Fréchet derivative `su3LeftTransDeriv G hx₀`
at `x₀`. -/
theorem su3LeftTrans_local_deriv (G : SU3) {x₀ : Fin 8 → ℝ} (hx₀ : x₀ ∈ su3GoodSet G) :
    su3GoodSet G ∈ 𝓝 x₀ ∧ HasStrictFDerivAt (su3LeftTrans G) (su3LeftTransDeriv G hx₀) x₀ := by
  set y₀ := su3LeftTrans G x₀
  have hy₀ : y₀ ∈ su3ChartOpen := su3LeftTrans_mem_open G hx₀
  have hΦ₀ : su3ConjChart y₀ = G * su3ConjChart x₀ := su3ConjChart_su3LeftTrans G hx₀
  let F₁ : (Fin 8 → ℝ) → (Fin 8 → ℝ) :=
    fun x => su3LocalChart (su3ConjChart y₀) (G * su3ConjChart x)
  let F₂ : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun y => su3LocalChart (su3ConjChart y₀) (su3ConjChart y)
  have hF₁_eq : F₁ = fun x => su3LocalChart (su3ConjChart x₀) (su3ConjChart x) := by
    ext x k
    change su3LocalChart (su3ConjChart y₀) (G * su3ConjChart x) k = _
    rw [hΦ₀, su3LocalChart_left_mul]
  have hF₁ : HasStrictFDerivAt F₁ (su3ConjDeriv x₀) x₀ := by
    rw [hF₁_eq]; exact hasStrictFDerivAt_su3LocalChart_conj x₀
  have hF₂ : HasStrictFDerivAt F₂ (su3ConjDerivEquiv hy₀ : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) y₀ :=
    hasStrictFDerivAt_su3LocalChart_conj y₀
  have hF₁₂_at : F₁ x₀ = F₂ y₀ := by simp [F₁, F₂, hΦ₀]
  let g : (Fin 8 → ℝ) → (Fin 8 → ℝ) := hF₂.localInverse F₂ (su3ConjDerivEquiv hy₀) y₀
  let ψ : (Fin 8 → ℝ) → (Fin 8 → ℝ) := g ∘ F₁
  have hg_deriv :
      HasStrictFDerivAt g (su3ConjDerivEquiv hy₀).symm.toContinuousLinearMap (F₁ x₀) := by
    rw [hF₁₂_at]; exact hF₂.to_localInverse
  have hψ_deriv : HasStrictFDerivAt ψ (su3LeftTransDeriv G hx₀) x₀ :=
    hg_deriv.comp x₀ hF₁
  have hψ_at : ψ x₀ = y₀ := by
    change g (F₁ x₀) = y₀
    rw [hF₁₂_at]
    exact hF₂.localInverse_apply_image
  have hψ_cont : ContinuousAt ψ x₀ := hψ_deriv.continuousAt
  have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ su3ChartOpen := isOpen_su3ChartOpen.mem_nhds hx₀.1
  have h2 : ∀ᶠ x in 𝓝 x₀, ψ x ∈ su3ChartOpen :=
    hψ_cont.eventually (isOpen_su3ChartOpen.mem_nhds (by rwa [hψ_at]))
  have h3 : ∀ᶠ x in 𝓝 x₀, G * su3ConjChart x ∈ su3LocalBall (su3ConjChart y₀) := by
    have hc : Continuous (fun x => G * su3ConjChart x) :=
      continuous_const.mul continuous_su3ConjChart
    exact hc.continuousAt.eventually
      ((isOpen_su3LocalBall _).mem_nhds (by dsimp only; rw [← hΦ₀]; exact mem_su3LocalBall_self _))
  have h4 : ∀ᶠ x in 𝓝 x₀, su3ConjChart (ψ x) ∈ su3LocalBall (su3ConjChart y₀) := by
    have hc : ContinuousAt (fun x => su3ConjChart (ψ x)) x₀ :=
      continuous_su3ConjChart.continuousAt.comp hψ_cont
    exact hc.eventually
      ((isOpen_su3LocalBall _).mem_nhds (by dsimp only; rw [hψ_at]; exact mem_su3LocalBall_self _))
  have h5 : ∀ᶠ x in 𝓝 x₀, F₂ (ψ x) = F₁ x := by
    have hr := hF₂.eventually_right_inverse
    rw [← hF₁₂_at] at hr
    exact hF₁.continuousAt.eventually hr
  have hall : ∀ᶠ x in 𝓝 x₀, x ∈ su3GoodSet G ∧ su3LeftTrans G x = ψ x := by
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    have hΦ_eq : su3ConjChart (ψ x) = G * su3ConjChart x :=
      injOn_su3LocalChart (su3ConjChart y₀) hx4 hx3 hx5
    have hx_good : x ∈ su3GoodSet G := ⟨hx1, ⟨ψ x, hx2, hΦ_eq⟩⟩
    refine ⟨hx_good, ?_⟩
    exact injOn_su3ConjChart (su3LeftTrans_mem_open G hx_good) hx2
      ((su3ConjChart_su3LeftTrans G hx_good).trans hΦ_eq.symm)
  refine ⟨hall.mono fun _ h => h.1, ?_⟩
  exact hψ_deriv.congr_of_eventuallyEq (hall.mono fun _ h => h.2.symm)

theorem isOpen_su3GoodSet (G : SU3) : IsOpen (su3GoodSet G) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => (su3LeftTrans_local_deriv G hx).1

/-- Raw weighted Lebesgue measure `J(x) dx` restricted to the open chart domain `su3ChartOpen`. -/
noncomputable def su3RawDensity : Measure (Fin 8 → ℝ) :=
  (volume.restrict su3ChartOpen).withDensity (fun x => ENNReal.ofReal (su3Jacobian x))

/-- Unnormalized pushforward measure `Φ_*(J(x) dx)` on `SU(3)`. -/
noncomputable def su3PushRaw : Measure SU3 :=
  su3RawDensity.map su3ConjChart

private theorem su3PushRaw_apply {E : Set SU3} (hE : MeasurableSet E) :
    su3PushRaw E = ∫⁻ x in su3ChartOpen,
      ENNReal.ofReal (su3Jacobian x) * E.indicator 1 (su3ConjChart x) := by
  unfold su3PushRaw su3RawDensity
  rw [Measure.map_apply continuous_su3ConjChart.measurable hE,
    withDensity_apply _ (continuous_su3ConjChart.measurable hE)]
  rw [← lintegral_indicator (continuous_su3ConjChart.measurable hE)]
  refine lintegral_congr fun x => ?_
  by_cases hx : su3ConjChart x ∈ E
  · simp [Set.mem_preimage, hx]
  · simp [Set.mem_preimage, hx]

private noncomputable def su3LeftTransDerivOrZero (G : SU3) (x : Fin 8 → ℝ) :
    (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) := by
  classical
  exact if h : x ∈ su3GoodSet G then su3LeftTransDeriv G h else 0

private theorem su3LeftTransDerivOrZero_of_mem (G : SU3) {x : Fin 8 → ℝ} (hx : x ∈ su3GoodSet G) :
    su3LeftTransDerivOrZero G x = su3LeftTransDeriv G hx := by
  classical
  simp [su3LeftTransDerivOrZero, hx]

theorem su3PushRaw_left_invariant (G : SU3) {E : Set SU3} (hE : MeasurableSet E) :
    su3PushRaw ((G * ·) ⁻¹' E) = su3PushRaw E := by
  have hE' : MeasurableSet ((G * ·) ⁻¹' E) :=
    (continuous_const.mul continuous_id).measurable hE
  rw [su3PushRaw_apply hE', su3PushRaw_apply hE]
  have hgood_ae : ∀ H : SU3, su3GoodSet H =ᵐ[volume] su3ChartOpen := fun H => by
    have hsub : su3GoodSet H ⊆ su3ChartOpen := fun _ hx => hx.1
    have hdiff : su3ChartOpen \ su3GoodSet H = su3BadSet H := by
      ext x; simp [su3GoodSet, su3BadSet]
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      by rw [hdiff]; exact volume_su3BadSet_eq_zero H⟩
  symm
  rw [← setLIntegral_congr (hgood_ae G⁻¹), ← setLIntegral_congr (hgood_ae G)]
  rw [← image_su3LeftTrans_goodSet G]
  have hf' : ∀ x ∈ su3GoodSet G,
      HasFDerivWithinAt (su3LeftTrans G) (su3LeftTransDerivOrZero G x) (su3GoodSet G) x := by
    intro x hx
    rw [su3LeftTransDerivOrZero_of_mem G hx]
    exact (su3LeftTrans_local_deriv G hx).2.hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (isOpen_su3GoodSet G).measurableSet hf'
    (injOn_su3LeftTrans G)]
  refine setLIntegral_congr_fun (isOpen_su3GoodSet G).measurableSet fun x hx => ?_
  rw [su3LeftTransDerivOrZero_of_mem G hx, abs_det_su3LeftTransDeriv G hx]
  have hy_pos : 0 < su3Jacobian (su3LeftTrans G x) := su3Jacobian_pos (su3LeftTrans_mem_open G hx)
  have hx_pos : 0 < su3Jacobian x := su3Jacobian_pos hx.1
  have hind : E.indicator (1 : SU3 → ℝ≥0∞) (G * su3ConjChart x) =
      ((G * ·) ⁻¹' E).indicator (1 : SU3 → ℝ≥0∞) (su3ConjChart x) := by
    by_cases hmem : G * su3ConjChart x ∈ E <;> simp [Set.mem_preimage, hmem]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hx_pos.le hy_pos.le),
    div_mul_cancel₀ _ hy_pos.ne', su3ConjChart_su3LeftTrans G hx, hind]

private theorem su3ChartOpen_nonempty : ∃ x : Fin 8 → ℝ, x ∈ su3ChartOpen := by
  let x : Fin 8 → ℝ := ![-Real.pi / 2, 0, Real.pi / 4, Real.pi / 4, 0, 0, Real.pi / 4, 0]
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨x, ⟨⟨by simp [x]; linarith, by simp [x]; linarith, by simp [x]; linarith⟩,
    by simp [x]; linarith, by simp [x]; linarith,
    by simp [x]; linarith, by simp [x]; linarith,
    by simp [x]; linarith, by simp [x]; linarith,
    by simp [x]; linarith, by simp [x]; linarith,
    by simp [x]; linarith, by simp [x]; linarith,
    by simp [x]; linarith, by simp [x]; linarith⟩⟩

private theorem su3ChartOpen_subset_box :
    su3ChartOpen ⊆ Set.univ.pi fun _ : Fin 8 => Set.Icc (-2 * Real.pi) (2 * Real.pi) := by
  intro x hx k _
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases hx with ⟨⟨a1, a2, a3⟩, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, h7l, h7u⟩
  dsimp only at a1 a2 a3
  fin_cases k <;> simp only [Set.mem_Icc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    exact ⟨by linarith, by linarith⟩

theorem su3PushRaw_univ_pos : 0 < su3PushRaw Set.univ := by
  rw [su3PushRaw_apply MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rcases su3ChartOpen_nonempty with ⟨x₀, hx₀⟩
  have hJ₀ : 0 < su3Jacobian x₀ := su3Jacobian_pos hx₀
  let U : Set (Fin 8 → ℝ) := su3ChartOpen ∩ {x | su3Jacobian x₀ / 2 < su3Jacobian x}
  have hU_open : IsOpen U :=
    isOpen_su3ChartOpen.inter (isOpen_lt continuous_const continuous_su3Jacobian)
  have hU_ne : U.Nonempty := ⟨x₀, hx₀, by change su3Jacobian x₀ / 2 < su3Jacobian x₀; linarith⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hle : ENNReal.ofReal (su3Jacobian x₀ / 2) * volume U ≤
      ∫⁻ x in su3ChartOpen, ENNReal.ofReal (su3Jacobian x) := by
    calc
      ENNReal.ofReal (su3Jacobian x₀ / 2) * volume U
          = ∫⁻ _ in U, ENNReal.ofReal (su3Jacobian x₀ / 2) := by
              rw [setLIntegral_const]
      _ ≤ ∫⁻ x in U, ENNReal.ofReal (su3Jacobian x) :=
            setLIntegral_mono' hU_open.measurableSet fun x hx =>
              ENNReal.ofReal_le_ofReal hx.2.le
      _ ≤ ∫⁻ x in su3ChartOpen, ENNReal.ofReal (su3Jacobian x) :=
            lintegral_mono_set Set.inter_subset_left
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (su3Jacobian x₀ / 2) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hU_pos.ne') hle

theorem su3PushRaw_univ_lt_top : su3PushRaw Set.univ < ⊤ := by
  rw [su3PushRaw_apply MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  let B : Set (Fin 8 → ℝ) := Set.univ.pi fun _ : Fin 8 => Set.Icc (-2 * Real.pi) (2 * Real.pi)
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := hB_comp.exists_bound_of_continuousOn continuous_su3Jacobian.continuousOn
  have hM' : ∀ x ∈ B, ENNReal.ofReal (su3Jacobian x) ≤ ENNReal.ofReal M := fun x hx =>
    ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM x hx))
  calc
    ∫⁻ x in su3ChartOpen, ENNReal.ofReal (su3Jacobian x)
        ≤ ∫⁻ x in B, ENNReal.ofReal (su3Jacobian x) := lintegral_mono_set su3ChartOpen_subset_box
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal M := setLIntegral_mono' hB_comp.measurableSet hM'
    _ = ENNReal.ofReal M * volume B := setLIntegral_const B (ENNReal.ofReal M)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_comp.measure_lt_top

/-- Normalized pushforward probability measure `(su3PushRaw univ)⁻¹ • su3PushRaw` on `SU(3)`. -/
noncomputable def su3PushHaar : Measure SU3 :=
  (su3PushRaw Set.univ)⁻¹ • su3PushRaw

instance : IsProbabilityMeasure su3PushHaar := by
  constructor
  unfold su3PushHaar
  rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel su3PushRaw_univ_pos.ne' su3PushRaw_univ_lt_top.ne]

instance : Measure.IsMulLeftInvariant su3PushHaar := by
  rw [← forall_measure_preimage_mul_iff]
  intro G E hE
  unfold su3PushHaar
  rw [smul_apply, smul_apply, su3PushRaw_left_invariant G hE]

/-- The Jacobian-weighted pushforward of Lebesgue measure under `su3ConjChart` equals the
normalized Haar probability measure `su3Haar`. -/
theorem su3PushHaar_eq_su3Haar : su3PushHaar = su3Haar :=
  su3Haar_eq_of_isMulLeftInvariant su3PushHaar

/-! ### Part 3: Fubini Split and Weyl Integration Formula on `SU(3)` -/

/-- Open 6D flag-coordinate domain `(0, π/2)² × (-π, π)² × (0, π/2) × (-π, π)`. -/
def su3FlagOpen : Set (Fin 6 → ℝ) :=
  {α : Fin 6 → ℝ |
    0 < α 0 ∧ α 0 < Real.pi / 2 ∧
    0 < α 1 ∧ α 1 < Real.pi / 2 ∧
    -Real.pi < α 2 ∧ α 2 < Real.pi ∧
    -Real.pi < α 3 ∧ α 3 < Real.pi ∧
    0 < α 4 ∧ α 4 < Real.pi / 2 ∧
    -Real.pi < α 5 ∧ α 5 < Real.pi}

/-- Flag-coordinate Jacobian weight `ω_flag(α)` on `Fin 6 → ℝ`. -/
noncomputable def su3FlagWeight6 (α : Fin 6 → ℝ) : ℝ :=
  Real.sin (α 0) ^ 3 * Real.cos (α 0) * Real.sin (α 1) * Real.cos (α 1) *
    Real.sin (α 4) * Real.cos (α 4)

/-- Measure-preserving coordinate split `(Fin 8 → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin 6 → ℝ)` separating the
two torus angles `(θ₁, θ₂)` from the six flag parameters `α`. -/
noncomputable def fin8SplitEquiv : (Fin 8 → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin 6 → ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 8 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 7 => ℝ) 0))).trans
    (MeasurableEquiv.prodAssoc).symm

theorem measurePreserving_fin8SplitEquiv : MeasurePreserving fin8SplitEquiv volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 8 => ℝ) 0
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 7 => ℝ) 0
  have h12 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 7 => ℝ) 0))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod h2
  have h3 := (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Fin 6 → ℝ)).symm
  exact h3.comp (h12.comp h1)

private theorem fin8SplitEquiv_apply (x : Fin 8 → ℝ) :
    fin8SplitEquiv x = ((x 0, x 1), fun k : Fin 6 => x ⟨k.1 + 2, by omega⟩) := by
  refine Prod.ext (Prod.ext rfl rfl) (funext fun k => ?_)
  rfl

private theorem fin8SplitEquiv_preimage_chart :
    fin8SplitEquiv ⁻¹' (su3WeylAlcove ×ˢ su3FlagOpen) = su3ChartOpen := by
  ext x
  simp only [Set.mem_preimage, Set.mem_prod, fin8SplitEquiv_apply, su3FlagOpen, su3ChartOpen,
    Set.mem_ofPred_eq]
  rfl

private theorem su3Jacobian_eq_split (x : Fin 8 → ℝ) :
    su3Jacobian x =
      su3VandermondeSq (fin8SplitEquiv x).1.1 (fin8SplitEquiv x).1.2 *
        su3FlagWeight6 (fin8SplitEquiv x).2 := by
  simp only [fin8SplitEquiv_apply, su3Jacobian, su3FlagWeight, su3FlagWeight6]
  change Real.sin (x 2) ^ 3 * Real.cos (x 2) * Real.sin (x 3) * Real.cos (x 3) *
      Real.sin (x 6) * Real.cos (x 6) * su3VandermondeSq (x 0) (x 1) =
    su3VandermondeSq (x 0) (x 1) *
      (Real.sin (x 2) ^ 3 * Real.cos (x 2) * Real.sin (x 3) * Real.cos (x 3) *
        Real.sin (x 6) * Real.cos (x 6))
  ring

private theorem su3FlagWeight6_integral_pos : 0 < ∫ α in su3FlagOpen, su3FlagWeight6 α := by
  have hopen : IsOpen su3FlagOpen := by
    have h := fun (k : Fin 6) (a b : ℝ) =>
      (isOpen_Ioo (a := a) (b := b)).preimage (continuous_apply (A := fun _ : Fin 6 => ℝ) k)
    have heq : su3FlagOpen =
        {α | α 0 ∈ Set.Ioo 0 (Real.pi / 2)} ∩ {α | α 1 ∈ Set.Ioo 0 (Real.pi / 2)} ∩
        {α | α 2 ∈ Set.Ioo (-Real.pi) Real.pi} ∩ {α | α 3 ∈ Set.Ioo (-Real.pi) Real.pi} ∩
        {α | α 4 ∈ Set.Ioo 0 (Real.pi / 2)} ∩ {α | α 5 ∈ Set.Ioo (-Real.pi) Real.pi} := by
      ext α; simp [su3FlagOpen]; tauto
    rw [heq]
    exact (((((h 0 _ _).inter (h 1 _ _)).inter (h 2 _ _)).inter (h 3 _ _)).inter (h 4 _ _)).inter
      (h 5 _ _)
  have hcont : Continuous su3FlagWeight6 := by unfold su3FlagWeight6; fun_prop
  have hpos_on : ∀ α ∈ su3FlagOpen, 0 < su3FlagWeight6 α := by
    intro α hα
    rcases hα with ⟨h0l, h0u, h1l, h1u, _, _, _, _, h4l, h4u, _, _⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have s0 := Real.sin_pos_of_pos_of_lt_pi h0l (by linarith)
    have c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h0u⟩
    have s1 := Real.sin_pos_of_pos_of_lt_pi h1l (by linarith)
    have c1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1u⟩
    have s4 := Real.sin_pos_of_pos_of_lt_pi h4l (by linarith)
    have c4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h4u⟩
    unfold su3FlagWeight6; positivity
  let B6 : Set (Fin 6 → ℝ) := Set.univ.pi fun _ : Fin 6 => Set.Icc (-Real.pi) Real.pi
  have hsub : su3FlagOpen ⊆ B6 := by
    intro α hα k _
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases hα with ⟨h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u⟩
    fin_cases k <;> simp only [Set.mem_Icc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      exact ⟨by linarith, by linarith⟩
  have hint : IntegrableOn su3FlagWeight6 su3FlagOpen volume :=
    (hcont.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  have hne : su3FlagOpen.Nonempty := by
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨![Real.pi / 4, Real.pi / 4, 0, 0, Real.pi / 4, 0], ?_⟩
    simp only [su3FlagOpen, Set.mem_ofPred_eq]
    refine ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  exact setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hopen.measurableSet fun α hα => (hpos_on α hα).le) hint |>.mpr
    (by
      have heq : Function.support su3FlagWeight6 ∩ su3FlagOpen = su3FlagOpen :=
        Set.inter_eq_right.mpr fun α hα => (hpos_on α hα).ne'
      rw [heq]
      exact hopen.measure_pos volume hne)

private theorem su3VandermondeSq_periodic_s3 :
    (∀ θ₁ θ₂, su3VandermondeSq (θ₁ + 2 * Real.pi) θ₂ = su3VandermondeSq θ₁ θ₂) ∧
    (∀ θ₁ θ₂, su3VandermondeSq θ₁ (θ₂ + 2 * Real.pi) = su3VandermondeSq θ₁ θ₂) ∧
    (∀ θ₁ θ₂, su3VandermondeSq θ₂ θ₁ = su3VandermondeSq θ₁ θ₂) ∧
    (∀ θ₁ θ₂, su3VandermondeSq θ₂ (-(θ₁ + θ₂)) = su3VandermondeSq θ₁ θ₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ₁ θ₂
    unfold su3VandermondeSq
    have h1 : (θ₁ + 2 * Real.pi - θ₂) / 2 = (θ₁ - θ₂) / 2 + Real.pi := by ring
    have h2 : (2 * (θ₁ + 2 * Real.pi) + θ₂) / 2 = (2 * θ₁ + θ₂) / 2 + 2 * Real.pi := by ring
    have h3 : (2 * θ₂ + (θ₁ + 2 * Real.pi)) / 2 = (2 * θ₂ + θ₁) / 2 + Real.pi := by ring
    rw [h1, h2, h3, Real.sin_add_pi, Real.sin_add_two_pi, Real.sin_add_pi]; ring
  · intro θ₁ θ₂
    unfold su3VandermondeSq
    have h1 : (θ₁ - (θ₂ + 2 * Real.pi)) / 2 = (θ₁ - θ₂) / 2 - Real.pi := by ring
    have h2 : (2 * θ₁ + (θ₂ + 2 * Real.pi)) / 2 = (2 * θ₁ + θ₂) / 2 + Real.pi := by ring
    have h3 : (2 * (θ₂ + 2 * Real.pi) + θ₁) / 2 = (2 * θ₂ + θ₁) / 2 + 2 * Real.pi := by ring
    rw [h1, h2, h3, Real.sin_sub_pi, Real.sin_add_pi, Real.sin_add_two_pi]; ring
  · intro θ₁ θ₂
    unfold su3VandermondeSq
    have h1 : (θ₂ - θ₁) / 2 = -((θ₁ - θ₂) / 2) := by ring
    rw [h1, Real.sin_neg]; ring
  · intro θ₁ θ₂
    unfold su3VandermondeSq
    have h1 : (θ₂ - -(θ₁ + θ₂)) / 2 = (2 * θ₂ + θ₁) / 2 := by ring
    have h2 : (2 * θ₂ + -(θ₁ + θ₂)) / 2 = -((θ₁ - θ₂) / 2) := by ring
    have h3 : (2 * -(θ₁ + θ₂) + θ₂) / 2 = -((2 * θ₁ + θ₂) / 2) := by ring
    rw [h1, h2, h3, Real.sin_neg, Real.sin_neg]; ring

private theorem integral_alcove_vandermonde :
    ∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  rcases su3VandermondeSq_periodic_s3 with ⟨h1, h2, h3, h4⟩
  have htile := integral_square_eq_six_mul_alcove (fun p : ℝ × ℝ => (su3VandermondeSq p.1 p.2 : ℂ))
    (Complex.continuous_ofReal.comp continuous_su3VandermondeSq)
    (fun a b => by rw [h1]) (fun a b => by rw [h2])
    (fun a b => by rw [h3]) (fun a b => by rw [h4])
  have hone : su3WeylIntegral (fun _ _ => (1 : ℂ)) = 1 := by
    have h := su3Weyl_orthonormal 0 0 0 0
    simpa [su3Char_zero_zero] using h
  unfold su3WeylIntegral at hone
  simp only [mul_one] at hone
  have hc_ne : ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      (su3VandermondeSq θ₁ θ₂ : ℂ) = ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    have := congrArg (fun z : ℂ => ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) * z) hone
    simpa [← mul_assoc, mul_inv_cancel₀ hc_ne] using this
  rw [hsq, Complex.real_smul] at htile
  have h6 : ((6 : ℝ) : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h6
  rw [← htile]
  push_cast; ring

/-- **Weyl Integration Formula on `SU(3)`**: for every continuous conjugation-invariant function
`f : SU3 → ℂ`, the Haar integral over `SU(3)` equals the normalized 2D Weyl integral over the
maximal torus `su3Diag θ₁ θ₂`. -/
theorem su3Haar_integral_eq_weyl (f : SU3 → ℂ) (hf : Continuous f)
    (hconj : ∀ Q U : SU3, f (Q * U * Q⁻¹) = f U) :
    ∫ U : SU3, f U ∂su3Haar = su3WeylIntegral (fun θ₁ θ₂ => f (su3Diag θ₁ θ₂)) := by
  -- Step 1: Express `∫ f d(su3Haar)` via `su3PushRaw` on `su3ChartOpen`.
  have hint_raw : ∀ g : SU3 → ℂ, Continuous g →
      ∫ U : SU3, g U ∂su3PushRaw =
        ∫ x in su3ChartOpen, (su3Jacobian x : ℂ) * g (su3ConjChart x) := by
    intro g hg
    unfold su3PushRaw su3RawDensity
    rw [integral_map continuous_su3ConjChart.measurable.aemeasurable hg.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun x => ENNReal.ofReal (su3Jacobian x))
      (ENNReal.continuous_ofReal.comp continuous_su3Jacobian).measurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun isOpen_su3ChartOpen.measurableSet fun x hx => ?_
    rw [ENNReal.toReal_ofReal (su3Jacobian_pos hx).le, Complex.real_smul]
  have hZ_eq : (su3PushRaw Set.univ).toReal =
      ∫ x in su3ChartOpen, su3Jacobian x := by
    rw [su3PushRaw_apply MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem isOpen_su3ChartOpen.measurableSet fun x hx =>
        (su3Jacobian_pos hx).le)
      continuous_su3Jacobian.aestronglyMeasurable]
  have hZ_pos : 0 < (su3PushRaw Set.univ).toReal :=
    ENNReal.toReal_pos su3PushRaw_univ_pos.ne' su3PushRaw_univ_lt_top.ne
  have hhaar_ratio : ∫ U : SU3, f U ∂su3Haar =
      ((su3PushRaw Set.univ).toReal : ℂ)⁻¹ *
        ∫ x in su3ChartOpen, (su3Jacobian x : ℂ) * f (su3ConjChart x) := by
    rw [← su3PushHaar_eq_su3Haar]
    unfold su3PushHaar
    rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, hint_raw f hf]
    push_cast; rfl
  -- Step 2: Factor the 8D chart integral into `su3WeylAlcove × su3FlagOpen` via Fubini.
  have hsplit_num :
      ∫ x in su3ChartOpen, (su3Jacobian x : ℂ) * f (su3ConjChart x) =
        (∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2)) *
          ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ) := by
    have hfun : ∀ x ∈ su3ChartOpen,
        (su3Jacobian x : ℂ) * f (su3ConjChart x) =
          ((su3VandermondeSq (fin8SplitEquiv x).1.1 (fin8SplitEquiv x).1.2 : ℂ) *
            f (su3Diag (fin8SplitEquiv x).1.1 (fin8SplitEquiv x).1.2)) *
          ((su3FlagWeight6 (fin8SplitEquiv x).2 : ℝ) : ℂ) := by
      intro x _
      rw [su3Jacobian_eq_split x, Complex.ofReal_mul]
      have hfc : f (su3ConjChart x) = f (su3Diag (x 0) (x 1)) := by
        unfold su3ConjChart; exact hconj _ _
      rw [hfc, fin8SplitEquiv_apply]
      ring
    rw [setIntegral_congr_fun isOpen_su3ChartOpen.measurableSet hfun]
    rw [← fin8SplitEquiv_preimage_chart]
    rw [measurePreserving_fin8SplitEquiv.setIntegral_preimage_emb
      fin8SplitEquiv.measurableEmbedding
      (fun q : (ℝ × ℝ) × (Fin 6 → ℝ) =>
        ((su3VandermondeSq q.1.1 q.1.2 : ℂ) * f (su3Diag q.1.1 q.1.2)) *
          ((su3FlagWeight6 q.2 : ℝ) : ℂ))
      (su3WeylAlcove ×ˢ su3FlagOpen)]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_mul
        (fun p : ℝ × ℝ => (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2))
        (fun α : Fin 6 → ℝ => (su3FlagWeight6 α : ℂ))]
    congr 1
    exact integral_ofReal
  have hsplit_den :
      ((su3PushRaw Set.univ).toReal : ℂ) =
        (∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ)) *
          ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ) := by
    have hden_c : ((∫ x in su3ChartOpen, su3Jacobian x : ℝ) : ℂ) =
        ∫ x in su3ChartOpen, (su3Jacobian x : ℂ) := (integral_ofReal).symm
    rw [hZ_eq, hden_c]
    have hfun1 : ∀ x ∈ su3ChartOpen,
        (su3Jacobian x : ℂ) =
          (su3VandermondeSq (fin8SplitEquiv x).1.1 (fin8SplitEquiv x).1.2 : ℂ) *
            ((su3FlagWeight6 (fin8SplitEquiv x).2 : ℝ) : ℂ) := fun x _ => by
      rw [su3Jacobian_eq_split x, Complex.ofReal_mul]
    rw [setIntegral_congr_fun isOpen_su3ChartOpen.measurableSet hfun1,
      ← fin8SplitEquiv_preimage_chart,
      measurePreserving_fin8SplitEquiv.setIntegral_preimage_emb
        fin8SplitEquiv.measurableEmbedding
        (fun q : (ℝ × ℝ) × (Fin 6 → ℝ) =>
          (su3VandermondeSq q.1.1 q.1.2 : ℂ) * ((su3FlagWeight6 q.2 : ℝ) : ℂ))
        (su3WeylAlcove ×ˢ su3FlagOpen),
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_mul
        (fun p : ℝ × ℝ => (su3VandermondeSq p.1 p.2 : ℂ))
        (fun α : Fin 6 → ℝ => (su3FlagWeight6 α : ℂ))]
    congr 1
    exact integral_ofReal
  -- Step 3: Cancel the positive flag integral and apply `integral_square_eq_six_mul_alcove`.
  have hW_ne : ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr su3FlagWeight6_integral_pos.ne'
  rw [hhaar_ratio, hsplit_den, hsplit_num, integral_alcove_vandermonde]
  have hcancel :
      ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ))⁻¹ *
        ((∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2)) *
          ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ)) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2) := by
    rw [mul_inv]
    have hmul : (((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ)⁻¹ *
        ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ)) = 1 := inv_mul_cancel₀ hW_ne
    calc
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ)⁻¹ *
          ((∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2)) *
            ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ))
          = (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
              (∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2)) *
              (((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ)⁻¹ *
                ((∫ α in su3FlagOpen, su3FlagWeight6 α : ℝ) : ℂ)) := by ring
      _ = (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
            ∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2) := by
            rw [hmul, mul_one]
  rw [hcancel]
  -- Apply the S₃ alcove tiling theorem to `p ↦ su3VandermondeSq p.1 p.2 * f (su3Diag p.1 p.2)`.
  rcases su3VandermondeSq_periodic_s3 with ⟨hv1, hv2, hv3, hv4⟩
  rcases su3Diag_conj_periodic_s3 f hconj with ⟨hf1, hf2, hf3, hf4⟩
  have htile := integral_square_eq_six_mul_alcove
    (fun p : ℝ × ℝ => (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2))
    ((Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul
      (hf.comp continuous_su3Diag))
    (fun a b => by rw [hv1, hf1]) (fun a b => by rw [hv2, hf2])
    (fun a b => by rw [hv3, hf3]) (fun a b => by rw [hv4, hf4])
  unfold su3WeylIntegral
  rw [htile, Complex.real_smul]
  have h6 : ((6 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hcast : ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((6 : ℝ) : ℂ)⁻¹ := by
    push_cast; rw [mul_inv, mul_comm]
  rw [hcast]
  calc
    (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2)
        = (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * (((6 : ℝ) : ℂ)⁻¹ * ((6 : ℝ) : ℂ)) *
            ∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2) := by
            rw [inv_mul_cancel₀ h6, mul_one]
    _ = (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((6 : ℝ) : ℂ)⁻¹ *
          (((6 : ℝ) : ℂ) *
            ∫ p in su3WeylAlcove, (su3VandermondeSq p.1 p.2 : ℂ) * f (su3Diag p.1 p.2)) := by ring

/-- Real-valued Weyl integration formula on `SU(3)`. -/
theorem su3Haar_integral_real_eq_weyl (f : SU3 → ℝ) (hf : Continuous f)
    (hconj : ∀ Q U : SU3, f (Q * U * Q⁻¹) = f U) :
    ∫ U : SU3, f U ∂su3Haar =
      (6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ * f (su3Diag θ₁ θ₂) := by
  have hc := su3Haar_integral_eq_weyl (fun U => (f U : ℂ))
    (Complex.continuous_ofReal.comp hf) (fun Q U => congrArg Complex.ofReal (hconj Q U))
  have hre := congrArg Complex.re hc
  have hint_c : Integrable (fun U : SU3 => (f U : ℂ)) su3Haar :=
    (Complex.continuous_ofReal.comp hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hofReal : (∫ U : SU3, (f U : ℂ) ∂su3Haar).re = ∫ U : SU3, f U ∂su3Haar := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    rfl
  rw [hofReal] at hre
  rw [hre]
  unfold su3WeylIntegral
  have hinv : (((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹) =
      (((6 * (2 * Real.pi) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul]
  congr 1
  have hK_cont : Continuous (fun p : ℝ × ℝ =>
      (su3VandermondeSq p.1 p.2 : ℂ) * (f (su3Diag p.1 p.2) : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul
      (Complex.continuous_ofReal.comp (hf.comp continuous_su3Diag))
  have houter_int : IntervalIntegrable
      (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi,
        (su3VandermondeSq θ₁ θ₂ : ℂ) * (f (su3Diag θ₁ θ₂) : ℂ))
      volume (-Real.pi) Real.pi :=
    (continuous_intervalIntegral_pi hK_cont).intervalIntegrable _ _
  have hinner_int : ∀ θ₁ : ℝ, IntervalIntegrable
      (fun θ₂ : ℝ => (su3VandermondeSq θ₁ θ₂ : ℂ) * (f (su3Diag θ₁ θ₂) : ℂ))
      volume (-Real.pi) Real.pi := fun θ₁ =>
    (hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM houter_int]
  refine intervalIntegral.integral_congr fun θ₁ _ => ?_
  rw [Complex.reCLM_apply, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (hinner_int θ₁)]
  refine intervalIntegral.integral_congr fun θ₂ _ => ?_
  rw [← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]

/-! ### Part 4: Haar–Weyl Unification Corollaries -/

private theorem su3HaarPlaqWeight_su3Diag (β θ₁ θ₂ : ℝ) :
    su3HaarPlaqWeight β (su3Diag θ₁ θ₂) = Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) := by
  unfold su3HaarPlaqWeight su3CosTrace
  congr 2
  have htr : (su3Diag θ₁ θ₂).mat.trace =
      Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
        Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) := by
    simp [su3Diag, SU3.mat, Matrix.trace, Fin.sum_univ_three]
  rw [htr, Complex.add_re, Complex.add_re]
  have h1 : (Complex.exp (Complex.I * (θ₁ : ℂ))).re = Real.cos θ₁ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have h2 : (Complex.exp (Complex.I * (θ₂ : ℂ))).re = Real.cos θ₂ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have h3 : (Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ))).re = Real.cos (θ₁ + θ₂) := by
    have he : -Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [he, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [h1, h2, h3]

/-- Matrix Haar `L²(SU(3), su3Haar)` orthonormality of irreducible characters `su3MatChar`. -/
theorem su3Haar_matChar_orthonormal (p q p' q' : ℕ) :
    ∫ U : SU3, star (su3MatChar p q U) * su3MatChar p' q' U ∂su3Haar =
      if p = p' ∧ q = q' then 1 else 0 := by
  rw [su3Haar_integral_eq_weyl
    (fun U => star (su3MatChar p q U) * su3MatChar p' q' U)
    ((continuous_star.comp (continuous_su3MatChar p q)).mul (continuous_su3MatChar p' q'))
    (fun Q U => by rw [su3MatChar_conj, su3MatChar_conj])]
  simpa only [su3MatChar_su3Diag] using su3Weyl_orthonormal p q p' q'

/-- Complex matrix Haar Fourier–Boltzmann projection: the imaginary part vanishes and the exact
complex Haar integral equals `(su3CharCoeff p q β : ℂ)`. -/
theorem su3Haar_boltzmann_matChar_eq_charCoeff (p q : ℕ) (β : ℝ) :
    ∫ P : SU3, (su3HaarPlaqWeight β P : ℂ) * star (su3MatChar p q P) ∂su3Haar =
      (su3CharCoeff p q β : ℂ) := by
  rw [su3Haar_integral_eq_weyl
    (fun P => (su3HaarPlaqWeight β P : ℂ) * star (su3MatChar p q P))
    ((Complex.continuous_ofReal.comp (continuous_su3HaarPlaqWeight β)).mul
      (continuous_star.comp (continuous_su3MatChar p q)))
    (fun Q U => by rw [su3HaarPlaqWeight_conj, su3MatChar_conj])]
  have hfn : (fun θ₁ θ₂ : ℝ =>
      (su3HaarPlaqWeight β (su3Diag θ₁ θ₂) : ℂ) * star (su3MatChar p q (su3Diag θ₁ θ₂))) =
      fun θ₁ θ₂ => Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
        star (su3Char p q θ₁ θ₂) := by
    funext θ₁ θ₂
    rw [su3HaarPlaqWeight_su3Diag, su3MatChar_su3Diag, Complex.ofReal_exp]
  rw [hfn, su3Weyl_boltzmann_eq_barsCreutz]

/-- Matrix Haar character coefficient `c_{p,q}^{Haar}(β)`. -/
noncomputable def su3HaarCharCoeff (p q : ℕ) (β : ℝ) : ℝ :=
  ∫ P : SU3, (su3MatChar p q P).re * su3HaarPlaqWeight β P ∂su3Haar

/-- Open-lattice rectangular Haar partition function alias matching Milestone M4 notation. -/
noncomputable abbrev su3HaarRectPartition (R T : ℕ) (β : ℝ) : ℝ :=
  su3HaarRectZ R T β

/-- Unification of matrix Haar character coefficients with Bars–Creutz Weyl coefficients:
`su3HaarCharCoeff p q β = su3CharCoeff p q β`. -/
theorem su3HaarCharCoeff_eq_su3CharCoeff (p q : ℕ) (β : ℝ) :
    su3HaarCharCoeff p q β = su3CharCoeff p q β := by
  unfold su3HaarCharCoeff
  rw [su3Haar_integral_real_eq_weyl
    (fun P => (su3MatChar p q P).re * su3HaarPlaqWeight β P)
    ((Complex.continuous_re.comp (continuous_su3MatChar p q)).mul (continuous_su3HaarPlaqWeight β))
    (fun Q U => by rw [su3MatChar_conj, su3HaarPlaqWeight_conj])]
  rw [su3CharCoeff_eq_real_weyl p q β]
  congr 1
  refine intervalIntegral.integral_congr fun θ₁ _ => ?_
  refine intervalIntegral.integral_congr fun θ₂ _ => ?_
  rw [su3MatChar_su3Diag p q θ₁ θ₂, su3HaarPlaqWeight_su3Diag β θ₁ θ₂]
  ring

/-- Unification of the matrix Haar plaquette partition function with `su3PlaqZ`:
`su3HaarPlaqZ β = su3PlaqZ β`. -/
theorem su3HaarPlaqZ_eq_su3PlaqZ (β : ℝ) : su3HaarPlaqZ β = su3PlaqZ β := by
  have h0 := su3HaarCharCoeff_eq_su3CharCoeff 0 0 β
  unfold su3HaarCharCoeff su3HaarPlaqZ su3PlaqZ at *
  have htriv : ∀ P : SU3,
      (su3MatChar 0 0 P).re * su3HaarPlaqWeight β P = su3HaarPlaqWeight β P := by
    intro P
    have h00 : su3MatChar 0 0 P = 1 := by
      rcases SU3.exists_conj_su3Diag_alcove P with ⟨Q, θ₁, θ₂, _, rfl⟩
      rw [su3MatChar_conj, su3MatChar_su3Diag, su3Char_zero_zero]
    rw [h00, Complex.one_re, one_mul]
  simpa [htriv] using h0

/-- Unification of the fundamental Haar character coefficient
`su3HaarFundCoeff β = su3CharCoeff 1 0 β`. -/
theorem su3HaarFundCoeff_eq_su3CharCoeff (β : ℝ) : su3HaarFundCoeff β = su3CharCoeff 1 0 β := by
  simpa [su3HaarFundCoeff, su3HaarCharCoeff, su3MatChar_one_zero] using
    su3HaarCharCoeff_eq_su3CharCoeff 1 0 β

/-- Unification of the fundamental Haar character ratio
`su3HaarFundRatio β = su3CharRatio 1 0 β`. -/
theorem su3HaarFundRatio_eq_su3CharRatio (β : ℝ) : su3HaarFundRatio β = su3CharRatio 1 0 β := by
  unfold su3HaarFundRatio su3CharRatio
  rw [su3HaarFundCoeff_eq_su3CharCoeff, su3HaarPlaqZ_eq_su3PlaqZ, irrepDim_one_zero]
  norm_num

/-- Unification of the open-lattice matrix Haar partition function:
`su3HaarRectPartition R T β = su3PlaqZ β ^ (R * T)`. -/
theorem su3HaarRectPartition_eq_pow (R T : ℕ) (β : ℝ) :
    su3HaarRectPartition R T β = su3PlaqZ β ^ (R * T) := by
  unfold su3HaarRectPartition
  rw [su3HaarRectZ_eq_pow, su3HaarPlaqZ_eq_su3PlaqZ]

/-- Exact equality between the matrix Haar rectangular partition function and `su3RectPartition`. -/
theorem su3HaarRectZ_eq_su3RectPartition (R T : ℕ) (β : ℝ) :
    su3HaarRectZ R T β = su3RectPartition R T β := by
  rw [su3HaarRectZ_eq_pow, su3HaarPlaqZ_eq_su3PlaqZ, su3RectPartition_eq_pow]

/-- Exact Wilson-action open-lattice partition function in terms of `su3PlaqZ`. -/
theorem su3HaarWilsonZ_eq_exp_mul_su3PlaqZ_pow (R T : ℕ) (β : ℝ) :
    su3HaarWilsonZ R T β = (Real.exp (-β) * su3PlaqZ β) ^ (R * T) := by
  rw [su3HaarWilsonZ_eq_pow, su3HaarPlaqZ_eq_su3PlaqZ]

/-- Unified exact matrix Wilson-loop area law directly in terms of the Bars–Creutz Weyl
character ratio `su3CharRatio 1 0 β`:
`(∫ (1 / 3) Tr(rectWilsonLoop U) exp(-S_W(β, U)) dμ) / Z_W(β) = (u_{1,0}(β))^(R * T)`. -/
theorem su3Haar_wilsonLoop_area_law_eq_charRatio (R T : ℕ) (β : ℝ) :
    (∫ U : LinkConfig R T,
        (1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace * (Real.exp (-wilsonAction β U) : ℂ)
        ∂linkHaar R T) / (su3HaarWilsonZ R T β : ℂ) =
      (((su3CharRatio 1 0 β ^ (R * T)) : ℝ) : ℂ) := by
  rw [su3Haar_wilsonLoop_area_law, su3HaarFundRatio_eq_su3CharRatio]

end

end BotgeAnalysisLean
