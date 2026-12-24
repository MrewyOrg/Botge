/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HilbertComplex

/-!
# Complexification of real Hilbert spaces and complex Hilbert complexes

Bridges the real Part 0 functional-analytic backbone (`Core.HilbertComplex`) to complex Hilbert
spaces and complex Hilbert complexes (such as Dolbeault complexes in Part IV):

* `Complexify V`: algebraic and Hilbert-space complexification `u + i v` of a real vector/Hilbert
  space `V`, with Hermitian inner product conjugate-linear in the first slot, complex conjugation
  `cconj`, basis/dimension lift `basis` / `finrank_complexify`, and functorial lifts `mapLM`,
  `mapCLM` (preserving norm bound, adjoints, and compactness), `mapLinearIsometryEquiv`, and
  `mapPMap` (preserving density, closedness, and adjoints).
* `RealView W`: the underlying real Hilbert space of a complex Hilbert space `W` with real inner
  product `Re ⟪a, b⟫_ℂ`, together with `toRealView` for unbounded operators (`LinearPMap`),
  proving `(toRealView T)† = toRealView T†`.
* `ComplexHilbertComplexAt`: two-step complex Hilbert complex segment delegating directly to
  `HilbertComplexAt` on `RealView`, yielding `thm_complex_closed_range_hodge` and
  `thm_complex_compactness_fredholm` with native `ℂ`-orthogonality and `ℂ`-linear cohomology
  isomorphism `Cohomology ≃ₗ[ℂ] harmonic`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Core

/-! ### Part A: Complexification `Complexify V` -/

/-- Complexification `V ⊗_ℝ ℂ` represented as pairs `re + i · im` with `re, im : V`. -/
@[ext]
structure Complexify (V : Type*) where
  /-- Real part of a complexified vector. -/
  re : V
  /-- Imaginary part of a complexified vector. -/
  im : V

namespace Complexify

section AddGroup

variable {V : Type*} [AddCommGroup V]

instance instZero : Zero (Complexify V) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (Complexify V) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance instNeg : Neg (Complexify V) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance instSub : Sub (Complexify V) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

instance instAddCommGroup : AddCommGroup (Complexify V) where
  nsmul k x := ⟨k • x.re, k • x.im⟩
  zsmul k x := ⟨k • x.re, k • x.im⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' k a := by ext <;> exact SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k a := by ext <;> exact SubNegMonoid.zsmul_neg' k _

@[simp] theorem zero_re : (0 : Complexify V).re = 0 := rfl
@[simp] theorem zero_im : (0 : Complexify V).im = 0 := rfl
@[simp] theorem add_re (x y : Complexify V) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : Complexify V) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : Complexify V) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : Complexify V) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : Complexify V) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : Complexify V) : (x - y).im = x.im - y.im := rfl

end AddGroup

section Algebraic

variable {V W U : Type*}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup U] [Module ℝ U]

instance instSMulReal : SMul ℝ (Complexify V) := ⟨fun r x => ⟨r • x.re, r • x.im⟩⟩

instance instSMulComplex : SMul ℂ (Complexify V) :=
  ⟨fun z x => ⟨z.re • x.re - z.im • x.im, z.im • x.re + z.re • x.im⟩⟩

@[simp] theorem real_smul_re (r : ℝ) (x : Complexify V) : (r • x).re = r • x.re := rfl
@[simp] theorem real_smul_im (r : ℝ) (x : Complexify V) : (r • x).im = r • x.im := rfl
@[simp] theorem complex_smul_re (z : ℂ) (x : Complexify V) :
    (z • x).re = z.re • x.re - z.im • x.im := rfl
@[simp] theorem complex_smul_im (z : ℂ) (x : Complexify V) :
    (z • x).im = z.im • x.re + z.re • x.im := rfl

theorem I_smul_re (x : Complexify V) : (Complex.I • x).re = -x.im := by simp
theorem I_smul_im (x : Complexify V) : (Complex.I • x).im = x.re := by simp

instance instModuleReal : Module ℝ (Complexify V) where
  one_smul _ := by ext <;> exact one_smul _ _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul _ _

instance instModuleComplex : Module ℂ (Complexify V) where
  one_smul _ := by ext <;> simp
  mul_smul z w x := by
    ext <;> simp [Complex.mul_re, Complex.mul_im, smul_add, smul_sub, sub_smul, add_smul,
      smul_smul] <;> abel
  smul_zero _ := by ext <;> simp
  smul_add z x y := by
    ext <;> simp [smul_add] <;> abel
  add_smul z w x := by
    ext <;> simp [add_smul] <;> abel
  zero_smul _ := by ext <;> simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (Complexify V) where
  smul_assoc r z x := by
    ext <;> simp [Complex.real_smul, smul_sub, smul_add, smul_smul]

/-- Canonical real-linear inclusion `V →ₗ[ℝ] Complexify V`, `u ↦ ⟨u, 0⟩`. -/
def ofReal : V →ₗ[ℝ] Complexify V where
  toFun u := ⟨u, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Real-part projection `Complexify V →ₗ[ℝ] V`. -/
def reLM : Complexify V →ₗ[ℝ] V where
  toFun := re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Imaginary-part projection `Complexify V →ₗ[ℝ] V`. -/
def imLM : Complexify V →ₗ[ℝ] V where
  toFun := im
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ofReal_re (u : V) : (ofReal u).re = u := rfl
@[simp] theorem ofReal_im (u : V) : (ofReal u).im = 0 := rfl
@[simp] theorem reLM_apply (x : Complexify V) : reLM x = x.re := rfl
@[simp] theorem imLM_apply (x : Complexify V) : imLM x = x.im := rfl

theorem eq_ofReal_add_I_smul (x : Complexify V) :
    x = ofReal x.re + Complex.I • ofReal x.im := by
  ext <;> simp

/-- Complex conjugation `⟨u, v⟩ ↦ ⟨u, -v⟩` as an `ℝ`-linear involution. -/
def cconj : Complexify V →ₗ[ℝ] Complexify V where
  toFun x := ⟨x.re, -x.im⟩
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

@[simp] theorem cconj_re (x : Complexify V) : (cconj x).re = x.re := rfl
@[simp] theorem cconj_im (x : Complexify V) : (cconj x).im = -x.im := rfl

@[simp] theorem cconj_cconj (x : Complexify V) : cconj (cconj x) = x := by
  ext <;> simp

theorem cconj_smul_complex (z : ℂ) (x : Complexify V) :
    cconj (z • x) = starRingEnd ℂ z • cconj x := by
  ext <;> simp [Complex.conj_re, Complex.conj_im]; abel

@[simp] theorem cconj_ofReal (u : V) : cconj (ofReal u) = ofReal u := by
  ext <;> simp

theorem cconj_eq_self_iff (x : Complexify V) : cconj x = x ↔ x.im = 0 := by
  constructor
  · intro h
    have hi : -x.im = x.im := congrArg im h
    have h2 : (2 : ℝ) • x.im = 0 := by
      rw [two_smul]
      calc x.im + x.im = x.im + (-x.im) := by rw [hi]
        _ = 0 := add_neg_cancel x.im
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro h; ext <;> simp [h]

/-- Functorial complexification of a real linear map `f : V →ₗ[ℝ] W`. -/
def mapLM (f : V →ₗ[ℝ] W) : Complexify V →ₗ[ℂ] Complexify W where
  toFun x := ⟨f x.re, f x.im⟩
  map_add' _ _ := by ext <;> exact map_add f _ _
  map_smul' z x := by
    ext <;> simp [map_sub, map_add, map_smul]

@[simp] theorem mapLM_re (f : V →ₗ[ℝ] W) (x : Complexify V) :
    (mapLM f x).re = f x.re := rfl
@[simp] theorem mapLM_im (f : V →ₗ[ℝ] W) (x : Complexify V) :
    (mapLM f x).im = f x.im := rfl

@[simp] theorem mapLM_id : mapLM (LinearMap.id : V →ₗ[ℝ] V) = LinearMap.id := by
  ext x <;> rfl

theorem mapLM_comp (g : W →ₗ[ℝ] U) (f : V →ₗ[ℝ] W) :
    mapLM (g.comp f) = (mapLM g).comp (mapLM f) := by
  ext x <;> rfl

theorem mapLM_cconj (f : V →ₗ[ℝ] W) (x : Complexify V) :
    mapLM f (cconj x) = cconj (mapLM f x) := by
  ext <;> simp [map_neg]

/-- Lift a real basis of `V` to a `ℂ`-basis of `Complexify V`. -/
def basis {ι : Type*} (b : Module.Basis ι ℝ V) : Module.Basis ι ℂ (Complexify V) :=
  Module.Basis.mk (v := fun i => ofReal (b i))
    (by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have hre_map : reLM (∑ j ∈ s, g j • ofReal (b j)) = 0 := by
        rw [hg]; rfl
      have him_map : imLM (∑ j ∈ s, g j • ofReal (b j)) = 0 := by
        rw [hg]; rfl
      rw [map_sum] at hre_map him_map
      have hre : ∑ j ∈ s, (g j).re • b j = 0 := by
        simpa [reLM_apply, complex_smul_re, ofReal_re, ofReal_im] using hre_map
      have him : ∑ j ∈ s, (g j).im • b j = 0 := by
        simpa [imLM_apply, complex_smul_im, ofReal_re, ofReal_im] using him_map
      have hre_i : (g i).re = 0 :=
        linearIndependent_iff'.mp b.linearIndependent s (fun j => (g j).re) hre i hi
      have him_i : (g i).im = 0 :=
        linearIndependent_iff'.mp b.linearIndependent s (fun j => (g j).im) him i hi
      exact Complex.ext hre_i him_i)
    (by
      intro x _
      have hre : x.re ∈ Submodule.span ℝ (Set.range b) := b.mem_span x.re
      have him : x.im ∈ Submodule.span ℝ (Set.range b) := b.mem_span x.im
      have hlift : ∀ u : V, u ∈ Submodule.span ℝ (Set.range b) →
          ofReal u ∈ Submodule.span ℂ (Set.range fun i => ofReal (b i)) := by
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨i, rfl⟩
        · simp
        · intro a c _ _ ha hc
          rw [map_add]
          exact Submodule.add_mem _ ha hc
        · intro r a _ ha
          have hsm : ofReal (r • a) = (r : ℂ) • ofReal a := by
            ext
            · change r • a = (r : ℂ).re • a - (r : ℂ).im • 0; simp
            · change (0 : V) = (r : ℂ).im • a + (r : ℂ).re • 0; simp
          rw [hsm]
          exact Submodule.smul_mem _ (r : ℂ) ha
      rw [eq_ofReal_add_I_smul x]
      exact Submodule.add_mem _ (hlift x.re hre) (Submodule.smul_mem _ _ (hlift x.im him)))

theorem finiteDimensional [FiniteDimensional ℝ V] : FiniteDimensional ℂ (Complexify V) :=
  (basis (Module.finBasis ℝ V)).finiteDimensional_of_finite

theorem finrank_complexify [FiniteDimensional ℝ V] :
    Module.finrank ℂ (Complexify V) = Module.finrank ℝ V := by
  have h1 := Module.finrank_eq_card_basis (basis (Module.finBasis ℝ V))
  simpa [Fintype.card_fin] using h1

end Algebraic

section Hilbert

variable {V W : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Real-linear bijection `Complexify V ≃ₗ[ℝ] WithLp 2 (V × V)`. -/
def toProdL2LinearEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Complexify V ≃ₗ[ℝ] WithLp 2 (V × V) where
  toFun x := WithLp.toLp 2 (x.re, x.im)
  invFun p := ⟨p.ofLp.1, p.ofLp.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (Complexify V) :=
  NormedAddCommGroup.induced (Complexify V) (WithLp 2 (V × V))
    (toProdL2LinearEquiv V).toLinearMap (toProdL2LinearEquiv V).injective

/-- Real-linear isometric equivalence `Complexify V ≃ₗᵢ[ℝ] WithLp 2 (V × V)`. -/
def toProdL2Isometry (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Complexify V ≃ₗᵢ[ℝ] WithLp 2 (V × V) where
  __ := toProdL2LinearEquiv V
  norm_map' _ := rfl

theorem norm_sq_def (x : Complexify V) : ‖x‖ ^ 2 = ‖x.re‖ ^ 2 + ‖x.im‖ ^ 2 := by
  change ‖WithLp.toLp 2 (x.re, x.im)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem norm_re_le (x : Complexify V) : ‖x.re‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_def x, sq_nonneg ‖x.im‖, norm_nonneg x.re, norm_nonneg x]

theorem norm_im_le (x : Complexify V) : ‖x.im‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_def x, sq_nonneg ‖x.re‖, norm_nonneg x.im, norm_nonneg x]

@[simp] theorem norm_cconj (x : Complexify V) : ‖cconj x‖ = ‖x‖ := by
  have hsq : ‖cconj x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [norm_sq_def]
  nlinarith [norm_nonneg (cconj x), norm_nonneg x]

instance instInnerComplex : Inner ℂ (Complexify V) where
  inner x y := ⟨⟪x.re, y.re⟫_ℝ + ⟪x.im, y.im⟫_ℝ, ⟪x.re, y.im⟫_ℝ - ⟪x.im, y.re⟫_ℝ⟩

@[simp] theorem inner_re (x y : Complexify V) :
    (⟪x, y⟫_ℂ).re = ⟪x.re, y.re⟫_ℝ + ⟪x.im, y.im⟫_ℝ := rfl

@[simp] theorem inner_im (x y : Complexify V) :
    (⟪x, y⟫_ℂ).im = ⟪x.re, y.im⟫_ℝ - ⟪x.im, y.re⟫_ℝ := rfl

instance instNormedSpaceReal : NormedSpace ℝ (Complexify V) where
  norm_smul_le r x := by
    have hsq : ‖r • x‖ ^ 2 = (‖r‖ * ‖x‖) ^ 2 := by
      simp [norm_sq_def, norm_smul, mul_pow, mul_add]
    exact le_of_sq_le_sq hsq.le (mul_nonneg (norm_nonneg r) (norm_nonneg x))

instance instNormedSpaceComplex : NormedSpace ℂ (Complexify V) where
  norm_smul_le z x := by
    have hsq : ‖z • x‖ ^ 2 = (‖z‖ * ‖x‖) ^ 2 := by
      rw [norm_sq_def, mul_pow, norm_sq_def, Complex.sq_norm, Complex.normSq_apply]
      simp only [complex_smul_re, complex_smul_im]
      have h1 : ‖z.re • x.re - z.im • x.im‖ ^ 2 =
          z.re ^ 2 * ‖x.re‖ ^ 2 - 2 * z.re * z.im * ⟪x.re, x.im⟫_ℝ + z.im ^ 2 * ‖x.im‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [conj_trivial, mul_pow, sq_abs]
        ring
      have h2 : ‖z.im • x.re + z.re • x.im‖ ^ 2 =
          z.im ^ 2 * ‖x.re‖ ^ 2 + 2 * z.re * z.im * ⟪x.re, x.im⟫_ℝ + z.re ^ 2 * ‖x.im‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [conj_trivial, mul_pow, sq_abs]
        ring
      linarith
    exact le_of_sq_le_sq hsq.le (mul_nonneg (norm_nonneg z) (norm_nonneg x))

instance instInnerProductSpaceComplex : InnerProductSpace ℂ (Complexify V) where
  norm_sq_eq_re_inner x := by
    simp [norm_sq_def]
  conj_inner_symm x y := by
    apply Complex.ext
    · change ⟪y.re, x.re⟫_ℝ + ⟪y.im, x.im⟫_ℝ = ⟪x.re, y.re⟫_ℝ + ⟪x.im, y.im⟫_ℝ
      rw [real_inner_comm y.re, real_inner_comm y.im]
    · change -(⟪y.re, x.im⟫_ℝ - ⟪y.im, x.re⟫_ℝ) = ⟪x.re, y.im⟫_ℝ - ⟪x.im, y.re⟫_ℝ
      rw [real_inner_comm y.re, real_inner_comm y.im]; ring
  add_left x y z := by
    apply Complex.ext <;> simp [inner_add_left] <;> ring
  smul_left x y z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      inner_sub_left, inner_add_left, inner_smul_left] <;> ring

instance instCompleteSpace [CompleteSpace V] : CompleteSpace (Complexify V) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcu : CauchySeq (fun n => (toProdL2Isometry V) (u n)) :=
    (toProdL2Isometry V).isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨(toProdL2Isometry V).symm y, ?_⟩
  have h := (toProdL2Isometry V).symm.isometry.continuous.continuousAt.tendsto.comp hy
  change Filter.Tendsto (fun n => (toProdL2Isometry V).symm ((toProdL2Isometry V) (u n)))
    Filter.atTop (𝓝 ((toProdL2Isometry V).symm y)) at h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

theorem inner_cconj_cconj (x y : Complexify V) :
    ⟪cconj x, cconj y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  apply Complex.ext
  · change ⟪x.re, y.re⟫_ℝ + ⟪-x.im, -y.im⟫_ℝ = ⟪x.re, y.re⟫_ℝ + ⟪x.im, y.im⟫_ℝ
    simp [inner_neg_left, inner_neg_right]
  · change ⟪x.re, -y.im⟫_ℝ - ⟪-x.im, y.re⟫_ℝ = -(⟪x.re, y.im⟫_ℝ - ⟪x.im, y.re⟫_ℝ)
    simp [inner_neg_left, inner_neg_right]; ring

theorem continuous_re : Continuous (re : Complexify V → V) :=
  (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 V V)).comp
    (toProdL2Isometry V).continuous

theorem continuous_im : Continuous (im : Complexify V → V) :=
  (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 V V)).comp
    (toProdL2Isometry V).continuous

theorem continuous_mk : Continuous (fun p : V × V => (⟨p.1, p.2⟩ : Complexify V)) :=
  (toProdL2Isometry V).symm.continuous.comp (WithLp.prod_continuous_toLp 2 V V)

/-- Complexification of a real bounded linear operator `T : V →L[ℝ] W`. -/
def mapCLM (T : V →L[ℝ] W) : Complexify V →L[ℂ] Complexify W :=
  LinearMap.mkContinuous (mapLM T.toLinearMap) ‖T‖ fun x => by
    have hsq : ‖mapLM T.toLinearMap x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
      rw [norm_sq_def, mul_pow, norm_sq_def]
      have h1 := T.le_opNorm x.re
      have h2 := T.le_opNorm x.im
      change ‖T x.re‖ ^ 2 + ‖T x.im‖ ^ 2 ≤ ‖T‖ ^ 2 * (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2)
      nlinarith [norm_nonneg (T x.re), norm_nonneg (T x.im),
        norm_nonneg T, norm_nonneg x.re, norm_nonneg x.im]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg T) (norm_nonneg x))

@[simp] theorem mapCLM_re (T : V →L[ℝ] W) (x : Complexify V) :
    (mapCLM T x).re = T x.re := rfl
@[simp] theorem mapCLM_im (T : V →L[ℝ] W) (x : Complexify V) :
    (mapCLM T x).im = T x.im := rfl

theorem opNorm_mapCLM_le (T : V →L[ℝ] W) : ‖mapCLM T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

theorem mapCLM_adjoint [CompleteSpace V] [CompleteSpace W] (T : V →L[ℝ] W) :
    (mapCLM T).adjoint = mapCLM T.adjoint := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  apply Complex.ext <;> simp [ContinuousLinearMap.adjoint_inner_right]

theorem mapCLM_isCompact {T : V →L[ℝ] W} (hT : IsCompactOperator T) :
    IsCompactOperator (mapCLM T) := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact] at hT ⊢
  obtain ⟨U, hU, K, hKc, hKsub⟩ := hT
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε,
    (fun p : W × W => (⟨p.1, p.2⟩ : Complexify W)) '' (K ×ˢ K),
    (hKc.prod hKc).image continuous_mk, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxε : ‖x‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hre : x.re ∈ U := hball (by
    simpa [Metric.mem_ball, dist_zero_right] using (norm_re_le x).trans_lt hxε)
  have him : x.im ∈ U := hball (by
    simpa [Metric.mem_ball, dist_zero_right] using (norm_im_le x).trans_lt hxε)
  exact ⟨(T x.re, T x.im), ⟨hKsub ⟨x.re, hre, rfl⟩, hKsub ⟨x.im, him, rfl⟩⟩, rfl⟩

/-- Complexification of a real linear isometry equivalence `e : V ≃ₗᵢ[ℝ] W`. -/
def mapLinearIsometryEquiv (e : V ≃ₗᵢ[ℝ] W) : Complexify V ≃ₗᵢ[ℂ] Complexify W where
  toFun := mapLM e.toLinearMap
  invFun := mapLM e.symm.toLinearMap
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  norm_map' x := by
    change ‖mapLM e.toLinearMap x‖ = ‖x‖
    have hsq : ‖mapLM e.toLinearMap x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [norm_sq_def, e.norm_map]
    nlinarith [norm_nonneg (mapLM e.toLinearMap x), norm_nonneg x]

/-- Complexification of an unbounded real operator `T : V →ₗ.[ℝ] W`. -/
def mapPMap (T : V →ₗ.[ℝ] W) : Complexify V →ₗ.[ℂ] Complexify W where
  domain :=
    { carrier := {x | x.re ∈ T.domain ∧ x.im ∈ T.domain}
      add_mem' := fun ha hb => ⟨T.domain.add_mem ha.1 hb.1, T.domain.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨T.domain.zero_mem, T.domain.zero_mem⟩
      smul_mem' := fun z x hx =>
        ⟨T.domain.sub_mem (T.domain.smul_mem z.re hx.1) (T.domain.smul_mem z.im hx.2),
         T.domain.add_mem (T.domain.smul_mem z.im hx.1) (T.domain.smul_mem z.re hx.2)⟩ }
  toFun :=
    { toFun := fun x => ⟨T ⟨x.1.re, x.2.1⟩, T ⟨x.1.im, x.2.2⟩⟩
      map_add' := fun x y => by
        ext
        · exact T.toFun.map_add ⟨x.1.re, x.2.1⟩ ⟨y.1.re, y.2.1⟩
        · exact T.toFun.map_add ⟨x.1.im, x.2.2⟩ ⟨y.1.im, y.2.2⟩
      map_smul' := fun z x => by
        ext
        · change T.toFun (z.re • ⟨x.1.re, x.2.1⟩ - z.im • ⟨x.1.im, x.2.2⟩) =
            z.re • T.toFun ⟨x.1.re, x.2.1⟩ - z.im • T.toFun ⟨x.1.im, x.2.2⟩
          rw [T.toFun.map_sub, T.toFun.map_smul, T.toFun.map_smul]
        · change T.toFun (z.im • ⟨x.1.re, x.2.1⟩ + z.re • ⟨x.1.im, x.2.2⟩) =
            z.im • T.toFun ⟨x.1.re, x.2.1⟩ + z.re • T.toFun ⟨x.1.im, x.2.2⟩
          rw [T.toFun.map_add, T.toFun.map_smul, T.toFun.map_smul] }

theorem mem_mapPMap_domain_iff {T : V →ₗ.[ℝ] W} {x : Complexify V} :
    x ∈ (mapPMap T).domain ↔ x.re ∈ T.domain ∧ x.im ∈ T.domain := Iff.rfl

@[simp] theorem mapPMap_re {T : V →ₗ.[ℝ] W} (x : (mapPMap T).domain) :
    (mapPMap T x).re = T ⟨x.1.re, x.2.1⟩ := rfl

@[simp] theorem mapPMap_im {T : V →ₗ.[ℝ] W} (x : (mapPMap T).domain) :
    (mapPMap T x).im = T ⟨x.1.im, x.2.2⟩ := rfl

theorem mapPMap_dense {T : V →ₗ.[ℝ] W} (hT : Dense (T.domain : Set V)) :
    Dense ((mapPMap T).domain : Set (Complexify V)) := by
  have hd : Dense ((T.domain : Set V) ×ˢ (T.domain : Set V)) := hT.prod hT
  have heq : ((mapPMap T).domain : Set (Complexify V)) =
      (fun p : V × V => (⟨p.1, p.2⟩ : Complexify V)) ''
        ((T.domain : Set V) ×ˢ (T.domain : Set V)) := by
    ext x
    constructor
    · intro hx; exact ⟨(x.re, x.im), hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact hp
  rw [heq]
  have hsurj : Function.Surjective (fun p : V × V => (⟨p.1, p.2⟩ : Complexify V)) :=
    fun x => ⟨(x.re, x.im), rfl⟩
  exact hsurj.denseRange.dense_image continuous_mk hd

/-- Complex version of `mem_graph_iff_dom` using a direct domain witness. -/
private theorem mem_graph_iff_domC {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {T : E →ₗ.[ℂ] F} {p : E × F} :
    p ∈ T.graph ↔ ∃ h : p.1 ∈ T.domain, T ⟨p.1, h⟩ = p.2 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl, hval⟩; exact ⟨hx, hval⟩
  · rintro ⟨hx, hval⟩; exact ⟨⟨p.1, hx⟩, rfl, hval⟩

theorem mapPMap_isClosed {T : V →ₗ.[ℝ] W} (hT : T.IsClosed) :
    (mapPMap T).IsClosed := by
  have heq : ((mapPMap T).graph : Set (Complexify V × Complexify W)) =
      ((fun p : Complexify V × Complexify W => (p.1.re, p.2.re)) ⁻¹' (T.graph : Set (V × W))) ∩
      ((fun p : Complexify V × Complexify W => (p.1.im, p.2.im)) ⁻¹' (T.graph : Set (V × W))) := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hxy
      obtain ⟨hx, hval⟩ := mem_graph_iff_domC.mp hxy
      exact ⟨mem_graph_iff_dom.mpr ⟨hx.1, congrArg re hval⟩,
        mem_graph_iff_dom.mpr ⟨hx.2, congrArg im hval⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨hxr, hvr⟩ := mem_graph_iff_dom.mp h1
      obtain ⟨hxi, hvi⟩ := mem_graph_iff_dom.mp h2
      exact mem_graph_iff_domC.mpr ⟨⟨hxr, hxi⟩, Complexify.ext hvr hvi⟩
  change IsClosed ((mapPMap T).graph : Set (Complexify V × Complexify W))
  rw [heq]
  exact (hT.preimage ((continuous_re.comp continuous_fst).prodMk
      (continuous_re.comp continuous_snd))).inter
    (hT.preimage ((continuous_im.comp continuous_fst).prodMk
      (continuous_im.comp continuous_snd)))

theorem mapPMap_adjoint_eq [CompleteSpace V] {T : V →ₗ.[ℝ] W}
    (hT : Dense (T.domain : Set V)) :
    (mapPMap T)† = mapPMap T† := by
  have hD : Dense ((mapPMap T).domain : Set (Complexify V)) := mapPMap_dense hT
  have hfa_real : ∀ (a : T.domain) (b : T†.domain),
      ⟪T a, b.1⟫_ℝ = ⟪a.1, T† b⟫_ℝ := fun a b => by
    have h := LinearPMap.adjoint_isFormalAdjoint hT b a
    calc ⟪T a, b.1⟫_ℝ
        = ⟪b.1, T a⟫_ℝ := real_inner_comm _ _
      _ = ⟪T† b, a.1⟫_ℝ := h.symm
      _ = ⟪a.1, T† b⟫_ℝ := real_inner_comm _ _
  have hfa : (mapPMap T).IsFormalAdjoint (mapPMap T†) := by
    intro x y
    apply Complex.ext
    · change ⟪T ⟨x.1.re, x.2.1⟩, y.1.re⟫_ℝ + ⟪T ⟨x.1.im, x.2.2⟩, y.1.im⟫_ℝ =
        ⟪x.1.re, T† ⟨y.1.re, y.2.1⟩⟫_ℝ + ⟪x.1.im, T† ⟨y.1.im, y.2.2⟩⟫_ℝ
      rw [hfa_real ⟨x.1.re, x.2.1⟩ ⟨y.1.re, y.2.1⟩, hfa_real ⟨x.1.im, x.2.2⟩ ⟨y.1.im, y.2.2⟩]
    · change ⟪T ⟨x.1.re, x.2.1⟩, y.1.im⟫_ℝ - ⟪T ⟨x.1.im, x.2.2⟩, y.1.re⟫_ℝ =
        ⟪x.1.re, T† ⟨y.1.im, y.2.2⟩⟫_ℝ - ⟪x.1.im, T† ⟨y.1.re, y.2.1⟩⟫_ℝ
      rw [hfa_real ⟨x.1.re, x.2.1⟩ ⟨y.1.im, y.2.2⟩, hfa_real ⟨x.1.im, x.2.2⟩ ⟨y.1.re, y.2.1⟩]
  have hle : mapPMap T† ≤ (mapPMap T)† := hfa.le_adjoint hD
  refine le_antisymm ?_ hle
  refine ⟨fun y hy => ?_, fun {x y} hxy => ?_⟩
  · have hfa_y : ∀ x : (mapPMap T).domain,
        ⟪(mapPMap T)† ⟨y, hy⟩, x.1⟫_ℂ = ⟪y, mapPMap T x⟫_ℂ :=
      fun x => LinearPMap.adjoint_isFormalAdjoint hD ⟨y, hy⟩ x
    have hT0 : T ⟨0, T.domain.zero_mem⟩ = 0 := T.toFun.map_zero
    have hre_dom : y.re ∈ T†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists y.re ⟨((mapPMap T)† ⟨y, hy⟩).re, fun a => by
        have h := congrArg Complex.re (hfa_y ⟨ofReal a.1, ⟨a.2, T.domain.zero_mem⟩⟩)
        change ⟪((mapPMap T)† ⟨y, hy⟩).re, a.1⟫_ℝ + ⟪((mapPMap T)† ⟨y, hy⟩).im, 0⟫_ℝ =
          ⟪y.re, T a⟫_ℝ + ⟪y.im, T ⟨0, T.domain.zero_mem⟩⟫_ℝ at h
        simpa [hT0] using h⟩
    have him_dom : y.im ∈ T†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists y.im ⟨((mapPMap T)† ⟨y, hy⟩).im, fun a => by
        have h := congrArg Complex.re
          (hfa_y ⟨⟨0, a.1⟩, ⟨T.domain.zero_mem, a.2⟩⟩)
        change ⟪((mapPMap T)† ⟨y, hy⟩).re, 0⟫_ℝ + ⟪((mapPMap T)† ⟨y, hy⟩).im, a.1⟫_ℝ =
          ⟪y.re, T ⟨0, T.domain.zero_mem⟩⟫_ℝ + ⟪y.im, T a⟫_ℝ at h
        simpa [hT0] using h⟩
    exact ⟨hre_dom, him_dom⟩
  · exact (hle.2 hxy.symm).symm

end Hilbert

end Complexify

/-! ### Part B: `RealView W` and `ComplexHilbertComplexAt` -/

/-- Underlying real Hilbert space of a complex Hilbert space `W`, with inner product
`⟪a, b⟫_ℝ = Re ⟪a.val, b.val⟫_ℂ`. -/
@[ext]
structure RealView (W : Type*) where
  /-- Underlying vector in `W`. -/
  val : W

namespace RealView

section Basic

variable {W E F : Type*}

instance instZero [Zero W] : Zero (RealView W) := ⟨⟨0⟩⟩
instance instAdd [Add W] : Add (RealView W) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance instNeg [Neg W] : Neg (RealView W) := ⟨fun a => ⟨-a.val⟩⟩
instance instSub [Sub W] : Sub (RealView W) := ⟨fun a b => ⟨a.val - b.val⟩⟩

@[simp] theorem zero_val [Zero W] : (0 : RealView W).val = 0 := rfl
@[simp] theorem add_val [Add W] (a b : RealView W) : (a + b).val = a.val + b.val := rfl
@[simp] theorem neg_val [Neg W] (a : RealView W) : (-a).val = -a.val := rfl
@[simp] theorem sub_val [Sub W] (a b : RealView W) : (a - b).val = a.val - b.val := rfl

instance instAddCommGroup [AddCommGroup W] : AddCommGroup (RealView W) where
  nsmul k a := ⟨k • a.val⟩
  zsmul k a := ⟨k • a.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' k a := by ext; exact SubNegMonoid.zsmul_succ' k a.val
  zsmul_neg' k a := by ext; exact SubNegMonoid.zsmul_neg' k a.val

instance instSMulReal [AddCommGroup W] [Module ℂ W] : SMul ℝ (RealView W) :=
  ⟨fun r a => ⟨(r : ℂ) • a.val⟩⟩

@[simp] theorem smul_val [AddCommGroup W] [Module ℂ W] (r : ℝ) (a : RealView W) :
    (r • a).val = (r : ℂ) • a.val := rfl

instance instModuleReal [AddCommGroup W] [Module ℂ W] : Module ℝ (RealView W) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

/-- Additive equivalence `RealView W ≃+ W`. -/
def toValAddEquiv (W : Type*) [AddCommGroup W] : RealView W ≃+ W where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance instNormedAddCommGroup [NormedAddCommGroup W] : NormedAddCommGroup (RealView W) :=
  NormedAddCommGroup.induced (RealView W) W (toValAddEquiv W) (toValAddEquiv W).injective

@[simp] theorem norm_val [NormedAddCommGroup W] (a : RealView W) : ‖a‖ = ‖a.val‖ := rfl

instance instNormedSpaceReal [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    NormedSpace ℝ (RealView W) where
  norm_smul_le r a := by
    change ‖(r : ℂ) • a.val‖ ≤ ‖r‖ * ‖a.val‖
    rw [norm_smul, Complex.norm_real]

instance instInnerReal [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    Inner ℝ (RealView W) where
  inner a b := (⟪a.val, b.val⟫_ℂ).re

@[simp] theorem inner_def [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (a b : RealView W) : ⟪a, b⟫_ℝ = (⟪a.val, b.val⟫_ℂ).re := rfl

instance instInnerProductSpaceReal [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    InnerProductSpace ℝ (RealView W) where
  norm_sq_eq_re_inner a := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) a.val
  conj_inner_symm a b := by
    change (⟪b.val, a.val⟫_ℂ).re = (⟪a.val, b.val⟫_ℂ).re
    exact inner_re_symm (𝕜 := ℂ) b.val a.val
  add_left a b c := by
    change (⟪a.val + b.val, c.val⟫_ℂ).re = (⟪a.val, c.val⟫_ℂ).re + (⟪b.val, c.val⟫_ℂ).re
    rw [inner_add_left, Complex.add_re]
  smul_left a b r := by
    change (⟪(r : ℂ) • a.val, b.val⟫_ℂ).re = r * (⟪a.val, b.val⟫_ℂ).re
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- Canonical isometric equivalence (as metric spaces) `RealView W ≃ᵢ W`. -/
def toValIsometryEquiv (W : Type*) [NormedAddCommGroup W] : RealView W ≃ᵢ W where
  toEquiv := (toValAddEquiv W).toEquiv
  isometry_toFun _ _ := rfl

instance instCompleteSpace [NormedAddCommGroup W] [CompleteSpace W] :
    CompleteSpace (RealView W) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcu : CauchySeq (fun n => (u n).val) :=
    (toValIsometryEquiv W).isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨⟨y⟩, ?_⟩
  have h := (toValIsometryEquiv W).symm.isometry.continuous.continuousAt.tendsto.comp hy
  exact h

/-- Orthogonality upgrade: real orthogonality to a `ℂ`-submodule implies full `ℂ`-orthogonality. -/
theorem inner_eq_zero_of_real_inner_eq_zero [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (S : Submodule ℂ W) {u : W} (h : ∀ s ∈ S, (⟪u, s⟫_ℂ).re = 0) :
    ∀ s ∈ S, ⟪u, s⟫_ℂ = 0 := fun s hs => by
  have hre : (⟪u, s⟫_ℂ).re = 0 := h s hs
  have hI := h ((-Complex.I) • s) (S.smul_mem (-Complex.I) hs)
  rw [inner_smul_right] at hI
  have him : (⟪u, s⟫_ℂ).im = 0 := by simpa [Complex.mul_re] using hI
  exact Complex.ext hre him

/-- View a `ℂ`-submodule `S` of `W` as an `ℝ`-submodule of `RealView W`. -/
def mapSubmodule [AddCommGroup W] [Module ℂ W] (S : Submodule ℂ W) : Submodule ℝ (RealView W) where
  carrier := {a | a.val ∈ S}
  add_mem' ha hb := S.add_mem ha hb
  zero_mem' := S.zero_mem
  smul_mem' r _ ha := S.smul_mem (r : ℂ) ha

theorem isClosed_mapSubmodule_iff [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (S : Submodule ℂ W) :
    IsClosed (mapSubmodule S : Set (RealView W)) ↔ IsClosed (S : Set W) := by
  have heq : (mapSubmodule S : Set (RealView W)) = (toValIsometryEquiv W) ⁻¹' (S : Set W) := rfl
  rw [heq]
  exact (toValIsometryEquiv W).toHomeomorph.isClosed_preimage

/-- View an unbounded `ℂ`-linear operator `T : E →ₗ.[ℂ] F` as a real operator on `RealView`. -/
def toRealOp [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →ₗ.[ℂ] F) :
    RealView E →ₗ.[ℝ] RealView F where
  domain := mapSubmodule T.domain
  toFun :=
    { toFun := fun x => ⟨T ⟨x.1.val, x.2⟩⟩
      map_add' := fun x y => by ext; exact T.toFun.map_add ⟨x.1.val, x.2⟩ ⟨y.1.val, y.2⟩
      map_smul' := fun r x => by ext; exact T.toFun.map_smul (r : ℂ) ⟨x.1.val, x.2⟩ }

theorem toRealOp_dense [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : E →ₗ.[ℂ] F}
    (hT : Dense (T.domain : Set E)) : Dense ((toRealOp T).domain : Set (RealView E)) := by
  have heq : ((toRealOp T).domain : Set (RealView E)) =
      (toValIsometryEquiv E).symm '' (T.domain : Set E) := by
    ext x
    constructor
    · intro hx; exact ⟨x.val, hx, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact he
  rw [heq]
  exact (toValIsometryEquiv E).symm.surjective.denseRange.dense_image
    (toValIsometryEquiv E).symm.continuous hT

theorem toRealOp_isClosed [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : E →ₗ.[ℂ] F}
    (hT : T.IsClosed) : (toRealOp T).IsClosed := by
  let h : (RealView E × RealView F) ≃ₜ (E × F) :=
    (toValIsometryEquiv E).toHomeomorph.prodCongr (toValIsometryEquiv F).toHomeomorph
  have heq : ((toRealOp T).graph : Set (RealView E × RealView F)) =
      h ⁻¹' (T.graph : Set (E × F)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage]
    constructor
    · intro hxy
      obtain ⟨hx, hval⟩ := mem_graph_iff_dom.mp hxy
      exact Complexify.mem_graph_iff_domC.mpr ⟨hx, congrArg val hval⟩
    · intro hxy
      obtain ⟨hx, hval⟩ := Complexify.mem_graph_iff_domC.mp hxy
      exact mem_graph_iff_dom.mpr ⟨hx, RealView.ext hval⟩
  change IsClosed ((toRealOp T).graph : Set (RealView E × RealView F))
  rw [heq]
  exact hT.preimage h.continuous

/-- The real adjoint of `toRealOp T` equals `toRealOp (T†)`. -/
theorem toRealOp_adjoint_eq [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {T : E →ₗ.[ℂ] F} (hT : Dense (T.domain : Set E)) :
    (toRealOp T)† = toRealOp (T†) := by
  have hD : Dense ((toRealOp T).domain : Set (RealView E)) := toRealOp_dense hT
  have hfa : (toRealOp T).IsFormalAdjoint (toRealOp (T†)) := fun x y => by
    change (⟪T ⟨x.1.val, x.2⟩, y.1.val⟫_ℂ).re = (⟪x.1.val, T† ⟨y.1.val, y.2⟩⟫_ℂ).re
    have h := LinearPMap.adjoint_isFormalAdjoint hT ⟨y.1.val, y.2⟩ ⟨x.1.val, x.2⟩
    have hc : ⟪T ⟨x.1.val, x.2⟩, y.1.val⟫_ℂ = ⟪x.1.val, T† ⟨y.1.val, y.2⟩⟫_ℂ := by
      calc ⟪T ⟨x.1.val, x.2⟩, y.1.val⟫_ℂ
          = starRingEnd ℂ ⟪y.1.val, T ⟨x.1.val, x.2⟩⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪T† ⟨y.1.val, y.2⟩, x.1.val⟫_ℂ := by rw [h]
        _ = ⟪x.1.val, T† ⟨y.1.val, y.2⟩⟫_ℂ := inner_conj_symm _ _
    exact congrArg Complex.re hc
  have hle : toRealOp (T†) ≤ (toRealOp T)† := hfa.le_adjoint hD
  refine le_antisymm ?_ hle
  refine ⟨fun y hy => ?_, fun {x y} hxy => ?_⟩
  · have hpair : ∀ x : T.domain,
        ⟪((toRealOp T)† ⟨y, hy⟩).val, x.1⟫_ℂ = ⟪y.val, T x⟫_ℂ := fun x => by
      have hre : (⟪((toRealOp T)† ⟨y, hy⟩).val, x.1⟫_ℂ).re = (⟪y.val, T x⟫_ℂ).re :=
        LinearPMap.adjoint_isFormalAdjoint hD ⟨y, hy⟩ ⟨⟨x.1⟩, x.2⟩
      have him_eq : (⟪((toRealOp T)† ⟨y, hy⟩).val, ((-Complex.I) • x).1⟫_ℂ).re =
          (⟪y.val, T ((-Complex.I) • x)⟫_ℂ).re :=
        LinearPMap.adjoint_isFormalAdjoint hD ⟨y, hy⟩ ⟨⟨((-Complex.I) • x).1⟩, ((-Complex.I) • x).2⟩
      have hsm : T ((-Complex.I) • x) = (-Complex.I) • T x := T.toFun.map_smul (-Complex.I) x
      rw [hsm, inner_smul_right] at him_eq
      change (⟪((toRealOp T)† ⟨y, hy⟩).val, (-Complex.I) • x.1⟫_ℂ).re = _ at him_eq
      rw [inner_smul_right] at him_eq
      have him : (⟪((toRealOp T)† ⟨y, hy⟩).val, x.1⟫_ℂ).im = (⟪y.val, T x⟫_ℂ).im := by
        simpa [Complex.mul_re] using him_eq
      exact Complex.ext hre him
    exact LinearPMap.mem_adjoint_domain_of_exists y.val ⟨((toRealOp T)† ⟨y, hy⟩).val, hpair⟩
  · exact (hle.2 hxy.symm).symm

end Basic

end RealView

/-! ### Complex Hilbert complexes delegating to Part 0 -/

/-- A two-step segment `d₀ : W₀ →ₗ.[ℂ] W₁`, `d₁ : W₁ →ₗ.[ℂ] W₂` of a complex Hilbert complex:
closed densely defined `ℂ`-linear operators with `d₁ ∘ d₀ = 0`. -/
structure ComplexHilbertComplexAt (W₀ W₁ W₂ : Type*)
    [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂] [CompleteSpace W₂] where
  /-- Incoming differential `d₀ : W₀ →ₗ.[ℂ] W₁`. -/
  d₀ : W₀ →ₗ.[ℂ] W₁
  /-- Outgoing differential `d₁ : W₁ →ₗ.[ℂ] W₂`. -/
  d₁ : W₁ →ₗ.[ℂ] W₂
  /-- `d₀` is densely defined. -/
  d₀_dense : Dense (d₀.domain : Set W₀)
  /-- `d₀` is closed. -/
  d₀_closed : d₀.IsClosed
  /-- `d₁` is densely defined. -/
  d₁_dense : Dense (d₁.domain : Set W₁)
  /-- `d₁` is closed. -/
  d₁_closed : d₁.IsClosed
  /-- Complex property: `range d₀ ⊆ dom d₁` and `d₁ ∘ d₀ = 0`. -/
  comp_zero : ∀ x : d₀.domain, ∃ hx : d₀ x ∈ d₁.domain, d₁ ⟨d₀ x, hx⟩ = 0

namespace ComplexHilbertComplexAt

variable {W₀ W₁ W₂ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] [CompleteSpace W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [CompleteSpace W₁]
variable [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂] [CompleteSpace W₂]
variable (C : ComplexHilbertComplexAt W₀ W₁ W₂)

/-- Kernel of an unbounded `ℂ`-linear operator as a `ℂ`-submodule. -/
def kerSubC {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →ₗ.[ℂ] F) : Submodule ℂ E :=
  (LinearMap.ker T.toFun).map T.domain.subtype

/-- Range of an unbounded `ℂ`-linear operator as a `ℂ`-submodule. -/
def rangeSubC {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →ₗ.[ℂ] F) : Submodule ℂ F :=
  LinearMap.range T.toFun

theorem mem_kerSubC_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : E →ₗ.[ℂ] F} {x : E} :
    x ∈ kerSubC T ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = 0 := by
  simp [kerSubC]

theorem mem_rangeSubC_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : E →ₗ.[ℂ] F} {y : F} :
    y ∈ rangeSubC T ↔ ∃ x : T.domain, T x = y := by
  simp [rangeSubC]

/-- Kernel of `d₁` as a `ℂ`-submodule of `W₁`. -/
def ker₁ : Submodule ℂ W₁ := kerSubC C.d₁

/-- Range of `d₀` as a `ℂ`-submodule of `W₁`. -/
def im₀ : Submodule ℂ W₁ := rangeSubC C.d₀

/-- Kernel of `d₀†` as a `ℂ`-submodule of `W₁`. -/
def ker₀Star : Submodule ℂ W₁ := kerSubC C.d₀†

/-- Range of `d₁†` as a `ℂ`-submodule of `W₁`. -/
def im₁Star : Submodule ℂ W₁ := rangeSubC C.d₁†

/-- Harmonic subspace `ker d₁ ⊓ ker d₀†` as a `ℂ`-submodule of `W₁`. -/
def harmonic : Submodule ℂ W₁ := C.ker₁ ⊓ C.ker₀Star

/-- Complex cohomology `ker d₁ / im d₀`. -/
abbrev Cohomology : Type _ :=
  C.ker₁ ⧸ C.im₀.comap C.ker₁.subtype

/-- Underlying real Hilbert complex segment on `RealView`. -/
def toRealView : HilbertComplexAt (RealView W₀) (RealView W₁) (RealView W₂) where
  d₀ := RealView.toRealOp C.d₀
  d₁ := RealView.toRealOp C.d₁
  d₀_dense := RealView.toRealOp_dense C.d₀_dense
  d₀_closed := RealView.toRealOp_isClosed C.d₀_closed
  d₁_dense := RealView.toRealOp_dense C.d₁_dense
  d₁_closed := RealView.toRealOp_isClosed C.d₁_closed
  comp_zero x := by
    obtain ⟨hx, hz⟩ := C.comp_zero ⟨x.1.val, x.2⟩
    exact ⟨hx, RealView.ext hz⟩

theorem toRealView_im₀_eq : C.toRealView.im₀ = RealView.mapSubmodule C.im₀ := by
  ext y
  change y ∈ rangeSub (RealView.toRealOp C.d₀) ↔ y.val ∈ rangeSubC C.d₀
  rw [mem_rangeSub_iff, mem_rangeSubC_iff]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨⟨x.1.val, x.2⟩, congrArg RealView.val hx⟩
  · rintro ⟨x, hx⟩; exact ⟨⟨⟨x.1⟩, x.2⟩, RealView.ext hx⟩

theorem toRealView_ker₁_eq : C.toRealView.ker₁ = RealView.mapSubmodule C.ker₁ := by
  ext x
  simp only [HilbertComplexAt.ker₁, mem_kerSub_iff, RealView.mapSubmodule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, ker₁, mem_kerSubC_iff]
  constructor
  · rintro ⟨hx, hz⟩; exact ⟨hx, congrArg RealView.val hz⟩
  · rintro ⟨hx, hz⟩; exact ⟨hx, RealView.ext hz⟩

theorem toRealView_ker₀Star_eq : C.toRealView.ker₀Star = RealView.mapSubmodule C.ker₀Star := by
  ext x
  simp only [HilbertComplexAt.ker₀Star, mem_kerSub_iff, RealView.mapSubmodule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, ker₀Star, mem_kerSubC_iff]
  have hadj : (C.toRealView.d₀)† = RealView.toRealOp (C.d₀†) :=
    RealView.toRealOp_adjoint_eq C.d₀_dense
  rw [hadj]
  constructor
  · rintro ⟨hx, hz⟩; exact ⟨hx, congrArg RealView.val hz⟩
  · rintro ⟨hx, hz⟩; exact ⟨hx, RealView.ext hz⟩

theorem toRealView_im₁Star_eq : C.toRealView.im₁Star = RealView.mapSubmodule C.im₁Star := by
  ext y
  have hadj : (C.toRealView.d₁)† = RealView.toRealOp (C.d₁†) :=
    RealView.toRealOp_adjoint_eq C.d₁_dense
  change y ∈ rangeSub (C.toRealView.d₁)† ↔ y.val ∈ rangeSubC C.d₁†
  rw [hadj, mem_rangeSub_iff, mem_rangeSubC_iff]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨⟨x.1.val, x.2⟩, congrArg RealView.val hx⟩
  · rintro ⟨x, hx⟩; exact ⟨⟨⟨x.1⟩, x.2⟩, RealView.ext hx⟩

theorem toRealView_harmonic_eq : C.toRealView.harmonic = RealView.mapSubmodule C.harmonic := by
  ext x
  change x ∈ C.toRealView.ker₁ ∧ x ∈ C.toRealView.ker₀Star ↔ x.val ∈ C.ker₁ ∧ x.val ∈ C.ker₀Star
  rw [C.toRealView_ker₁_eq, C.toRealView_ker₀Star_eq]
  rfl

/-- Complex dual graph domain `dom(d₁) ⊓ dom(d₀†)`. -/
structure DomBoth where
  /-- Underlying vector in `W₁`. -/
  val : W₁
  /-- Membership in `dom(d₁)`. -/
  mem₁ : val ∈ C.d₁.domain
  /-- Membership in `dom(d₀†)`. -/
  mem₀Star : val ∈ C.d₀†.domain

namespace DomBoth

variable {C}

@[ext] theorem ext {u v : C.DomBoth} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

/-- Image under `d₁`. -/
def d₁App (u : C.DomBoth) : W₂ := C.d₁ ⟨u.val, u.mem₁⟩

/-- Image under `d₀†`. -/
def d₀StarApp (u : C.DomBoth) : W₀ := C.d₀† ⟨u.val, u.mem₀Star⟩

instance instAddCommGroup : AddCommGroup C.DomBoth where
  zero := ⟨0, C.d₁.domain.zero_mem, C.d₀†.domain.zero_mem⟩
  add u v := ⟨u.val + v.val, C.d₁.domain.add_mem u.mem₁ v.mem₁,
    C.d₀†.domain.add_mem u.mem₀Star v.mem₀Star⟩
  neg u := ⟨-u.val, C.d₁.domain.neg_mem u.mem₁, C.d₀†.domain.neg_mem u.mem₀Star⟩
  sub u v := ⟨u.val - v.val, C.d₁.domain.sub_mem u.mem₁ v.mem₁,
    C.d₀†.domain.sub_mem u.mem₀Star v.mem₀Star⟩
  nsmul k u := ⟨k • u.val, AddSubgroup.nsmul_mem C.d₁.domain.toAddSubgroup u.mem₁ k,
    AddSubgroup.nsmul_mem C.d₀†.domain.toAddSubgroup u.mem₀Star k⟩
  zsmul k u := ⟨k • u.val, AddSubgroup.zsmul_mem C.d₁.domain.toAddSubgroup u.mem₁ k,
    AddSubgroup.zsmul_mem C.d₀†.domain.toAddSubgroup u.mem₀Star k⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' k a := by ext; exact SubNegMonoid.zsmul_succ' k a.val
  zsmul_neg' k a := by ext; exact SubNegMonoid.zsmul_neg' k a.val

instance instModuleComplex : Module ℂ C.DomBoth where
  smul z u := ⟨z • u.val, C.d₁.domain.smul_mem z u.mem₁, C.d₀†.domain.smul_mem z u.mem₀Star⟩
  one_smul _ := by ext; exact one_smul _ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul _ _

/-- Embedding of `C.DomBoth` into `WithLp 2 (WithLp 2 (W₁ × W₂) × W₀)`. -/
def toTripleL2 (u : C.DomBoth) : WithLp 2 (WithLp 2 (W₁ × W₂) × W₀) :=
  WithLp.toLp 2 (WithLp.toLp 2 (u.val, u.d₁App), u.d₀StarApp)

/-- Linear map version of `toTripleL2`. -/
def toTripleL2LM (C : ComplexHilbertComplexAt W₀ W₁ W₂) :
    C.DomBoth →ₗ[ℂ] WithLp 2 (WithLp 2 (W₁ × W₂) × W₀) where
  toFun := toTripleL2
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_)) ?_
    · exact C.d₁.toFun.map_add ⟨u.val, u.mem₁⟩ ⟨v.val, v.mem₁⟩
    · exact C.d₀†.toFun.map_add ⟨u.val, u.mem₀Star⟩ ⟨v.val, v.mem₀Star⟩
  map_smul' z u := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_)) ?_
    · exact C.d₁.toFun.map_smul z ⟨u.val, u.mem₁⟩
    · exact C.d₀†.toFun.map_smul z ⟨u.val, u.mem₀Star⟩

theorem toTripleL2LM_injective (C : ComplexHilbertComplexAt W₀ W₁ W₂) :
    Function.Injective (toTripleL2LM C) := fun u v h => by
  ext
  exact congrArg (fun p : WithLp 2 (WithLp 2 (W₁ × W₂) × W₀) => p.ofLp.1.ofLp.1) h

instance instNormedAddCommGroup : NormedAddCommGroup C.DomBoth :=
  NormedAddCommGroup.induced C.DomBoth (WithLp 2 (WithLp 2 (W₁ × W₂) × W₀))
    (toTripleL2LM C) (toTripleL2LM_injective C)

instance instNormedSpaceComplex : NormedSpace ℂ C.DomBoth where
  norm_smul_le z u := by
    change ‖toTripleL2LM C (z • u)‖ ≤ ‖z‖ * ‖toTripleL2LM C u‖
    rw [map_smul, norm_smul]

theorem norm_sq_def (u : C.DomBoth) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.d₁App‖ ^ 2 + ‖u.d₀StarApp‖ ^ 2 := by
  change ‖WithLp.toLp 2 (WithLp.toLp 2 (u.val, u.d₁App), u.d₀StarApp)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem norm_val_le (u : C.DomBoth) : ‖u.val‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_def u, sq_nonneg ‖u.d₁App‖, sq_nonneg ‖u.d₀StarApp‖,
    norm_nonneg u.val, norm_nonneg u]

/-- Continuous `ℂ`-linear inclusion `C.DomBoth →L[ℂ] W₁`. -/
def incl (C : ComplexHilbertComplexAt W₀ W₁ W₂) : C.DomBoth →L[ℂ] W₁ :=
  LinearMap.mkContinuous
    { toFun := val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_val_le u)

@[simp] theorem incl_apply (u : C.DomBoth) : incl C u = u.val := rfl

end DomBoth

/-- Apply equality `(RealView.toRealOp T)† = RealView.toRealOp T†` at a vector. -/
private theorem toRealOp_adjoint_apply_val
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {T : E →ₗ.[ℂ] F} (hT : Dense (T.domain : Set E))
    {y : F} (hy : y ∈ T†.domain)
    (hy' : (⟨y⟩ : RealView F) ∈ (RealView.toRealOp T)†.domain) :
    ((RealView.toRealOp T)† ⟨⟨y⟩, hy'⟩).val = T† ⟨y, hy⟩ := by
  have hadj : (RealView.toRealOp T)† = RealView.toRealOp (T†) := RealView.toRealOp_adjoint_eq hT
  have heq : (RealView.toRealOp T)† ⟨⟨y⟩, hy'⟩ = RealView.toRealOp (T†) ⟨⟨y⟩, hy⟩ :=
    (le_of_eq hadj).2 (x := ⟨⟨y⟩, hy'⟩) (y := ⟨⟨y⟩, hy⟩) rfl
  exact congrArg RealView.val heq

/-- **Closed-range Hodge theorem for complex Hilbert complexes** (delegating to Part 0). -/
theorem thm_complex_closed_range_hodge
    (h0_closed : IsClosed (C.im₀ : Set W₁))
    (h1_closed : IsClosed (rangeSubC C.d₁ : Set W₂)) :
    IsClosed (C.im₁Star : Set W₁) ∧
    IsClosed (rangeSubC C.d₀† : Set W₀) ∧
    (∀ u : W₁, ∃! t : C.harmonic × C.im₀ × C.im₁Star,
      ⟪t.1.1, t.2.1.1⟫_ℂ = 0 ∧ ⟪t.1.1, t.2.2.1⟫_ℂ = 0 ∧ ⟪t.2.1.1, t.2.2.1⟫_ℂ = 0 ∧
      u = t.1.1 + t.2.1.1 + t.2.2.1 ∧
      ‖u‖ ^ 2 = ‖t.1.1‖ ^ 2 + ‖t.2.1.1‖ ^ 2 + ‖t.2.2.1‖ ^ 2) ∧
    Nonempty (C.Cohomology ≃ₗ[ℂ] C.harmonic) ∧
    (∀ (h : C.harmonic) (b : C.im₀), ‖h.1‖ ≤ ‖h.1 + b.1‖ ∧ (‖h.1‖ = ‖h.1 + b.1‖ ↔ b.1 = 0)) ∧
    (∃ cP : ℝ, 0 < cP ∧ ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖)) := by
  have hr0 : IsClosed (C.toRealView.im₀ : Set (RealView W₁)) := by
    rw [C.toRealView_im₀_eq, RealView.isClosed_mapSubmodule_iff]
    exact h0_closed
  have hr1 : IsClosed (rangeSub C.toRealView.d₁ : Set (RealView W₂)) := by
    have heq : (rangeSub C.toRealView.d₁ : Set (RealView W₂)) =
        (RealView.toValIsometryEquiv W₂) ⁻¹' (rangeSubC C.d₁ : Set W₂) := by
      ext y
      change y ∈ rangeSub (RealView.toRealOp C.d₁) ↔ y.val ∈ rangeSubC C.d₁
      rw [mem_rangeSub_iff, mem_rangeSubC_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨⟨x.1.val, x.2⟩, congrArg RealView.val hx⟩,
        fun ⟨x, hx⟩ => ⟨⟨⟨x.1⟩, x.2⟩, RealView.ext hx⟩⟩
    rw [heq]
    exact h1_closed.preimage (RealView.toValIsometryEquiv W₂).continuous
  obtain ⟨h1s_r, h0s_r, hdec_r, _, hmin_r, ⟨cP, hcP, hPF_r⟩⟩ :=
    C.toRealView.thm_closed_range_hodge hr0 hr1
  have h1s_closed : IsClosed (C.im₁Star : Set W₁) := by
    rwa [C.toRealView_im₁Star_eq, RealView.isClosed_mapSubmodule_iff] at h1s_r
  have h0s_closed : IsClosed (rangeSubC C.d₀† : Set W₀) := by
    have hadj : (C.toRealView.d₀)† = RealView.toRealOp (C.d₀†) :=
      RealView.toRealOp_adjoint_eq C.d₀_dense
    have heq : (rangeSub (C.toRealView.d₀)† : Set (RealView W₀)) =
        (RealView.toValIsometryEquiv W₀) ⁻¹' (rangeSubC C.d₀† : Set W₀) := by
      rw [hadj]; ext y
      change y ∈ rangeSub (RealView.toRealOp C.d₀†) ↔ y.val ∈ rangeSubC C.d₀†
      rw [mem_rangeSub_iff, mem_rangeSubC_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨⟨x.1.val, x.2⟩, congrArg RealView.val hx⟩,
        fun ⟨x, hx⟩ => ⟨⟨⟨x.1⟩, x.2⟩, RealView.ext hx⟩⟩
    rw [heq] at h0s_r
    exact (RealView.toValIsometryEquiv W₀).toHomeomorph.isClosed_preimage.mp h0s_r
  have hdec_c : ∀ u : W₁, ∃! t : C.harmonic × C.im₀ × C.im₁Star,
      ⟪t.1.1, t.2.1.1⟫_ℂ = 0 ∧ ⟪t.1.1, t.2.2.1⟫_ℂ = 0 ∧ ⟪t.2.1.1, t.2.2.1⟫_ℂ = 0 ∧
      u = t.1.1 + t.2.1.1 + t.2.2.1 ∧
      ‖u‖ ^ 2 = ‖t.1.1‖ ^ 2 + ‖t.2.1.1‖ ^ 2 + ‖t.2.2.1‖ ^ 2 := fun u => by
    obtain ⟨⟨hr, ar, br⟩, ⟨hhr, har, hbr, hha, hhb, hab, hsum, hnorm⟩, huniq⟩ := hdec_r ⟨u⟩
    have hh : hr.val ∈ C.harmonic := by rwa [C.toRealView_harmonic_eq] at hhr
    have ha : ar.val ∈ C.im₀ := by rwa [C.toRealView_im₀_eq] at har
    have hb : br.val ∈ C.im₁Star := by rwa [C.toRealView_im₁Star_eq] at hbr
    have hha_c : ⟪hr.val, ar.val⟫_ℂ = 0 := by
      refine RealView.inner_eq_zero_of_real_inner_eq_zero C.im₀ ?_ ar.val ha
      intro s hs
      have hmem : (⟨s⟩ : RealView W₁) ∈ C.toRealView.im₀ := by rwa [C.toRealView_im₀_eq]
      have horth := C.toRealView.harmonic_eq_orthogonal ▸ hhr
      exact (real_inner_comm _ _).trans (horth ⟨s⟩ (Submodule.mem_sup_left hmem))
    have hhb_c : ⟪hr.val, br.val⟫_ℂ = 0 := by
      refine RealView.inner_eq_zero_of_real_inner_eq_zero C.im₁Star ?_ br.val hb
      intro s hs
      have hmem : (⟨s⟩ : RealView W₁) ∈ C.toRealView.im₁Star := by rwa [C.toRealView_im₁Star_eq]
      have horth := C.toRealView.harmonic_eq_orthogonal ▸ hhr
      exact (real_inner_comm _ _).trans (horth ⟨s⟩ (Submodule.mem_sup_right hmem))
    have hab_c : ⟪ar.val, br.val⟫_ℂ = 0 := by
      refine RealView.inner_eq_zero_of_real_inner_eq_zero C.im₁Star ?_ br.val hb
      intro s hs
      have hmem : (⟨s⟩ : RealView W₁) ∈ C.toRealView.im₁Star := by rwa [C.toRealView_im₁Star_eq]
      exact C.toRealView.im₀_orthogonal_im₁Star ar har ⟨s⟩ hmem
    refine ⟨(⟨hr.val, hh⟩, ⟨ar.val, ha⟩, ⟨br.val, hb⟩),
      ⟨hha_c, hhb_c, hab_c, congrArg RealView.val hsum, hnorm⟩, ?_⟩
    rintro ⟨⟨h', hh'⟩, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ ⟨hha', hhb', hab', hsum', hnorm'⟩
    have hh'r : (⟨h'⟩ : RealView W₁) ∈ C.toRealView.harmonic := by rwa [C.toRealView_harmonic_eq]
    have ha'r : (⟨a'⟩ : RealView W₁) ∈ C.toRealView.im₀ := by rwa [C.toRealView_im₀_eq]
    have hb'r : (⟨b'⟩ : RealView W₁) ∈ C.toRealView.im₁Star := by rwa [C.toRealView_im₁Star_eq]
    have heq := huniq (⟨h'⟩, ⟨a'⟩, ⟨b'⟩)
      ⟨hh'r, ha'r, hb'r, congrArg Complex.re hha', congrArg Complex.re hhb',
        congrArg Complex.re hab', RealView.ext hsum', hnorm'⟩
    have heq1 : h' = hr.val := congrArg (fun p => p.1.val) heq
    have heq2 : a' = ar.val := congrArg (fun p => p.2.1.val) heq
    have heq3 : b' = br.val := congrArg (fun p => p.2.2.val) heq
    subst heq1 heq2 heq3; rfl
  let φ : C.harmonic →ₗ[ℂ] C.Cohomology :=
    { toFun := fun h => Submodule.Quotient.mk ⟨h.1, h.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    change (Submodule.Quotient.mk ⟨h.1, h.2.1⟩ : C.Cohomology) = 0 at hh
    have hmem : h.1 ∈ C.im₀ :=
      (Submodule.Quotient.mk_eq_zero (C.im₀.comap C.ker₁.subtype)).mp hh
    have hhr : (⟨h.1⟩ : RealView W₁) ∈ C.toRealView.harmonic := by
      rw [C.toRealView_harmonic_eq]; exact h.2
    have hbr : (⟨h.1⟩ : RealView W₁) ∈ C.toRealView.im₀ := by
      rw [C.toRealView_im₀_eq]; exact hmem
    have h0 : ⟪(⟨h.1⟩ : RealView W₁), ⟨h.1⟩⟫_ℝ = 0 :=
      (C.toRealView.harmonic_eq_orthogonal ▸ hhr) ⟨h.1⟩ (Submodule.mem_sup_left hbr)
    exact Subtype.ext (congrArg RealView.val (inner_self_eq_zero.mp h0))
  have hφ_surj : Function.Surjective φ := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨⟨h, a, b⟩, ⟨_, _, _, hsum, _⟩, _⟩ := hdec_c x.1
    have hb_ker : (⟨b.1⟩ : RealView W₁) ∈ C.toRealView.ker₁ := by
      rw [C.toRealView_ker₁_eq]
      have hbeq : b.1 = x.1 - h.1 - a.1 := by
        rw [hsum]; abel
      rw [hbeq]
      have ha_ker : a.1 ∈ C.ker₁ := by
        have : (⟨a.1⟩ : RealView W₁) ∈ C.toRealView.im₀ := by rw [C.toRealView_im₀_eq]; exact a.2
        have := C.toRealView.im₀_le_ker₁ this
        rwa [C.toRealView_ker₁_eq] at this
      exact C.ker₁.sub_mem (C.ker₁.sub_mem x.2 h.2.1) ha_ker
    have hb_orth : (⟨b.1⟩ : RealView W₁) ∈ C.toRealView.ker₁ᗮ := by
      have hmem : (⟨b.1⟩ : RealView W₁) ∈ C.toRealView.im₁Star := by
        rw [C.toRealView_im₁Star_eq]; exact b.2
      intro z hz
      have hbr : (⟨b.1⟩ : RealView W₁) ∈ rangeSub (C.toRealView.d₁)† := hmem
      have hzr : z ∈ kerSub C.toRealView.d₁ := hz
      rw [← rangeSub_adjoint_orthogonal_eq_kerSub C.toRealView.d₁_dense C.toRealView.d₁_closed]
        at hzr
      exact (real_inner_comm _ _).trans (hzr ⟨b.1⟩ hbr)
    have hb0 : b.1 = 0 := congrArg RealView.val (inner_self_eq_zero.mp (hb_orth ⟨b.1⟩ hb_ker))
    refine ⟨h, ?_⟩
    change Submodule.Quotient.mk ⟨h.1, h.2.1⟩ = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    have hdiff : h.1 - x.1 = -a.1 := by rw [hsum, hb0]; abel
    change h.1 - x.1 ∈ C.im₀
    rw [hdiff]
    exact C.im₀.neg_mem a.2
  let eC : C.Cohomology ≃ₗ[ℂ] C.harmonic := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
  have hmin_c : ∀ (h : C.harmonic) (b : C.im₀),
      ‖h.1‖ ≤ ‖h.1 + b.1‖ ∧ (‖h.1‖ = ‖h.1 + b.1‖ ↔ b.1 = 0) := fun h b => by
    have hhr : (⟨h.1⟩ : RealView W₁) ∈ C.toRealView.harmonic := by
      rw [C.toRealView_harmonic_eq]; exact h.2
    have hbr : (⟨b.1⟩ : RealView W₁) ∈ C.toRealView.im₀ := by
      rw [C.toRealView_im₀_eq]; exact b.2
    have hker : (⟨h.1 + b.1⟩ : RealView W₁) ∈ C.toRealView.ker₁ :=
      C.toRealView.ker₁.add_mem hhr.1 (C.toRealView.im₀_le_ker₁ hbr)
    have hsub : (⟨h.1 + b.1⟩ : RealView W₁) - ⟨h.1⟩ ∈ C.toRealView.im₀ := by
      have heq : (⟨h.1 + b.1⟩ : RealView W₁) - ⟨h.1⟩ = ⟨b.1⟩ := by ext; simp
      rw [heq]; exact hbr
    have hr := hmin_r ⟨h.1 + b.1⟩ hker ⟨h.1⟩ hhr hsub ⟨b.1⟩ hbr
    exact ⟨hr.1, ⟨fun heq => congrArg RealView.val (hr.2 heq), fun hb0 => by simp [hb0]⟩⟩
  have hPF_c : ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖) := fun u hu => by
    have hadj : (C.toRealView.d₀)† = RealView.toRealOp (C.d₀†) :=
      RealView.toRealOp_adjoint_eq C.d₀_dense
    have hmem0s : (⟨u.val⟩ : RealView W₁) ∈ (C.toRealView.d₀)†.domain := by
      rw [hadj]; exact u.mem₀Star
    have hur : (⟨u.val⟩ : RealView W₁) ∈ C.toRealView.harmonicᗮ := fun h hh => by
      rw [C.toRealView_harmonic_eq] at hh
      exact congrArg Complex.re (hu h.val hh)
    have hres := hPF_r ⟨⟨u.val⟩, u.mem₁, hmem0s⟩ hur
    have hval : (⟨⟨u.val⟩, u.mem₁, hmem0s⟩ : C.toRealView.DomBoth).d₀StarApp.val = u.d₀StarApp :=
      toRealOp_adjoint_apply_val C.d₀_dense u.mem₀Star hmem0s
    change ‖u.val‖ ≤ cP * (‖u.d₁App‖ +
      ‖(⟨⟨u.val⟩, u.mem₁, hmem0s⟩ : C.toRealView.DomBoth).d₀StarApp.val‖) at hres
    rwa [hval] at hres
  exact ⟨h1s_closed, h0s_closed, hdec_c, ⟨eC⟩, hmin_c, ⟨cP, hcP, hPF_c⟩⟩

/-- **Compactness & Fredholm theorem for complex Hilbert complexes** (delegating to Part 0). -/
theorem thm_complex_compactness_fredholm
    (hcomp : IsCompactOperator (DomBoth.incl C)) :
    FiniteDimensional ℂ C.harmonic ∧
    IsClosed (C.im₀ : Set W₁) ∧
    IsClosed (rangeSubC C.d₁ : Set W₂) ∧
    (∃ cP : ℝ, 0 < cP ∧ ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖)) := by
  have hadj : (C.toRealView.d₀)† = RealView.toRealOp (C.d₀†) :=
    RealView.toRealOp_adjoint_eq C.d₀_dense
  have hcomp_r : IsCompactOperator (HilbertComplexAt.DomBoth.incl C.toRealView) := by
    rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact] at hcomp ⊢
    obtain ⟨U, hU, K, hKc, hKsub⟩ := hcomp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε,
      (RealView.toValIsometryEquiv W₁).symm '' K,
      hKc.image (RealView.toValIsometryEquiv W₁).symm.continuous, ?_⟩
    rintro _ ⟨ur, hur, rfl⟩
    have hmem0s : ur.val.val ∈ C.d₀†.domain := by
      have h := ur.mem₀Star; rw [hadj] at h; exact h
    let uc : C.DomBoth := ⟨ur.val.val, ur.mem₁, hmem0s⟩
    have hstar : ur.d₀StarApp.val = uc.d₀StarApp :=
      toRealOp_adjoint_apply_val C.d₀_dense hmem0s ur.mem₀Star
    have hnorm : ‖uc‖ = ‖ur‖ := by
      have hsq : ‖uc‖ ^ 2 = ‖ur‖ ^ 2 := by
        rw [DomBoth.norm_sq_def, HilbertComplexAt.DomBoth.norm_sq_def, ← add_assoc]
        change ‖ur.val.val‖ ^ 2 + ‖C.d₁ ⟨ur.val.val, ur.mem₁⟩‖ ^ 2 + ‖uc.d₀StarApp‖ ^ 2 =
          ‖ur.val.val‖ ^ 2 + ‖C.d₁ ⟨ur.val.val, ur.mem₁⟩‖ ^ 2 + ‖ur.d₀StarApp.val‖ ^ 2
        rw [hstar]
      nlinarith [norm_nonneg uc, norm_nonneg ur]
    have huc_mem : uc ∈ U := hball (by
      rw [Metric.mem_ball, dist_zero_right, hnorm]
      simpa [Metric.mem_ball, dist_zero_right] using hur)
    exact ⟨uc.val, hKsub ⟨uc, huc_mem, rfl⟩, rfl⟩
  obtain ⟨hfin_r, h0_r, h1_r, ⟨cP, hcP, hPF_r⟩, _, _⟩ :=
    C.toRealView.thm_compactness_fredholm_resolvent hcomp_r
  have hfin_c : FiniteDimensional ℂ C.harmonic := by
    let eR : C.toRealView.harmonic ≃ᵢ C.harmonic :=
      { toFun := fun h => ⟨h.1.val,
          (congrArg (h.1 ∈ ·) C.toRealView_harmonic_eq).mp h.2⟩
        invFun := fun h => ⟨⟨h.1⟩,
          (congrArg ((⟨h.1⟩ : RealView W₁) ∈ ·) C.toRealView_harmonic_eq).mpr h.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        isometry_toFun := fun _ _ => rfl }
    have hcomp_ball : IsCompact (Metric.closedBall (0 : C.toRealView.harmonic) 1) :=
      isCompact_closedBall 0 1
    have hcomp_c : IsCompact (Metric.closedBall (0 : C.harmonic) 1) := by
      have heq : Metric.closedBall (0 : C.harmonic) 1 =
          eR '' Metric.closedBall (0 : C.toRealView.harmonic) 1 := by
        ext x; constructor
        · intro hx
          refine ⟨eR.symm x, ?_, eR.apply_symm_apply x⟩
          have hx' : ‖x.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hx'
        · rintro ⟨y, hy, rfl⟩
          have hy' : ‖y.1.val‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hy'
      rw [heq]; exact hcomp_ball.image eR.continuous
    exact FiniteDimensional.of_isCompact_closedBall ℂ zero_lt_one hcomp_c
  have h0_c : IsClosed (C.im₀ : Set W₁) := by
    rwa [C.toRealView_im₀_eq, RealView.isClosed_mapSubmodule_iff] at h0_r
  have h1_c : IsClosed (rangeSubC C.d₁ : Set W₂) := by
    have heq : (rangeSub C.toRealView.d₁ : Set (RealView W₂)) =
        (RealView.toValIsometryEquiv W₂) ⁻¹' (rangeSubC C.d₁ : Set W₂) := by
      ext y
      change y ∈ rangeSub (RealView.toRealOp C.d₁) ↔ y.val ∈ rangeSubC C.d₁
      rw [mem_rangeSub_iff, mem_rangeSubC_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨⟨x.1.val, x.2⟩, congrArg RealView.val hx⟩,
        fun ⟨x, hx⟩ => ⟨⟨⟨x.1⟩, x.2⟩, RealView.ext hx⟩⟩
    rw [heq] at h1_r
    exact (RealView.toValIsometryEquiv W₂).toHomeomorph.isClosed_preimage.mp h1_r
  have hPF_c : ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖) := fun u hu => by
    have hmem0s : (⟨u.val⟩ : RealView W₁) ∈ (C.toRealView.d₀)†.domain := by
      rw [hadj]; exact u.mem₀Star
    have hur : (⟨u.val⟩ : RealView W₁) ∈ C.toRealView.harmonicᗮ := fun h hh => by
      rw [C.toRealView_harmonic_eq] at hh
      exact congrArg Complex.re (hu h.val hh)
    have hres := hPF_r ⟨⟨u.val⟩, u.mem₁, hmem0s⟩ hur
    have hval : (⟨⟨u.val⟩, u.mem₁, hmem0s⟩ : C.toRealView.DomBoth).d₀StarApp.val = u.d₀StarApp :=
      toRealOp_adjoint_apply_val C.d₀_dense u.mem₀Star hmem0s
    change ‖u.val‖ ≤ cP * (‖u.d₁App‖ +
      ‖(⟨⟨u.val⟩, u.mem₁, hmem0s⟩ : C.toRealView.DomBoth).d₀StarApp.val‖) at hres
    rwa [hval] at hres
  exact ⟨hfin_c, h0_c, h1_c, ⟨cP, hcP, hPF_c⟩⟩

end ComplexHilbertComplexAt

end BotgeAnalysis2Lean.Core
