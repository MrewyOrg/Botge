/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3AlcoveFlag
public import BotgeAnalysisLean.SU3WeylBessel
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strict Fréchet Derivative and Decoupled Root-Space Jacobian of `su3ConjChart`

Re-exports `SU3LieCharts` (`su3Lie`, `su3LieEquiv`, `su3LocalChart`, `injOn_su3LocalChart`) and
`SU3AlcoveFlag` (`su3WeylAlcove`, `su3FlagQ`, `su3ConjChart`, `injOn_su3ConjChart`,
`surjOn_su3ConjChart_compact`), and proves:
1. Entrywise strict Fréchet differentiability `HasStrictFDerivAt` for `su3ConjChartMat` on all of
   `ℝ⁸` and for the local-chart pullback `su3LocalChart (su3ConjChart x) ∘ su3ConjChart`.
2. Explicit Maurer–Cartan factorization of the derivative `su3ConjDeriv x : (Fin 8 → ℝ) →L[ℝ]
   (Fin 8 → ℝ)` into `Ad(Q)` × root-space Vandermonde block × flag manifold block.
3. Exact decoupled Jacobian formula
   `|(su3ConjDeriv x).det| = su3FlagWeight x * su3VandermondeSq (x 0) (x 1)`
   and invertibility `su3ConjDerivEquiv` on the open chart domain `su3ChartOpen`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix Topology
open scoped Matrix.Norms.Elementwise

/-! ### Matrix Strict Fréchet Calculus Helpers -/

/-- Continuous real-linear map constructed from a real-linear map `(Fin 8 → ℝ) →ₗ[ℝ] F`. -/
noncomputable def fin8ToCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin 8 → ℝ) →ₗ[ℝ] F) : (Fin 8 → ℝ) →L[ℝ] F :=
  ⟨L, L.continuous_of_finiteDimensional⟩

@[simp] private theorem fin8ToCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin 8 → ℝ) →ₗ[ℝ] F) (v : Fin 8 → ℝ) : fin8ToCLM L v = L v := rfl

/-- Coordinate projection `(Fin 8 → ℝ) →L[ℝ] ℝ` onto index `k`. -/
noncomputable def fin8Proj (k : Fin 8) : (Fin 8 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) k

private noncomputable def matEntryCLM (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℂ :=
  { toLinearMap :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    cont := (continuous_apply j).comp (continuous_apply i) }

@[simp] private theorem matEntryCLM_apply (i j : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    matEntryCLM i j M = M i j := rfl

@[simp] private theorem matEntryCLM_comp_apply (i j : Fin 3)
    (L : (Fin 8 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 8 → ℝ) :
    ((matEntryCLM i j).comp L) v = L v i j := rfl

private theorem hasStrictFDerivAt_mat_iff {F : (Fin 8 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ}
    {L : (Fin 8 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ} {x : Fin 8 → ℝ} :
    HasStrictFDerivAt F L x ↔
      ∀ i j : Fin 3, HasStrictFDerivAt (fun y => F y i j) ((matEntryCLM i j).comp L) x := by
  constructor
  · intro h i j
    exact (matEntryCLM i j).hasStrictFDerivAt.comp x h
  · intro h
    have hpi : HasStrictFDerivAt (fun y : Fin 8 → ℝ => fun i j : Fin 3 => F y i j)
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
          (matEntryCLM i j).comp L) x :=
      hasStrictFDerivAt_pi.mpr fun i => hasStrictFDerivAt_pi.mpr fun j => h i j
    have hL : L = ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        (matEntryCLM i j).comp L := by
      ext v i j; rfl
    rw [hL]
    exact hpi

private theorem hasStrictFDerivAt_congr_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {f' g' : E →L[ℝ] F}
    {x : E} (hf : HasStrictFDerivAt f f' x) (hfg : f = g) (hder : f' = g') :
    HasStrictFDerivAt g g' x :=
  hfg ▸ hder ▸ hf

private theorem hasStrictFDerivAt_congr_deriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F}
    {x : E} (hf : HasStrictFDerivAt f f' x) (h : f' = g') : HasStrictFDerivAt f g' x :=
  h ▸ hf

private theorem hasStrictFDerivAt_mat_entry {F : (Fin 8 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ}
    {L : (Fin 8 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ} {x : Fin 8 → ℝ}
    (h : ∀ i j : Fin 3, ∃ f' : (Fin 8 → ℝ) →L[ℝ] ℂ,
      HasStrictFDerivAt (fun y => F y i j) f' x ∧ ∀ v, f' v = L v i j) :
    HasStrictFDerivAt F (fin8ToCLM L) x := by
  apply hasStrictFDerivAt_mat_iff.mpr
  intro i j
  rcases h i j with ⟨f', hf', heq⟩
  refine hasStrictFDerivAt_congr_deriv hf' ?_
  ext v
  exact heq v

private theorem hasStrictFDerivAt_complex_iff {f : (Fin 8 → ℝ) → ℂ} {L : (Fin 8 → ℝ) →L[ℝ] ℂ}
    {x : Fin 8 → ℝ} :
    HasStrictFDerivAt f L x ↔
      HasStrictFDerivAt (fun y => (f y).re) (Complex.reCLM.comp L) x ∧
      HasStrictFDerivAt (fun y => (f y).im) (Complex.imCLM.comp L) x := by
  constructor
  · intro h
    exact ⟨Complex.reCLM.hasStrictFDerivAt.comp x h, Complex.imCLM.hasStrictFDerivAt.comp x h⟩
  · rintro ⟨hre, him⟩
    have hcomp :=
      Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasStrictFDerivAt.comp x (hre.prodMk him)
    refine hasStrictFDerivAt_congr_eq hcomp ?_ ?_
    · ext y
      change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (f y)) = f y
      exact Complex.equivRealProdCLM.symm_apply_apply (f y)
    · ext v
      change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (L v)) = L v
      exact Complex.equivRealProdCLM.symm_apply_apply (L v)

private theorem hasStrictFDerivAt_complex_mul {f g : (Fin 8 → ℝ) → ℂ}
    {f' g' : (Fin 8 → ℝ) →L[ℝ] ℂ} {x : Fin 8 → ℝ}
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x) :
    HasStrictFDerivAt (fun y => f y * g y)
      (fin8ToCLM
        { toFun := fun v => f' v * g x + f x * g' v
          map_add' := fun u v => by simp only [map_add]; ring
          map_smul' := fun c v => by
            simp only [map_smul, Complex.real_smul, RingHom.id_apply]; ring })
      x := by
  rcases hasStrictFDerivAt_complex_iff.mp hf with ⟨hfre, hfim⟩
  rcases hasStrictFDerivAt_complex_iff.mp hg with ⟨hgre, hgim⟩
  apply hasStrictFDerivAt_complex_iff.mpr
  refine ⟨?_, ?_⟩
  · refine hasStrictFDerivAt_congr_eq ((hfre.mul hgre).sub (hfim.mul hgim)) ?_ ?_
    · ext y; simp [Complex.mul_re]
    · ext v
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, fin8ToCLM_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.mul_re]
      ring
  · refine hasStrictFDerivAt_congr_eq ((hfre.mul hgim).add (hfim.mul hgre)) ?_ ?_
    · ext y; simp [Complex.mul_im]
    · ext v
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, fin8ToCLM_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.add_im, Complex.mul_im]
      ring

private theorem hasStrictFDerivAt_mat_mul {F G : (Fin 8 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ}
    {F' G' : (Fin 8 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ} {x : Fin 8 → ℝ}
    (hF : HasStrictFDerivAt F F' x) (hG : HasStrictFDerivAt G G' x) :
    HasStrictFDerivAt (fun y => F y * G y)
      (fin8ToCLM
        { toFun := fun v => F' v * G x + F x * G' v
          map_add' := fun u v => by
            simp only [map_add, Matrix.add_mul, Matrix.mul_add]; abel
          map_smul' := fun c v => by
            simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_add] })
      x := by
  refine hasStrictFDerivAt_mat_entry fun i j => ?_
  have hsum := HasStrictFDerivAt.fun_sum (u := Finset.univ) fun (k : Fin 3) _ =>
    hasStrictFDerivAt_complex_mul ((matEntryCLM i k).hasStrictFDerivAt.comp x hF)
      ((matEntryCLM k j).hasStrictFDerivAt.comp x hG)
  refine ⟨_, hasStrictFDerivAt_congr_eq hsum (by ext y; simp [Matrix.mul_apply]) rfl, fun v => ?_⟩
  change ∑ k : Fin 3, (F' v i k * G x k j + F x i k * G' v k j) =
    (F' v * G x + F x * G' v) i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private theorem hasStrictFDerivAt_mat_conjTranspose {F : (Fin 8 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ}
    {F' : (Fin 8 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ} {x : Fin 8 → ℝ}
    (hF : HasStrictFDerivAt F F' x) :
    HasStrictFDerivAt (fun y => (F y)ᴴ)
      (fin8ToCLM
        { toFun := fun v => (F' v)ᴴ
          map_add' := fun u v => by rw [map_add, conjTranspose_add]
          map_smul' := fun c v => by
            rw [map_smul]
            ext i j
            simp [conjTranspose_apply, Complex.real_smul, Complex.conj_ofReal] }) x := by
  apply hasStrictFDerivAt_mat_iff.mpr
  intro i j
  have h1 := (matEntryCLM j i).hasStrictFDerivAt.comp x hF
  have h2 := Complex.conjCLE.hasStrictFDerivAt.comp x h1
  refine hasStrictFDerivAt_congr_eq h2 ?_ ?_
  · ext y; rfl
  · ext v; rfl

private theorem hasStrictFDerivAt_coord (k : Fin 8) (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => y k) (fin8Proj k) x :=
  (fin8Proj k).hasStrictFDerivAt

private theorem hasStrictFDerivAt_ofReal_cos_coord (k : Fin 8) (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => (Real.cos (y k) : ℂ))
      ((-(Real.sin (x k) : ℂ)) • (Complex.ofRealCLM.comp (fin8Proj k))) x := by
  have h1 := (Real.hasStrictDerivAt_cos (x k)).comp_hasStrictFDerivAt x
    (hasStrictFDerivAt_coord k x)
  have h2 := Complex.ofRealCLM.hasStrictFDerivAt.comp x h1
  have hder : (-(Real.sin (x k) : ℂ)) • (Complex.ofRealCLM.comp (fin8Proj k)) =
      Complex.ofRealCLM.comp (-Real.sin (x k) • fin8Proj k) := by
    ext v; simp [Complex.real_smul]
  rw [hder]
  exact h2

private theorem hasStrictFDerivAt_ofReal_sin_coord (k : Fin 8) (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => (Real.sin (y k) : ℂ))
      ((Real.cos (x k) : ℂ) • (Complex.ofRealCLM.comp (fin8Proj k))) x := by
  have h1 := (Real.hasStrictDerivAt_sin (x k)).comp_hasStrictFDerivAt x
    (hasStrictFDerivAt_coord k x)
  have h2 := Complex.ofRealCLM.hasStrictFDerivAt.comp x h1
  have hder : (Real.cos (x k) : ℂ) • (Complex.ofRealCLM.comp (fin8Proj k)) =
      Complex.ofRealCLM.comp (Real.cos (x k) • fin8Proj k) := by
    ext v; simp [Complex.real_smul]
  rw [hder]
  exact h2

private theorem hasStrictFDerivAt_cexp_I_lin {L : (Fin 8 → ℝ) →L[ℝ] ℝ} (c : ℂ) (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => Complex.exp (c * (L y : ℂ)))
      ((c * Complex.exp (c * (L x : ℂ))) • (Complex.ofRealCLM.comp L)) x := by
  have hL : HasStrictFDerivAt (fun y : Fin 8 → ℝ => c * (L y : ℂ))
      (c • (Complex.ofRealCLM.comp L)) x := by
    have h0 := (Complex.ofRealCLM.comp L).hasStrictFDerivAt (x := x)
    exact h0.const_mul c
  have hexp : HasStrictFDerivAt Complex.exp
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (c * (L x : ℂ)))) (c * (L x : ℂ)) :=
    (Complex.hasStrictDerivAt_exp (c * (L x : ℂ))).hasStrictFDerivAt
  have hcomp := (hexp.restrictScalars ℝ).comp x hL
  have hder : (c * Complex.exp (c * (L x : ℂ))) • (Complex.ofRealCLM.comp L) =
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (c * (L x : ℂ)))).restrictScalars
        ℝ).comp (c • (Complex.ofRealCLM.comp L)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    change c * Complex.exp (c * ↑(L x)) * ↑(L v) = c * ↑(L v) * Complex.exp (c * ↑(L x))
    ring
  rw [hder]
  exact hcomp

/-! ### Left Maurer–Cartan Derivatives of the Elementary Factors -/

/-- Left Maurer–Cartan form `Λ_{D1}(v) = diag(0, i v₄, i v₅)`. -/
def lamD1 (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![0, Complex.I * (v 4 : ℂ), Complex.I * (v 5 : ℂ)]

/-- Left Maurer–Cartan form `Λ_{S12}(v) = !![0, 0, 0; 0, 0, -v₃; 0, v₃, 0]`. -/
def lamS12 (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 0, 0, -(v 3 : ℂ); 0, (v 3 : ℂ), 0]

/-- Left Maurer–Cartan form `Λ_{S01}(v) = !![0, v₂, 0; -v₂, 0, 0; 0, 0, 0]`. -/
def lamS01 (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (v 2 : ℂ), 0; -(v 2 : ℂ), 0, 0; 0, 0, 0]

/-- Left Maurer–Cartan form `Λ_{T12}(a₃)(v) = T₁₂(a₃, b₃)ᴴ ∂T₁₂(a₃, b₃)(v)`. -/
noncomputable def lamT12 (a₃ : ℝ) (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0;
     0, Complex.I * (Real.sin a₃ ^ 2 : ℝ) * (v 7 : ℂ),
        -(v 6 : ℂ) + Complex.I * (Real.sin a₃ * Real.cos a₃ : ℝ) * (v 7 : ℂ);
     0, (v 6 : ℂ) + Complex.I * (Real.sin a₃ * Real.cos a₃ : ℝ) * (v 7 : ℂ),
        Complex.I * (Real.cos a₃ ^ 2 : ℝ) * (v 7 : ℂ)]

/-- Left Maurer–Cartan form `Λ_{D3}(v) = diag(0, 0, -i(v₄ + v₅ + v₇))`. -/
def lamD3 (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![0, 0, -Complex.I * ((v 4 : ℂ) + (v 5 : ℂ) + (v 7 : ℂ))]

/-- Left Maurer–Cartan form `Λ_D(v) = diag(i v₀, i v₁, -i(v₀ + v₁))` of `su3Diag`. -/
def lamDiag (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.I * (v 0 : ℂ), Complex.I * (v 1 : ℂ),
    -Complex.I * ((v 0 : ℂ) + (v 1 : ℂ))]

/-- Combined left Maurer–Cartan form `Ω_M(x)(v) = M(x)ᴴ ∂M(x)(v)` of `M = D₁ S₁₂ S₀₁`. -/
noncomputable def omegaM (x v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (flagS01 (x 2))ᴴ * (flagS12 (x 3))ᴴ * lamD1 v * flagS12 (x 3) * flagS01 (x 2) +
    (flagS01 (x 2))ᴴ * lamS12 v * flagS01 (x 2) + lamS01 v

/-- Combined left Maurer–Cartan form `Ω_Q(x)(v) = Q(x)ᴴ ∂Q(x)(v)` of `su3FlagQ`. -/
noncomputable def omegaQ (x v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (flagD3 (x 4 + x 5 + x 7))ᴴ *
      ((flagT12 (x 6) (x 7))ᴴ * omegaM x v * flagT12 (x 6) (x 7) + lamT12 (x 6) v) *
      flagD3 (x 4 + x 5 + x 7) +
    lamD3 v

private theorem omegaQ_mem_su3Lie (x v : Fin 8 → ℝ) : omegaQ x v ∈ su3Lie := by
  have hskew_D1 : (lamD1 v)ᴴ = -lamD1 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamD1]
  have hskew_S12 : (lamS12 v)ᴴ = -lamS12 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamS12]
  have hskew_S01 : (lamS01 v)ᴴ = -lamS01 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamS01]
  have hskew_T12 : (lamT12 (x 6) v)ᴴ = -lamT12 (x 6) v := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lamT12, conj_ofReal, conj_cos_ofReal, conj_sin_ofReal] <;> ring
  have hskew_D3 : (lamD3 v)ᴴ = -lamD3 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamD3]
  have hskew_M : (omegaM x v)ᴴ = -omegaM x v := by
    unfold omegaM
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, hskew_D1,
      hskew_S12, hskew_S01, Matrix.mul_neg, Matrix.neg_mul, neg_add, Matrix.mul_assoc]
  have hskew_Q : (omegaQ x v)ᴴ = -omegaQ x v := by
    unfold omegaQ
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, hskew_M,
      hskew_T12, hskew_D3, Matrix.mul_neg, Matrix.neg_mul, neg_add, Matrix.mul_assoc]
    noncomm_ring
  have htr_Q : (omegaQ x v).trace = 0 := by
    have hconj_tr : ∀ (U A : Matrix (Fin 3) (Fin 3) ℂ), U ∈ Matrix.unitaryGroup (Fin 3) ℂ →
        (Uᴴ * A * U).trace = A.trace := fun U A hU => by
      have hUU : U * Uᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    have hM_tr : (omegaM x v).trace = Complex.I * ((v 4 : ℂ) + (v 5 : ℂ)) := by
      unfold omegaM
      rw [Matrix.trace_add, Matrix.trace_add]
      have h1 : ((flagS01 (x 2))ᴴ * (flagS12 (x 3))ᴴ * lamD1 v * flagS12 (x 3) *
          flagS01 (x 2)).trace = (lamD1 v).trace := by
        calc
          ((flagS01 (x 2))ᴴ * (flagS12 (x 3))ᴴ * lamD1 v * flagS12 (x 3) * flagS01 (x 2)).trace
              = ((flagS01 (x 2))ᴴ * ((flagS12 (x 3))ᴴ * lamD1 v * flagS12 (x 3)) *
                  flagS01 (x 2)).trace := by simp only [Matrix.mul_assoc]
          _ = ((flagS12 (x 3))ᴴ * lamD1 v * flagS12 (x 3)).trace :=
                hconj_tr _ _ (flagS01_mem_unitary (x 2))
          _ = (lamD1 v).trace := hconj_tr _ _ (flagS12_mem_unitary (x 3))
      have h2 : ((flagS01 (x 2))ᴴ * lamS12 v * flagS01 (x 2)).trace = (lamS12 v).trace :=
        hconj_tr _ _ (flagS01_mem_unitary (x 2))
      rw [h1, h2]
      simp [lamD1, lamS12, lamS01, Matrix.trace, Fin.sum_univ_three]
      ring
    unfold omegaQ
    rw [Matrix.trace_add, hconj_tr _ _ (flagD3_mem_unitary _), Matrix.trace_add,
      hconj_tr _ _ (flagT12_mem_unitary _ _), hM_tr]
    have hT_tr : (lamT12 (x 6) v).trace = Complex.I * (v 7 : ℂ) := by
      simp only [lamT12, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_add]
      have hsc : ((Real.sin (x 6) ^ 2 : ℝ) : ℂ) + ((Real.cos (x 6) ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_add, Real.sin_sq_add_cos_sq, Complex.ofReal_one]
      linear_combination Complex.I * (v 7 : ℂ) * hsc
    have hD3_tr : (lamD3 v).trace = -Complex.I * ((v 4 : ℂ) + (v 5 : ℂ) + (v 7 : ℂ)) := by
      simp [lamD3, Matrix.trace, Fin.sum_univ_three]
    rw [hT_tr, hD3_tr]
    ring
  exact ⟨hskew_Q, htr_Q⟩

private theorem hasStrictFDerivAt_flagD1 (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => flagD1 (y 4) (y 5))
      (fin8ToCLM
        { toFun := fun v => flagD1 (x 4) (x 5) * lamD1 v
          map_add' := fun u v => by
            rw [← Matrix.mul_add]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;> simp [lamD1] <;> ring
          map_smul' := fun c v => by
            rw [← Matrix.mul_smul]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [lamD1, Complex.real_smul] <;> ring }) x := by
  refine hasStrictFDerivAt_mat_entry fun i j => ?_
  fin_cases i <;> fin_cases j
  all_goals dsimp [flagD1]
  · exact ⟨_, hasStrictFDerivAt_const (1 : ℂ) x, fun v => by simp [lamD1]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD1]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD1]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD1]⟩
  · exact ⟨_, hasStrictFDerivAt_cexp_I_lin (L := fin8Proj 4) Complex.I x, fun v => by
      simp [fin8Proj, lamD1]; ring⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD1]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD1]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD1]⟩
  · exact ⟨_, hasStrictFDerivAt_cexp_I_lin (L := fin8Proj 5) Complex.I x, fun v => by
      simp [fin8Proj, lamD1]; ring⟩

private theorem hasStrictFDerivAt_flagS12 (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => flagS12 (y 3))
      (fin8ToCLM
        { toFun := fun v => flagS12 (x 3) * lamS12 v
          map_add' := fun u v => by
            rw [← Matrix.mul_add]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;> simp [lamS12]; ring
          map_smul' := fun c v => by
            rw [← Matrix.mul_smul]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [lamS12, Complex.real_smul] }) x := by
  refine hasStrictFDerivAt_mat_entry fun i j => ?_
  fin_cases i <;> fin_cases j
  all_goals dsimp [flagS12]
  · exact ⟨_, hasStrictFDerivAt_const (1 : ℂ) x, fun v => by simp [lamS12]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamS12]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamS12]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamS12]⟩
  · exact ⟨_, hasStrictFDerivAt_ofReal_cos_coord 3 x, fun v => by simp [fin8Proj, lamS12]⟩
  · exact ⟨_, (hasStrictFDerivAt_ofReal_sin_coord 3 x).neg, fun v => by simp [fin8Proj, lamS12]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamS12]⟩
  · exact ⟨_, hasStrictFDerivAt_ofReal_sin_coord 3 x, fun v => by simp [fin8Proj, lamS12]⟩
  · exact ⟨_, hasStrictFDerivAt_ofReal_cos_coord 3 x, fun v => by simp [fin8Proj, lamS12]⟩

private theorem hasStrictFDerivAt_flagS01 (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => flagS01 (y 2))
      (fin8ToCLM
        { toFun := fun v => flagS01 (x 2) * lamS01 v
          map_add' := fun u v => by
            rw [← Matrix.mul_add]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;> simp [lamS01]; ring
          map_smul' := fun c v => by
            rw [← Matrix.mul_smul]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [lamS01, Complex.real_smul] }) x := by
  refine hasStrictFDerivAt_mat_entry fun i j => ?_
  fin_cases i <;> fin_cases j
  all_goals dsimp [flagS01]
  · exact ⟨_, hasStrictFDerivAt_ofReal_cos_coord 2 x, fun v => by simp [fin8Proj, lamS01]⟩
  · exact ⟨_, hasStrictFDerivAt_ofReal_sin_coord 2 x, fun v => by simp [fin8Proj, lamS01]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamS01]⟩
  · exact ⟨_, (hasStrictFDerivAt_ofReal_sin_coord 2 x).neg, fun v => by simp [fin8Proj, lamS01]⟩
  · exact ⟨_, hasStrictFDerivAt_ofReal_cos_coord 2 x, fun v => by simp [fin8Proj, lamS01]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamS01]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamS01]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamS01]⟩
  · exact ⟨_, hasStrictFDerivAt_const (1 : ℂ) x, fun v => by simp [lamS01]⟩

private theorem hasStrictFDerivAt_flagT12 (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => flagT12 (y 6) (y 7))
      (fin8ToCLM
        { toFun := fun v => flagT12 (x 6) (x 7) * lamT12 (x 6) v
          map_add' := fun u v => by
            rw [← Matrix.mul_add]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;> simp [lamT12] <;> ring
          map_smul' := fun c v => by
            rw [← Matrix.mul_smul]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [lamT12, Complex.real_smul] <;> ring }) x := by
  have hsc : Complex.sin (x 6 : ℂ) ^ 2 + Complex.cos (x 6 : ℂ) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq (x 6 : ℂ)
  refine hasStrictFDerivAt_mat_entry fun i j => ?_
  fin_cases i <;> fin_cases j
  all_goals dsimp [flagT12]
  · exact ⟨_, hasStrictFDerivAt_const (1 : ℂ) x, fun v => by simp [lamT12]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamT12]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamT12]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamT12]⟩
  · exact ⟨_, hasStrictFDerivAt_ofReal_cos_coord 6 x, fun v => by simp [fin8Proj, lamT12]; ring⟩
  · exact ⟨_, (hasStrictFDerivAt_ofReal_sin_coord 6 x).neg, fun v => by
      simp [fin8Proj, lamT12]; ring⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamT12]⟩
  · have h1 := hasStrictFDerivAt_cexp_I_lin (L := fin8Proj 7) Complex.I x
    have h2 := hasStrictFDerivAt_ofReal_sin_coord 6 x
    refine ⟨_, hasStrictFDerivAt_complex_mul h1 h2, fun v => ?_⟩
    simp [fin8Proj, lamT12]
    linear_combination
      -Complex.exp (Complex.I * (x 7 : ℂ)) * Complex.I * Complex.sin (x 6 : ℂ) * (v 7 : ℂ) * hsc
  · have h1 := hasStrictFDerivAt_cexp_I_lin (L := fin8Proj 7) Complex.I x
    have h2 := hasStrictFDerivAt_ofReal_cos_coord 6 x
    refine ⟨_, hasStrictFDerivAt_complex_mul h1 h2, fun v => ?_⟩
    simp [fin8Proj, lamT12]
    linear_combination
      -Complex.exp (Complex.I * (x 7 : ℂ)) * Complex.I * Complex.cos (x 6 : ℂ) * (v 7 : ℂ) * hsc

private theorem hasStrictFDerivAt_flagD3 (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => flagD3 (y 4 + y 5 + y 7))
      (fin8ToCLM
        { toFun := fun v => flagD3 (x 4 + x 5 + x 7) * lamD3 v
          map_add' := fun u v => by
            rw [← Matrix.mul_add]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;> simp [lamD3]; ring
          map_smul' := fun c v => by
            rw [← Matrix.mul_smul]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [lamD3, Complex.real_smul]; ring }) x := by
  let L : (Fin 8 → ℝ) →L[ℝ] ℝ := (fin8Proj 4 + fin8Proj 5) + fin8Proj 7
  refine hasStrictFDerivAt_mat_entry fun i j => ?_
  fin_cases i <;> fin_cases j
  all_goals dsimp [flagD3]
  · exact ⟨_, hasStrictFDerivAt_const (1 : ℂ) x, fun v => by simp [lamD3]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD3]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD3]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD3]⟩
  · exact ⟨_, hasStrictFDerivAt_const (1 : ℂ) x, fun v => by simp [lamD3]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD3]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD3]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamD3]⟩
  · exact ⟨_, hasStrictFDerivAt_cexp_I_lin (L := L) (-Complex.I) x, fun v => by
      simp [L, fin8Proj, lamD3]; ring⟩

private theorem hasStrictFDerivAt_su3DiagMat (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => (su3Diag (y 0) (y 1)).mat)
      (fin8ToCLM
        { toFun := fun v => (su3Diag (x 0) (x 1)).mat * lamDiag v
          map_add' := fun u v => by
            rw [← Matrix.mul_add]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;> simp [lamDiag] <;> ring
          map_smul' := fun c v => by
            rw [← Matrix.mul_smul]; congr 1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [lamDiag, Complex.real_smul] <;> ring }) x := by
  let L01 : (Fin 8 → ℝ) →L[ℝ] ℝ := fin8Proj 0 + fin8Proj 1
  refine hasStrictFDerivAt_mat_entry fun i j => ?_
  fin_cases i <;> fin_cases j
  all_goals dsimp [su3Diag, SU3.mat]
  · exact ⟨_, hasStrictFDerivAt_cexp_I_lin (L := fin8Proj 0) Complex.I x, fun v => by
      simp [fin8Proj, lamDiag]; ring⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamDiag]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamDiag]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamDiag]⟩
  · exact ⟨_, hasStrictFDerivAt_cexp_I_lin (L := fin8Proj 1) Complex.I x, fun v => by
      simp [fin8Proj, lamDiag]; ring⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamDiag]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamDiag]⟩
  · exact ⟨_, hasStrictFDerivAt_const (0 : ℂ) x, fun v => by simp [lamDiag]⟩
  · refine ⟨_, hasStrictFDerivAt_congr_eq (hasStrictFDerivAt_cexp_I_lin (L := L01) (-Complex.I) x)
      (by ext y; simp [L01, fin8Proj]) rfl, fun v => ?_⟩
    simp [L01, fin8Proj, lamDiag]; ring

private theorem unitary_mul_conj_cancel {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private theorem omegaQ_add (x u v : Fin 8 → ℝ) :
    omegaQ x (u + v) = omegaQ x u + omegaQ x v := by
  have h1 : lamD1 (u + v) = lamD1 u + lamD1 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamD1] <;> ring
  have h2 : lamS12 (u + v) = lamS12 u + lamS12 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamS12]; ring
  have h3 : lamS01 (u + v) = lamS01 u + lamS01 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamS01]; ring
  have h4 : lamT12 (x 6) (u + v) = lamT12 (x 6) u + lamT12 (x 6) v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamT12] <;> ring
  have h5 : lamD3 (u + v) = lamD3 u + lamD3 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamD3]; ring
  have hM : omegaM x (u + v) = omegaM x u + omegaM x v := by
    unfold omegaM; rw [h1, h2, h3]; noncomm_ring
  unfold omegaQ; rw [hM, h4, h5]; noncomm_ring

private theorem omegaQ_smul (x : Fin 8 → ℝ) (c : ℝ) (v : Fin 8 → ℝ) :
    omegaQ x (c • v) = c • omegaQ x v := by
  have h1 : lamD1 (c • v) = c • lamD1 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamD1, Complex.real_smul] <;> ring
  have h2 : lamS12 (c • v) = c • lamS12 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamS12, Complex.real_smul]
  have h3 : lamS01 (c • v) = c • lamS01 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamS01, Complex.real_smul]
  have h4 : lamT12 (x 6) (c • v) = c • lamT12 (x 6) v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamT12, Complex.real_smul] <;> ring
  have h5 : lamD3 (c • v) = c • lamD3 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamD3, Complex.real_smul]; ring
  have hM : omegaM x (c • v) = c • omegaM x v := by
    unfold omegaM
    rw [h1, h2, h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_add]
  unfold omegaQ
  rw [hM, h4, h5, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_add]

/-- Strict Fréchet derivative linear map `v ↦ Q(x) Ω_Q(x)(v)` of `su3FlagQ`. -/
noncomputable def su3FlagMatDeriv (x : Fin 8 → ℝ) :
    (Fin 8 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
  fin8ToCLM
    { toFun := fun v => (su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)).mat * omegaQ x v
      map_add' := fun u v => by rw [omegaQ_add, Matrix.mul_add]
      map_smul' := fun c v => by rw [omegaQ_smul, Matrix.mul_smul]; rfl }

/-- Strict Fréchet derivative of `x ↦ (su3FlagQ x₂..x₇).mat` in Maurer–Cartan form `Q(x) Ω_Q(x)`. -/
theorem hasStrictFDerivAt_su3FlagMat (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => (su3FlagQ (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)).mat)
      (su3FlagMatDeriv x) x := by
  have h12 := hasStrictFDerivAt_mat_mul (hasStrictFDerivAt_flagD1 x) (hasStrictFDerivAt_flagS12 x)
  have h123 := hasStrictFDerivAt_mat_mul h12 (hasStrictFDerivAt_flagS01 x)
  have h1234 := hasStrictFDerivAt_mat_mul h123 (hasStrictFDerivAt_flagT12 x)
  have h12345 := hasStrictFDerivAt_mat_mul h1234 (hasStrictFDerivAt_flagD3 x)
  have hS12 := unitary_mul_conj_cancel (flagS12_mem_unitary (x 3))
  have hS01 := unitary_mul_conj_cancel (flagS01_mem_unitary (x 2))
  have hT12 := unitary_mul_conj_cancel (flagT12_mem_unitary (x 6) (x 7))
  have hD3 := unitary_mul_conj_cancel (flagD3_mem_unitary (x 4 + x 5 + x 7))
  refine hasStrictFDerivAt_congr_deriv h12345 ?_
  ext v i j
  have heq :
      ((((flagD1 (x 4) (x 5) * lamD1 v * flagS12 (x 3) +
            flagD1 (x 4) (x 5) * (flagS12 (x 3) * lamS12 v)) * flagS01 (x 2) +
          flagD1 (x 4) (x 5) * flagS12 (x 3) * (flagS01 (x 2) * lamS01 v)) *
            flagT12 (x 6) (x 7) +
        flagD1 (x 4) (x 5) * flagS12 (x 3) * flagS01 (x 2) *
          (flagT12 (x 6) (x 7) * lamT12 (x 6) v)) * flagD3 (x 4 + x 5 + x 7) +
      flagD1 (x 4) (x 5) * flagS12 (x 3) * flagS01 (x 2) * flagT12 (x 6) (x 7) *
        (flagD3 (x 4 + x 5 + x 7) * lamD3 v)) =
      (su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)).mat * omegaQ x v := by
    symm
    simp only [su3FlagQ, su3FlagMat, SU3.mat, omegaQ, omegaM, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
    have c1 : flagD3 (x 4 + x 5 + x 7) * (flagD3 (x 4 + x 5 + x 7))ᴴ = 1 := hD3
    have c2 : flagT12 (x 6) (x 7) * (flagT12 (x 6) (x 7))ᴴ = 1 := hT12
    have c3 : flagS01 (x 2) * (flagS01 (x 2))ᴴ = 1 := hS01
    have c4 : flagS12 (x 3) * (flagS12 (x 3))ᴴ = 1 := hS12
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (flagD1 (x 4) (x 5) * flagS12 (x 3) * flagS01 (x 2) * flagT12 (x 6) (x 7))
      (flagD3 (x 4 + x 5 + x 7)) (flagD3 (x 4 + x 5 + x 7))ᴴ, c1, Matrix.mul_one]
    rw [Matrix.mul_assoc (flagD1 (x 4) (x 5) * flagS12 (x 3) * flagS01 (x 2))
      (flagT12 (x 6) (x 7)) (flagT12 (x 6) (x 7))ᴴ, c2, Matrix.mul_one]
    rw [Matrix.mul_assoc (flagD1 (x 4) (x 5) * flagS12 (x 3))
      (flagS01 (x 2)) (flagS01 (x 2))ᴴ, c3, Matrix.mul_one]
    rw [Matrix.mul_assoc (flagD1 (x 4) (x 5))
      (flagS12 (x 3)) (flagS12 (x 3))ᴴ, c4, Matrix.mul_one]
  exact congrFun (congrFun heq i) j

/-- Pullback Maurer–Cartan matrix `Φ(x)ᴴ ∂Φ(x)(v) ∈ su(3)`. -/
noncomputable def su3ConjMC (x v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let Q := su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  let D := su3Diag (x 0) (x 1)
  Q.mat * (lamDiag v + D.matᴴ * omegaQ x v * D.mat - omegaQ x v) * Q.matᴴ

theorem su3ConjMC_mem_su3Lie (x v : Fin 8 → ℝ) : su3ConjMC x v ∈ su3Lie := by
  have hQ := omegaQ_mem_su3Lie x v
  have hD_lam : lamDiag v ∈ su3Lie := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [lamDiag]
    · simp [lamDiag, Matrix.trace, Fin.sum_univ_three]; ring
  have hinner : lamDiag v + (su3Diag (x 0) (x 1)).matᴴ * omegaQ x v * (su3Diag (x 0) (x 1)).mat -
      omegaQ x v ∈ su3Lie := by
    have h1 : (su3Diag (x 0) (x 1)).matᴴ * omegaQ x v * (su3Diag (x 0) (x 1)).mat ∈ su3Lie := by
      have h := ad_mem_su3Lie (su3Diag (x 0) (x 1))⁻¹ hQ
      simpa [SU3.mat_inv, conjTranspose_conjTranspose] using h
    exact su3Lie.sub_mem (su3Lie.add_mem hD_lam h1) hQ
  exact ad_mem_su3Lie (su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)) hinner

private theorem su3ConjMC_add (x u v : Fin 8 → ℝ) :
    su3ConjMC x (u + v) = su3ConjMC x u + su3ConjMC x v := by
  have h1 : lamDiag (u + v) = lamDiag u + lamDiag v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamDiag] <;> ring
  unfold su3ConjMC; dsimp only; rw [h1, omegaQ_add]; noncomm_ring

private theorem su3ConjMC_smul (x : Fin 8 → ℝ) (c : ℝ) (v : Fin 8 → ℝ) :
    su3ConjMC x (c • v) = c • su3ConjMC x v := by
  have h1 : lamDiag (c • v) = c • lamDiag v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamDiag, Complex.real_smul] <;> ring
  unfold su3ConjMC; dsimp only
  rw [h1, omegaQ_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_sub,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Explicit real-linear derivative `M(x) : ℝ⁸ →L[ℝ] ℝ⁸` of `su3LocalChart (Φ x) ∘ Φ` at `x`. -/
noncomputable def su3ConjDeriv (x : Fin 8 → ℝ) : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  fin8ToCLM
    { toFun := fun v => su3LieCoord (su3ConjMC x v)
      map_add' := fun u v => by rw [su3ConjMC_add, map_add]
      map_smul' := fun c v => by rw [su3ConjMC_smul, map_smul]; rfl }

/-- Strict Fréchet derivative of `x ↦ (su3ConjChart x).mat` at any `x ∈ ℝ⁸`. -/
noncomputable def su3ConjChartMatDeriv (x : Fin 8 → ℝ) :
    (Fin 8 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
  fin8ToCLM
    { toFun := fun v => (su3ConjChart x).mat * su3ConjMC x v
      map_add' := fun u v => by rw [su3ConjMC_add, Matrix.mul_add]
      map_smul' := fun c v => by rw [su3ConjMC_smul, Matrix.mul_smul]; rfl }

private theorem conj_deriv_algebra (Q D : SU3) (Ω Λ : Matrix (Fin 3) (Fin 3) ℂ) (hskew : Ωᴴ = -Ω) :
    (Q.mat * Ω * D.mat + Q.mat * (D.mat * Λ)) * Q.matᴴ + Q.mat * D.mat * (Q.mat * Ω)ᴴ =
      (Q * D * Q⁻¹).mat * (Q.mat * (Λ + D.matᴴ * Ω * D.mat - Ω) * Q.matᴴ) := by
  symm
  simp only [SU3.mat_mul, SU3.mat_inv, conjTranspose_mul, hskew, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hQ1 : Q.matᴴ * Q.mat = 1 := Q.conjTranspose_mul_self
  have hD1 : D.mat * D.matᴴ = 1 := D.mul_conjTranspose_self
  calc
    Q.mat * (D.mat * (Q.matᴴ * (Q.mat * (Λ * Q.matᴴ)))) +
        Q.mat * (D.mat * (Q.matᴴ * (Q.mat * (D.matᴴ * (Ω * (D.mat * Q.matᴴ)))))) -
      Q.mat * (D.mat * (Q.matᴴ * (Q.mat * (Ω * Q.matᴴ))))
        = Q.mat * (D.mat * (Λ * Q.matᴴ)) +
            Q.mat * ((D.mat * D.matᴴ) * (Ω * (D.mat * Q.matᴴ))) -
          Q.mat * (D.mat * (Ω * Q.matᴴ)) := by
            simp only [← Matrix.mul_assoc Q.matᴴ Q.mat, hQ1, Matrix.one_mul, Matrix.mul_assoc]
    _ = Q.mat * (Ω * (D.mat * Q.matᴴ)) + Q.mat * (D.mat * (Λ * Q.matᴴ)) +
          -(Q.mat * (D.mat * (Ω * Q.matᴴ))) := by
            rw [hD1, Matrix.one_mul]; abel

theorem hasStrictFDerivAt_su3ConjChartMat (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => (su3ConjChart y).mat) (su3ConjChartMatDeriv x) x := by
  have hQ := hasStrictFDerivAt_su3FlagMat x
  have hD := hasStrictFDerivAt_su3DiagMat x
  have hQinv := hasStrictFDerivAt_mat_conjTranspose hQ
  have hQD := hasStrictFDerivAt_mat_mul hQ hD
  have hQDQ := hasStrictFDerivAt_mat_mul hQD hQinv
  have hfn : (fun y : Fin 8 → ℝ => (su3ConjChart y).mat) =
      fun y => (su3FlagQ (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)).mat * (su3Diag (y 0) (y 1)).mat *
        ((su3FlagQ (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)).mat)ᴴ := by
    ext y i j; simp [su3ConjChart, SU3.mat_mul, SU3.mat_inv]
  rw [hfn]
  refine hasStrictFDerivAt_congr_deriv hQDQ ?_
  ext v i j
  have heq := conj_deriv_algebra (su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7))
    (su3Diag (x 0) (x 1)) (omegaQ x v) (lamDiag v) (omegaQ_mem_su3Lie x v).1
  exact congrFun (congrFun heq i) j

/-- Every local-chart pullback `y ↦ su3LocalChart U₀ (su3ConjChart y)` is strictly differentiable
everywhere on `ℝ⁸`. -/
theorem differentiable_su3LocalChart_comp_conj (U₀ : SU3) :
    Differentiable ℝ (fun y : Fin 8 → ℝ => su3LocalChart U₀ (su3ConjChart y)) := fun x =>
  ((su3LocalChartLin U₀).hasStrictFDerivAt.comp x
    (hasStrictFDerivAt_su3ConjChartMat x)).hasFDerivAt.differentiableAt

/-- At `x ∈ ℝ⁸`, the chart pullback `y ↦ su3LocalChart (su3ConjChart x) (su3ConjChart y)` has
strict Fréchet derivative `su3ConjDeriv x`. -/
theorem hasStrictFDerivAt_su3LocalChart_conj (x : Fin 8 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 8 → ℝ => su3LocalChart (su3ConjChart x) (su3ConjChart y))
      (su3ConjDeriv x) x := by
  have hcomp := (su3LocalChartLin (su3ConjChart x)).hasStrictFDerivAt.comp x
    (hasStrictFDerivAt_su3ConjChartMat x)
  refine hasStrictFDerivAt_congr_deriv hcomp ?_
  ext v k
  change su3LocalChartLin (su3ConjChart x) ((su3ConjChart x).mat * su3ConjMC x v) k =
    su3LieCoord (su3ConjMC x v) k
  rw [su3LocalChartLin_self_mul (su3ConjChart x) (su3ConjMC_mem_su3Lie x v)]

/-! ### Decoupled Root-Space Jacobian `|(su3ConjDeriv x).det| = ω_flag(x) · |Δ(x₀, x₁)|²` -/

/-- Positive flag-manifold Jacobian weight
`ω_flag(x) = sin³(a₁) cos(a₁) sin(a₂) cos(a₂) sin(a₃) cos(a₃)`. -/
noncomputable def su3FlagWeight (x : Fin 8 → ℝ) : ℝ :=
  Real.sin (x 2) ^ 3 * Real.cos (x 2) * Real.sin (x 3) * Real.cos (x 3) *
    Real.sin (x 6) * Real.cos (x 6)

/-- Total Jacobian density `J(x) = ω_flag(x) · su3VandermondeSq(x₀, x₁)` on `ℝ⁸`. -/
noncomputable def su3Jacobian (x : Fin 8 → ℝ) : ℝ :=
  su3FlagWeight x * su3VandermondeSq (x 0) (x 1)

theorem continuous_su3FlagWeight : Continuous su3FlagWeight := by
  unfold su3FlagWeight; fun_prop

theorem continuous_su3Jacobian : Continuous su3Jacobian := by
  unfold su3Jacobian su3FlagWeight su3VandermondeSq
  fun_prop

theorem su3FlagWeight_nonneg {x : Fin 8 → ℝ} (hx : x ∈ su3ChartCompact) :
    0 ≤ su3FlagWeight x := by
  rcases hx with ⟨_, h2l, h2r, h3l, h3r, _, _, _, _, h6l, h6r, _, _⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs2 : 0 ≤ Real.sin (x 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h2l (by linarith only [h2r, hpi])
  have hc2 : 0 ≤ Real.cos (x 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [h2l, hpi], h2r⟩
  have hs3 : 0 ≤ Real.sin (x 3) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h3l (by linarith only [h3r, hpi])
  have hc3 : 0 ≤ Real.cos (x 3) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [h3l, hpi], h3r⟩
  have hs6 : 0 ≤ Real.sin (x 6) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h6l (by linarith only [h6r, hpi])
  have hc6 : 0 ≤ Real.cos (x 6) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [h6l, hpi], h6r⟩
  unfold su3FlagWeight
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs2 3) hc2) hs3)
    hc3) hs6) hc6

theorem su3FlagWeight_pos {x : Fin 8 → ℝ} (hx : x ∈ su3ChartOpen) :
    0 < su3FlagWeight x := by
  rcases hx with ⟨_, h2l, h2r, h3l, h3r, _, _, _, _, h6l, h6r, _, _⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs2 : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi h2l (by linarith only [h2r, hpi])
  have hc2 : 0 < Real.cos (x 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith only [h2l, hpi], h2r⟩
  have hs3 : 0 < Real.sin (x 3) := Real.sin_pos_of_pos_of_lt_pi h3l (by linarith only [h3r, hpi])
  have hc3 : 0 < Real.cos (x 3) := Real.cos_pos_of_mem_Ioo ⟨by linarith only [h3l, hpi], h3r⟩
  have hs6 : 0 < Real.sin (x 6) := Real.sin_pos_of_pos_of_lt_pi h6l (by linarith only [h6r, hpi])
  have hc6 : 0 < Real.cos (x 6) := Real.cos_pos_of_mem_Ioo ⟨by linarith only [h6l, hpi], h6r⟩
  unfold su3FlagWeight
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hs2 3) hc2) hs3) hc3) hs6) hc6

theorem su3Jacobian_pos {x : Fin 8 → ℝ} (hx : x ∈ su3ChartOpen) : 0 < su3Jacobian x := by
  unfold su3Jacobian
  have h01 : (x 0, x 1) ∈ su3WeylAlcove := hx.1
  exact mul_pos (su3FlagWeight_pos hx) (su3VandermondeSq_pos_of_mem_alcove (p := (x 0, x 1)) h01)

/-- Real `2 × 2` matrix representing multiplication by `w : ℂ` on `ℂ ≃ ℝ²`. -/
private def cMulMat2 (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w.re, -w.im; w.im, w.re]

private theorem cMulMat2_det (w : ℂ) : (cMulMat2 w).det = Complex.normSq w := by
  rw [Matrix.det_fin_two]
  simp [cMulMat2, Complex.normSq_apply]

/-- Generic `8 × 8` block-diagonal matrix for three complex multipliers `w₁₂, w₁₃, w₂₃`. -/
private def weylRootMatOf (w₁₂ w₁₃ w₂₃ : ℂ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => w₁₂.re
    | 2, 3 => -w₁₂.im
    | 3, 2 => w₁₂.im
    | 3, 3 => w₁₂.re
    | 4, 4 => w₁₃.re
    | 4, 5 => -w₁₃.im
    | 5, 4 => w₁₃.im
    | 5, 5 => w₁₃.re
    | 6, 6 => w₂₃.re
    | 6, 7 => -w₂₃.im
    | 7, 6 => w₂₃.im
    | 7, 7 => w₂₃.re
    | _, _ => 0

/-- Block-diagonal `8 × 8` matrix for the root-space Weyl factor `Λ_D + (Ad(Dᴴ) - I)`. -/
private noncomputable def weylRootMat (θ₁ θ₂ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let z₁ := Complex.exp (Complex.I * θ₁)
  let z₂ := Complex.exp (Complex.I * θ₂)
  let z₃ := Complex.exp (-Complex.I * (θ₁ + θ₂))
  weylRootMatOf (star z₁ * z₂ - 1) (star z₁ * z₃ - 1) (star z₂ * z₃ - 1)

private theorem det_block_diag_2_2_2_2 (B₀ B₁ B₂ B₃ : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.of fun i j : Fin 8 =>
      if h : i.1 / 2 = j.1 / 2 then
        match i.1 / 2 with
        | 0 => B₀ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        | 1 => B₁ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        | 2 => B₂ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        | _ => B₃ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      else 0).det = B₀.det * B₁.det * B₂.det * B₃.det := by
  let e8 : Fin 8 ≃ Fin 4 ⊕ Fin 4 := (finSumFinEquiv (m := 4) (n := 4)).symm
  let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  let M01 : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.fromBlocks B₀ 0 0 B₁).submatrix e4 e4
  let M23 : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.fromBlocks B₂ 0 0 B₃).submatrix e4 e4
  let M : Matrix (Fin 8) (Fin 8) ℝ := (Matrix.fromBlocks M01 0 0 M23).submatrix e8 e8
  have hM : (Matrix.of fun i j : Fin 8 =>
      if h : i.1 / 2 = j.1 / 2 then
        match i.1 / 2 with
        | 0 => B₀ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        | 1 => B₁ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        | 2 => B₂ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        | _ => B₃ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      else 0) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, M01, M23, e8, e4, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks]
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
  ring

private theorem weylRootMatOf_det (w₁₂ w₁₃ w₂₃ : ℂ) :
    (weylRootMatOf w₁₂ w₁₃ w₂₃).det =
      Complex.normSq w₁₂ * Complex.normSq w₁₃ * Complex.normSq w₂₃ := by
  have hEq := det_block_diag_2_2_2_2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (cMulMat2 w₁₂) (cMulMat2 w₁₃) (cMulMat2 w₂₃)
  have hmat : weylRootMatOf w₁₂ w₁₃ w₂₃ =
      Matrix.of fun i j : Fin 8 =>
        if h : i.1 / 2 = j.1 / 2 then
          match i.1 / 2 with
          | 0 => (1 : Matrix (Fin 2) (Fin 2) ℝ)
              ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
          | 1 => cMulMat2 w₁₂
              ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
          | 2 => cMulMat2 w₁₃
              ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
          | _ => cMulMat2 w₂₃
              ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weylRootMatOf, cMulMat2]
  rw [hmat, hEq, Matrix.det_one, one_mul, cMulMat2_det, cMulMat2_det, cMulMat2_det]

private theorem weylRootMat_det (θ₁ θ₂ : ℝ) :
    (weylRootMat θ₁ θ₂).det = su3VandermondeSq θ₁ θ₂ := by
  let z₁ := Complex.exp (Complex.I * θ₁)
  let z₂ := Complex.exp (Complex.I * θ₂)
  let z₃ := Complex.exp (-Complex.I * (θ₁ + θ₂))
  change (weylRootMatOf (star z₁ * z₂ - 1) (star z₁ * z₃ - 1) (star z₂ * z₃ - 1)).det = _
  rw [weylRootMatOf_det, su3VandermondeSq_eq_normSq]
  have hn : ∀ a b : ℂ, Complex.normSq a = 1 →
      Complex.normSq (star a * b - 1) = Complex.normSq (a - b) := fun a b ha => by
    have hmul : a * (star a * b - 1) = b - a := by
      have h1 : a * star a = 1 := by
        rw [Complex.star_def, Complex.mul_conj, ha, Complex.ofReal_one]
      linear_combination b * h1
    have hns := congrArg Complex.normSq hmul
    rw [map_mul, ha, one_mul] at hns
    rw [hns, ← neg_sub, Complex.normSq_neg]
  have hz1 : Complex.normSq z₁ = 1 := by
    dsimp only [z₁]
    rw [Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hz2 : Complex.normSq z₂ = 1 := by
    dsimp only [z₂]
    rw [Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hn z₁ z₂ hz1, hn z₁ z₃ hz1, hn z₂ z₃ hz2, map_mul, map_mul]
  have hsym : Complex.normSq (z₃ - z₁) = Complex.normSq (z₁ - z₃) := by
    rw [← neg_sub, Complex.normSq_neg]
  rw [hsym]; ring

/-- Rotation block `D3ConjMat g` multiplying off-diagonal `(0,2)` and `(1,2)` by `e^{-i g}`. -/
private noncomputable def d3ConjMat (g : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let u := Complex.exp (-Complex.I * (g : ℂ))
  Matrix.of fun i j =>
    if h : i.1 / 2 = j.1 / 2 then
      match i.1 / 2 with
      | 0 => (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      | 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      | 2 => cMulMat2 u
          ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      | _ => cMulMat2 u
          ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
    else 0

private theorem d3ConjMat_det (g : ℝ) : (d3ConjMat g).det = 1 := by
  unfold d3ConjMat
  rw [det_block_diag_2_2_2_2, Matrix.det_one, cMulMat2_det]
  have hu : Complex.normSq (Complex.exp (-Complex.I * (g : ℂ))) = 1 := by
    have harg : -Complex.I * (g : ℂ) = ((-g : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hu]; ring

/-- Orthogonal `4 × 4` real matrix representing right multiplication of `(z₁, z₂) ∈ ℂ²` by the
unitary `2 × 2` block `W₃` of `flagT12 a₃ b₃`. -/
private noncomputable def w3RealMat4 (a₃ b₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := Real.cos a₃
  let s := Real.sin a₃
  let cb := Real.cos b₃
  let sb := Real.sin b₃
  !![c, 0, s * cb, -s * sb;
     0, c, s * sb, s * cb;
     -s, 0, c * cb, -c * sb;
     0, -s, c * sb, c * cb]

private theorem w3RealMat4_abs_det (a₃ b₃ : ℝ) : |(w3RealMat4 a₃ b₃).det| = 1 := by
  set W := w3RealMat4 a₃ b₃
  have horth : Wᵀ * W = 1 := by
    have hsc3 := Real.sin_sq_add_cos_sq a₃
    have hscb := Real.sin_sq_add_cos_sq b₃
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, w3RealMat4, Matrix.mul_apply, Fin.sum_univ_four] <;>
      nlinarith only [hsc3, hscb]
  have hsq : W.det ^ 2 = 1 := by
    have h := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq W.det]
  nlinarith only [hsq, sq_abs W.det, abs_nonneg W.det]

/-- `8 × 8` block-diagonal embedding `diag(I₂, w3RealMat4 a₃ b₃, I₂)`. -/
private noncomputable def w3BlockMat8 (a₃ b₃ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let e8 : Fin 8 ≃ Fin 2 ⊕ Fin 6 := (finSumFinEquiv (m := 2) (n := 6)).symm
  let e6 : Fin 6 ≃ Fin 4 ⊕ Fin 2 := (finSumFinEquiv (m := 4) (n := 2)).symm
  let B6 : Matrix (Fin 6) (Fin 6) ℝ :=
    (Matrix.fromBlocks (w3RealMat4 a₃ b₃) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).submatrix e6 e6
  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 B6).submatrix e8 e8

private theorem w3BlockMat8_abs_det (a₃ b₃ : ℝ) : |(w3BlockMat8 a₃ b₃).det| = 1 := by
  unfold w3BlockMat8
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, mul_one]
  exact w3RealMat4_abs_det a₃ b₃

/-- Explicit `4 × 4` block `A₄(a₁, a₂)` for `(Re(0,1), Im(0,1), Re(0,2), Im(0,2))` of `omegaM`. -/
private noncomputable def flagBlockA4 (a₁ a₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s1 := Real.sin a₁
  let c1 := Real.cos a₁
  let s2 := Real.sin a₂
  let c2 := Real.cos a₂
  !![1, 0, 0, 0;
     0, 0, -s1 * c1 * c2 ^ 2, -s1 * c1 * s2 ^ 2;
     0, s1, 0, 0;
     0, 0, s1 * c2 * s2, -s1 * c2 * s2]

private theorem flagBlockA4_det (a₁ a₂ : ℝ) :
    (flagBlockA4 a₁ a₂).det =
      -(Real.sin a₁ ^ 3 * Real.cos a₁ * Real.sin a₂ * Real.cos a₂) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, flagBlockA4, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Fin.val_zero, pow_zero, one_mul]
  have hsub : ((!![(1 : ℝ), 0, 0, 0;
        0, 0, -Real.sin a₁ * Real.cos a₁ * Real.cos a₂ ^ 2,
          -Real.sin a₁ * Real.cos a₁ * Real.sin a₂ ^ 2;
        0, Real.sin a₁, 0, 0;
        0, 0, Real.sin a₁ * Real.cos a₂ * Real.sin a₂,
          -Real.sin a₁ * Real.cos a₂ * Real.sin a₂]).submatrix Fin.succ (Fin.succAbove 0)).det =
      -(Real.sin a₁ ^ 3 * Real.cos a₁ * Real.sin a₂ * Real.cos a₂) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.succAbove_zero]
    have hsc := Real.sin_sq_add_cos_sq a₂
    have he : ∀ (r c : Fin 4), r = 3 ∨ c = 3 → True := fun _ _ _ => trivial
    change (0 : ℝ) * 0 * (-Real.sin a₁ * Real.cos a₂ * Real.sin a₂) -
        0 * 0 * (Real.sin a₁ * Real.cos a₂ * Real.sin a₂) -
      (-Real.sin a₁ * Real.cos a₁ * Real.cos a₂ ^ 2) * Real.sin a₁ *
        (-Real.sin a₁ * Real.cos a₂ * Real.sin a₂) +
      (-Real.sin a₁ * Real.cos a₁ * Real.cos a₂ ^ 2) * 0 * 0 +
      (-Real.sin a₁ * Real.cos a₁ * Real.sin a₂ ^ 2) * Real.sin a₁ *
        (Real.sin a₁ * Real.cos a₂ * Real.sin a₂) -
      (-Real.sin a₁ * Real.cos a₁ * Real.sin a₂ ^ 2) * 0 * 0 = _
    linear_combination -(Real.sin a₁ ^ 3 * Real.cos a₁ * Real.sin a₂ * Real.cos a₂) * hsc
  rw [hsub]; ring

/-- Explicit `2 × 2` block `A₂(a₃)` for `(Re(1,2), Im(1,2))` of `lamT12`. -/
private noncomputable def flagBlockA2 (a₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 0; 0, Real.sin a₃ * Real.cos a₃]

private theorem flagBlockA2_det (a₃ : ℝ) :
    (flagBlockA2 a₃).det = -(Real.sin a₃ * Real.cos a₃) := by
  rw [Matrix.det_fin_two]; simp [flagBlockA2]

/-- Block lower-triangular `8 × 8` matrix `T_flag(x)` whose bottom-left `2 × 4` block holds the
`(1, 2)` entry of `T₁₂ᴴ Ω_M T₁₂`. -/
private noncomputable def triangFlagMat (x : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let e8 : Fin 8 ≃ Fin 2 ⊕ Fin 6 := (finSumFinEquiv (m := 2) (n := 6)).symm
  let e6 : Fin 6 ≃ Fin 4 ⊕ Fin 2 := (finSumFinEquiv (m := 4) (n := 2)).symm
  let C : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j =>
    let v : Fin 8 → ℝ := Pi.single ⟨j.1 + 2, by omega⟩ 1
    let z : ℂ := ((flagT12 (x 6) (x 7))ᴴ * omegaM x v * flagT12 (x 6) (x 7)) 1 2
    if i.1 = 0 then z.re else z.im
  let B6 : Matrix (Fin 6) (Fin 6) ℝ :=
    (Matrix.fromBlocks (flagBlockA4 (x 2) (x 3)) 0 C (flagBlockA2 (x 6))).submatrix e6 e6
  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 B6).submatrix e8 e8

private theorem triangFlagMat_det (x : Fin 8 → ℝ) :
    (triangFlagMat x).det = su3FlagWeight x := by
  unfold triangFlagMat
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, flagBlockA4_det, flagBlockA2_det]
  unfold su3FlagWeight; ring

private theorem omegaM_offdiag (x v : Fin 8 → ℝ) :
    omegaM x v 0 1 =
      (v 2 : ℂ) + Complex.I *
        ((-(Real.sin (x 2) * Real.cos (x 2) * Real.cos (x 3) ^ 2) * v 4 +
          -(Real.sin (x 2) * Real.cos (x 2) * Real.sin (x 3) ^ 2) * v 5 : ℝ) : ℂ) ∧
    omegaM x v 0 2 =
      ((Real.sin (x 2) * v 3 : ℝ) : ℂ) + Complex.I *
        ((Real.sin (x 2) * Real.cos (x 3) * Real.sin (x 3) * v 4 +
          -(Real.sin (x 2) * Real.cos (x 3) * Real.sin (x 3)) * v 5 : ℝ) : ℂ) := by
  constructor
  · simp [omegaM, flagS01, flagS12, lamD1, lamS12, lamS01, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_three, conj_cos_ofReal, conj_sin_ofReal]
    ring
  · simp [omegaM, flagS01, flagS12, lamD1, lamS12, lamS01, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_three, conj_cos_ofReal, conj_sin_ofReal]
    ring

private theorem su3ConjDeriv_eq_factorization (x v : Fin 8 → ℝ) :
    su3ConjDeriv x v =
      su3AdLin (su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7))
        (weylRootMat (x 0) (x 1) *ᵥ
          (d3ConjMat (x 4 + x 5 + x 7) *ᵥ
            (w3BlockMat8 (x 6) (x 7) *ᵥ (triangFlagMat x *ᵥ v)))) := by
  set Q := su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  set D := su3Diag (x 0) (x 1)
  set B : Matrix (Fin 3) (Fin 3) ℂ := lamDiag v + D.matᴴ * omegaQ x v * D.mat - omegaQ x v
  have hB_mem : B ∈ su3Lie := by
    have hD_lam : lamDiag v ∈ su3Lie := by
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [lamDiag]
      · simp [lamDiag, Matrix.trace, Fin.sum_univ_three]; ring
    have h1 : D.matᴴ * omegaQ x v * D.mat ∈ su3Lie := by
      simpa [SU3.mat_inv, conjTranspose_conjTranspose] using
        ad_mem_su3Lie D⁻¹ (omegaQ_mem_su3Lie x v)
    exact su3Lie.sub_mem (su3Lie.add_mem hD_lam h1) (omegaQ_mem_su3Lie x v)
  have hLHS : su3ConjDeriv x v = su3AdLin Q (su3LieCoord B) := by
    change su3LieCoord (Q.mat * B * Q.matᴴ) =
      su3LieCoord (Q.mat * su3LieMat (su3LieCoord B) * Q.matᴴ)
    rw [su3LieMat_su3LieCoord hB_mem]
  rw [hLHS]
  congr 1
  -- Now prove: su3LieCoord B = weylRootMat *ᵥ (d3ConjMat *ᵥ (w3BlockMat8 *ᵥ (triangFlagMat *ᵥ v)))
  set w0 : Fin 8 → ℝ := triangFlagMat x *ᵥ v
  set w1 : Fin 8 → ℝ := w3BlockMat8 (x 6) (x 7) *ᵥ w0
  set w2 : Fin 8 → ℝ := d3ConjMat (x 4 + x 5 + x 7) *ᵥ w1
  -- Step A: Compute w0 = triangFlagMat x *ᵥ v
  have hM := omegaM_offdiag x v
  have hw0_0 : w0 0 = v 0 := by
    simp [w0, triangFlagMat, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv, Fin.addCases,
      Matrix.fromBlocks]
  have hw0_1 : w0 1 = v 1 := by
    simp [w0, triangFlagMat, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv, Fin.addCases,
      Matrix.fromBlocks]
  have hw0_2 : w0 2 = (omegaM x v 0 1).re := by
    rw [hM.1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    simp [w0, triangFlagMat, flagBlockA4, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
      Fin.addCases, Matrix.fromBlocks]
  have hw0_3 : w0 3 = (omegaM x v 0 1).im := by
    rw [hM.1, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp [w0, triangFlagMat, flagBlockA4, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
      Fin.addCases, Matrix.fromBlocks]
  have hw0_4 : w0 4 = (omegaM x v 0 2).re := by
    rw [hM.2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    simp [w0, triangFlagMat, flagBlockA4, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
      Fin.addCases, Matrix.fromBlocks]
  have hw0_5 : w0 5 = (omegaM x v 0 2).im := by
    rw [hM.2, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp [w0, triangFlagMat, flagBlockA4, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
      Fin.addCases, Matrix.fromBlocks]
  have hT_lin : ∀ a b : Fin 8 → ℝ, omegaM x (a + b) = omegaM x a + omegaM x b := fun a b => by
    have h1 : lamD1 (a + b) = lamD1 a + lamD1 b := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lamD1] <;> ring
    have h2 : lamS12 (a + b) = lamS12 a + lamS12 b := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lamS12]; ring
    have h3 : lamS01 (a + b) = lamS01 a + lamS01 b := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lamS01]; ring
    unfold omegaM; rw [h1, h2, h3]; noncomm_ring
  have hT_smul : ∀ (c : ℝ) (a : Fin 8 → ℝ), omegaM x (c • a) = c • omegaM x a := fun c a => by
    have h1 : lamD1 (c • a) = c • lamD1 a := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lamD1, Complex.real_smul] <;> ring
    have h2 : lamS12 (c • a) = c • lamS12 a := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lamS12, Complex.real_smul]
    have h3 : lamS01 (c • a) = c • lamS01 a := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lamS01, Complex.real_smul]
    unfold omegaM
    rw [h1, h2, h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_add]
  have hM_decomp : omegaM x v =
      v 2 • omegaM x (Pi.single 2 1) + v 3 • omegaM x (Pi.single 3 1) +
        v 4 • omegaM x (Pi.single 4 1) + v 5 • omegaM x (Pi.single 5 1) := by
    have hv_eq : omegaM x v = omegaM x
        (v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 +
          v 4 • Pi.single 4 1 + v 5 • Pi.single 5 1) := by
      have h1 : lamD1 v = lamD1 (v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 +
          v 4 • Pi.single 4 1 + v 5 • Pi.single 5 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [lamD1]
      have h2 : lamS12 v = lamS12 (v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 +
          v 4 • Pi.single 4 1 + v 5 • Pi.single 5 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [lamS12]
      have h3 : lamS01 v = lamS01 (v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 +
          v 4 • Pi.single 4 1 + v 5 • Pi.single 5 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [lamS01]
      unfold omegaM; rw [h1, h2, h3]
    rw [hv_eq, hT_lin, hT_lin, hT_lin, hT_smul, hT_smul, hT_smul, hT_smul]
  set mid : Matrix (Fin 3) (Fin 3) ℂ :=
    (flagT12 (x 6) (x 7))ᴴ * omegaM x v * flagT12 (x 6) (x 7) + lamT12 (x 6) v
  have hw0_67 : w0 6 = (mid 1 2).re ∧ w0 7 = (mid 1 2).im := by
    have hmid12 : mid 1 2 =
        v 2 * ((flagT12 (x 6) (x 7))ᴴ * omegaM x (Pi.single 2 1) * flagT12 (x 6) (x 7)) 1 2 +
        v 3 * ((flagT12 (x 6) (x 7))ᴴ * omegaM x (Pi.single 3 1) * flagT12 (x 6) (x 7)) 1 2 +
        v 4 * ((flagT12 (x 6) (x 7))ᴴ * omegaM x (Pi.single 4 1) * flagT12 (x 6) (x 7)) 1 2 +
        v 5 * ((flagT12 (x 6) (x 7))ᴴ * omegaM x (Pi.single 5 1) * flagT12 (x 6) (x 7)) 1 2 +
        (-(v 6 : ℂ) + Complex.I * (Real.sin (x 6) * Real.cos (x 6) : ℝ) * (v 7 : ℂ)) := by
      dsimp [mid]
      rw [hM_decomp]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul]
      simp [lamT12]
    constructor
    · rw [hmid12]
      simp [w0, triangFlagMat, flagBlockA2, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
        Fin.addCases, Matrix.fromBlocks, Complex.add_re, Complex.mul_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      ring
    · rw [hmid12]
      simp [w0, triangFlagMat, flagBlockA2, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
        Fin.addCases, Matrix.fromBlocks, Complex.add_im, Complex.mul_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      ring
  -- Step B: Compute w1 = w3BlockMat8 *ᵥ w0 = (v₀, v₁, mid 0 1, mid 0 2, mid 1 2)
  have hmid01 : mid 0 1 =
      omegaM x v 0 1 * (Real.cos (x 6) : ℂ) +
        omegaM x v 0 2 * (Complex.exp (Complex.I * (x 7 : ℂ)) * (Real.sin (x 6) : ℂ)) := by
    simp [mid, flagT12, lamT12, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  have hmid02 : mid 0 2 =
      omegaM x v 0 1 * (-(Real.sin (x 6) : ℂ)) +
        omegaM x v 0 2 * (Complex.exp (Complex.I * (x 7 : ℂ)) * (Real.cos (x 6) : ℂ)) := by
    simp [mid, flagT12, lamT12, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  have hexp7 : Complex.exp (Complex.I * (x 7 : ℂ)) =
      (Real.cos (x 7) : ℂ) + (Real.sin (x 7) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  have hw1 : w1 0 = v 0 ∧ w1 1 = v 1 ∧ w1 2 = (mid 0 1).re ∧ w1 3 = (mid 0 1).im ∧
      w1 4 = (mid 0 2).re ∧ w1 5 = (mid 0 2).im ∧ w1 6 = (mid 1 2).re ∧ w1 7 = (mid 1 2).im := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [w1, w3BlockMat8, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv, Fin.addCases,
        Matrix.fromBlocks, hw0_0]
    · simp [w1, w3BlockMat8, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv, Fin.addCases,
        Matrix.fromBlocks, hw0_1]
    · rw [hmid01, hexp7]
      simp [w1, w3BlockMat8, w3RealMat4, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
        Fin.addCases, Matrix.fromBlocks, hw0_2, hw0_3, hw0_4, hw0_5, Complex.add_re, Complex.mul_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      ring
    · rw [hmid01, hexp7]
      simp [w1, w3BlockMat8, w3RealMat4, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
        Fin.addCases, Matrix.fromBlocks, hw0_2, hw0_3, hw0_4, hw0_5, Complex.add_im, Complex.mul_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      ring
    · rw [hmid02, hexp7]
      simp [w1, w3BlockMat8, w3RealMat4, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
        Fin.addCases, Matrix.fromBlocks, hw0_2, hw0_3, hw0_4, hw0_5, Complex.add_re, Complex.mul_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      ring
    · rw [hmid02, hexp7]
      simp [w1, w3BlockMat8, w3RealMat4, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv,
        Fin.addCases, Matrix.fromBlocks, hw0_2, hw0_3, hw0_4, hw0_5, Complex.add_im, Complex.mul_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      ring
    · simp [w1, w3BlockMat8, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv, Fin.addCases,
        Matrix.fromBlocks, hw0_67.1]
    · simp [w1, w3BlockMat8, mulVec, dotProduct, Fin.sum_univ_eight, finSumFinEquiv, Fin.addCases,
        Matrix.fromBlocks, hw0_67.2]
  -- Step C: Compute w2 = d3ConjMat *ᵥ w1 = (v₀, v₁, omegaQ 0 1, omegaQ 0 2, omegaQ 1 2)
  have hQ01 : omegaQ x v 0 1 = mid 0 1 := by
    simp [omegaQ, mid, flagD3, lamD3, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  have hQ02 : omegaQ x v 0 2 =
      Complex.exp (-Complex.I * ((x 4 + x 5 + x 7 : ℝ) : ℂ)) * mid 0 2 := by
    simp [omegaQ, mid, flagD3, lamD3, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
    ring
  have hQ12 : omegaQ x v 1 2 =
      Complex.exp (-Complex.I * ((x 4 + x 5 + x 7 : ℝ) : ℂ)) * mid 1 2 := by
    simp [omegaQ, mid, flagD3, lamD3, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
    ring
  have hw2 : w2 0 = v 0 ∧ w2 1 = v 1 ∧ w2 2 = (omegaQ x v 0 1).re ∧ w2 3 = (omegaQ x v 0 1).im ∧
      w2 4 = (omegaQ x v 0 2).re ∧ w2 5 = (omegaQ x v 0 2).im ∧
      w2 6 = (omegaQ x v 1 2).re ∧ w2 7 = (omegaQ x v 1 2).im := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [w2, d3ConjMat, mulVec, dotProduct, Fin.sum_univ_eight, hw1.1]
    · simp [w2, d3ConjMat, mulVec, dotProduct, Fin.sum_univ_eight, hw1.2.1]
    · rw [hQ01]; simp [w2, d3ConjMat, mulVec, dotProduct, Fin.sum_univ_eight, hw1.2.2.1]
    · rw [hQ01]; simp [w2, d3ConjMat, mulVec, dotProduct, Fin.sum_univ_eight, hw1.2.2.2.1]
    · rw [hQ02]
      simp [w2, d3ConjMat, cMulMat2, mulVec, dotProduct, Fin.sum_univ_eight, hw1.2.2.2.2.1,
        hw1.2.2.2.2.2.1, Complex.mul_re]
      ring
    · rw [hQ02]
      simp [w2, d3ConjMat, cMulMat2, mulVec, dotProduct, Fin.sum_univ_eight, hw1.2.2.2.2.1,
        hw1.2.2.2.2.2.1, Complex.mul_im]
      ring
    · rw [hQ12]
      simp [w2, d3ConjMat, cMulMat2, mulVec, dotProduct, Fin.sum_univ_eight, hw1.2.2.2.2.2.2.1,
        hw1.2.2.2.2.2.2.2, Complex.mul_re]
      ring
    · rw [hQ12]
      simp [w2, d3ConjMat, cMulMat2, mulVec, dotProduct, Fin.sum_univ_eight, hw1.2.2.2.2.2.2.1,
        hw1.2.2.2.2.2.2.2, Complex.mul_im]
      ring
  -- Step D: Compute su3LieCoord B = weylRootMat *ᵥ w2
  have hB00 : (B 0 0).im = v 0 := by
    have h := exp_I_mul_conj_mul (x 0)
    have h0 : (D.matᴴ * omegaQ x v * D.mat) 0 0 = omegaQ x v 0 0 := by
      simp [D, su3Diag, SU3.mat, Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination omegaQ x v 0 0 * h
    simp [B, lamDiag, h0]
  have hB11 : (B 1 1).im = v 1 := by
    have h := exp_I_mul_conj_mul (x 1)
    have h1 : (D.matᴴ * omegaQ x v * D.mat) 1 1 = omegaQ x v 1 1 := by
      simp [D, su3Diag, SU3.mat, Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination omegaQ x v 1 1 * h
    simp [B, lamDiag, h1]
  have hB01 : B 0 1 =
      (star (Complex.exp (Complex.I * (x 0 : ℂ))) * Complex.exp (Complex.I * (x 1 : ℂ)) - 1) *
        omegaQ x v 0 1 := by
    simp [B, D, su3Diag, SU3.mat, lamDiag, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hB02 : B 0 2 =
      (star (Complex.exp (Complex.I * (x 0 : ℂ))) *
          Complex.exp (-Complex.I * ((x 0 : ℂ) + (x 1 : ℂ))) - 1) *
        omegaQ x v 0 2 := by
    simp [B, D, su3Diag, SU3.mat, lamDiag, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hB12 : B 1 2 =
      (star (Complex.exp (Complex.I * (x 1 : ℂ))) *
          Complex.exp (-Complex.I * ((x 0 : ℂ) + (x 1 : ℂ))) - 1) *
        omegaQ x v 1 2 := by
    simp [B, D, su3Diag, SU3.mat, lamDiag, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  ext k
  fin_cases k
  · simp [su3LieCoord, weylRootMat, weylRootMatOf, mulVec, dotProduct, Fin.sum_univ_eight, hB00,
      hw2.1]
  · simp [su3LieCoord, weylRootMat, weylRootMatOf, mulVec, dotProduct, Fin.sum_univ_eight, hB11,
      hw2.2.1]
  · simp [su3LieCoord, weylRootMat, weylRootMatOf, mulVec, dotProduct, Fin.sum_univ_eight, hB01,
      hw2.2.2.1, hw2.2.2.2.1, Complex.mul_re]; ring
  · simp [su3LieCoord, weylRootMat, weylRootMatOf, mulVec, dotProduct, Fin.sum_univ_eight, hB01,
      hw2.2.2.1, hw2.2.2.2.1, Complex.mul_im]; ring
  · simp [su3LieCoord, weylRootMat, weylRootMatOf, mulVec, dotProduct, Fin.sum_univ_eight, hB02,
      hw2.2.2.2.2.1, hw2.2.2.2.2.2.1, Complex.mul_re]; ring
  · simp [su3LieCoord, weylRootMat, weylRootMatOf, mulVec, dotProduct, Fin.sum_univ_eight, hB02,
      hw2.2.2.2.2.1, hw2.2.2.2.2.2.1, Complex.mul_im]; ring
  · simp [su3LieCoord, weylRootMat, weylRootMatOf, mulVec, dotProduct, Fin.sum_univ_eight, hB12,
      hw2.2.2.2.2.2.2.1, hw2.2.2.2.2.2.2.2, Complex.mul_re]; ring
  · simp [su3LieCoord, weylRootMat, weylRootMatOf, mulVec, dotProduct, Fin.sum_univ_eight, hB12,
      hw2.2.2.2.2.2.2.1, hw2.2.2.2.2.2.2.2, Complex.mul_im]; ring

/-- Exact decoupled root-space Jacobian formula:
`|(su3ConjDeriv x).det| = su3FlagWeight x * su3VandermondeSq (x 0) (x 1)` on `su3ChartCompact`. -/
theorem abs_det_su3ConjDeriv {x : Fin 8 → ℝ} (hx : x ∈ su3ChartCompact) :
    |(su3ConjDeriv x).det| = su3Jacobian x := by
  have hcomp : (su3ConjDeriv x).toLinearMap =
      (su3AdLin (su3FlagQ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7))).comp
        ((Matrix.toLin' (weylRootMat (x 0) (x 1))).comp
          ((Matrix.toLin' (d3ConjMat (x 4 + x 5 + x 7))).comp
            ((Matrix.toLin' (w3BlockMat8 (x 6) (x 7))).comp
              (Matrix.toLin' (triangFlagMat x))))) := by
    apply LinearMap.ext
    intro v
    simpa [LinearMap.comp_apply, Matrix.toLin'_apply] using su3ConjDeriv_eq_factorization x v
  change |LinearMap.det (su3ConjDeriv x).toLinearMap| = su3Jacobian x
  rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp,
    LinearMap.det_toLin', LinearMap.det_toLin', LinearMap.det_toLin', LinearMap.det_toLin',
    abs_mul, abs_mul, abs_mul, abs_mul,
    abs_det_su3AdLin, weylRootMat_det, d3ConjMat_det, w3BlockMat8_abs_det, triangFlagMat_det,
    one_mul, abs_one, one_mul, one_mul,
    abs_of_nonneg (su3VandermondeSq_nonneg (x 0) (x 1)),
    abs_of_nonneg (su3FlagWeight_nonneg hx)]
  unfold su3Jacobian; ring

/-- Sign form of the decoupled Jacobian:
`(su3ConjDeriv x).det = su3Jacobian x ∨ (su3ConjDeriv x).det = -su3Jacobian x`. -/
theorem det_su3ConjDeriv_eq_pm {x : Fin 8 → ℝ} (hx : x ∈ su3ChartCompact) :
    (su3ConjDeriv x).det = su3Jacobian x ∨ (su3ConjDeriv x).det = -su3Jacobian x :=
  eq_or_eq_neg_of_abs_eq (abs_det_su3ConjDeriv hx)

theorem det_su3ConjDeriv_ne_zero {x : Fin 8 → ℝ} (hx : x ∈ su3ChartOpen) :
    (su3ConjDeriv x).det ≠ 0 := by
  intro h0
  have habs := abs_det_su3ConjDeriv (su3ChartOpen_subset_compact hx)
  rw [h0, abs_zero] at habs
  exact (su3Jacobian_pos hx).ne' habs.symm

/-- Invertible continuous linear equivalence `su3ConjDerivEquiv x : ℝ⁸ ≃L[ℝ] ℝ⁸` for
`x ∈ su3ChartOpen`. -/
noncomputable def su3ConjDerivEquiv {x : Fin 8 → ℝ} (hx : x ∈ su3ChartOpen) :
    (Fin 8 → ℝ) ≃L[ℝ] (Fin 8 → ℝ) :=
  ((su3ConjDeriv x).toLinearMap.equivOfDetNeZero
    (det_su3ConjDeriv_ne_zero hx)).toContinuousLinearEquiv

@[simp]
theorem coe_su3ConjDerivEquiv {x : Fin 8 → ℝ} (hx : x ∈ su3ChartOpen) :
    (su3ConjDerivEquiv hx : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) = su3ConjDeriv x := by
  ext v k; rfl

end

end BotgeAnalysisLean
