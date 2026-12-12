/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3TensorIrrep
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Schur Irreducibility, Matrix-Entry Orthogonality, and Character Convolution on `SU(3)`

Develops the representation-theoretic core for `SU(3)` lattice gauge theory over the explicit
unitary irreps `irrepSpace p q` / `irrepAction p q` constructed in `SU3TensorIrrep`:

1. Orthonormal basis `irrepONB p q` and unitary matrix realization `su3IrrepMat p q U` with
   `Tr(su3IrrepMat p q U) = su3MatChar p q U`.
2. Haar intertwining projector `intertwineProj` whose trace equals
   `∫ χ_{p₁,q₁} · star χ_{p₂,q₂} dU = δ_{(p₁,q₁),(p₂,q₂)}`, yielding irreducibility
   `su3Irrep_irreducible`, Schur's lemma, and Peter–Weyl matrix-entry orthogonality
   `su3IrrepMat_orthogonality`.
3. Migdal–Makeenko character convolution `su3_char_conv`, `su3_char_conv_inv`,
   `su3_char_conv_mid`, and handle self-gluing `su3_char_self_conv`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### Orthonormal Basis and Unitary Matrix Realization -/

/-- Canonical orthonormal basis of `irrepSpace p q` indexed by `Fin (irrepDim p q)`. -/
noncomputable def irrepONB (p q : ℕ) :
    OrthonormalBasis (Fin (irrepDim p q)) ℂ (irrepSpace p q) :=
  (stdOrthonormalBasis ℂ (irrepSpace p q)).reindex (finCongr (irrepSpace_finrank p q))

/-- Explicit unitary matrix representation `ρ_{p,q}(U)` in `irrepONB p q`. -/
noncomputable def su3IrrepMat (p q : ℕ) (U : SU3) :
    Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ :=
  LinearMap.toMatrix (irrepONB p q).toBasis (irrepONB p q).toBasis
    (irrepAction p q U).toLinearMap

theorem su3IrrepMat_apply (p q : ℕ) (U : SU3) (i j : Fin (irrepDim p q)) :
    su3IrrepMat p q U i j = ⟪irrepONB p q i, irrepAction p q U (irrepONB p q j)⟫_ℂ := by
  rw [su3IrrepMat, LinearMap.toMatrix_apply]
  exact (irrepONB p q).repr_apply_apply _ i

theorem su3IrrepMat_one (p q : ℕ) : su3IrrepMat p q 1 = 1 := by
  rw [su3IrrepMat, irrepAction_one]
  ext i j
  rw [LinearMap.toMatrix_apply]
  change ((irrepONB p q).repr (irrepONB p q j)) i = (1 : Matrix _ _ ℂ) i j
  rw [(irrepONB p q).repr_self]
  simp [Matrix.one_apply]

theorem su3IrrepMat_mul (p q : ℕ) (U V : SU3) :
    su3IrrepMat p q (U * V) = su3IrrepMat p q U * su3IrrepMat p q V := by
  rw [su3IrrepMat, su3IrrepMat, su3IrrepMat, ← LinearMap.toMatrix_comp]
  congr 1
  ext T
  simp [irrepAction_mul]

theorem su3IrrepMat_inv (p q : ℕ) (U : SU3) :
    su3IrrepMat p q U⁻¹ = (su3IrrepMat p q U)ᴴ := by
  ext i j
  rw [su3IrrepMat_apply, Matrix.conjTranspose_apply, su3IrrepMat_apply]
  have hunit := (irrepAction p q U).inner_map_map (irrepONB p q i)
    (irrepAction p q U⁻¹ (irrepONB p q j))
  have hcomp : irrepAction p q U (irrepAction p q U⁻¹ (irrepONB p q j)) = irrepONB p q j := by
    change ((irrepAction p q U⁻¹).trans (irrepAction p q U)) (irrepONB p q j) = _
    rw [← irrepAction_mul, mul_inv_cancel, irrepAction_one]
    rfl
  rw [hcomp] at hunit
  rw [← hunit, ← starRingEnd_apply, inner_conj_symm]

theorem su3IrrepMat_conjTranspose_mul_self (p q : ℕ) (U : SU3) :
    (su3IrrepMat p q U)ᴴ * su3IrrepMat p q U = 1 := by
  rw [← su3IrrepMat_inv, ← su3IrrepMat_mul, inv_mul_cancel, su3IrrepMat_one]

theorem su3IrrepMat_mul_conjTranspose (p q : ℕ) (U : SU3) :
    su3IrrepMat p q U * (su3IrrepMat p q U)ᴴ = 1 := by
  rw [← su3IrrepMat_inv, ← su3IrrepMat_mul, mul_inv_cancel, su3IrrepMat_one]

theorem su3IrrepMat_trace (p q : ℕ) (U : SU3) :
    (su3IrrepMat p q U).trace = su3MatChar p q U := by
  rw [su3IrrepMat, ← LinearMap.trace_eq_matrix_trace ℂ (irrepONB p q).toBasis]
  exact irrepAction_trace p q U

theorem su3MatChar_mul_comm (p q : ℕ) (A B : SU3) :
    su3MatChar p q (A * B) = su3MatChar p q (B * A) := by
  rw [← su3IrrepMat_trace, su3IrrepMat_mul, Matrix.trace_mul_comm, ← su3IrrepMat_mul,
    su3IrrepMat_trace]

private theorem continuous_finset_prod_c {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℂ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x => ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 : (fun x => ∏ b ∈ insert a s, f b x) = fun x => f a x * ∏ b ∈ s, f b x :=
      funext fun x => Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem continuous_finset_sum_c {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℂ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem integrable_su3_continuous (f : SU3 → ℂ) (hf : Continuous f) :
    Integrable f su3Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_finset_sum_c {α : Type*} (s : Finset α) (f : α → SU3 → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    ∫ U : SU3, (∑ a ∈ s, f a U) ∂su3Haar = ∑ a ∈ s, ∫ U : SU3, f a U ∂su3Haar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 : Continuous fun U => ∑ b ∈ s, f b U :=
      continuous_finset_sum_c s f fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [integral_add (integrable_su3_continuous _ (hf a (Finset.mem_insert_self a s)))
      (integrable_su3_continuous _ h1), ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private theorem continuous_tensorActionMat (p q : ℕ) (x y : TensorIdx p q) :
    Continuous fun U : SU3 => tensorActionMat p q U x y := by
  unfold tensorActionMat
  refine Continuous.mul ?_ ?_
  · refine continuous_finset_prod_c _ _ fun a _ => ?_
    exact (continuous_apply (y.1 a)).comp ((continuous_apply (x.1 a)).comp SU3.continuous_mat)
  · refine continuous_finset_prod_c _ _ fun b _ => ?_
    exact continuous_star.comp
      ((continuous_apply (y.2 b)).comp ((continuous_apply (x.2 b)).comp SU3.continuous_mat))

theorem continuous_su3IrrepMat_entry (p q : ℕ) (i j : Fin (irrepDim p q)) :
    Continuous fun U : SU3 => su3IrrepMat p q U i j := by
  have hfn : (fun U : SU3 => su3IrrepMat p q U i j) =
      fun U : SU3 => ∑ x : TensorIdx p q, ∑ y : TensorIdx p q,
        star ((irrepONB p q i).1.ofLp x) * (irrepONB p q j).1.ofLp y *
          tensorActionMat p q U x y := by
    ext U
    rw [su3IrrepMat_apply, Submodule.coe_inner, irrepAction_coe, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, starRingEnd_apply, tensorAction_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hfn]
  refine continuous_finset_sum_c _ _ fun x _ => continuous_finset_sum_c _ _ fun y _ => ?_
  exact continuous_const.mul (continuous_tensorActionMat p q x y)

/-! ### Schur Intertwining Projector, Irreducibility, and Orthogonality -/

/-- Haar-averaged intertwining map on `Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ`. -/
noncomputable def intertwineFun (p₁ q₁ p₂ q₂ : ℕ)
    (A : Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ) :
    Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ :=
  fun i k => ∫ U : SU3, (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) i k ∂su3Haar

private theorem continuous_intertwine_entry (p₁ q₁ p₂ q₂ : ℕ)
    (A : Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ)
    (i : Fin (irrepDim p₁ q₁)) (k : Fin (irrepDim p₂ q₂)) :
    Continuous fun U : SU3 =>
      (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) i k := by
  have hexp : (fun U : SU3 => (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) i k) =
      fun U : SU3 => ∑ a : Fin (irrepDim p₁ q₁), ∑ b : Fin (irrepDim p₂ q₂),
        su3IrrepMat p₁ q₁ U i a * A a b * star (su3IrrepMat p₂ q₂ U k b) := by
    ext U
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp]
  refine continuous_finset_sum_c _ _ fun a _ => continuous_finset_sum_c _ _ fun b _ => ?_
  exact ((continuous_su3IrrepMat_entry p₁ q₁ i a).mul continuous_const).mul
    (continuous_star.comp (continuous_su3IrrepMat_entry p₂ q₂ k b))

/-- Haar-averaged intertwining linear projector on `Hom(V_{p₂,q₂}, V_{p₁,q₁})`. -/
noncomputable def intertwineProj (p₁ q₁ p₂ q₂ : ℕ) :
    Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ →ₗ[ℂ]
      Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ where
  toFun := intertwineFun p₁ q₁ p₂ q₂
  map_add' A B := by
    ext i k
    simp only [intertwineFun, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
    exact integral_add
      (integrable_su3_continuous _ (continuous_intertwine_entry p₁ q₁ p₂ q₂ A i k))
      (integrable_su3_continuous _ (continuous_intertwine_entry p₁ q₁ p₂ q₂ B i k))
  map_smul' c A := by
    ext i k
    simp only [intertwineFun, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
    exact integral_smul c _

private theorem intertwineProj_comm (p₁ q₁ p₂ q₂ : ℕ)
    (A : Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ) (V : SU3) :
    su3IrrepMat p₁ q₁ V * intertwineProj p₁ q₁ p₂ q₂ A =
      intertwineProj p₁ q₁ p₂ q₂ A * su3IrrepMat p₂ q₂ V := by
  ext i k
  change (∑ j, su3IrrepMat p₁ q₁ V i j *
      ∫ U : SU3, (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) j k ∂su3Haar) =
    ∑ l, (∫ U : SU3, (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) i l ∂su3Haar) *
      su3IrrepMat p₂ q₂ V l k
  simp_rw [← integral_const_mul, ← integral_mul_const]
  have hl := integral_finset_sum_c (Finset.univ : Finset (Fin (irrepDim p₁ q₁)))
    (fun j U => su3IrrepMat p₁ q₁ V i j *
      (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) j k)
    (fun j _ => continuous_const.mul (continuous_intertwine_entry p₁ q₁ p₂ q₂ A j k))
  have hr := integral_finset_sum_c (Finset.univ : Finset (Fin (irrepDim p₂ q₂)))
    (fun l U => (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) i l * su3IrrepMat p₂ q₂ V l k)
    (fun l _ => (continuous_intertwine_entry p₁ q₁ p₂ q₂ A i l).mul_const _)
  rw [← hl, ← hr]
  have hL : (fun U : SU3 => ∑ j, su3IrrepMat p₁ q₁ V i j *
      (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) j k) =
      fun U : SU3 => (su3IrrepMat p₁ q₁ (V * U) * A * (su3IrrepMat p₂ q₂ (V * U))ᴴ *
        su3IrrepMat p₂ q₂ V) i k := by
    ext U
    have hm1 : (su3IrrepMat p₁ q₁ V * (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ)) i k =
        ∑ j, su3IrrepMat p₁ q₁ V i j *
          (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) j k := Matrix.mul_apply
    rw [← hm1, su3IrrepMat_mul p₁ q₁ V U, su3IrrepMat_mul p₂ q₂ V U, Matrix.conjTranspose_mul]
    have hm2 : (su3IrrepMat p₂ q₂ U)ᴴ * (su3IrrepMat p₂ q₂ V)ᴴ * su3IrrepMat p₂ q₂ V =
        (su3IrrepMat p₂ q₂ U)ᴴ := by
      rw [Matrix.mul_assoc, su3IrrepMat_conjTranspose_mul_self, Matrix.mul_one]
    calc (su3IrrepMat p₁ q₁ V * (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ)) i k
        = (su3IrrepMat p₁ q₁ V * su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) i k := by
          simp [Matrix.mul_assoc]
      _ = (su3IrrepMat p₁ q₁ V * su3IrrepMat p₁ q₁ U * A *
            ((su3IrrepMat p₂ q₂ U)ᴴ * (su3IrrepMat p₂ q₂ V)ᴴ * su3IrrepMat p₂ q₂ V)) i k := by
          rw [hm2]
      _ = _ := by simp [Matrix.mul_assoc]
  rw [hL]
  have hcomp : ∫ U : SU3, (su3IrrepMat p₁ q₁ (V * U) * A * (su3IrrepMat p₂ q₂ (V * U))ᴴ *
        su3IrrepMat p₂ q₂ V) i k ∂su3Haar =
      ∫ W : SU3, (su3IrrepMat p₁ q₁ W * A * (su3IrrepMat p₂ q₂ W)ᴴ *
        su3IrrepMat p₂ q₂ V) i k ∂su3Haar := by
    let e := Equiv.mulLeft V
    have hme : MeasurableEmbedding e := (Homeomorph.mulLeft V).measurableEmbedding
    exact (measurePreserving_su3Haar_mul_left V).integral_comp hme
      (fun W => (su3IrrepMat p₁ q₁ W * A * (su3IrrepMat p₂ q₂ W)ᴴ * su3IrrepMat p₂ q₂ V) i k)
  rw [hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  exact Matrix.mul_apply

private theorem intertwineProj_of_comm (p₁ q₁ p₂ q₂ : ℕ)
    (A : Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ)
    (hcomm : ∀ U : SU3, su3IrrepMat p₁ q₁ U * A = A * su3IrrepMat p₂ q₂ U) :
    intertwineProj p₁ q₁ p₂ q₂ A = A := by
  ext i k
  have hconst : (fun U : SU3 => (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) i k) =
      fun _ => A i k := by
    ext U
    rw [hcomm U, Matrix.mul_assoc, su3IrrepMat_mul_conjTranspose, Matrix.mul_one]
  change (∫ U : SU3, (su3IrrepMat p₁ q₁ U * A * (su3IrrepMat p₂ q₂ U)ᴴ) i k ∂su3Haar) = A i k
  rw [hconst, integral_const]
  simp

private theorem intertwineProj_idem (p₁ q₁ p₂ q₂ : ℕ)
    (A : Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ) :
    intertwineProj p₁ q₁ p₂ q₂ (intertwineProj p₁ q₁ p₂ q₂ A) = intertwineProj p₁ q₁ p₂ q₂ A :=
  intertwineProj_of_comm p₁ q₁ p₂ q₂ _ (intertwineProj_comm p₁ q₁ p₂ q₂ A)

private theorem trace_idem_eq_finrank_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (P : V →ₗ[ℂ] V) (hP : P.comp P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  let R := LinearMap.range P
  let K := LinearMap.ker P
  have hcomp : IsCompl R K := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hxK
      have hPy : P (P y) = P y := by rw [← LinearMap.comp_apply, hP]
      rw [LinearMap.mem_ker.mp hxK] at hPy
      exact hPy.symm
    · rw [codisjoint_iff_le_sup, top_le_iff, Submodule.eq_top_iff']
      intro x
      have hx : P x ∈ R := LinearMap.mem_range_self P x
      have hkx : x - P x ∈ K := by
        rw [LinearMap.mem_ker, map_sub, show P (P x) = P x from by rw [← LinearMap.comp_apply, hP],
          sub_self]
      rw [show x = P x + (x - P x) by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hkx)
  let e := Submodule.prodEquivOfIsCompl R K hcomp
  let fR : R →ₗ[ℂ] R := LinearMap.id
  let fK : K →ₗ[ℂ] K := 0
  have hconj : e.symm.conj P = LinearMap.prodMap fR fK := by
    apply LinearMap.ext; rintro ⟨⟨x, y, rfl⟩, z⟩
    apply e.injective
    dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.prodMap_apply, fR, fK, LinearMap.id_apply, LinearMap.zero_apply]
    rw [e.apply_symm_apply]
    have hPy : P (P y) = P y := by rw [← LinearMap.comp_apply, hP]
    have hzk : P z.1 = 0 := LinearMap.mem_ker.mp z.2
    exact show P (P y + z.1) = P y + (0 : K).1 by rw [map_add, hPy, hzk, ZeroMemClass.coe_zero]
  rw [← LinearMap.trace_conj' P e.symm, hconj]
  let bR := Module.finBasis ℂ R
  let bK := Module.finBasis ℂ K
  let b := bR.prod bK
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag, Fintype.sum_sum_type]
  have hR : (∑ i : Fin (Module.finrank ℂ R),
      LinearMap.toMatrix b b (LinearMap.prodMap fR fK) (Sum.inl i) (Sum.inl i)) =
      (Module.finrank ℂ R : ℂ) := by
    have he : ∀ i : Fin (Module.finrank ℂ R),
        LinearMap.toMatrix b b (LinearMap.prodMap fR fK) (Sum.inl i) (Sum.inl i) = 1 := fun i => by
      rw [LinearMap.toMatrix_apply]
      simp [b, Module.Basis.prod_apply, fR]
    simp_rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hK : (∑ j : Fin (Module.finrank ℂ K),
      LinearMap.toMatrix b b (LinearMap.prodMap fR fK) (Sum.inr j) (Sum.inr j)) = 0 := by
    have he : ∀ j : Fin (Module.finrank ℂ K),
        LinearMap.toMatrix b b (LinearMap.prodMap fR fK) (Sum.inr j) (Sum.inr j) = 0 := fun j => by
      rw [LinearMap.toMatrix_apply]
      simp [b, Module.Basis.prod_apply, fK]
    simp_rw [he, Finset.sum_const_zero]
  rw [hR, hK, add_zero]

private theorem intertwineProj_trace (p₁ q₁ p₂ q₂ : ℕ) :
    LinearMap.trace ℂ (Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ)
        (intertwineProj p₁ q₁ p₂ q₂) =
      if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0 := by
  let b := Matrix.stdBasis ℂ (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂))
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ p : Fin (irrepDim p₁ q₁) × Fin (irrepDim p₂ q₂),
      LinearMap.toMatrix b b (intertwineProj p₁ q₁ p₂ q₂) p p =
        ∫ U : SU3, su3IrrepMat p₁ q₁ U p.1 p.1 * star (su3IrrepMat p₂ q₂ U p.2 p.2) ∂su3Haar := by
    intro ⟨i, k⟩
    rw [LinearMap.toMatrix_apply]
    change b.repr (intertwineProj p₁ q₁ p₂ q₂ (b (i, k))) (i, k) = _
    have hrep : ∀ M : Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ,
        b.repr M (i, k) = M i k := fun M => by
      have hexp : M = ∑ q : Fin (irrepDim p₁ q₁) × Fin (irrepDim p₂ q₂), M q.1 q.2 • b q := by
        ext r s
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single s]
          · simp [b, Matrix.stdBasis_eq_single]
          · intro s' _ hs
            simp [b, Matrix.stdBasis_eq_single, show ¬s' = s from hs]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        · intro r' _ hr
          refine Finset.sum_eq_zero fun s' _ => ?_
          simp [b, Matrix.stdBasis_eq_single, show ¬r' = r from hr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hcoef : ∀ (s : Finset (Fin (irrepDim p₁ q₁) × Fin (irrepDim p₂ q₂))),
          (∑ q ∈ s, M q.1 q.2 • b.repr (b q)) (i, k) =
            ∑ q ∈ s, M q.1 q.2 * (b.repr (b q)) (i, k) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply,
            Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
      conv_lhs => rw [hexp, map_sum]
      simp_rw [map_smul]
      rw [hcoef Finset.univ, Finset.sum_eq_single (i, k)]
      · rw [b.repr_self, Finsupp.single_eq_same, mul_one]
      · intro q _ hq; rw [b.repr_self, Finsupp.single_eq_of_ne hq.symm, mul_zero]
      · intro hq; exact absurd (Finset.mem_univ (i, k)) hq
    rw [hrep, show b (i, k) = Matrix.single i k (1 : ℂ) from Matrix.stdBasis_eq_single ℂ i k]
    change (∫ U : SU3, (su3IrrepMat p₁ q₁ U * Matrix.single i k (1 : ℂ) *
        (su3IrrepMat p₂ q₂ U)ᴴ) i k ∂su3Haar) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk; simp [hk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro i' _ hi
      exact Finset.sum_eq_zero fun k' _ => by simp [hi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [Matrix.diag, hdiag, Fintype.sum_prod_type]
  have hint_outer : ∀ i : Fin (irrepDim p₁ q₁),
      (∑ k : Fin (irrepDim p₂ q₂),
        ∫ U : SU3, su3IrrepMat p₁ q₁ U i i * star (su3IrrepMat p₂ q₂ U k k) ∂su3Haar) =
      ∫ U : SU3, ∑ k : Fin (irrepDim p₂ q₂),
        su3IrrepMat p₁ q₁ U i i * star (su3IrrepMat p₂ q₂ U k k) ∂su3Haar := fun i =>
    (integral_finset_sum_c _ _ fun k _ =>
      (continuous_su3IrrepMat_entry p₁ q₁ i i).mul
        (continuous_star.comp (continuous_su3IrrepMat_entry p₂ q₂ k k))).symm
  simp_rw [hint_outer]
  have hint_all := integral_finset_sum_c (Finset.univ : Finset (Fin (irrepDim p₁ q₁)))
    (fun i U => ∑ k : Fin (irrepDim p₂ q₂),
      su3IrrepMat p₁ q₁ U i i * star (su3IrrepMat p₂ q₂ U k k))
    (fun i _ => continuous_finset_sum_c _ _ fun k _ =>
      (continuous_su3IrrepMat_entry p₁ q₁ i i).mul
        (continuous_star.comp (continuous_su3IrrepMat_entry p₂ q₂ k k)))
  rw [← hint_all]
  have htr : ∫ U : SU3, (∑ i, ∑ k, su3IrrepMat p₁ q₁ U i i * star (su3IrrepMat p₂ q₂ U k k))
        ∂su3Haar =
      ∫ U : SU3, star (su3MatChar p₂ q₂ U) * su3MatChar p₁ q₁ U ∂su3Haar := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    have ht1 : (∑ i, su3IrrepMat p₁ q₁ U i i) = su3MatChar p₁ q₁ U := su3IrrepMat_trace p₁ q₁ U
    have ht2 : (∑ k, su3IrrepMat p₂ q₂ U k k) = su3MatChar p₂ q₂ U := su3IrrepMat_trace p₂ q₂ U
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← star_sum, ht1, ht2, mul_comm]
  rw [htr, su3Haar_matChar_orthonormal p₂ q₂ p₁ q₁]
  simp only [eq_comm]

theorem intertwineProj_eq_zero_of_ne {p₁ q₁ p₂ q₂ : ℕ} (hne : p₁ ≠ p₂ ∨ q₁ ≠ q₂)
    (A : Matrix (Fin (irrepDim p₁ q₁)) (Fin (irrepDim p₂ q₂)) ℂ) :
    intertwineProj p₁ q₁ p₂ q₂ A = 0 := by
  have htr := intertwineProj_trace p₁ q₁ p₂ q₂
  have hnot : ¬(p₁ = p₂ ∧ q₁ = q₂) := fun ⟨hp, hq⟩ => hne.elim (fun h => h hp) (fun h => h hq)
  have htr_idem := trace_idem_eq_finrank_range (intertwineProj p₁ q₁ p₂ q₂)
    (LinearMap.ext fun B => intertwineProj_idem p₁ q₁ p₂ q₂ B)
  simp only [hnot, ↓reduceIte] at htr
  rw [htr_idem] at htr
  have hzero : Module.finrank ℂ (LinearMap.range (intertwineProj p₁ q₁ p₂ q₂)) = 0 := by
    exact_mod_cast htr
  have hbot : LinearMap.range (intertwineProj p₁ q₁ p₂ q₂) = ⊥ := Submodule.finrank_eq_zero.mp hzero
  exact LinearMap.congr_fun (LinearMap.range_eq_bot.mp hbot) A

theorem intertwineProj_eq_smul_one (p q : ℕ)
    (A : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) :
    intertwineProj p q p q A = (A.trace / (irrepDim p q : ℂ)) • (1 : Matrix _ _ ℂ) := by
  have htr := intertwineProj_trace p q p q
  have htr_idem := trace_idem_eq_finrank_range (intertwineProj p q p q)
    (LinearMap.ext fun B => intertwineProj_idem p q p q B)
  simp only [and_self, ↓reduceIte] at htr
  rw [htr_idem] at htr
  have hrank : Module.finrank ℂ (LinearMap.range (intertwineProj p q p q)) = 1 := by
    exact_mod_cast htr
  have h1_mem : (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) ∈
      LinearMap.range (intertwineProj p q p q) :=
    ⟨1, intertwineProj_of_comm p q p q 1 fun U => by simp⟩
  have hspan_le : ℂ ∙ (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) ≤
      LinearMap.range (intertwineProj p q p q) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr h1_mem
  have h1_ne : (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) ≠ 0 := by
    intro h
    have hp := congrFun (congrFun h ⟨0, irrepDim_pos p q⟩) ⟨0, irrepDim_pos p q⟩
    simp at hp
  have hspan_rank : Module.finrank ℂ
      (ℂ ∙ (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ)) = 1 :=
    finrank_span_singleton h1_ne
  have heq_sub : ℂ ∙ (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) =
      LinearMap.range (intertwineProj p q p q) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan_rank, hrank])
  have hmem : intertwineProj p q p q A ∈
      ℂ ∙ (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) :=
    heq_sub ▸ LinearMap.mem_range_self _ A
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have htr_proj : (intertwineProj p q p q A).trace = A.trace := by
    change (∑ i, ∫ U : SU3, (su3IrrepMat p q U * A * (su3IrrepMat p q U)ᴴ) i i ∂su3Haar) =
      A.trace
    rw [← integral_finset_sum_c _ _ fun i _ => continuous_intertwine_entry p q p q A i i]
    have hpt : (fun U : SU3 => ∑ i, (su3IrrepMat p q U * A * (su3IrrepMat p q U)ᴴ) i i) =
        fun _ => A.trace := by
      ext U
      change (su3IrrepMat p q U * A * (su3IrrepMat p q U)ᴴ).trace = A.trace
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, su3IrrepMat_conjTranspose_mul_self,
        Matrix.one_mul]
    rw [hpt, integral_const]
    simp
  have hc_eq : c = A.trace / (irrepDim p q : ℂ) := by
    have htrc := congrArg Matrix.trace hc
    rw [htr_proj, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htrc
    have hpos : (irrepDim p q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos p q).ne'
    exact eq_div_of_mul_eq hpos htrc
  rw [← hc, hc_eq]

/-- Irreducibility of `irrepSpace p q` under `irrepAction p q`:
any invariant submodule is `⊥` or `⊤`. -/
theorem su3Irrep_irreducible (p q : ℕ) (W : Submodule ℂ (irrepSpace p q))
    (hinv : ∀ U : SU3, ∀ v ∈ W, irrepAction p q U v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let P : irrepSpace p q →ₗ[ℂ] irrepSpace p q := W.starProjection.toLinearMap
  have hWo : ∀ U : SU3, ∀ w ∈ Wᗮ, irrepAction p q U w ∈ Wᗮ := by
    intro U w hw v hv
    have hv' := hinv U⁻¹ v hv
    have h0 := hw (irrepAction p q U⁻¹ v) hv'
    have hu := (irrepAction p q U).inner_map_map (irrepAction p q U⁻¹ v) w
    have hcomp : irrepAction p q U (irrepAction p q U⁻¹ v) = v := by
      change ((irrepAction p q U⁻¹).trans (irrepAction p q U)) v = v
      rw [← irrepAction_mul, mul_inv_cancel, irrepAction_one]; rfl
    rw [hcomp] at hu
    rw [hu, h0]
  have hcomm_op : ∀ U : SU3,
      (irrepAction p q U).toLinearMap.comp P = P.comp (irrepAction p q U).toLinearMap := by
    intro U
    apply LinearMap.ext; intro v
    have hv_split : v = W.starProjection v + (v - W.starProjection v) := by abel
    have hw1 : W.starProjection v ∈ W := by
      rw [Submodule.starProjection_apply]; exact (W.orthogonalProjectionOnto v).2
    have hw2 : v - W.starProjection v ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hP1 : W.starProjection (W.starProjection v) = W.starProjection v :=
      Submodule.starProjection_eq_self_iff.mpr hw1
    have hW_zero : ∀ z ∈ Wᗮ, W.starProjection z = 0 := fun z hz => by
      have hself : Wᗮ.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr hz
      rw [Submodule.starProjection_orthogonal] at hself
      change z - W.starProjection z = z at hself
      exact sub_eq_self.mp hself
    have hU1 : W.starProjection (irrepAction p q U (W.starProjection v)) =
        irrepAction p q U (W.starProjection v) :=
      Submodule.starProjection_eq_self_iff.mpr (hinv U _ hw1)
    have hU2 : W.starProjection (irrepAction p q U (v - W.starProjection v)) = 0 :=
      hW_zero _ (hWo U _ hw2)
    change irrepAction p q U (W.starProjection v) = W.starProjection (irrepAction p q U v)
    conv_rhs => rw [hv_split, map_add, map_add, hU1, hU2, add_zero]
  let M : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ :=
    LinearMap.toMatrix (irrepONB p q).toBasis (irrepONB p q).toBasis P
  have hcomm_M : ∀ U : SU3, su3IrrepMat p q U * M = M * su3IrrepMat p q U := fun U => by
    rw [su3IrrepMat,
      ← LinearMap.toMatrix_comp (irrepONB p q).toBasis (irrepONB p q).toBasis
        (irrepONB p q).toBasis,
      hcomm_op U,
      LinearMap.toMatrix_comp (irrepONB p q).toBasis (irrepONB p q).toBasis
        (irrepONB p q).toBasis]
  have hM_proj := intertwineProj_of_comm p q p q M hcomm_M
  rw [intertwineProj_eq_smul_one] at hM_proj
  have hidem_M : M * M = M := by
    rw [← LinearMap.toMatrix_comp (irrepONB p q).toBasis (irrepONB p q).toBasis
      (irrepONB p q).toBasis]
    congr 1
    apply LinearMap.ext; intro v
    change W.starProjection (W.starProjection v) = W.starProjection v
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (W.orthogonalProjectionOnto v).2
  set c := M.trace / (irrepDim p q : ℂ)
  have hcsq : (c * c - c) • (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) = 0 := by
    have h1 : (c • (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ)) *
        (c • (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ)) = c • 1 := by
      rw [hM_proj]; exact hidem_M
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at h1
    rw [sub_smul, h1, sub_self]
  have h1_ne : (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) ≠ 0 := by
    intro h
    have hp := congrFun (congrFun h ⟨0, irrepDim_pos p q⟩) ⟨0, irrepDim_pos p q⟩
    simp at hp
  have hc01 : c = 0 ∨ c = 1 := by
    rcases smul_eq_zero.mp hcsq with hcc | hbot
    · have hfac : c * (c - 1) = 0 := by linear_combination hcc
      exact (mul_eq_zero.mp hfac).imp id fun h => sub_eq_zero.mp h
    · exact absurd hbot h1_ne
  rcases hc01 with hc0 | hc1
  · left
    rw [hc0, zero_smul] at hM_proj
    have hP0 : P = 0 := by
      apply (LinearMap.toMatrix (irrepONB p q).toBasis (irrepONB p q).toBasis).injective
      rw [map_zero]; exact hM_proj.symm
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hpv := LinearMap.congr_fun hP0 v
    rw [LinearMap.zero_apply] at hpv
    have hself : W.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
    exact hself.symm.trans hpv
  · right
    rw [hc1, one_smul] at hM_proj
    have hP1 : P = LinearMap.id := by
      apply (LinearMap.toMatrix (irrepONB p q).toBasis (irrepONB p q).toBasis).injective
      rw [LinearMap.toMatrix_id]; exact hM_proj.symm
    rw [Submodule.eq_top_iff']
    intro v
    have hpv := LinearMap.congr_fun hP1 v
    rw [LinearMap.id_apply] at hpv
    have hw : W.starProjection v ∈ W := by
      rw [Submodule.starProjection_apply]; exact (W.orthogonalProjectionOnto v).2
    rwa [show W.starProjection v = P v from rfl, hpv] at hw

/-- Schur matrix-entry orthogonality on `(SU(3), su3Haar)`. -/
theorem su3IrrepMat_orthogonality (p₁ q₁ p₂ q₂ : ℕ)
    (i₁ i₂ : Fin (irrepDim p₁ q₁)) (j₁ j₂ : Fin (irrepDim p₂ q₂)) :
    ∫ U : SU3, su3IrrepMat p₁ q₁ U i₁ i₂ * star (su3IrrepMat p₂ q₂ U j₁ j₂) ∂su3Haar =
      if h : p₁ = p₂ ∧ q₁ = q₂ then
        if i₁ = Fin.cast (by rw [h.1, h.2]) j₁ ∧ i₂ = Fin.cast (by rw [h.1, h.2]) j₂
        then (1 : ℂ) / irrepDim p₁ q₁ else 0
      else 0 := by
  by_cases h : p₁ = p₂ ∧ q₁ = q₂
  · rcases h with ⟨rfl, rfl⟩
    have hproj := congrFun (congrFun (intertwineProj_eq_smul_one p₁ q₁
      (Matrix.single i₂ j₂ (1 : ℂ))) i₁) j₁
    have hlhs : intertwineProj p₁ q₁ p₁ q₁ (Matrix.single i₂ j₂ (1 : ℂ)) i₁ j₁ =
        ∫ U : SU3, su3IrrepMat p₁ q₁ U i₁ i₂ * star (su3IrrepMat p₁ q₁ U j₁ j₂) ∂su3Haar := by
      change (∫ U : SU3, (su3IrrepMat p₁ q₁ U * Matrix.single i₂ j₂ (1 : ℂ) *
          (su3IrrepMat p₁ q₁ U)ᴴ) i₁ j₁ ∂su3Haar) = _
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single j₂]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hk; exact absurd (Finset.mem_univ j₂) hk
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
      · intro ha; exact absurd (Finset.mem_univ i₂) ha
    rw [hlhs] at hproj
    simp only [hproj, Fin.cast_refl, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have htr : (Matrix.single i₂ j₂ (1 : ℂ)).trace = if i₂ = j₂ then 1 else 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
      by_cases hij : i₂ = j₂
      · subst hij; simp
      · simp [hij, show j₂ ≠ i₂ from fun h => hij h.symm]
    rw [htr]
    split_ifs <;> simp_all [div_eq_mul_inv]
  · simp only [h, ↓reduceDIte]
    have hne : p₁ ≠ p₂ ∨ q₁ ≠ q₂ := not_and_or.mp h
    have hproj := congrFun (congrFun (intertwineProj_eq_zero_of_ne hne
      (Matrix.single i₂ j₂ (1 : ℂ))) i₁) j₁
    change (∫ U : SU3, (su3IrrepMat p₁ q₁ U * Matrix.single i₂ j₂ (1 : ℂ) *
        (su3IrrepMat p₂ q₂ U)ᴴ) i₁ j₁ ∂su3Haar) = _ at hproj
    rw [Matrix.zero_apply] at hproj
    rw [← hproj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single j₂]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hk; exact absurd (Finset.mem_univ j₂) hk
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro ha; exact absurd (Finset.mem_univ i₂) ha

theorem su3IrrepMat_orthogonality_inv (p₁ q₁ p₂ q₂ : ℕ)
    (i₁ i₂ : Fin (irrepDim p₁ q₁)) (j₁ j₂ : Fin (irrepDim p₂ q₂)) :
    ∫ U : SU3, su3IrrepMat p₁ q₁ U i₁ i₂ * su3IrrepMat p₂ q₂ U⁻¹ j₂ j₁ ∂su3Haar =
      if h : p₁ = p₂ ∧ q₁ = q₂ then
        if i₁ = Fin.cast (by rw [h.1, h.2]) j₁ ∧ i₂ = Fin.cast (by rw [h.1, h.2]) j₂
        then (1 : ℂ) / irrepDim p₁ q₁ else 0
      else 0 := by
  simp_rw [su3IrrepMat_inv, Matrix.conjTranspose_apply]
  exact su3IrrepMat_orthogonality p₁ q₁ p₂ q₂ i₁ i₂ j₁ j₂

/-! ### Character Convolution and Handle Self-Gluing -/

private theorem integral_sum4 {α₁ α₂ α₃ α₄ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] (f : α₁ → α₂ → α₃ → α₄ → SU3 → ℂ)
    (hf : ∀ a₁ a₂ a₃ a₄, Continuous (f a₁ a₂ a₃ a₄)) :
    ∫ U : SU3, (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄ U) ∂su3Haar =
      ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∫ U : SU3, f a₁ a₂ a₃ a₄ U ∂su3Haar := by
  rw [integral_finset_sum_c _ _ fun a₁ _ =>
    continuous_finset_sum_c _ _ fun a₂ _ => continuous_finset_sum_c _ _ fun a₃ _ =>
      continuous_finset_sum_c _ _ fun a₄ _ => hf a₁ a₂ a₃ a₄]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [integral_finset_sum_c _ _ fun a₂ _ =>
    continuous_finset_sum_c _ _ fun a₃ _ => continuous_finset_sum_c _ _ fun a₄ _ =>
      hf a₁ a₂ a₃ a₄]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [integral_finset_sum_c _ _ fun a₃ _ =>
    continuous_finset_sum_c _ _ fun a₄ _ => hf a₁ a₂ a₃ a₄]
  refine Finset.sum_congr rfl fun a₃ _ =>
    integral_finset_sum_c _ _ fun a₄ _ => hf a₁ a₂ a₃ a₄

/-- Exact character convolution on `(SU(3), su3Haar)`:
`∫ χ_{p₁,q₁}(A U) χ_{p₂,q₂}(U⁻¹ B) dU = (δ / d_{p₁,q₁}) χ_{p₁,q₁}(A B)`. -/
theorem su3_char_conv (p₁ q₁ p₂ q₂ : ℕ) (A B : SU3) :
    ∫ U : SU3, su3MatChar p₁ q₁ (A * U) * su3MatChar p₂ q₂ (U⁻¹ * B) ∂su3Haar =
      if p₁ = p₂ ∧ q₁ = q₂ then
        (1 : ℂ) / irrepDim p₁ q₁ * su3MatChar p₁ q₁ (A * B)
      else 0 := by
  have hexp : ∀ U : SU3, su3MatChar p₁ q₁ (A * U) * su3MatChar p₂ q₂ (U⁻¹ * B) =
      ∑ i₁ : Fin (irrepDim p₁ q₁), ∑ i₂ : Fin (irrepDim p₁ q₁),
        ∑ j₁ : Fin (irrepDim p₂ q₂), ∑ j₂ : Fin (irrepDim p₂ q₂),
          (su3IrrepMat p₁ q₁ A i₁ i₂ * su3IrrepMat p₂ q₂ B j₂ j₁) *
            (su3IrrepMat p₁ q₁ U i₂ i₁ * su3IrrepMat p₂ q₂ U⁻¹ j₁ j₂) := fun U => by
    rw [← su3IrrepMat_trace, ← su3IrrepMat_trace, su3IrrepMat_mul, su3IrrepMat_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
  simp_rw [hexp]
  have hint := integral_sum4
    (fun i₁ i₂ j₁ j₂ U => (su3IrrepMat p₁ q₁ A i₁ i₂ * su3IrrepMat p₂ q₂ B j₂ j₁) *
      (su3IrrepMat p₁ q₁ U i₂ i₁ * su3IrrepMat p₂ q₂ U⁻¹ j₁ j₂))
    fun i₁ i₂ j₁ j₂ => continuous_const.mul
      ((continuous_su3IrrepMat_entry p₁ q₁ i₂ i₁).mul
        ((continuous_su3IrrepMat_entry p₂ q₂ j₁ j₂).comp continuous_inv))
  rw [hint]
  simp_rw [integral_const_mul, su3IrrepMat_orthogonality_inv]
  by_cases h : p₁ = p₂ ∧ q₁ = q₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, ↓reduceDIte, Fin.cast_refl, id_eq]
    have hcollapse : ∀ i₁ i₂ : Fin (irrepDim p₁ q₁),
        (∑ j₁ : Fin (irrepDim p₁ q₁), ∑ j₂ : Fin (irrepDim p₁ q₁),
          su3IrrepMat p₁ q₁ A i₁ i₂ * su3IrrepMat p₁ q₁ B j₂ j₁ *
            (if i₂ = j₂ ∧ i₁ = j₁ then (1 : ℂ) / irrepDim p₁ q₁ else 0)) =
        (1 : ℂ) / irrepDim p₁ q₁ * (su3IrrepMat p₁ q₁ A i₁ i₂ * su3IrrepMat p₁ q₁ B i₂ i₁) := by
      intro i₁ i₂
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single i₂]
        · simp [mul_comm, mul_assoc]
        · intro j₂ _ hj; simp [hj.symm]
        · intro hj; exact absurd (Finset.mem_univ i₂) hj
      · intro j₁ _ hj; exact Finset.sum_eq_zero fun j₂ _ => by simp [hj.symm]
      · intro hj; exact absurd (Finset.mem_univ i₁) hj
    simp_rw [hcollapse, ← Finset.mul_sum, ← su3IrrepMat_trace, su3IrrepMat_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ =>
      Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => by simp

/-- Inverse-argument variant of `su3_char_conv`. -/
theorem su3_char_conv_inv (p₁ q₁ p₂ q₂ : ℕ) (A B : SU3) :
    ∫ U : SU3, su3MatChar p₁ q₁ (A * U⁻¹) * su3MatChar p₂ q₂ (U * B) ∂su3Haar =
      if p₁ = p₂ ∧ q₁ = q₂ then
        (1 : ℂ) / irrepDim p₁ q₁ * su3MatChar p₁ q₁ (A * B)
      else 0 := by
  let e : SU3 ≃ SU3 := Equiv.inv SU3
  have hme : MeasurableEmbedding e := (Homeomorph.inv SU3).measurableEmbedding
  have hcomp := measurePreserving_su3Haar_inv.integral_comp hme
    (fun U : SU3 => su3MatChar p₁ q₁ (A * U) * su3MatChar p₂ q₂ (U⁻¹ * B))
  change ∫ U : SU3, su3MatChar p₁ q₁ (A * U⁻¹) * su3MatChar p₂ q₂ (U⁻¹⁻¹ * B) ∂su3Haar = _ at hcomp
  simp_rw [inv_inv] at hcomp
  rw [hcomp]
  exact su3_char_conv p₁ q₁ p₂ q₂ A B

/-- Conjugated/mid-product form of `su3_char_conv`:
`∫ χ_{p₁,q₁}(A U B) χ_{p₂,q₂}(C U⁻¹ D) dU = (δ / d_{p₁,q₁}) χ_{p₁,q₁}(A D C B)`. -/
theorem su3_char_conv_mid (p₁ q₁ p₂ q₂ : ℕ) (A B C D : SU3) :
    ∫ U : SU3, su3MatChar p₁ q₁ (A * U * B) * su3MatChar p₂ q₂ (C * U⁻¹ * D) ∂su3Haar =
      if p₁ = p₂ ∧ q₁ = q₂ then
        (1 : ℂ) / irrepDim p₁ q₁ * su3MatChar p₁ q₁ (A * D * C * B)
      else 0 := by
  have h1 : ∀ U : SU3, su3MatChar p₁ q₁ (A * U * B) = su3MatChar p₁ q₁ (B * A * U) := fun U => by
    rw [su3MatChar_mul_comm p₁ q₁ (A * U) B, ← mul_assoc]
  have h2 : ∀ U : SU3, su3MatChar p₂ q₂ (C * U⁻¹ * D) = su3MatChar p₂ q₂ (U⁻¹ * (D * C)) :=
    fun U => by rw [mul_assoc C U⁻¹ D, ← su3MatChar_mul_comm p₂ q₂ (U⁻¹ * D) C, mul_assoc]
  simp_rw [h1, h2]
  rw [su3_char_conv]
  split_ifs with h
  · congr 1
    rw [mul_assoc B A (D * C), su3MatChar_mul_comm p₁ q₁ B (A * (D * C))]
    simp only [mul_assoc]
  · rfl

/-- Handle / self-gluing Haar integral:
`∫ χ_{p,q}(A U B U⁻¹) dU = (1 / d_{p,q}) χ_{p,q}(A) χ_{p,q}(B)`. -/
theorem su3_char_self_conv (p q : ℕ) (A B : SU3) :
    ∫ U : SU3, su3MatChar p q (A * U * B * U⁻¹) ∂su3Haar =
      (1 : ℂ) / irrepDim p q * su3MatChar p q A * su3MatChar p q B := by
  have hexp : ∀ U : SU3, su3MatChar p q (A * U * B * U⁻¹) =
      ∑ i : Fin (irrepDim p q), ∑ j : Fin (irrepDim p q),
        ∑ k : Fin (irrepDim p q), ∑ l : Fin (irrepDim p q),
          (su3IrrepMat p q A i j * su3IrrepMat p q B k l) *
            (su3IrrepMat p q U j k * su3IrrepMat p q U⁻¹ l i) := fun U => by
    rw [← su3IrrepMat_trace, su3IrrepMat_mul, su3IrrepMat_mul, su3IrrepMat_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep1 :
        (∑ l : Fin (irrepDim p q), (∑ k : Fin (irrepDim p q),
          (∑ j : Fin (irrepDim p q), su3IrrepMat p q A i j * su3IrrepMat p q U j k) *
            su3IrrepMat p q B k l) * su3IrrepMat p q U⁻¹ l i) =
        ∑ l, ∑ k, ∑ j, su3IrrepMat p q A i j * su3IrrepMat p q B k l *
          (su3IrrepMat p q U j k * su3IrrepMat p q U⁻¹ l i) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        (∑ k : Fin (irrepDim p q), ∑ l : Fin (irrepDim p q), ∑ j : Fin (irrepDim p q),
          su3IrrepMat p q A i j * su3IrrepMat p q B k l *
            (su3IrrepMat p q U j k * su3IrrepMat p q U⁻¹ l i)) =
        ∑ k, ∑ j, ∑ l, su3IrrepMat p q A i j * su3IrrepMat p q B k l *
          (su3IrrepMat p q U j k * su3IrrepMat p q U⁻¹ l i) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hstep2, Finset.sum_comm]
  simp_rw [hexp]
  have hint := integral_sum4
    (fun i j k l U => (su3IrrepMat p q A i j * su3IrrepMat p q B k l) *
      (su3IrrepMat p q U j k * su3IrrepMat p q U⁻¹ l i))
    fun i j k l => continuous_const.mul
      ((continuous_su3IrrepMat_entry p q j k).mul
        ((continuous_su3IrrepMat_entry p q l i).comp continuous_inv))
  rw [hint]
  simp_rw [integral_const_mul, su3IrrepMat_orthogonality_inv]
  simp only [and_self, ↓reduceDIte, Fin.cast_refl, id_eq]
  have hcollapse : ∀ i k : Fin (irrepDim p q),
      (∑ j : Fin (irrepDim p q), ∑ l : Fin (irrepDim p q),
        su3IrrepMat p q A i j * su3IrrepMat p q B k l *
          if j = i ∧ k = l then (1 : ℂ) / irrepDim p q else 0) =
      (1 : ℂ) / irrepDim p q * (su3IrrepMat p q A i i * su3IrrepMat p q B k k) := fun i k => by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp [mul_comm, mul_assoc]
      · intro l _ hl; simp [hl.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j _ hj; exact Finset.sum_eq_zero fun l _ => by simp [hj]
    · intro hj; exact absurd (Finset.mem_univ i) hj
  have hswap : (∑ i : Fin (irrepDim p q), ∑ j : Fin (irrepDim p q),
      ∑ k : Fin (irrepDim p q), ∑ l : Fin (irrepDim p q),
        su3IrrepMat p q A i j * su3IrrepMat p q B k l *
          if j = i ∧ k = l then (1 : ℂ) / irrepDim p q else 0) =
      ∑ i : Fin (irrepDim p q), ∑ k : Fin (irrepDim p q),
        (1 : ℂ) / irrepDim p q * (su3IrrepMat p q A i i * su3IrrepMat p q B k k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hcollapse i k
  rw [hswap]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← su3IrrepMat_trace]
  simp [Matrix.trace, Matrix.diag, mul_assoc]

end

end BotgeAnalysisLean
