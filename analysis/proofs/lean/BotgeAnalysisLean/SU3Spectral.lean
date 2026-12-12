/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Characters
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Spectral Diagonalization, Matrix Deltoid Surjectivity, and Matrix Characters on `SU(3)`

Establishes:
1. Induced topology on `SU3` and the diagonal maximal-torus embedding `su3Diag θ₁ θ₂`.
2. Elementary 3-step unitary diagonalization `SU3.exists_conj_su3Diag`: every `U : SU3` is
   conjugate in `SU(3)` to `su3Diag θ₁ θ₂` via `Module.End.exists_eigenvalue`, unitary
   orthogonal-complement invariance, and determinant-1 column-3 phase adjustment.
3. Matrix Steiner deltoid characterization: forward bound `0 ≤ su3DeltoidPoly` on `SU3` and
   converse surjectivity onto the closed deltoid `{D(x, y) ≥ 0, x² + y² ≤ 1}`.
4. Explicit matrix class functions `su3MatChar p q U = h_p(U) h_q(U⁻¹) - h_{p-1}(U) h_{q-1}(U⁻¹)`
   as polynomials in `Tr U` and `star (Tr U)`, proving conjugation invariance, agreement with
   `su3Char` on `su3Diag`, and continuity.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix Polynomial Topology

/-! ### Induced Topology and Maximal Torus Embedding -/

noncomputable instance : TopologicalSpace SU3 :=
  TopologicalSpace.induced SU3.mat inferInstance

theorem SU3.isInducing_mat : IsInducing SU3.mat := ⟨rfl⟩

theorem SU3.continuous_mat : Continuous SU3.mat :=
  SU3.isInducing_mat.continuous

theorem SU3.continuous_trace : Continuous (fun U : SU3 => U.mat.trace) := by
  change Continuous (fun U : SU3 => ∑ i : Fin 3, U.mat i i)
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp ((continuous_apply i).comp SU3.continuous_mat))

theorem SU3.trace_conj (Q U : SU3) : (Q * U * Q⁻¹).mat.trace = U.mat.trace := by
  simp only [SU3.mat_mul, SU3.mat_inv]
  rw [Matrix.trace_mul_cycle, Q.conjTranspose_mul_self, Matrix.one_mul]

theorem SU3.trace_inv (U : SU3) : (U⁻¹).mat.trace = star U.mat.trace := by
  rw [SU3.mat_inv, Matrix.trace_conjTranspose]

private theorem exp_I_mul_mem_unitary (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ unitary ℂ := by
  rw [Unitary.mem_iff, Complex.star_def, Complex.mul_conj', mul_comm (starRingEnd ℂ _),
    Complex.mul_conj']
  have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I (θ : ℂ)]
    exact Complex.norm_exp_ofReal_mul_I θ
  simp [hn]

/-- Diagonal `SU(3)` element `diag(e^{i θ₁}, e^{i θ₂}, e^{-i(θ₁ + θ₂)})`. -/
noncomputable def su3Diag (θ₁ θ₂ : ℝ) : SU3 :=
  ⟨⟨Matrix.diagonal ![Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂),
      Complex.exp (-Complex.I * (θ₁ + θ₂))], by
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
      constructor
      · ext i
        fin_cases i
        · exact (Unitary.mem_iff.mp (exp_I_mul_mem_unitary θ₁)).1
        · exact (Unitary.mem_iff.mp (exp_I_mul_mem_unitary θ₂)).1
        · have harg : -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) =
              Complex.I * ((-(θ₁ + θ₂) : ℝ) : ℂ) := by push_cast; ring
          simpa [harg] using (Unitary.mem_iff.mp (exp_I_mul_mem_unitary (-(θ₁ + θ₂)))).1
      · ext i
        fin_cases i
        · exact (Unitary.mem_iff.mp (exp_I_mul_mem_unitary θ₁)).2
        · exact (Unitary.mem_iff.mp (exp_I_mul_mem_unitary θ₂)).2
        · have harg : -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) =
              Complex.I * ((-(θ₁ + θ₂) : ℝ) : ℂ) := by push_cast; ring
          simpa [harg] using (Unitary.mem_iff.mp (exp_I_mul_mem_unitary (-(θ₁ + θ₂)))).2⟩, by
    change (Matrix.diagonal ![Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂),
      Complex.exp (-Complex.I * (θ₁ + θ₂))]).det = 1
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ← Complex.exp_add]
    have hsum :
        Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) + -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = 0 := by
      ring
    rw [hsum, Complex.exp_zero]⟩

@[simp]
theorem su3Diag_zero : su3Diag 0 0 = 1 := by
  apply SU3.ext
  ext i j
  rw [SU3.mat_one]
  fin_cases i <;> fin_cases j <;> simp [su3Diag, SU3.mat]

theorem su3Diag_trace (θ₁ θ₂ : ℝ) : (su3Diag θ₁ θ₂).mat.trace = 3 * su3CharTrace θ₁ θ₂ := by
  simp only [su3Diag, SU3.mat, Matrix.trace_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, su3CharTrace]
  ring

theorem su3Diag_trace_div_three (θ₁ θ₂ : ℝ) :
    (su3Diag θ₁ θ₂).mat.trace / 3 = su3CharTrace θ₁ θ₂ := by
  rw [su3Diag_trace]
  ring

theorem continuous_su3Diag : Continuous (fun p : ℝ × ℝ => su3Diag p.1 p.2) := by
  rw [SU3.isInducing_mat.continuous_iff]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.1 : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
  have h2 : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have h3 : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (-Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp continuous_fst).add
        (Complex.continuous_ofReal.comp continuous_snd)))
  fin_cases i <;> fin_cases j
  · simpa [su3Diag, SU3.mat] using h1
  · simpa [su3Diag, SU3.mat] using (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℂ))
  · simpa [su3Diag, SU3.mat] using (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℂ))
  · simpa [su3Diag, SU3.mat] using (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℂ))
  · simpa [su3Diag, SU3.mat] using h2
  · simpa [su3Diag, SU3.mat] using (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℂ))
  · simpa [su3Diag, SU3.mat] using (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℂ))
  · simpa [su3Diag, SU3.mat] using (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℂ))
  · simpa [su3Diag, SU3.mat] using h3

/-! ### Elementary 3-Step Unitary Diagonalization on `ℂ³` -/

private theorem herm_inner_self_re (v : Fin 3 → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : Fin 3, Complex.normSq (v i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    ← Complex.normSq_eq_norm_sq]

private theorem herm_inner_self_im (v : Fin 3 → ℂ) : (star v ⬝ᵥ v).im = 0 := by
  simp only [dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]

private theorem herm_inner_self_pos {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ v).re := by
  rw [herm_inner_self_re]
  have hex : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hex with ⟨i, hi⟩
  have hpos : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))

private theorem herm_inner_mulVec {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Mᴴ * M = 1)
    (u v : Fin 3 → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ v := by
  calc
    star (M *ᵥ u) ⬝ᵥ (M *ᵥ v)
        = (star u ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ v) := by rw [Matrix.star_mulVec]
    _ = star u ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ v)) := (Matrix.dotProduct_mulVec (star u) Mᴴ (M *ᵥ v)).symm
    _ = star u ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = star u ⬝ᵥ v := by rw [hM, Matrix.one_mulVec]

private theorem unitary_eigenvalue_norm {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Mᴴ * M = 1)
    {μ : ℂ} {v : Fin 3 → ℂ} (hv : v ≠ 0) (heig : M *ᵥ v = μ • v) :
    ‖μ‖ = 1 := by
  have h1 := herm_inner_mulVec hM v v
  rw [heig] at h1
  have h2 : star (μ • v) ⬝ᵥ (μ • v) = (star μ * μ) * (star v ⬝ᵥ v) := by
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [h2] at h1
  have hne : star v ⬝ᵥ v ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    simp only [Complex.zero_re] at hre
    linarith [herm_inner_self_pos hv]
  have hmul : star μ * μ = 1 := by
    apply mul_right_cancel₀ hne
    simpa [one_mul] using h1
  have hns : Complex.normSq μ = 1 := by
    have hc := congrArg Complex.re hmul
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      ← Complex.normSq_eq_norm_sq, Complex.one_re] at hc
    exact hc
  have hsq : ‖μ‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
  nlinarith [norm_nonneg μ]

private theorem normalize_vec {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    ∃ u : Fin 3 → ℂ, (∃ c : ℂ, c ≠ 0 ∧ u = c • v) ∧ star u ⬝ᵥ u = 1 := by
  set r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (herm_inner_self_pos hv)
  let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  refine ⟨c • v, ⟨c, by simp [c, hr_pos.ne'], rfl⟩, ?_⟩
  have hre_eq : (star v ⬝ᵥ v) = (((star v ⬝ᵥ v).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [herm_inner_self_im]
  have hstar_c : star c = c := by simp [c]
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hstar_c]
  rw [hre_eq]
  have hsq : r * r = (star v ⬝ᵥ v).re := Real.mul_self_sqrt (herm_inner_self_pos hv).le
  have hcast : c * (c * ((star v ⬝ᵥ v).re : ℂ)) =
      (((r⁻¹ * (r⁻¹ * (star v ⬝ᵥ v).re)) : ℝ) : ℂ) := by
    simp only [c]; push_cast; ring
  rw [hcast, ← hsq]
  have h1 : r⁻¹ * (r⁻¹ * (r * r)) = 1 := by field_simp [hr_pos.ne']
  rw [h1, Complex.ofReal_one]

private theorem orth_invariant_of_eigenvector {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Mᴴ * M = 1)
    {μ : ℂ} {v w : Fin 3 → ℂ} (hv : v ≠ 0) (heig : M *ᵥ v = μ • v)
    (horth : star v ⬝ᵥ w = 0) :
    star v ⬝ᵥ (M *ᵥ w) = 0 := by
  have hμ_norm : ‖μ‖ = 1 := unitary_eigenvalue_norm hM hv heig
  have hμ_ne : star μ ≠ 0 := by
    intro hz
    have h0 : μ = 0 := star_eq_zero.mp hz
    rw [h0, norm_zero] at hμ_norm
    norm_num at hμ_norm
  have h1 := herm_inner_mulVec hM v w
  rw [heig, horth, star_smul, smul_dotProduct, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left hμ_ne

private theorem exists_unit_eigenvector_on_submodule {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : Mᴴ * M = 1) (W : Submodule ℂ (Fin 3 → ℂ))
    (hinv : ∀ w ∈ W, M *ᵥ w ∈ W) (hnt : Nontrivial W) :
    ∃ (μ : ℂ) (u : Fin 3 → ℂ), u ∈ W ∧ star u ⬝ᵥ u = 1 ∧ ‖μ‖ = 1 ∧ M *ᵥ u = μ • u := by
  let f : Module.End ℂ W := LinearMap.restrict M.mulVecLin (fun w hw => hinv w hw)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector
  have hv_ne : (v : Fin 3 → ℂ) ≠ 0 := by
    intro h0
    exact hv_eig.2 (Subtype.ext h0)
  have hMv : M *ᵥ (v : Fin 3 → ℂ) = μ • (v : Fin 3 → ℂ) := by
    have hfv : f v = μ • v := hv_eig.apply_eq_smul
    exact congrArg Subtype.val hfv
  obtain ⟨u, ⟨c, _, rfl⟩, hu_norm⟩ := normalize_vec hv_ne
  refine ⟨μ, c • (v : Fin 3 → ℂ), W.smul_mem c v.2, hu_norm,
    unitary_eigenvalue_norm hM hv_ne hMv, ?_⟩
  rw [Matrix.mulVec_smul, hMv, smul_comm]

private theorem exists_orthonormal_eigenbasis (U : SU3) :
    ∃ (μ : Fin 3 → ℂ) (v : Fin 3 → Fin 3 → ℂ),
      (∀ i j : Fin 3, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) ∧
      (∀ j : Fin 3, U.mat *ᵥ v j = μ j • v j) ∧
      (∀ j : Fin 3, ‖μ j‖ = 1) := by
  have hM : U.matᴴ * U.mat = 1 := U.conjTranspose_mul_self
  -- Step 1: First eigenvector on ⊤
  have hnt0 : Nontrivial (⊤ : Submodule ℂ (Fin 3 → ℂ)) :=
    ⟨⟨⟨![1, 0, 0], trivial⟩, ⟨0, trivial⟩, by
      intro h
      have h0 := congrArg (fun x : (⊤ : Submodule ℂ (Fin 3 → ℂ)) => x.1 0) h
      simp at h0⟩⟩
  obtain ⟨μ₁, v₁, _, hv₁_norm, hμ₁, heig₁⟩ :=
    exists_unit_eigenvector_on_submodule hM ⊤ (fun _ _ => trivial) hnt0
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0; rw [h0] at hv₁_norm; simp at hv₁_norm
  -- Step 2: Second eigenvector on v₁⊥
  let L₁ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => star v₁ ⬝ᵥ w
      map_add' := fun x y => dotProduct_add _ x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  let W₁ : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker L₁
  have hinv₁ : ∀ w ∈ W₁, U.mat *ᵥ w ∈ W₁ := fun w hw =>
    orth_invariant_of_eigenvector hM hv₁_ne heig₁ hw
  have hnt₁ : Nontrivial W₁ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L₁
    have hdom : Module.finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
    have hrng : Module.finrank ℂ (LinearMap.range L₁) ≤ 1 := by
      have hle := Submodule.finrank_le (LinearMap.range L₁)
      simpa using hle
    have hker_pos : 0 < Module.finrank ℂ W₁ := by dsimp [W₁]; omega
    exact Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨μ₂, v₂, hv₂_mem, hv₂_norm, hμ₂, heig₂⟩ :=
    exists_unit_eigenvector_on_submodule hM W₁ hinv₁ hnt₁
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0; rw [h0] at hv₂_norm; simp at hv₂_norm
  have horth₁₂ : star v₁ ⬝ᵥ v₂ = 0 := hv₂_mem
  -- Step 3: Third eigenvector on {v₁, v₂}⊥
  let L₂ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun w => ![star v₁ ⬝ᵥ w, star v₂ ⬝ᵥ w]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  let W₂ : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker L₂
  have hmem₂ : ∀ w : Fin 3 → ℂ, w ∈ W₂ ↔ star v₁ ⬝ᵥ w = 0 ∧ star v₂ ⬝ᵥ w = 0 := by
    intro w
    change L₂ w = 0 ↔ _
    constructor
    · intro h
      exact ⟨by simpa [L₂] using congrFun h 0, by simpa [L₂] using congrFun h 1⟩
    · rintro ⟨h1, h2⟩
      ext i; fin_cases i <;> simp [L₂, h1, h2]
  have hinv₂ : ∀ w ∈ W₂, U.mat *ᵥ w ∈ W₂ := by
    intro w hw
    rcases (hmem₂ w).mp hw with ⟨h1, h2⟩
    exact (hmem₂ _).mpr
      ⟨orth_invariant_of_eigenvector hM hv₁_ne heig₁ h1,
       orth_invariant_of_eigenvector hM hv₂_ne heig₂ h2⟩
  have hnt₂ : Nontrivial W₂ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L₂
    have hdom : Module.finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
    have hrng : Module.finrank ℂ (LinearMap.range L₂) ≤ 2 := by
      have hle := Submodule.finrank_le (LinearMap.range L₂)
      simpa [Module.finrank_fin_fun] using hle
    have hker_pos : 0 < Module.finrank ℂ W₂ := by dsimp [W₂]; omega
    exact Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨μ₃, v₃, hv₃_mem, hv₃_norm, hμ₃, heig₃⟩ :=
    exists_unit_eigenvector_on_submodule hM W₂ hinv₂ hnt₂
  rcases (hmem₂ v₃).mp hv₃_mem with ⟨horth₁₃, horth₂₃⟩
  have horth_symm : ∀ a b : Fin 3 → ℂ, star a ⬝ᵥ b = 0 → star b ⬝ᵥ a = 0 := by
    intro a b hab
    have hstar : star (star a ⬝ᵥ b) = 0 := by rw [hab, star_zero]
    rw [star_dotProduct, star_star] at hstar
    simpa [dotProduct_comm] using hstar
  refine ⟨![μ₁, μ₂, μ₃], ![v₁, v₂, v₃], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hv₁_norm, hv₂_norm, hv₃_norm, horth₁₂, horth₁₃, horth₂₃,
        horth_symm v₁ v₂ horth₁₂, horth_symm v₁ v₃ horth₁₃, horth_symm v₂ v₃ horth₂₃]
  · intro j
    fin_cases j <;> simp [heig₁, heig₂, heig₃]
  · intro j
    fin_cases j <;> simp [hμ₁, hμ₂, hμ₃]

private theorem exp_I_arg_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm (Complex.arg z : ℂ) Complex.I] at h
  exact h

/-- Elementary 3-step unitary diagonalization on `SU(3)`: every `U : SU3` is conjugate in `SU(3)`
to a diagonal maximal-torus element `su3Diag θ₁ θ₂`. -/
theorem SU3.exists_conj_su3Diag (U : SU3) :
    ∃ Q : SU3, ∃ θ₁ θ₂ : ℝ, Q * U * Q⁻¹ = su3Diag θ₁ θ₂ := by
  obtain ⟨μ, v, horth, heig, hμ_norm⟩ := exists_orthonormal_eigenbasis U
  let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => v j i
  have hV_unit : Vᴴ * V = 1 := by
    ext j k
    change (∑ i : Fin 3, star (v j i) * v k i) = (1 : Matrix (Fin 3) (Fin 3) ℂ) j k
    simpa [dotProduct, Matrix.one_apply] using horth j k
  have hV_det_norm : star V.det * V.det = 1 := by
    have hdet := congrArg Matrix.det hV_unit
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
    exact hdet
  let α : ℂ := star V.det
  have hα_mul : star α * α = 1 := by
    change star (star V.det) * star V.det = 1
    rw [star_star, mul_comm]
    exact hV_det_norm
  have hα_mem : α ∈ unitary ℂ := by
    rw [Unitary.mem_iff]
    exact ⟨hα_mul, by rw [mul_comm]; exact hα_mul⟩
  let Dα : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, α]
  have hDα_unit : Dαᴴ * Dα = 1 := by
    have hmem : Dα ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
      constructor
      · ext i
        fin_cases i
        · simp
        · simp
        · simpa [Complex.star_def] using hα_mul
      · ext i
        fin_cases i
        · simp
        · simp
        · simpa [Complex.star_def, mul_comm] using hα_mul
    simpa [star_eq_conjTranspose] using hmem.1
  let W : Matrix (Fin 3) (Fin 3) ℂ := V * Dα
  have hW_unit_l : Wᴴ * W = 1 := by
    calc
      Wᴴ * W = Dαᴴ * (Vᴴ * V) * Dα := by simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dαᴴ * Dα := by rw [hV_unit, Matrix.mul_one]
      _ = 1 := hDα_unit
  have hW_mem : W ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa [star_eq_conjTranspose] using hW_unit_l)
  have hW_det : W.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul, α]
    rw [mul_comm]
    exact hV_det_norm
  let Q : SU3 :=
    ⟨⟨Wᴴ, by
        rw [Matrix.mem_unitaryGroup_iff']
        simpa [star_eq_conjTranspose] using hW_mem.2⟩, by
      change Wᴴ.det = 1
      rw [Matrix.det_conjTranspose, hW_det, star_one]⟩
  have hMV : U.mat * V = V * Matrix.diagonal μ := by
    ext i j
    have hcol := congrFun (heig j) i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      V, Matrix.of_apply] at hcol ⊢
    rw [hcol]
    simp [Matrix.diagonal_apply, mul_comm]
  have hdiag : (Q * U * Q⁻¹).mat = Matrix.diagonal μ := by
    have hQ : Q.mat = Wᴴ := rfl
    have hQinv : (Q⁻¹).mat = W := by rw [SU3.mat_inv, hQ, Matrix.conjTranspose_conjTranspose]
    rw [SU3.mat_mul, SU3.mat_mul, hQ, hQinv]
    calc
      Wᴴ * U.mat * W = Dαᴴ * (Vᴴ * (U.mat * V)) * Dα := by
          simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dαᴴ * (Vᴴ * (V * Matrix.diagonal μ)) * Dα := by rw [hMV]
      _ = Dαᴴ * ((Vᴴ * V) * Matrix.diagonal μ) * Dα := by simp [Matrix.mul_assoc]
      _ = Dαᴴ * Matrix.diagonal μ * Dα := by rw [hV_unit, Matrix.one_mul]
      _ = Matrix.diagonal μ := by
          have hα2 : (starRingEnd ℂ) α * μ 2 * α = μ 2 := by
            simpa [Complex.star_def] using
              show star α * μ 2 * α = μ 2 by
                calc
                  star α * μ 2 * α = (star α * α) * μ 2 := by ring
                  _ = μ 2 := by rw [hα_mul, one_mul]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Dα, Matrix.mul_apply, Fin.sum_univ_three, hα2]
  have hprod_μ : μ 0 * μ 1 * μ 2 = 1 := by
    have hdet := congrArg Matrix.det hdiag
    rw [Matrix.det_diagonal, Fin.prod_univ_three, (Q * U * Q⁻¹).det_eq_one] at hdet
    exact hdet.symm
  let θ₁ : ℝ := Complex.arg (μ 0)
  let θ₂ : ℝ := Complex.arg (μ 1)
  have h0 : Complex.exp (Complex.I * (θ₁ : ℂ)) = μ 0 := exp_I_arg_of_norm_one (hμ_norm 0)
  have h1 : Complex.exp (Complex.I * (θ₂ : ℂ)) = μ 1 := exp_I_arg_of_norm_one (hμ_norm 1)
  have h2 : Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) = μ 2 := by
    have hexp_prod :
        Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) *
          Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hsum : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) +
          -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = 0 := by ring
      rw [hsum, Complex.exp_zero]
    rw [h0, h1] at hexp_prod
    have hne : μ 0 * μ 1 ≠ 0 := by
      intro hz
      have h0' : μ 0 * μ 1 * μ 2 = 0 := by rw [hz, zero_mul]
      rw [hprod_μ] at h0'
      exact one_ne_zero h0'
    exact mul_left_cancel₀ hne (hexp_prod.trans hprod_μ.symm)
  refine ⟨Q, θ₁, θ₂, ?_⟩
  apply SU3.ext
  rw [hdiag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su3Diag, SU3.mat, h0, h1]
  simpa [neg_mul] using h2.symm

/-! ### Matrix Steiner Deltoid Forward Bound and Converse Surjectivity -/

theorem SU3.deltoidPoly_nonneg (U : SU3) :
    0 ≤ su3DeltoidPoly (U.mat.trace / 3).re (U.mat.trace / 3).im := by
  obtain ⟨Q, θ₁, θ₂, hQ⟩ := U.exists_conj_su3Diag
  have htr : U.mat.trace / 3 = su3CharTrace θ₁ θ₂ := by
    rw [← SU3.trace_conj Q U, hQ, su3Diag_trace_div_three]
  rw [htr]
  exact su3DeltoidPoly_nonneg θ₁ θ₂

theorem SU3.trace_div_three_norm_sq_le_one (U : SU3) :
    (U.mat.trace / 3).re ^ 2 + (U.mat.trace / 3).im ^ 2 ≤ 1 := by
  obtain ⟨Q, θ₁, θ₂, hQ⟩ := U.exists_conj_su3Diag
  have htr : U.mat.trace / 3 = su3CharTrace θ₁ θ₂ := by
    rw [← SU3.trace_conj Q U, hQ, su3Diag_trace_div_three]
  rw [htr]
  have hn1 : ‖Complex.exp (Complex.I * (θ₁ : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I (θ₁ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I θ₁
  have hn2 : ‖Complex.exp (Complex.I * (θ₂ : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I (θ₂ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I θ₂
  have hn3 : ‖Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))‖ = 1 := by
    have harg : -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I (-(θ₁ + θ₂))
  have hnorm_le : ‖su3CharTrace θ₁ θ₂‖ ≤ 1 := by
    unfold su3CharTrace
    rw [norm_mul]
    have hc : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    rw [hc]
    have hsum :
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
            Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))‖ ≤ 3 := by
      calc
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
            Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))‖
            ≤ ‖Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ))‖ +
                ‖Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))‖ := norm_add_le _ _
        _ ≤ ‖Complex.exp (Complex.I * (θ₁ : ℂ))‖ + ‖Complex.exp (Complex.I * (θ₂ : ℂ))‖ +
              ‖Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))‖ := by
              linarith [norm_add_le (Complex.exp (Complex.I * (θ₁ : ℂ)))
                (Complex.exp (Complex.I * (θ₂ : ℂ)))]
        _ = 3 := by rw [hn1, hn2, hn3]; norm_num
    linarith
  have hsq : Complex.normSq (su3CharTrace θ₁ θ₂) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (su3CharTrace θ₁ θ₂)]
  simpa [Complex.normSq_apply, sq] using hsq

private theorem cubic_discriminant_eq_deltoid (w z₁ z₂ z₃ : ℂ)
    (he1 : z₁ + z₂ + z₃ = 3 * w) (he2 : z₁ * z₂ + z₂ * z₃ + z₃ * z₁ = 3 * star w)
    (he3 : z₁ * z₂ * z₃ = 1) :
    -((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) ^ 2 =
      ((27 * su3DeltoidPoly w.re w.im : ℝ) : ℂ) := by
  have hpoly :
      (z₁ - z₂) ^ 2 * (z₂ - z₃) ^ 2 * (z₃ - z₁) ^ 2 -
        ((z₁ + z₂ + z₃) ^ 2 * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) ^ 2 -
          4 * (z₁ + z₂ + z₃) ^ 3 * (z₁ * z₂ * z₃) -
          4 * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) ^ 3 +
          18 * (z₁ + z₂ + z₃) * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) * (z₁ * z₂ * z₃) -
          27 * (z₁ * z₂ * z₃) ^ 2) = 0 := by ring
  rw [he1, he2, he3] at hpoly
  have hsq : ((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) ^ 2 =
      (z₁ - z₂) ^ 2 * (z₂ - z₃) ^ 2 * (z₃ - z₁) ^ 2 := by ring
  set x : ℝ := w.re
  set y : ℝ := w.im
  have hw : w = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hstar : star w = (x : ℂ) - (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [x, y]
  have hdisc :
      -((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) ^ 2 =
        -((3 * w) ^ 2 * (3 * star w) ^ 2 - 4 * (3 * w) ^ 3 * 1 -
          4 * (3 * star w) ^ 3 + 18 * (3 * w) * (3 * star w) * 1 - 27 * 1 ^ 2) := by
    rw [hsq]
    linear_combination -hpoly
  conv_lhs => rw [hdisc, hstar, hw]
  unfold su3DeltoidPoly
  push_cast
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  ring_nf
  simp only [hi2, hi4]
  ring

private theorem neg_disc_lt_zero_of_recip_pair {z₁ z₂ z₃ : ℂ}
    (hprod : z₁ * z₂ * z₃ = 1) (hnorm : ‖z₁‖ ≠ 1) (hpair : z₂ = (star z₁)⁻¹) :
    (-((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) ^ 2).re < 0 := by
  have hz1_ne : z₁ ≠ 0 := by
    intro hz; rw [hz, zero_mul, zero_mul] at hprod; exact zero_ne_one hprod
  set r : ℝ := ‖z₁‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz1_ne
  have hr_ne : r ≠ 1 := hnorm
  set u : ℂ := z₁ / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hu_ne : u ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hu_norm; norm_num at hu_norm
  have hu_star : star u = u⁻¹ := by
    have hmul : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hu_norm]; simp
    exact eq_inv_of_mul_eq_one_right hmul
  have hz1_eq : z₁ = (r : ℂ) * u := by
    dsimp [u]
    field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
  have hz2_eq : z₂ = ((r⁻¹ : ℝ) : ℂ) * u := by
    rw [hpair, hz1_eq, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      hu_star, mul_inv, inv_inv, Complex.ofReal_inv, mul_comm]
  have hz3_eq : z₃ = (u ^ 2)⁻¹ := by
    have h12 : z₁ * z₂ = u ^ 2 := by
      rw [hz1_eq, hz2_eq]
      have hrr : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one]
      calc
        (r : ℂ) * u * (((r⁻¹ : ℝ) : ℂ) * u) = ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * u ^ 2 := by ring
        _ = u ^ 2 := by rw [hrr, one_mul]
    rw [h12] at hprod
    exact eq_inv_of_mul_eq_one_right hprod
  have hreal_u3 : u ^ 3 + (u ^ 3)⁻¹ = ((2 * (u ^ 3).re : ℝ) : ℂ) := by
    set z : ℂ := u ^ 3
    have hstar3 : z⁻¹ = star z := by
      change (u ^ 3)⁻¹ = star (u ^ 3)
      rw [star_pow, hu_star, inv_pow]
    rw [hstar3, Complex.star_def]
    apply Complex.ext <;> simp [two_mul]
  let d : ℝ := -(r - r⁻¹) * (2 * (u ^ 3).re - (r + r⁻¹))
  have hD_eq : (z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁) = (d : ℂ) := by
    rw [hz1_eq, hz2_eq, hz3_eq]
    have hd_cast : (d : ℂ) =
        -((r : ℂ) - (r : ℂ)⁻¹) * ((u ^ 3 + (u ^ 3)⁻¹) - ((r : ℂ) + (r : ℂ)⁻¹)) := by
      dsimp [d]
      rw [hreal_u3]
      push_cast
      ring
    rw [hd_cast, Complex.ofReal_inv]
    have hne_r : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hu_ne, hne_r]
    ring
  have hd_ne : d ≠ 0 := by
    have hsub_ne : r - r⁻¹ ≠ 0 := by
      intro hz
      have hsq : r ^ 2 = 1 := by
        have h1 : r = r⁻¹ := sub_eq_zero.mp hz
        calc r ^ 2 = r * r := sq r
          _ = r * r⁻¹ := by rw [← h1]
          _ = 1 := mul_inv_cancel₀ hr_pos.ne'
      have h1 : (r - 1) * (r + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact hr_ne (sub_eq_zero.mp h)
      · linarith
    have hre_le : (u ^ 3).re ≤ 1 := by
      have h1 := Complex.re_le_norm (u ^ 3)
      rw [norm_pow, hu_norm, one_pow] at h1
      exact h1
    have hgt2 : 2 < r + r⁻¹ := by
      have hpos : 0 < (r - 1) ^ 2 / r := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr_ne)) hr_pos
      have heq : (r - 1) ^ 2 / r = r + r⁻¹ - 2 := by field_simp [hr_pos.ne']; ring
      linarith
    have hfac2_ne : 2 * (u ^ 3).re - (r + r⁻¹) ≠ 0 := by linarith
    exact mul_ne_zero (neg_ne_zero.mpr hsub_ne) hfac2_ne
  rw [hD_eq]
  have hre : (-((d : ℂ) ^ 2)).re = -(d ^ 2) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re]
  rw [hre]
  have hpos : 0 < d ^ 2 := sq_pos_of_ne_zero hd_ne
  linarith

/-- Converse deltoid surjectivity onto the maximal torus: every `(x, y)` with
`0 ≤ su3DeltoidPoly x y` is the normalized trace `su3CharTrace θ₁ θ₂` of a diagonal `SU(3)`
matrix (in particular `x² + y² ≤ 1` is forced automatically). -/
theorem exists_su3CharTrace_of_deltoid {x y : ℝ} (hD : 0 ≤ su3DeltoidPoly x y) :
    ∃ θ₁ θ₂ : ℝ, su3CharTrace θ₁ θ₂ = ⟨x, y⟩ := by
  let w : ℂ := ⟨x, y⟩
  let P : Polynomial ℂ := X ^ 3 - C (3 * w) * X ^ 2 + C (3 * star w) * X - 1
  have hdeg : P.natDegree = 3 := by
    dsimp [P]
    compute_degree!
  have hmonic : P.Monic := by
    dsimp [P]
    monicity!
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = 3 := by
    rw [← hsplits.natDegree_eq_card_roots, hdeg]
  obtain ⟨z₁, z₂, z₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hfac : P = (X - C z₁) * (X - C z₂) * (X - C z₃) := by
    have hprod := hsplits.eq_prod_roots_of_monic hmonic
    rw [hroots] at hprod
    simpa [mul_assoc] using hprod
  have hfac_exp :
      (X - C z₁) * (X - C z₂) * (X - C z₃) =
        X ^ 3 - C (z₁ + z₂ + z₃) * X ^ 2 + C (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) * X -
          C (z₁ * z₂ * z₃) := by
    simp only [map_add, map_mul]
    ring
  have hP_eq :
      X ^ 3 - C (3 * w) * X ^ 2 + C (3 * star w) * X - C (1 : ℂ) =
        X ^ 3 - C (z₁ + z₂ + z₃) * X ^ 2 + C (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) * X -
          C (z₁ * z₂ * z₃) := by
    simpa [P, hfac_exp] using hfac
  have hcoeff_poly : ∀ (a b c : ℂ),
      (X ^ 3 - C a * X ^ 2 + C b * X - C c).coeff 2 = -a ∧
      (X ^ 3 - C a * X ^ 2 + C b * X - C c).coeff 1 = b ∧
      (X ^ 3 - C a * X ^ 2 + C b * X - C c).coeff 0 = -c := by
    intro a b c
    refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_X_pow]
  have he1 : z₁ + z₂ + z₃ = 3 * w := by
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff 2) hP_eq
    rw [(hcoeff_poly _ _ _).1, (hcoeff_poly _ _ _).1] at hc
    exact neg_inj.mp hc.symm
  have he2 : z₁ * z₂ + z₂ * z₃ + z₃ * z₁ = 3 * star w := by
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) hP_eq
    rw [(hcoeff_poly _ _ _).2.1, (hcoeff_poly _ _ _).2.1] at hc
    exact hc.symm
  have he3 : z₁ * z₂ * z₃ = 1 := by
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff 0) hP_eq
    rw [(hcoeff_poly _ _ _).2.2, (hcoeff_poly _ _ _).2.2] at hc
    exact neg_inj.mp hc.symm
  have hdisc_re : (-((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) ^ 2).re = 27 * su3DeltoidPoly x y := by
    have hd := cubic_discriminant_eq_deltoid w z₁ z₂ z₃ he1 he2 he3
    have hre := congrArg Complex.re hd
    simpa [w] using hre
  have hrecip_root : ∀ z : ℂ, z ≠ 0 → P.eval z = 0 → P.eval (star z)⁻¹ = 0 := by
    intro z hz hPz
    have hstar_ne : star z ≠ 0 := by simpa using hz
    have heval : P.eval (star z)⁻¹ = -((star z)⁻¹) ^ 3 * star (P.eval z) := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        star_sub, star_add, star_mul, star_pow, star_one, star_star]
      have hc3 : star (3 : ℂ) = 3 := by simp
      rw [hc3]
      field_simp [hstar_ne]
      ring
    rw [heval, hPz, star_zero, mul_zero]
  have hnorm_all : ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ∧ ‖z₃‖ = 1 := by
    have hnorm_of : ∀ a b c : ℂ,
        a * b * c = 1 →
        (∀ u : ℂ, P.eval u = (u - a) * (u - b) * (u - c)) →
        (-((a - b) * (b - c) * (c - a)) ^ 2).re = 27 * su3DeltoidPoly x y →
        ‖a‖ = 1 := by
      intro a b c hprod heval_fac hdisc_abc
      by_contra hne
      have ha_ne : a ≠ 0 := by
        intro hz; rw [hz, zero_mul, zero_mul] at hprod; exact zero_ne_one hprod
      have hPa : P.eval a = 0 := by rw [heval_fac]; ring
      have hPr := hrecip_root a ha_ne hPa
      rw [heval_fac] at hPr
      have hneq_a : (star a)⁻¹ - a ≠ 0 := by
        intro hz
        have h1 : (star a)⁻¹ = a := sub_eq_zero.mp hz
        have hmul : star a * a = 1 := by
          calc
            star a * a = star a * (star a)⁻¹ := by rw [h1]
            _ = 1 := mul_inv_cancel₀ (star_ne_zero.mpr ha_ne)
        have hns : Complex.normSq a = 1 := by
          have hc := congrArg Complex.re hmul
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            ← Complex.normSq_eq_norm_sq, Complex.one_re] at hc
          exact hc
        have hsq : ‖a‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
        exact hne (by nlinarith [norm_nonneg a])
      rcases mul_eq_zero.mp hPr with h12 | hc
      · rcases mul_eq_zero.mp h12 with ha' | hb'
        · exact hneq_a ha'
        · have hb : b = (star a)⁻¹ := (sub_eq_zero.mp hb').symm
          have hlt := neg_disc_lt_zero_of_recip_pair hprod hne hb
          linarith
      · have hc' : c = (star a)⁻¹ := (sub_eq_zero.mp hc).symm
        have hprod' : a * c * b = 1 := by linear_combination hprod
        have hlt := neg_disc_lt_zero_of_recip_pair hprod' hne hc'
        have hsymm : ((a - c) * (c - b) * (b - a)) ^ 2 =
            ((a - b) * (b - c) * (c - a)) ^ 2 := by ring
        rw [hsymm] at hlt
        linarith
    have heval_base : ∀ u : ℂ, P.eval u = (u - z₁) * (u - z₂) * (u - z₃) := by
      intro u
      rw [hfac]
      simp
    refine ⟨hnorm_of z₁ z₂ z₃ he3 heval_base hdisc_re,
      hnorm_of z₂ z₃ z₁ (by linear_combination he3)
        (fun u => by rw [heval_base]; ring)
        (by rw [show ((z₂ - z₃) * (z₃ - z₁) * (z₁ - z₂)) ^ 2 =
              ((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) ^ 2 by ring]; exact hdisc_re),
      hnorm_of z₃ z₁ z₂ (by linear_combination he3)
        (fun u => by rw [heval_base]; ring)
        (by rw [show ((z₃ - z₁) * (z₁ - z₂) * (z₂ - z₃)) ^ 2 =
              ((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) ^ 2 by ring]; exact hdisc_re)⟩
  rcases hnorm_all with ⟨hn1, hn2, _⟩
  let θ₁ : ℝ := Complex.arg z₁
  let θ₂ : ℝ := Complex.arg z₂
  have hz1 : Complex.exp (Complex.I * (θ₁ : ℂ)) = z₁ := exp_I_arg_of_norm_one hn1
  have hz2 : Complex.exp (Complex.I * (θ₂ : ℂ)) = z₂ := exp_I_arg_of_norm_one hn2
  have hz3 : Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) = z₃ := by
    have hexp_prod :
        Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) *
          Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hsum : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) +
          -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = 0 := by ring
      rw [hsum, Complex.exp_zero]
    rw [hz1, hz2] at hexp_prod
    have hne : z₁ * z₂ ≠ 0 := by
      intro hz; rw [hz, zero_mul] at he3; exact zero_ne_one he3
    exact mul_left_cancel₀ hne (hexp_prod.trans he3.symm)
  refine ⟨θ₁, θ₂, ?_⟩
  unfold su3CharTrace
  rw [hz1, hz2, hz3, he1]
  ring

/-- Converse matrix deltoid surjectivity onto `{D(x, y) ≥ 0}` in `SU(3)`. -/
theorem exists_su3_trace_of_deltoid {x y : ℝ} (hD : 0 ≤ su3DeltoidPoly x y) :
    ∃ U : SU3, U.mat.trace / 3 = ⟨x, y⟩ := by
  obtain ⟨θ₁, θ₂, hθ⟩ := exists_su3CharTrace_of_deltoid hD
  exact ⟨su3Diag θ₁ θ₂, by rw [su3Diag_trace_div_three, hθ]⟩

/-- Complete matrix characterization of the closed Steiner deltoid `{D(x, y) ≥ 0, x² + y² ≤ 1}`. -/
theorem exists_su3_trace_iff_deltoid (x y : ℝ) :
    (∃ U : SU3, U.mat.trace / 3 = ⟨x, y⟩) ↔
      x ^ 2 + y ^ 2 ≤ 1 ∧ 0 ≤ su3DeltoidPoly x y := by
  constructor
  · rintro ⟨U, hU⟩
    have hnorm := U.trace_div_three_norm_sq_le_one
    have hD := U.deltoidPoly_nonneg
    rw [hU] at hnorm hD
    exact ⟨hnorm, hD⟩
  · rintro ⟨_, hD⟩
    exact exists_su3_trace_of_deltoid hD

/-! ### Matrix Class Functions `su3MatChar (p q : ℕ) (U : SU3)` -/

/-- Complete homogeneous symmetric polynomial `h_k(z₁, z₂, z₃)` in elementary symmetric traces
`e₁ = Tr U`, `e₂ = Tr(U⁻¹)`, with `e₃ = det U = 1`. -/
def su3HomPoly : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, e₁, _ => e₁
  | 2, e₁, e₂ => e₁ ^ 2 - e₂
  | k + 3, e₁, e₂ =>
    e₁ * su3HomPoly (k + 2) e₁ e₂ - e₂ * su3HomPoly (k + 1) e₁ e₂ + su3HomPoly k e₁ e₂

/-- Complete homogeneous symmetric class function `h_k(U)` on `SU(3)`. -/
noncomputable def su3MatSym (k : ℕ) (U : SU3) : ℂ :=
  su3HomPoly k U.mat.trace (star U.mat.trace)

/-- Matrix `SU(3)` irrep class function
`χ_{p,q}(U) = h_p(U) h_q(U⁻¹) - h_{p-1}(U) h_{q-1}(U⁻¹)` (with `h_{-1} = 0`). -/
noncomputable def su3MatChar : ℕ → ℕ → SU3 → ℂ
  | 0, q, U => su3MatSym q U⁻¹
  | p + 1, 0, U => su3MatSym (p + 1) U
  | p + 1, q + 1, U =>
    su3MatSym (p + 1) U * su3MatSym (q + 1) U⁻¹ - su3MatSym p U * su3MatSym q U⁻¹

theorem su3MatSym_conj (k : ℕ) (Q U : SU3) :
    su3MatSym k (Q * U * Q⁻¹) = su3MatSym k U := by
  simp only [su3MatSym, SU3.trace_conj]

theorem su3MatChar_conj (p q : ℕ) (Q U : SU3) :
    su3MatChar p q (Q * U * Q⁻¹) = su3MatChar p q U := by
  cases p with
  | zero =>
    have hinv : (Q * U * Q⁻¹)⁻¹ = Q * U⁻¹ * Q⁻¹ := by group
    simp only [su3MatChar, hinv, su3MatSym_conj]
  | succ p =>
    cases q with
    | zero => simp only [su3MatChar, su3MatSym_conj]
    | succ q =>
      have hinv : (Q * U * Q⁻¹)⁻¹ = Q * U⁻¹ * Q⁻¹ := by group
      simp only [su3MatChar, hinv, su3MatSym_conj]

@[simp]
theorem su3MatChar_zero_zero (U : SU3) : su3MatChar 0 0 U = 1 := rfl

@[simp]
theorem su3MatChar_one_zero (U : SU3) : su3MatChar 1 0 U = U.mat.trace := rfl

@[simp]
theorem su3MatChar_zero_one (U : SU3) : su3MatChar 0 1 U = star U.mat.trace := by
  simp [su3MatChar, su3MatSym, su3HomPoly]

private theorem continuous_su3HomPoly (k : ℕ) {f g : SU3 → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun U : SU3 => su3HomPoly k (f U) (g U)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact continuous_const
    | 1 => exact hf
    | 2 => exact (hf.pow 2).sub hg
    | m + 3 =>
      simp only [su3HomPoly]
      exact ((hf.mul (ih (m + 2) (by omega))).sub (hg.mul (ih (m + 1) (by omega)))).add
        (ih m (by omega))

theorem continuous_su3MatSym (k : ℕ) : Continuous (su3MatSym k) :=
  continuous_su3HomPoly k SU3.continuous_trace (continuous_star.comp SU3.continuous_trace)

theorem continuous_su3MatSym_inv (k : ℕ) : Continuous (fun U : SU3 => su3MatSym k U⁻¹) := by
  have heq : (fun U : SU3 => su3MatSym k U⁻¹) =
      fun U : SU3 => su3HomPoly k (star U.mat.trace) U.mat.trace := by
    ext U
    simp [su3MatSym]
  rw [heq]
  exact continuous_su3HomPoly k (continuous_star.comp SU3.continuous_trace) SU3.continuous_trace

theorem continuous_su3MatChar (p q : ℕ) : Continuous (su3MatChar p q) := by
  cases p with
  | zero => exact continuous_su3MatSym_inv q
  | succ p =>
    cases q with
    | zero => exact continuous_su3MatSym (p + 1)
    | succ q =>
      exact ((continuous_su3MatSym (p + 1)).mul (continuous_su3MatSym_inv (q + 1))).sub
        ((continuous_su3MatSym p).mul (continuous_su3MatSym_inv q))

private theorem su3HomPoly_mul_altPolyRing (k : ℕ) {z₁ z₂ z₃ : ℂ} (hprod : z₁ * z₂ * z₃ = 1) :
    su3HomPoly k (z₁ + z₂ + z₃) (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) * altPolyRing 2 1 0 z₁ z₂ z₃ =
      altPolyRing (k + 2) 1 0 z₁ z₂ z₃ := by
  set e₁ : ℂ := z₁ + z₂ + z₃
  set e₂ : ℂ := z₁ * z₂ + z₂ * z₃ + z₃ * z₁
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [su3HomPoly]
    | 1 => simp only [su3HomPoly, e₁, altPolyRing]; ring
    | 2 => simp only [su3HomPoly, e₁, e₂, altPolyRing]; ring
    | m + 3 =>
      have hrec : ∀ z : ℂ, (z = z₁ ∨ z = z₂ ∨ z = z₃) →
          z ^ (m + 5) = e₁ * z ^ (m + 4) - e₂ * z ^ (m + 3) + z ^ (m + 2) := by
        intro z hz
        have hcubic : z ^ 3 - e₁ * z ^ 2 + e₂ * z - 1 = 0 := by
          have hfac : (z - z₁) * (z - z₂) * (z - z₃) = 0 := by
            rcases hz with rfl | rfl | rfl <;> ring
          have hexp : (z - z₁) * (z - z₂) * (z - z₃) =
              z ^ 3 - e₁ * z ^ 2 + e₂ * z - z₁ * z₂ * z₃ := by
            dsimp [e₁, e₂]; ring
          rw [hexp, hprod] at hfac
          exact hfac
        have hmul : z ^ (m + 2) * (z ^ 3 - e₁ * z ^ 2 + e₂ * z - 1) = 0 := by
          rw [hcubic, mul_zero]
        have hpow5 : z ^ (m + 5) = z ^ (m + 2) * z ^ 3 := by rw [← pow_add]
        have hpow4 : z ^ (m + 4) = z ^ (m + 2) * z ^ 2 := by rw [← pow_add]
        have hpow3 : z ^ (m + 3) = z ^ (m + 2) * z := by rw [← pow_succ]
        rw [hpow5, hpow4, hpow3]
        linear_combination hmul
      simp only [su3HomPoly]
      calc
        (e₁ * su3HomPoly (m + 2) e₁ e₂ - e₂ * su3HomPoly (m + 1) e₁ e₂ + su3HomPoly m e₁ e₂) *
            altPolyRing 2 1 0 z₁ z₂ z₃
            = e₁ * (su3HomPoly (m + 2) e₁ e₂ * altPolyRing 2 1 0 z₁ z₂ z₃) -
                e₂ * (su3HomPoly (m + 1) e₁ e₂ * altPolyRing 2 1 0 z₁ z₂ z₃) +
                su3HomPoly m e₁ e₂ * altPolyRing 2 1 0 z₁ z₂ z₃ := by ring
        _ = e₁ * altPolyRing (m + 4) 1 0 z₁ z₂ z₃ -
              e₂ * altPolyRing (m + 3) 1 0 z₁ z₂ z₃ +
              altPolyRing (m + 2) 1 0 z₁ z₂ z₃ := by
              rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
        _ = altPolyRing (m + 5) 1 0 z₁ z₂ z₃ := by
              unfold altPolyRing
              rw [hrec z₁ (Or.inl rfl), hrec z₂ (Or.inr (Or.inl rfl)),
                hrec z₃ (Or.inr (Or.inr rfl))]
              ring

private theorem altPolyRing_inv_eq (q : ℕ) {z₁ z₂ z₃ : ℂ} (hprod : z₁ * z₂ * z₃ = 1) :
    altPolyRing (q + 2) 1 0 z₁⁻¹ z₂⁻¹ z₃⁻¹ = -altPolyRing (q + 2) (q + 1) 0 z₁ z₂ z₃ := by
  have hz1 : z₁⁻¹ = z₂ * z₃ := eq_inv_of_mul_eq_one_right (by linear_combination hprod) |>.symm
  have hz2 : z₂⁻¹ = z₃ * z₁ := eq_inv_of_mul_eq_one_right (by linear_combination hprod) |>.symm
  have hz3 : z₃⁻¹ = z₁ * z₂ := eq_inv_of_mul_eq_one_right (by linear_combination hprod) |>.symm
  have hterm : ∀ a b c : ℂ, a * b * c = 1 →
      (b * c) ^ (q + 2) * (c * a) = c ^ (q + 2) * b ^ (q + 1) := by
    intro a b c habc
    have hq1 : (b * c) ^ (q + 2) = (b * c) * (b * c) ^ (q + 1) := by
      rw [← pow_succ']
    rw [hq1, mul_pow]
    calc
      b * c * (b ^ (q + 1) * c ^ (q + 1)) * (c * a)
          = (a * b * c) * (c ^ (q + 1) * c * b ^ (q + 1)) := by ring
      _ = c ^ (q + 2) * b ^ (q + 1) := by rw [habc, one_mul, ← pow_succ]
  unfold altPolyRing
  simp only [pow_zero, pow_one, mul_one, hz1, hz2, hz3]
  have h12 := hterm z₁ z₂ z₃ hprod
  have h13 : (z₂ * z₃) ^ (q + 2) * (z₁ * z₂) = z₂ ^ (q + 2) * z₃ ^ (q + 1) := by
    simpa [mul_comm] using hterm z₁ z₃ z₂ (by linear_combination hprod)
  have h21 : (z₃ * z₁) ^ (q + 2) * (z₂ * z₃) = z₃ ^ (q + 2) * z₁ ^ (q + 1) := by
    simpa [mul_comm] using hterm z₂ z₁ z₃ (by linear_combination hprod)
  have h23 := hterm z₂ z₃ z₁ (by linear_combination hprod)
  have h31 := hterm z₃ z₁ z₂ (by linear_combination hprod)
  have h32 : (z₁ * z₂) ^ (q + 2) * (z₃ * z₁) = z₁ ^ (q + 2) * z₂ ^ (q + 1) := by
    simpa [mul_comm] using hterm z₃ z₂ z₁ (by linear_combination hprod)
  rw [h12, h13, h21, h23, h31, h32]
  ring

private theorem su3HomPoly_inv_mul_altPolyRing (q : ℕ) {z₁ z₂ z₃ : ℂ} (hprod : z₁ * z₂ * z₃ = 1) :
    su3HomPoly q (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) (z₁ + z₂ + z₃) * altPolyRing 2 1 0 z₁ z₂ z₃ =
      altPolyRing (q + 2) (q + 1) 0 z₁ z₂ z₃ := by
  have hz1 : z₁⁻¹ = z₂ * z₃ := (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
  have hz2 : z₂⁻¹ = z₃ * z₁ := (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
  have hz3 : z₃⁻¹ = z₁ * z₂ := (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
  have hprod_inv : z₁⁻¹ * z₂⁻¹ * z₃⁻¹ = 1 := by
    rw [← mul_inv, ← mul_inv, hprod, inv_one]
  have he1_inv : z₁⁻¹ + z₂⁻¹ + z₃⁻¹ = z₁ * z₂ + z₂ * z₃ + z₃ * z₁ := by
    rw [hz1, hz2, hz3]; ring
  have he2_inv : z₁⁻¹ * z₂⁻¹ + z₂⁻¹ * z₃⁻¹ + z₃⁻¹ * z₁⁻¹ = z₁ + z₂ + z₃ := by
    rw [hz1, hz2, hz3]
    calc
      z₂ * z₃ * (z₃ * z₁) + z₃ * z₁ * (z₁ * z₂) + z₁ * z₂ * (z₂ * z₃)
          = (z₁ * z₂ * z₃) * (z₁ + z₂ + z₃) := by ring
      _ = z₁ + z₂ + z₃ := by rw [hprod, one_mul]
  have hmain := su3HomPoly_mul_altPolyRing q hprod_inv
  rw [he1_inv, he2_inv, altPolyRing_inv_eq q hprod, altPolyRing_inv_eq 0 hprod] at hmain
  have h0 : altPolyRing 2 1 0 z₁ z₂ z₃ = altPolyRing (0 + 2) (0 + 1) 0 z₁ z₂ z₃ := rfl
  rw [← h0] at hmain
  linear_combination -hmain

private theorem altPolyRing_two_by_two (p q : ℕ) (z₁ z₂ z₃ : ℂ) :
    altPolyRing (p + 2) 1 0 z₁ z₂ z₃ * altPolyRing (q + 2) (q + 1) 0 z₁ z₂ z₃ -
      z₁ * z₂ * z₃ *
        (altPolyRing (p + 1) 1 0 z₁ z₂ z₃ * altPolyRing (q + 1) q 0 z₁ z₂ z₃) =
      altPolyRing (p + q + 2) (q + 1) 0 z₁ z₂ z₃ * altPolyRing 2 1 0 z₁ z₂ z₃ := by
  set A₁ : ℂ := z₁ ^ (p + 1)
  set A₂ : ℂ := z₂ ^ (p + 1)
  set A₃ : ℂ := z₃ ^ (p + 1)
  set B₁ : ℂ := z₁ ^ q
  set B₂ : ℂ := z₂ ^ q
  set B₃ : ℂ := z₃ ^ q
  have hp1 : z₁ ^ (p + 2) = z₁ * A₁ := by rw [pow_succ']
  have hp2 : z₂ ^ (p + 2) = z₂ * A₂ := by rw [pow_succ']
  have hp3 : z₃ ^ (p + 2) = z₃ * A₃ := by rw [pow_succ']
  have hq1 : z₁ ^ (q + 1) = z₁ * B₁ := by rw [pow_succ']
  have hq2 : z₂ ^ (q + 1) = z₂ * B₂ := by rw [pow_succ']
  have hq3 : z₃ ^ (q + 1) = z₃ * B₃ := by rw [pow_succ']
  have hq1' : z₁ ^ (q + 2) = z₁ ^ 2 * B₁ := by rw [pow_succ', hq1]; ring
  have hq2' : z₂ ^ (q + 2) = z₂ ^ 2 * B₂ := by rw [pow_succ', hq2]; ring
  have hq3' : z₃ ^ (q + 2) = z₃ ^ 2 * B₃ := by rw [pow_succ', hq3]; ring
  have hpq1 : z₁ ^ (p + q + 2) = z₁ * A₁ * B₁ := by
    rw [show p + q + 2 = (p + 1) + q + 1 by omega, pow_succ', pow_add]; ring
  have hpq2 : z₂ ^ (p + q + 2) = z₂ * A₂ * B₂ := by
    rw [show p + q + 2 = (p + 1) + q + 1 by omega, pow_succ', pow_add]; ring
  have hpq3 : z₃ ^ (p + q + 2) = z₃ * A₃ * B₃ := by
    rw [show p + q + 2 = (p + 1) + q + 1 by omega, pow_succ', pow_add]; ring
  unfold altPolyRing
  simp only [pow_zero, pow_one, mul_one, hp1, hp2, hp3, hq1, hq2, hq3, hq1', hq2', hq3',
    hpq1, hpq2, hpq3]
  change (z₁ * A₁ * z₂ - z₁ * A₁ * z₃ - z₂ * A₂ * z₁ + z₂ * A₂ * z₃ + z₃ * A₃ * z₁ -
      z₃ * A₃ * z₂) *
      (z₁ ^ 2 * B₁ * (z₂ * B₂) - z₁ ^ 2 * B₁ * (z₃ * B₃) - z₂ ^ 2 * B₂ * (z₁ * B₁) +
        z₂ ^ 2 * B₂ * (z₃ * B₃) + z₃ ^ 2 * B₃ * (z₁ * B₁) - z₃ ^ 2 * B₃ * (z₂ * B₂)) -
      z₁ * z₂ * z₃ *
        ((A₁ * z₂ - A₁ * z₃ - A₂ * z₁ + A₂ * z₃ + A₃ * z₁ - A₃ * z₂) *
          (z₁ * B₁ * B₂ - z₁ * B₁ * B₃ - z₂ * B₂ * B₁ + z₂ * B₂ * B₃ + z₃ * B₃ * B₁ -
            z₃ * B₃ * B₂)) =
    (z₁ * A₁ * B₁ * (z₂ * B₂) - z₁ * A₁ * B₁ * (z₃ * B₃) - z₂ * A₂ * B₂ * (z₁ * B₁) +
      z₂ * A₂ * B₂ * (z₃ * B₃) + z₃ * A₃ * B₃ * (z₁ * B₁) - z₃ * A₃ * B₃ * (z₂ * B₂)) *
      (z₁ ^ 2 * z₂ - z₁ ^ 2 * z₃ - z₂ ^ 2 * z₁ + z₂ ^ 2 * z₃ + z₃ ^ 2 * z₁ - z₃ ^ 2 * z₂)
  ring

/-- Matrix class functions agree identically with the Weyl characters on the maximal torus. -/
theorem su3MatChar_su3Diag (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3MatChar p q (su3Diag θ₁ θ₂) = su3Char p q θ₁ θ₂ := by
  refine eq_of_mul_altPoly_eq
    (f := fun a b => su3MatChar p q (su3Diag a b))
    ((continuous_su3MatChar p q).comp continuous_su3Diag) (continuous_su3Char p q)
    (fun a b => ?_) θ₁ θ₂
  let z₁ : ℂ := Complex.exp (Complex.I * a)
  let z₂ : ℂ := Complex.exp (Complex.I * b)
  let z₃ : ℂ := Complex.exp (-Complex.I * (a + b))
  have hprod : z₁ * z₂ * z₃ = 1 := by
    dsimp [z₁, z₂, z₃]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hsum : Complex.I * (a : ℂ) + Complex.I * (b : ℂ) +
        -Complex.I * ((a : ℂ) + (b : ℂ)) = 0 := by ring
    rw [hsum, Complex.exp_zero]
  have htr : (su3Diag a b).mat.trace = z₁ + z₂ + z₃ := by
    rw [su3Diag_trace, su3CharTrace]; dsimp [z₁, z₂, z₃]; ring
  have hstar_tr : star (su3Diag a b).mat.trace = z₁ * z₂ + z₂ * z₃ + z₃ * z₁ := by
    rw [htr, star_add, star_add]
    have hz1s : star z₁ = z₂ * z₃ := by
      have hm : z₁ * star z₁ = 1 := by
        rw [Complex.star_def, Complex.mul_conj']
        have hn : ‖z₁‖ = 1 := by
          dsimp [z₁]; rw [mul_comm Complex.I (a : ℂ)]; exact Complex.norm_exp_ofReal_mul_I a
        simp [hn]
      have hi : star z₁ = z₁⁻¹ := eq_inv_of_mul_eq_one_right hm
      rw [hi]
      exact (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
    have hz2s : star z₂ = z₃ * z₁ := by
      have hm : z₂ * star z₂ = 1 := by
        rw [Complex.star_def, Complex.mul_conj']
        have hn : ‖z₂‖ = 1 := by
          dsimp [z₂]; rw [mul_comm Complex.I (b : ℂ)]; exact Complex.norm_exp_ofReal_mul_I b
        simp [hn]
      have hi : star z₂ = z₂⁻¹ := eq_inv_of_mul_eq_one_right hm
      rw [hi]
      exact (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
    have hz3s : star z₃ = z₁ * z₂ := by
      have hm : z₃ * star z₃ = 1 := by
        rw [Complex.star_def, Complex.mul_conj']
        have harg : -Complex.I * ((a : ℂ) + (b : ℂ)) = ((-(a + b) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have hn : ‖z₃‖ = 1 := by
          dsimp [z₃]; rw [harg]; exact Complex.norm_exp_ofReal_mul_I (-(a + b))
        simp [hn]
      have hi : star z₃ = z₃⁻¹ := eq_inv_of_mul_eq_one_right hm
      rw [hi]
      exact (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
    rw [hz1s, hz2s, hz3s]; ring
  have halt2 : altPoly 2 1 0 a b = altPolyRing 2 1 0 z₁ z₂ z₃ := by
    change altPoly (2 : ℕ) (1 : ℕ) (0 : ℕ) a b = _
    exact altPoly_eq_nat_ring 2 1 0 a b
  have hchar : su3Char p q a b * altPoly 2 1 0 a b =
      altPolyRing (p + q + 2) (q + 1) 0 z₁ z₂ z₃ := by
    rw [su3Char_mul_altPoly]
    change altPoly (p + q + 2 : ℕ) (q + 1 : ℕ) (0 : ℕ) a b = _
    exact altPoly_eq_nat_ring (p + q + 2) (q + 1) 0 a b
  rw [hchar]
  cases p with
  | zero =>
    simp only [su3MatChar, su3MatSym, SU3.trace_inv, star_star, halt2, Nat.zero_add]
    rw [hstar_tr, htr]
    exact su3HomPoly_inv_mul_altPolyRing q hprod
  | succ p =>
    cases q with
    | zero =>
      simp only [su3MatChar, su3MatSym, halt2, Nat.add_zero, Nat.zero_add]
      rw [hstar_tr, htr]
      exact su3HomPoly_mul_altPolyRing (p + 1) hprod
    | succ q =>
      have hcontL : Continuous (fun x : ℝ × ℝ =>
          su3MatChar (p + 1) (q + 1) (su3Diag x.1 x.2) * altPoly 2 1 0 x.1 x.2) :=
        ((continuous_su3MatChar (p + 1) (q + 1)).comp continuous_su3Diag).mul
          (continuous_altPoly 2 1 0)
      have hcontR : Continuous (fun x : ℝ × ℝ =>
          altPoly ((p + 1) + (q + 1) + 2 : ℕ) ((q + 1) + 1 : ℕ) (0 : ℕ) x.1 x.2) :=
        continuous_altPoly _ _ _
      rw [← altPoly_eq_nat_ring]
      refine eq_of_mul_altPoly_eq
        (f := fun u v => su3MatChar (p + 1) (q + 1) (su3Diag u v) * altPoly 2 1 0 u v)
        (g := fun u v => altPoly ((p + 1) + (q + 1) + 2 : ℕ) ((q + 1) + 1 : ℕ) (0 : ℕ) u v)
        hcontL hcontR (fun u v => ?_) a b
      let w₁ : ℂ := Complex.exp (Complex.I * u)
      let w₂ : ℂ := Complex.exp (Complex.I * v)
      let w₃ : ℂ := Complex.exp (-Complex.I * (u + v))
      have hwprod : w₁ * w₂ * w₃ = 1 := by
        dsimp [w₁, w₂, w₃]
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hsum : Complex.I * (u : ℂ) + Complex.I * (v : ℂ) +
            -Complex.I * ((u : ℂ) + (v : ℂ)) = 0 := by ring
        rw [hsum, Complex.exp_zero]
      have hwtr : (su3Diag u v).mat.trace = w₁ + w₂ + w₃ := by
        rw [su3Diag_trace, su3CharTrace]; dsimp [w₁, w₂, w₃]; ring
      have hwstar : star (su3Diag u v).mat.trace = w₁ * w₂ + w₂ * w₃ + w₃ * w₁ := by
        rw [hwtr, star_add, star_add]
        have h1 : star w₁ = w₂ * w₃ := by
          have hm : w₁ * star w₁ = 1 := by
            rw [Complex.star_def, Complex.mul_conj']
            have hn : ‖w₁‖ = 1 := by
              dsimp [w₁]; rw [mul_comm Complex.I (u : ℂ)]; exact Complex.norm_exp_ofReal_mul_I u
            simp [hn]
          rw [eq_inv_of_mul_eq_one_right hm]
          exact (eq_inv_of_mul_eq_one_right (by linear_combination hwprod)).symm
        have h2 : star w₂ = w₃ * w₁ := by
          have hm : w₂ * star w₂ = 1 := by
            rw [Complex.star_def, Complex.mul_conj']
            have hn : ‖w₂‖ = 1 := by
              dsimp [w₂]; rw [mul_comm Complex.I (v : ℂ)]; exact Complex.norm_exp_ofReal_mul_I v
            simp [hn]
          rw [eq_inv_of_mul_eq_one_right hm]
          exact (eq_inv_of_mul_eq_one_right (by linear_combination hwprod)).symm
        have h3 : star w₃ = w₁ * w₂ := by
          have hm : w₃ * star w₃ = 1 := by
            rw [Complex.star_def, Complex.mul_conj']
            have harg : -Complex.I * ((u : ℂ) + (v : ℂ)) = ((-(u + v) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            have hn : ‖w₃‖ = 1 := by
              dsimp [w₃]; rw [harg]; exact Complex.norm_exp_ofReal_mul_I (-(u + v))
            simp [hn]
          rw [eq_inv_of_mul_eq_one_right hm]
          exact (eq_inv_of_mul_eq_one_right (by linear_combination hwprod)).symm
        rw [h1, h2, h3]; ring
      have hwalt : altPoly 2 1 0 u v = altPolyRing 2 1 0 w₁ w₂ w₃ := by
        change altPoly (2 : ℕ) (1 : ℕ) (0 : ℕ) u v = _
        exact altPoly_eq_nat_ring 2 1 0 u v
      have hwalt_num :
          altPoly ((p + 1) + (q + 1) + 2 : ℕ) ((q + 1) + 1 : ℕ) (0 : ℕ) u v =
            altPolyRing (p + 1 + (q + 1) + 2) (q + 1 + 1) 0 w₁ w₂ w₃ :=
        altPoly_eq_nat_ring _ _ _ u v
      simp only [su3MatChar, su3MatSym, SU3.trace_inv, star_star, hwalt, hwalt_num]
      rw [hwstar, hwtr]
      set e₁ := w₁ + w₂ + w₃
      set e₂ := w₁ * w₂ + w₂ * w₃ + w₃ * w₁
      set D := altPolyRing 2 1 0 w₁ w₂ w₃
      calc
        (su3HomPoly (p + 1) e₁ e₂ * su3HomPoly (q + 1) e₂ e₁ -
            su3HomPoly p e₁ e₂ * su3HomPoly q e₂ e₁) * D * D
            = (su3HomPoly (p + 1) e₁ e₂ * D) * (su3HomPoly (q + 1) e₂ e₁ * D) -
                (su3HomPoly p e₁ e₂ * D) * (su3HomPoly q e₂ e₁ * D) := by ring
        _ = altPolyRing (p + 1 + 2) 1 0 w₁ w₂ w₃ * altPolyRing (q + 1 + 2) (q + 1 + 1) 0 w₁ w₂ w₃ -
              altPolyRing (p + 2) 1 0 w₁ w₂ w₃ * altPolyRing (q + 2) (q + 1) 0 w₁ w₂ w₃ := by
              rw [su3HomPoly_mul_altPolyRing (p + 1) hwprod,
                su3HomPoly_inv_mul_altPolyRing (q + 1) hwprod,
                su3HomPoly_mul_altPolyRing p hwprod,
                su3HomPoly_inv_mul_altPolyRing q hwprod]
        _ = altPolyRing (p + 1 + 2) 1 0 w₁ w₂ w₃ * altPolyRing (q + 1 + 2) (q + 1 + 1) 0 w₁ w₂ w₃ -
              w₁ * w₂ * w₃ *
                (altPolyRing (p + 1 + 1) 1 0 w₁ w₂ w₃ *
                  altPolyRing (q + 1 + 1) (q + 1) 0 w₁ w₂ w₃) := by
              rw [hwprod, one_mul]
        _ = altPolyRing (p + 1 + (q + 1) + 2) (q + 1 + 1) 0 w₁ w₂ w₃ * D :=
              altPolyRing_two_by_two (p + 1) (q + 1) w₁ w₂ w₃

theorem su3MatChar_one (p q : ℕ) : su3MatChar p q 1 = (irrepDim p q : ℂ) := by
  rw [← su3Diag_zero, su3MatChar_su3Diag, su3Char_zero]

theorem su3MatChar_inv (p q : ℕ) (U : SU3) :
    su3MatChar p q U⁻¹ = su3MatChar q p U := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => simp [su3MatChar]
  | succ p =>
    cases q with
    | zero => simp [su3MatChar]
    | succ q => simp [su3MatChar]; ring

theorem su3MatChar_star (p q : ℕ) (U : SU3) :
    star (su3MatChar p q U) = su3MatChar q p U := by
  have hhom : ∀ (k : ℕ) (e₁ e₂ : ℂ),
      star (su3HomPoly k e₁ e₂) = su3HomPoly k (star e₁) (star e₂) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro e₁ e₂
      match k with
      | 0 => simp [su3HomPoly]
      | 1 => simp [su3HomPoly]
      | 2 => simp [su3HomPoly]
      | m + 3 =>
        simp only [su3HomPoly, star_add, star_sub, star_mul, ih (m + 2) (by omega),
          ih (m + 1) (by omega), ih m (by omega)]
        ring
  have hsym : ∀ (k : ℕ) (V : SU3), star (su3MatSym k V) = su3MatSym k V⁻¹ := by
    intro k V
    simp only [su3MatSym, hhom, SU3.trace_inv, star_star]
  cases p with
  | zero =>
    cases q with
    | zero => simp [su3MatChar, su3MatSym, su3HomPoly]
    | succ q => simp [su3MatChar, hsym]
  | succ p =>
    cases q with
    | zero => simp [su3MatChar, hsym]
    | succ q => simp [su3MatChar, hsym]; ring

theorem norm_su3MatChar_le (p q : ℕ) (U : SU3) :
    ‖su3MatChar p q U‖ ≤ (irrepDim p q : ℝ) := by
  obtain ⟨Q, θ₁, θ₂, hQ⟩ := U.exists_conj_su3Diag
  rw [← su3MatChar_conj p q Q U, hQ, su3MatChar_su3Diag]
  exact norm_su3Char_le p q θ₁ θ₂

end

end BotgeAnalysisLean
