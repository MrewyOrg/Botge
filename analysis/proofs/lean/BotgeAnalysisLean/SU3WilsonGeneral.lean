/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Convolution
public import BotgeAnalysisLean.SU3MigdalChain
public import BotgeAnalysisLean.SU3MigdalTorus

/-!
# Genus-0 Sphere Haar Partition Function and General-Irrep `(p, q)` Area Law on `SU(3)`

Derives directly from compact lattice Haar integrals:
1. `su3HaarSphereZ_eq_migdal` and `su3HaarSphereWilsonZ_eq_migdal`: exact genus-0 sphere partition
   `Z_{S²}(A, β) = z₁(β)^A · su3SphereRatio A β` for every `1 ≤ A` and every `β : ℝ`.
2. `su3Haar_wilsonLoop_area_law_general`: exact expectation of the normalized `(p, q)`
   character `d_{p,q}⁻¹ χ_{p,q}(rectWilsonLoop U)` on an open `R × T` lattice equals
   `(u_{p,q}(β))^(R * T)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped BigOperators

/-! ### Part 1: Genus-0 Sphere Haar Partition Function -/

/-- Genus-0 sphere lattice Haar partition function with unshifted Boltzmann weights across
`A - 1` independent plaquettes and the Bianchi-constrained `closingPlaquette`. -/
noncomputable def su3HaarSphereZ (A : ℕ) (β : ℝ) : ℝ :=
  ∫ P : SpherePlaquetteConfig A,
    (∏ i : Fin (A - 1), su3HaarPlaqWeight β (P.free i)) *
      su3HaarPlaqWeight β (closingPlaquette P) ∂sphereHaar A

/-- Genus-0 sphere lattice Haar partition function with Wilson action `exp(-sphereWilsonAction)`. -/
noncomputable def su3HaarSphereWilsonZ (A : ℕ) (β : ℝ) : ℝ :=
  ∫ P : SpherePlaquetteConfig A, Real.exp (-sphereWilsonAction β P) ∂sphereHaar A

theorem su3HaarSphereWilsonZ_eq_mul_sphereZ {A : ℕ} (hA : 1 ≤ A) (β : ℝ) :
    su3HaarSphereWilsonZ A β = Real.exp (-β * (A : ℝ)) * su3HaarSphereZ A β := by
  unfold su3HaarSphereWilsonZ su3HaarSphereZ
  have hA_ne : A ≠ 0 := by omega
  have hsub : ((A - 1 : ℕ) : ℝ) + 1 = (A : ℝ) := by exact_mod_cast Nat.sub_add_cancel hA
  have hshift : ∀ P : SpherePlaquetteConfig A,
      Real.exp (-sphereWilsonAction β P) =
        Real.exp (-β * (A : ℝ)) *
          ((∏ i : Fin (A - 1), su3HaarPlaqWeight β (P.free i)) *
            su3HaarPlaqWeight β (closingPlaquette P)) := by
    intro P
    have hprod :
        (∏ i : Fin (A - 1), su3HaarPlaqWeight β (P.free i)) =
          Real.exp ((β / 3) * ∑ i : Fin (A - 1), (P.free i).mat.trace.re) := by
      simp_rw [su3HaarPlaqWeight, ← Real.exp_sum, ← Finset.mul_sum]
    rw [hprod, su3HaarPlaqWeight, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [sphereWilsonAction, hA_ne, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination -β * hsub
  simp_rw [hshift, integral_const_mul]

private theorem integral_sphereHaar {A : ℕ} (f : SpherePlaquetteConfig A → ℝ) :
    ∫ P : SpherePlaquetteConfig A, f P ∂sphereHaar A =
      ∫ v : Fin (A - 1) → SU3, f ⟨v⟩ ∂rowHaar (A - 1) := by
  let e := sphereConfigMeasEquiv A
  have hmp : MeasurePreserving e.symm (rowHaar (A - 1)) (sphereHaar A) :=
    ⟨e.symm.measurable, rfl⟩
  exact (hmp.integral_comp e.symm.measurableEmbedding f).symm

private theorem slicePolyakov_one (n : ℕ) :
    slicePolyakov (fun _ : Fin n => (1 : SU3)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : slicePolyakov (fun _ : Fin (n + 1) => (1 : SU3)) =
        (1 : SU3) * slicePolyakov (fun _ : Fin n => (1 : SU3)) := by
      unfold slicePolyakov; rw [List.ofFn_succ, List.prod_cons]
    rw [h1, ih, one_mul]

/-- Exact genus-0 sphere Haar partition function `Z_{S²}(A, β) = z₁(β)^A · su3SphereRatio A β`
for every `1 ≤ A` and all couplings `β : ℝ`. -/
theorem su3HaarSphereZ_eq_migdal {A : ℕ} (hA : 1 ≤ A) (β : ℝ) :
    su3HaarSphereZ A β = su3PlaqZ β ^ A * su3SphereRatio A β := by
  have hrew_r : su3HaarSphereZ A β =
      ∫ v : Fin (A - 1) → SU3,
        (∏ i : Fin (A - 1), su3HaarPlaqWeight β (v i)) *
          su3HaarPlaqWeight β (slicePolyakov v) ∂rowHaar (A - 1) := by
    unfold su3HaarSphereZ
    rw [integral_sphereHaar]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hc : closingPlaquette ⟨v⟩ = (slicePolyakov v)⁻¹ := rfl
    dsimp only; rw [hc, su3HaarPlaqWeight_inv]
  have hint_r : Integrable (fun v : Fin (A - 1) → SU3 =>
      (∏ i : Fin (A - 1), su3HaarPlaqWeight β (v i)) *
        su3HaarPlaqWeight β (slicePolyakov v)) (rowHaar (A - 1)) := by
    have hcont : Continuous (fun v : Fin (A - 1) → SU3 =>
        (∏ i : Fin (A - 1), su3HaarPlaqWeight β (v i)) *
          su3HaarPlaqWeight β (slicePolyakov v)) :=
      (continuous_finsetProd _ fun i _ =>
        (continuous_su3HaarPlaqWeight β).comp (continuous_apply i)).mul
        ((continuous_su3HaarPlaqWeight β).comp continuous_slicePolyakov)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hclm := Complex.ofRealCLM.integral_comp_comm hint_r
  have hcast : (su3HaarSphereZ A β : ℂ) =
      ∫ v : Fin (A - 1) → SU3,
        (∏ i : Fin (A - 1), (su3HaarPlaqWeight β (v i) : ℂ)) *
          (su3HaarPlaqWeight β (slicePolyakov v) : ℂ) ∂rowHaar (A - 1) := by
    change Complex.ofRealCLM (su3HaarSphereZ A β) = _
    rw [hrew_r, ← hclm]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only; rw [Complex.ofRealCLM_apply]; push_cast; rfl
  let F : ℕ × ℕ → (Fin (A - 1) → SU3) → ℂ := fun r v =>
    (su3CharCoeff r.1 r.2 β : ℂ) *
      ((∏ i : Fin (A - 1), (su3HaarPlaqWeight β (v i) : ℂ)) *
        su3MatChar r.1 r.2 (slicePolyakov v))
  have hexp :
      (fun v : Fin (A - 1) → SU3 =>
        (∏ i : Fin (A - 1), (su3HaarPlaqWeight β (v i) : ℂ)) *
          (su3HaarPlaqWeight β (slicePolyakov v) : ℂ)) =
        fun v => ∑' r : ℕ × ℕ, F r v := by
    funext v
    rw [su3_mat_boltzmann_expansion β (slicePolyakov v), ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    dsimp [F]; ring
  let b : ℕ × ℕ → ℝ := fun r =>
    Real.exp (|β| * ((A - 1 : ℕ) : ℝ)) * (|su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ))
  have hb : Summable b := (summable_abs_su3CharCoeff_mul_dim β).mul_left _
  have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) (rowHaar (A - 1)) := fun r =>
    (continuous_const.mul ((continuous_finsetProd _ fun i _ =>
      Complex.continuous_ofReal.comp ((continuous_su3HaarPlaqWeight β).comp
        (continuous_apply i))).mul
      ((continuous_su3MatChar r.1 r.2).comp continuous_slicePolyakov))).aestronglyMeasurable
  have hbd : ∀ r : ℕ × ℕ, ∀ v : Fin (A - 1) → SU3, ‖F r v‖ ≤ b r := fun r v => by
    dsimp [F, b]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
    have hprod_le : (∏ i : Fin (A - 1), ‖(su3HaarPlaqWeight β (v i) : ℂ)‖) ≤
        Real.exp (|β| * ((A - 1 : ℕ) : ℝ)) := by
      have hterm : ∀ i ∈ Finset.univ,
          ‖(su3HaarPlaqWeight β (v i) : ℂ)‖ ≤ Real.exp |β| := fun i _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (su3HaarPlaqWeight_pos β (v i)).le]
        exact su3HaarPlaqWeight_le_exp_abs β (v i)
      calc ∏ i : Fin (A - 1), ‖(su3HaarPlaqWeight β (v i) : ℂ)‖
          ≤ ∏ _i : Fin (A - 1), Real.exp |β| :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => hterm i hi)
        _ = Real.exp |β| ^ (A - 1) := by simp
        _ = Real.exp (|β| * ((A - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    have hchi : ‖su3MatChar r.1 r.2 (slicePolyakov v)‖ ≤ (irrepDim r.1 r.2 : ℝ) :=
      norm_su3MatChar_le r.1 r.2 (slicePolyakov v)
    calc |su3CharCoeff r.1 r.2 β| *
          ((∏ i : Fin (A - 1), ‖(su3HaarPlaqWeight β (v i) : ℂ)‖) *
            ‖su3MatChar r.1 r.2 (slicePolyakov v)‖)
        ≤ |su3CharCoeff r.1 r.2 β| *
            (Real.exp (|β| * ((A - 1 : ℕ) : ℝ)) * (irrepDim r.1 r.2 : ℝ)) := by gcongr
      _ = _ := by ring
  have htsum : (su3HaarSphereZ A β : ℂ) = ∑' r : ℕ × ℕ, ∫ v : Fin (A - 1) → SU3, F r v
      ∂rowHaar (A - 1) := by
    rw [hcast, hexp]
    exact integral_tsum_of_bound (rowHaar (A - 1)) F b hb hmeas hbd
  have hterm : ∀ r : ℕ × ℕ,
      (∫ v : Fin (A - 1) → SU3, F r v ∂rowHaar (A - 1)) =
        (((su3PlaqZ β ^ A : ℝ) *
          ((irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A) : ℝ) : ℂ) := by
    intro r
    have hrew_F : (fun v : Fin (A - 1) → SU3 => F r v) = fun v =>
        (su3CharCoeff r.1 r.2 β : ℂ) *
          ((∏ i : Fin (A - 1), (su3HaarPlaqWeight β ((1 : SU3) * (v i)⁻¹) : ℂ)) *
            su3MatChar r.1 r.2 (1 * slicePolyakov v * 1)) := by
      funext v; dsimp [F]
      simp only [one_mul, mul_one, su3HaarPlaqWeight_inv]
    rw [hrew_F, integral_const_mul, integral_rowHaar_prod_plaqWeight_inv_mul_slicePolyakov,
      slicePolyakov_one, one_mul, mul_one, su3MatChar_one]
    have hcr : (su3CharCoeff r.1 r.2 β : ℂ) =
        ((su3PlaqZ β * (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β : ℝ) : ℂ) := by
      have hc := su3CharCoeff_div_dim_eq r.1 r.2 β
      have hd : (irrepDim r.1 r.2 : ℝ) ≠ 0 := by exact_mod_cast (irrepDim_pos r.1 r.2).ne'
      have hr : su3CharCoeff r.1 r.2 β =
          su3PlaqZ β * (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β := by
        rw [div_eq_iff hd] at hc; linarith
      exact congrArg Complex.ofReal hr
    have hsubA : A - 1 + 1 = A := Nat.sub_add_cancel hA
    have hreal :
        (su3PlaqZ β * (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β) *
            ((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (A - 1) * (irrepDim r.1 r.2 : ℝ)) =
          su3PlaqZ β ^ A * ((irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A) := by
      calc (su3PlaqZ β * (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β) *
            ((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (A - 1) * (irrepDim r.1 r.2 : ℝ))
          = (su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (A - 1 + 1) *
              ((irrepDim r.1 r.2 : ℝ) ^ 2) := by rw [pow_succ]; ring
        _ = (su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ A * ((irrepDim r.1 r.2 : ℝ) ^ 2) := by
              rw [hsubA]
        _ = su3PlaqZ β ^ A * ((irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A) := by
              rw [mul_pow]; ring
    have hrc := congrArg Complex.ofReal hreal
    push_cast at hrc
    rw [hcr]; simpa [mul_assoc] using hrc
  refine Complex.ofReal_injective ?_
  rw [htsum]
  simp_rw [hterm]
  simp_rw [Complex.ofReal_mul (su3PlaqZ β ^ A)]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  rfl

/-- Exact genus-0 sphere Wilson-action Haar partition function
`Z_{S²}^{Wilson}(A, β) = exp(-β A) z₁(β)^A · su3SphereRatio A β`. -/
theorem su3HaarSphereWilsonZ_eq_migdal {A : ℕ} (hA : 1 ≤ A) (β : ℝ) :
    su3HaarSphereWilsonZ A β =
      Real.exp (-β * (A : ℝ)) * (su3PlaqZ β ^ A * su3SphereRatio A β) := by
  rw [su3HaarSphereWilsonZ_eq_mul_sphereZ hA β, su3HaarSphereZ_eq_migdal hA β]

/-! ### Part 2: General-Irrep `(p, q)` Open-Lattice Matrix Wilson-Loop Area Law -/

theorem norm_su3IrrepMat_entry_le_one (p q : ℕ) (U : SU3) (i j : Fin (irrepDim p q)) :
    ‖su3IrrepMat p q U i j‖ ≤ 1 := by
  have hdiag : ((su3IrrepMat p q U)ᴴ * su3IrrepMat p q U) j j = 1 := by
    rw [su3IrrepMat_conjTranspose_mul_self]; simp
  have hsum : ∑ k : Fin (irrepDim p q), Complex.normSq (su3IrrepMat p q U k j) = 1 := by
    have hc := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
    rw [← hc, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
  have hle : Complex.normSq (su3IrrepMat p q U i j) ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (su3IrrepMat p q U k j))
      (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (su3IrrepMat p q U i j)]

private theorem continuous_matrix_entry_gen {d : ℕ} (i j : Fin d) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem continuous_su3IrrepMat (p q : ℕ) : Continuous (su3IrrepMat p q) :=
  continuous_pi fun i => continuous_pi fun j => continuous_su3IrrepMat_entry p q i j

/-- Single-plaquette Boltzmann-weighted irrep matrix Haar average:
`∫_{SU(3)} w_β(P) ρ_{p,q}(P)_{i j} dμ(P) = δ_{i j} z₁(β) u_{p,q}(β)`. -/
theorem integral_su3Haar_plaqWeight_irrepMat (p q : ℕ) (β : ℝ) (i j : Fin (irrepDim p q)) :
    ∫ P : SU3, (su3HaarPlaqWeight β P : ℂ) * su3IrrepMat p q P i j ∂su3Haar =
      if i = j then ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) else 0 := by
  let F : ℕ × ℕ → SU3 → ℂ := fun r P =>
    (su3CharCoeff r.1 r.2 β : ℂ) * (su3MatChar r.1 r.2 P⁻¹ * su3IrrepMat p q P i j)
  have hexp :
      (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) * su3IrrepMat p q P i j) =
        fun P => ∑' r : ℕ × ℕ, F r P := by
    funext P
    rw [← su3HaarPlaqWeight_inv β P, su3_mat_boltzmann_expansion β P⁻¹, ← tsum_mul_right]
    refine tsum_congr fun r => ?_
    dsimp [F]; ring
  let b : ℕ × ℕ → ℝ := fun r => |su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ)
  have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) su3Haar := fun r =>
    (continuous_const.mul (((continuous_su3MatChar r.1 r.2).comp continuous_inv).mul
      (continuous_su3IrrepMat_entry p q i j))).aestronglyMeasurable
  have hbd : ∀ r : ℕ × ℕ, ∀ P : SU3, ‖F r P‖ ≤ b r := fun r P => by
    dsimp [F, b]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    have h1 : ‖su3MatChar r.1 r.2 P⁻¹‖ ≤ (irrepDim r.1 r.2 : ℝ) :=
      norm_su3MatChar_le r.1 r.2 P⁻¹
    have h2 : ‖su3IrrepMat p q P i j‖ ≤ 1 := norm_su3IrrepMat_entry_le_one p q P i j
    calc |su3CharCoeff r.1 r.2 β| * ‖su3MatChar r.1 r.2 P⁻¹‖ * ‖su3IrrepMat p q P i j‖
        ≤ |su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  rw [hexp, integral_tsum_of_bound su3Haar F b (summable_abs_su3CharCoeff_mul_dim β) hmeas hbd]
  have hterm : ∀ r : ℕ × ℕ,
      (∫ P : SU3, F r P ∂su3Haar) =
        if r = (p, q) then
          (if i = j then ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) else 0)
        else 0 := by
    rintro ⟨r1, r2⟩
    have hrew : (fun P : SU3 => F (r1, r2) P) = fun P =>
        (su3CharCoeff r1 r2 β : ℂ) *
          ∑ k : Fin (irrepDim r1 r2),
            su3IrrepMat p q P i j * su3IrrepMat r1 r2 P⁻¹ k k := by
      funext P; dsimp [F]
      rw [← su3IrrepMat_trace r1 r2 P⁻¹]
      simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum,
        mul_comm (su3IrrepMat p q P i j)]
    have hint_k : ∀ k : Fin (irrepDim r1 r2),
        Integrable (fun P : SU3 => su3IrrepMat p q P i j * su3IrrepMat r1 r2 P⁻¹ k k)
          su3Haar := fun k =>
      ((continuous_su3IrrepMat_entry p q i j).mul
        ((continuous_su3IrrepMat_entry r1 r2 k k).comp continuous_inv))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun k _ => hint_k k]
    simp_rw [su3IrrepMat_orthogonality_inv]
    by_cases hr : r1 = p ∧ r2 = q
    · rcases hr with ⟨hr1, hr2⟩
      subst hr1; subst hr2
      simp only [and_self, ↓reduceDIte, ↓reduceIte, Fin.cast_refl, id_eq]
      have hsum_k :
          (∑ k : Fin (irrepDim r1 r2),
            if i = k ∧ j = k then (1 : ℂ) / (irrepDim r1 r2 : ℂ) else 0) =
            if i = j then (1 : ℂ) / (irrepDim r1 r2 : ℂ) else 0 := by
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, and_self]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : ¬ (i = k ∧ j = k) := fun h => hij (h.1.trans h.2.symm)
          simp [hnot]
      rw [hsum_k]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        rw [mul_one_div, su3CharCoeff_div_dim_eq_complex]
      · simp [hij]
    · have hne_p : (r1, r2) ≠ (p, q) := fun h => hr (Prod.ext_iff.mp h)
      have hne_sym : ¬ (p = r1 ∧ q = r2) := fun h => hr ⟨h.1.symm, h.2.symm⟩
      simp [hne_p, hne_sym]
  simp_rw [hterm, tsum_ite_eq]

private noncomputable def matIntegralGen {d : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : α → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ a, F a i j ∂μ

private theorem matIntegralGen_trace {d : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F : α → Matrix (Fin d) (Fin d) ℂ}
    (hF : ∀ i j : Fin d, Integrable (fun a => F a i j) μ) :
    (matIntegralGen μ F).trace = ∫ a, (F a).trace ∂μ := by
  change ∑ i : Fin d, ∫ a, F a i i ∂μ = ∫ a, ∑ i : Fin d, F a i i ∂μ
  exact (integral_finsetSum Finset.univ fun i _ => hF i i).symm

private theorem matIntegralGen_const_mul {d : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : Matrix (Fin d) (Fin d) ℂ) {F : α → Matrix (Fin d) (Fin d) ℂ}
    (hF : ∀ i j : Fin d, Integrable (fun a => F a i j) μ) :
    A * matIntegralGen μ F = matIntegralGen μ (fun a => A * F a) := by
  ext i j
  simp only [matIntegralGen, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ fun k _ => (hF k j).const_mul (A i k)]
  refine Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

private theorem matIntegralGen_mul_const {d : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (B : Matrix (Fin d) (Fin d) ℂ) {F : α → Matrix (Fin d) (Fin d) ℂ}
    (hF : ∀ i j : Fin d, Integrable (fun a => F a i j) μ) :
    matIntegralGen μ F * B = matIntegralGen μ (fun a => F a * B) := by
  ext i j
  simp only [matIntegralGen, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ fun k _ => (hF i k).mul_const (B k j)]
  refine Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm

private theorem matIntegralGen_prod_mul {d : ℕ} {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] (μ : Measure α) (ν : Measure γ)
    [SFinite μ] [SFinite ν]
    {F : α → Matrix (Fin d) (Fin d) ℂ} {G : γ → Matrix (Fin d) (Fin d) ℂ}
    (hF : ∀ i j : Fin d, Integrable (fun a => F a i j) μ)
    (hG : ∀ i j : Fin d, Integrable (fun b => G b i j) ν) :
    matIntegralGen (μ.prod ν) (fun p => F p.1 * G p.2) =
      matIntegralGen μ F * matIntegralGen ν G := by
  ext i j
  simp only [matIntegralGen, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ fun k _ => (hF i k).mul_prod (hG k j)]
  refine Finset.sum_congr rfl fun k _ =>
    integral_prod_mul (fun a => F a i k) (fun b => G b k j)

private theorem continuous_list_prod_matGen {d : ℕ} {α : Type*} [TopologicalSpace α] {n : ℕ}
    (g : Fin n → α → Matrix (Fin d) (Fin d) ℂ) (hg : ∀ i : Fin n, Continuous (g i)) :
    Continuous (fun x : Fin n → α => (List.ofFn fun i : Fin n => g i (x i)).prod) := by
  induction n with
  | zero => exact continuous_const
  | succ m ihm =>
    have h1 : Continuous (fun x : Fin (m + 1) → α => g 0 (x 0)) :=
      (hg 0).comp (continuous_apply 0)
    have h2 : Continuous (fun x : Fin (m + 1) → α =>
        (List.ofFn fun i : Fin m => g i.succ (x i.succ)).prod) :=
      (ihm (fun i => g i.succ) (fun i => hg i.succ)).comp
        (continuous_pi fun i => continuous_apply i.succ)
    have heq : (fun x : Fin (m + 1) → α =>
        (List.ofFn fun i : Fin (m + 1) => g i (x i)).prod) =
        fun x => g 0 (x 0) * (List.ofFn fun i : Fin m => g i.succ (x i.succ)).prod := by
      funext x; simp only [List.ofFn_succ, List.prod_cons]
    rw [heq]; exact h1.matrix_mul h2

private theorem continuous_rev_list_prod_matGen {d : ℕ} {α : Type*} [TopologicalSpace α]
    {n : ℕ} (g : Fin n → α → Matrix (Fin d) (Fin d) ℂ) (hg : ∀ i : Fin n, Continuous (g i)) :
    Continuous (fun x : Fin n → α =>
      (List.ofFn fun i : Fin n => g i (x i)).reverse.prod) := by
  induction n with
  | zero => exact continuous_const
  | succ m ihm =>
    have h1 : Continuous (fun x : Fin (m + 1) → α => g (Fin.last m) (x (Fin.last m))) :=
      (hg (Fin.last m)).comp (continuous_apply (Fin.last m))
    have h2 : Continuous (fun x : Fin (m + 1) → α =>
        (List.ofFn fun i : Fin m => g i.castSucc (x i.castSucc)).reverse.prod) :=
      (ihm (fun i => g i.castSucc) (fun i => hg i.castSucc)).comp
        (continuous_pi fun i => continuous_apply i.castSucc)
    have heq : (fun x : Fin (m + 1) → α =>
          (List.ofFn fun i : Fin (m + 1) => g i (x i)).reverse.prod) =
        fun x => g (Fin.last m) (x (Fin.last m)) *
          (List.ofFn fun i : Fin m => g i.castSucc (x i.castSucc)).reverse.prod := by
      funext x
      simp only [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.prod_cons]
    rw [heq]; exact h1.matrix_mul h2

private theorem matIntegralGen_list_prod_rowHaar {d : ℕ} {n : ℕ}
    (f : SU3 → Matrix (Fin d) (Fin d) ℂ) (hf : Continuous f) :
    matIntegralGen (rowHaar n) (fun row => (List.ofFn fun t : Fin n => f (row t)).prod) =
      (matIntegralGen su3Haar f) ^ n := by
  induction n with
  | zero => ext i j; simp [matIntegralGen, rowHaar]
  | succ n ih =>
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU3) (0 : Fin (n + 1)))
        (rowHaar (n + 1)) (su3Haar.prod (rowHaar n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => su3Haar) (0 : Fin (n + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU3) (0 : Fin (n + 1))
    have hstep :
        matIntegralGen (rowHaar (n + 1))
            (fun row => (List.ofFn fun t : Fin (n + 1) => f (row t)).prod) =
          matIntegralGen (su3Haar.prod (rowHaar n))
            (fun p => f p.1 * (List.ofFn fun t : Fin n => f (p.2 t)).prod) := by
      ext i j
      simp only [matIntegralGen, Matrix.of_apply]
      rw [← hmp.integral_comp e.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun row => ?_)
      dsimp only [e]; rw [List.ofFn_succ, List.prod_cons]; rfl
    have hcont_f : ∀ i j : Fin d, Integrable (fun P : SU3 => f P i j) su3Haar := fun i j =>
      ((continuous_matrix_entry_gen i j).comp hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcont_tail : ∀ i j : Fin d,
        Integrable (fun row : Fin n → SU3 => (List.ofFn fun t : Fin n => f (row t)).prod i j)
          (rowHaar n) := fun i j =>
      ((continuous_matrix_entry_gen i j).comp
        (continuous_list_prod_matGen (fun _ => f) (fun _ => hf))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hstep, matIntegralGen_prod_mul su3Haar (rowHaar n) hcont_f hcont_tail, ih, pow_succ']

private theorem matIntegralGen_rev_list_prod_gridHaar {d R T : ℕ}
    (g : Fin R → (Fin T → SU3) → Matrix (Fin d) (Fin d) ℂ)
    (hg : ∀ r : Fin R, Continuous (g r)) :
    matIntegralGen (gridHaar R T)
        (fun plaq => (List.ofFn fun r : Fin R => g r (plaq r)).reverse.prod) =
      (List.ofFn fun r : Fin R => matIntegralGen (rowHaar T) (g r)).reverse.prod := by
  induction R with
  | zero => ext i j; simp [matIntegralGen, gridHaar]
  | succ R ih =>
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 1) => Fin T → SU3) (Fin.last R))
        (gridHaar (R + 1) T) ((rowHaar T).prod (gridHaar R T)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (R + 1) => rowHaar T) (Fin.last R)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 1) => Fin T → SU3) (Fin.last R)
    have hstep :
        matIntegralGen (gridHaar (R + 1) T)
            (fun plaq => (List.ofFn fun r : Fin (R + 1) => g r (plaq r)).reverse.prod) =
          matIntegralGen ((rowHaar T).prod (gridHaar R T))
            (fun p => g (Fin.last R) p.1 *
              (List.ofFn fun r : Fin R => g r.castSucc (p.2 r)).reverse.prod) := by
      ext i j
      simp only [matIntegralGen, Matrix.of_apply]
      rw [← hmp.integral_comp e.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun plaq => ?_)
      dsimp only [e]
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
      have hsub : (List.ofFn fun r : Fin R => g r.castSucc (plaq r.castSucc)) =
          List.ofFn fun r : Fin R => g r.castSucc (plaq ((Fin.last R).succAbove r)) := by
        congr 1; funext r
        have hs : (Fin.last R).succAbove r = r.castSucc := by ext; simp [Fin.succAbove]
        rw [hs]
      rw [hsub]; rfl
    have hint_head : ∀ i j : Fin d,
        Integrable (fun row : Fin T → SU3 => g (Fin.last R) row i j) (rowHaar T) := fun i j =>
      ((continuous_matrix_entry_gen i j).comp (hg (Fin.last R))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_tail : ∀ i j : Fin d,
        Integrable (fun pl : Fin R → Fin T → SU3 =>
          (List.ofFn fun r : Fin R => g r.castSucc (pl r)).reverse.prod i j) (gridHaar R T) :=
      fun i j =>
        ((continuous_matrix_entry_gen i j).comp (continuous_rev_list_prod_matGen
          (fun r => g r.castSucc) (fun r => hg r.castSucc))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    rw [hstep, matIntegralGen_prod_mul (rowHaar T) (gridHaar R T) hint_head hint_tail,
      ih (fun r => g r.castSucc) (fun r => hg r.castSucc), List.ofFn_succ',
      List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons]

private theorem list_prod_su3IrrepMat (p q : ℕ) (L : List SU3) :
    su3IrrepMat p q L.prod = (L.map (su3IrrepMat p q)).prod := by
  induction L with
  | nil => simp [su3IrrepMat_one]
  | cons x xs ih => simp [su3IrrepMat_mul, ih]

private theorem list_prod_smul_matGen {d : ℕ} {α : Type*} (L : List α)
    (c : α → ℂ) (M : α → Matrix (Fin d) (Fin d) ℂ) :
    (L.map fun a => c a • M a).prod = (L.map c).prod • (L.map M).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm]

private theorem list_prod_ofFn_eq_finset_prod_c {n : ℕ} (c : Fin n → ℂ) :
    (List.ofFn c).prod = ∏ i : Fin n, c i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private theorem list_prod_reverse_comm_c (L : List ℂ) : L.reverse.prod = L.prod := by
  induction L with | nil => simp | cons x xs ih => simp [ih, mul_comm]

private noncomputable def wilsonIntegrandGen (p q : ℕ) {R T : ℕ} (β : ℝ)
    (U : LinkConfig R T) : ℂ :=
  ((1 : ℂ) / (irrepDim p q : ℂ)) * su3MatChar p q (rectWilsonLoop U) *
    (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) : ℂ)

private theorem continuous_wilsonIntegrandGen (p q R T : ℕ) (β : ℝ) :
    Continuous (wilsonIntegrandGen p q (R := R) (T := T) β) :=
  (continuous_const.mul ((continuous_su3MatChar p q).comp continuous_rectWilsonLoop)).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun t _ =>
        Complex.continuous_re.comp (SU3.continuous_trace.comp (continuous_plaquette r t))))))

private theorem wilsonIntegrandGen_gauge_invariant (p q : ℕ) {R T : ℕ} (β : ℝ)
    (g : GaugeTransform R T) (U : LinkConfig R T) :
    wilsonIntegrandGen p q β (gaugeAct g U) = wilsonIntegrandGen p q β U := by
  unfold wilsonIntegrandGen
  rw [rectWilsonLoop_gaugeAct, su3MatChar_conj]
  refine congrArg (fun x : ℝ => ((1 : ℂ) / (irrepDim p q : ℂ)) *
    su3MatChar p q (rectWilsonLoop U) * (Real.exp ((β / 3) * x) : ℂ)) ?_
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [plaquette_gaugeAct, SU3.trace_conj]

private theorem su3Haar_rectWilsonLoop_general_axial_inner (p q R T : ℕ) (β : ℝ)
    (base : Fin R → SU3) :
    ∫ plaq : Fin R → Fin T → SU3, wilsonIntegrandGen p q β (axialLink base plaq)
        ∂gridHaar R T =
      ((((su3PlaqZ β * su3CharRatio p q β) ^ (R * T) : ℝ) : ℂ)) := by
  set lam : ℂ := ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ)
  have hschur : matIntegralGen su3Haar
      (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) • su3IrrepMat p q P) =
      lam • (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) := by
    ext i j
    simp only [matIntegralGen, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [integral_su3Haar_plaqWeight_irrepMat]
    split_ifs <;> simp [lam]
  have hcont_cell : Continuous
      (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) • su3IrrepMat p q P) :=
    continuous_pi fun i => continuous_pi fun j =>
      (Complex.continuous_ofReal.comp (continuous_su3HaarPlaqWeight β)).mul
        (continuous_su3IrrepMat_entry p q i j)
  have hcont_row : Continuous (fun row : Fin T → SU3 =>
      (List.ofFn fun t : Fin T =>
        (su3HaarPlaqWeight β (row t) : ℂ) • su3IrrepMat p q (row t)).prod) :=
    continuous_list_prod_matGen (fun _ => fun P =>
      (su3HaarPlaqWeight β P : ℂ) • su3IrrepMat p q P) (fun _ => hcont_cell)
  let c : Fin R → SU3 := fun r =>
    horizPrefix (axialLink (T := T) base (fun _ _ => 1)) 0 r.castSucc
  have hc_eq : ∀ (plaq : Fin R → Fin T → SU3) (r : Fin R),
      horizPrefix (axialLink base plaq) 0 r.castSucc = c r := by
    intro plaq r
    suffices ∀ (k : ℕ) (hk : k ≤ R),
        horizPrefix (axialLink base plaq) 0 ⟨k, by omega⟩ =
          horizPrefix (axialLink (T := T) base (fun _ _ => 1)) 0 ⟨k, by omega⟩ from
      this r.1 (by omega)
    intro k hk
    induction k with
    | zero => exact (horizPrefix_zero _ 0).trans (horizPrefix_zero _ 0).symm
    | succ k ih =>
      rw [horizPrefix, horizPrefix, ih (by omega), axialLink_horiz_zero, axialLink_horiz_zero]
  let fCol : Fin R → (Fin T → SU3) →
      Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ := fun r row =>
    su3IrrepMat p q (c r) *
      (List.ofFn fun t : Fin T =>
        (su3HaarPlaqWeight β (row t) : ℂ) • su3IrrepMat p q (row t)).prod *
      su3IrrepMat p q (c r)⁻¹
  have hΦ_eq : ∀ plaq : Fin R → Fin T → SU3,
      wilsonIntegrandGen p q β (axialLink base plaq) =
        ((1 : ℂ) / (irrepDim p q : ℂ)) *
          ((List.ofFn fun r : Fin R => fCol r (plaq r)).reverse.prod).trace := by
    intro plaq
    unfold wilsonIntegrandGen
    have hwt : (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T,
          (plaquette (axialLink base plaq) r t).mat.trace.re) : ℂ) =
        ∏ r : Fin R, ∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ) := by
      simp_rw [axialLink_plaquette, Finset.mul_sum, Real.exp_sum, su3HaarPlaqWeight]
      push_cast; rfl
    rw [hwt, rectWilsonLoop_axial (axialLink_vert base plaq), ← su3IrrepMat_trace]
    have hfCol_eq : ∀ r : Fin R, fCol r (plaq r) =
        (∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ)) •
          su3IrrepMat p q (horizPrefix (axialLink base plaq) 0 r.castSucc *
            (List.ofFn fun t : Fin T => plaquette (axialLink base plaq) r t).prod *
            (horizPrefix (axialLink base plaq) 0 r.castSucc)⁻¹) := by
      intro r
      change su3IrrepMat p q (c r) *
          (List.ofFn fun t : Fin T =>
            (su3HaarPlaqWeight β (plaq r t) : ℂ) • su3IrrepMat p q (plaq r t)).prod *
          su3IrrepMat p q (c r)⁻¹ = _
      rw [hc_eq plaq r]
      have hrow_smul :
          (List.ofFn fun t : Fin T =>
              (su3HaarPlaqWeight β (plaq r t) : ℂ) • su3IrrepMat p q (plaq r t)).prod =
            (∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ)) •
              (List.ofFn fun t : Fin T => su3IrrepMat p q (plaq r t)).prod := by
        have h1 := list_prod_smul_matGen (List.ofFn fun t : Fin T => plaq r t)
          (fun P => (su3HaarPlaqWeight β P : ℂ)) (su3IrrepMat p q)
        simp only [List.map_ofFn, Function.comp_def] at h1
        rw [h1, list_prod_ofFn_eq_finset_prod_c]
      rw [hrow_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [su3IrrepMat_mul, axialLink_plaquette, list_prod_su3IrrepMat, List.map_ofFn,
        Function.comp_def]
    have hmat :
        ((List.ofFn fun r : Fin R => fCol r (plaq r)).reverse.prod) =
          (∏ r : Fin R, ∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ)) •
            su3IrrepMat p q (((List.ofFn fun r : Fin R =>
              horizPrefix (axialLink base plaq) 0 r.castSucc *
                (List.ofFn fun t : Fin T => plaquette (axialLink base plaq) r t).prod *
                (horizPrefix (axialLink base plaq) 0 r.castSucc)⁻¹).reverse).prod) := by
      have hlist : (List.ofFn fun r : Fin R => fCol r (plaq r)).reverse =
          (List.ofFn fun r : Fin R => r).reverse.map fun r =>
            (∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ)) •
              su3IrrepMat p q (horizPrefix (axialLink base plaq) 0 r.castSucc *
                (List.ofFn fun t : Fin T => plaquette (axialLink base plaq) r t).prod *
                (horizPrefix (axialLink base plaq) 0 r.castSucc)⁻¹) := by
        rw [List.map_reverse, List.map_ofFn]; congr 2; funext r; exact hfCol_eq r
      rw [hlist, list_prod_smul_matGen]
      congr 1
      · rw [List.map_reverse, list_prod_reverse_comm_c, List.map_ofFn,
          list_prod_ofFn_eq_finset_prod_c]; rfl
      · rw [list_prod_su3IrrepMat, List.map_reverse, List.map_reverse, List.map_ofFn,
          List.map_ofFn]; rfl
    rw [hmat, Matrix.trace_smul, smul_eq_mul]; ring
  have hcont_fCol : ∀ r : Fin R, Continuous (fCol r) := fun r =>
    (continuous_const.matrix_mul hcont_row).matrix_mul continuous_const
  have hint_prod : ∀ i j : Fin (irrepDim p q),
      Integrable (fun plaq : Fin R → Fin T → SU3 =>
        (List.ofFn fun r : Fin R => fCol r (plaq r)).reverse.prod i j) (gridHaar R T) :=
    fun i j => ((continuous_matrix_entry_gen i j).comp
      (continuous_rev_list_prod_matGen fCol hcont_fCol)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [hΦ_eq]
  rw [integral_const_mul, ← matIntegralGen_trace (gridHaar R T) hint_prod,
    matIntegralGen_rev_list_prod_gridHaar fCol hcont_fCol]
  have hcol_val : ∀ r : Fin R, matIntegralGen (rowHaar T) (fCol r) =
      lam ^ T • (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) := by
    intro r
    have hint_in : ∀ i j : Fin (irrepDim p q), Integrable (fun row : Fin T → SU3 =>
        (List.ofFn fun t : Fin T =>
          (su3HaarPlaqWeight β (row t) : ℂ) • su3IrrepMat p q (row t)).prod i j)
          (rowHaar T) := fun i j =>
      ((continuous_matrix_entry_gen i j).comp hcont_row).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_in_l : ∀ i j : Fin (irrepDim p q), Integrable (fun row : Fin T → SU3 =>
        (su3IrrepMat p q (c r) * (List.ofFn fun t : Fin T =>
          (su3HaarPlaqWeight β (row t) : ℂ) • su3IrrepMat p q (row t)).prod) i j)
          (rowHaar T) := fun i j =>
      ((continuous_matrix_entry_gen i j).comp
        (continuous_const.matrix_mul hcont_row)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    change matIntegralGen (rowHaar T) (fun row => su3IrrepMat p q (c r) *
      (List.ofFn fun t : Fin T =>
        (su3HaarPlaqWeight β (row t) : ℂ) • su3IrrepMat p q (row t)).prod *
      su3IrrepMat p q (c r)⁻¹) = _
    rw [← matIntegralGen_mul_const (rowHaar T) (su3IrrepMat p q (c r)⁻¹) hint_in_l,
      ← matIntegralGen_const_mul (rowHaar T) (su3IrrepMat p q (c r)) hint_in,
      matIntegralGen_list_prod_rowHaar _ hcont_cell, hschur, smul_pow, one_pow, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, su3IrrepMat_inv, su3IrrepMat_mul_conjTranspose]
  have houter : (List.ofFn fun r : Fin R => matIntegralGen (rowHaar T) (fCol r)).reverse.prod =
      lam ^ (R * T) • (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ) := by
    have hfn : (List.ofFn fun r : Fin R => matIntegralGen (rowHaar T) (fCol r)) =
        List.replicate R
          (lam ^ T • (1 : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ)) := by
      simp_rw [hcol_val]; exact List.ofFn_const R _
    rw [hfn, List.reverse_replicate, List.prod_replicate, smul_pow, one_pow, ← pow_mul, mul_comm]
  have hd : (irrepDim p q : ℂ) ≠ 0 := by exact_mod_cast (irrepDim_pos p q).ne'
  rw [houter, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul]
  rw [mul_comm (lam ^ (R * T)), ← mul_assoc, div_mul_cancel₀ _ hd, one_mul]
  dsimp [lam]; rw [← Complex.ofReal_pow]

/-- Exact numerator Haar integral of `d_{p,q}⁻¹ χ_{p,q}(rectWilsonLoop U)` against the
unshifted Boltzmann weight on an open `R × T` lattice. -/
theorem su3Haar_rectWilsonLoop_general_integral (p q R T : ℕ) (β : ℝ) :
    ∫ U : LinkConfig R T,
        ((1 : ℂ) / (irrepDim p q : ℂ)) * su3MatChar p q (rectWilsonLoop U) *
          (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) : ℂ)
        ∂linkHaar R T =
      ((((su3PlaqZ β * su3CharRatio p q β) ^ (R * T) : ℝ) : ℂ)) := by
  change ∫ U : LinkConfig R T, wilsonIntegrandGen p q β U ∂linkHaar R T = _
  have hint : Integrable (wilsonIntegrandGen p q (R := R) (T := T) β) (linkHaar R T) :=
    (continuous_wilsonIntegrandGen p q R T β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ax : Integrable (fun pl : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
      wilsonIntegrandGen p q β (axialLink pl.1 pl.2)) ((rowHaar R).prod (gridHaar R T)) := by
    have hcont_ax : Continuous (fun pl : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
        axialLink pl.1 pl.2) :=
      (linkConfigHomeomorph R T).symm.continuous.comp
        ((continuous_axialPlaquetteEquiv_symm R T).prodMk continuous_const)
    exact ((continuous_wilsonIntegrandGen p q R T β).comp
      hcont_ax).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_linkHaar_eq_axial (wilsonIntegrandGen p q β)
    (wilsonIntegrandGen_gauge_invariant p q β) hint, integral_prod _ hint_ax]
  simp_rw [su3Haar_rectWilsonLoop_general_axial_inner p q R T β]
  rw [integral_const]
  simp

/-- General-irrep `(p, q)` open-lattice matrix Wilson-loop area law (unshifted weight):
`⟨d_{p,q}⁻¹ χ_{p,q}(rectWilsonLoop U)⟩_{R×T} = (u_{p,q}(β))^(R * T)`. -/
theorem su3Haar_rectWilsonLoop_area_law_general (p q R T : ℕ) (β : ℝ) :
    (∫ U : LinkConfig R T,
        ((1 : ℂ) / (irrepDim p q : ℂ)) * su3MatChar p q (rectWilsonLoop U) *
          (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T,
            (plaquette U r t).mat.trace.re) : ℂ) ∂linkHaar R T) /
      (su3HaarRectZ R T β : ℂ) =
      (((su3CharRatio p q β ^ (R * T)) : ℝ) : ℂ) := by
  rw [su3Haar_rectWilsonLoop_general_integral, su3HaarRectZ_eq_pow, su3HaarPlaqZ_eq_su3PlaqZ]
  have hz : (su3PlaqZ β : ℂ) ^ (R * T) ≠ 0 := by
    have hp := su3HaarPlaqZ_pos β
    rw [su3HaarPlaqZ_eq_su3PlaqZ] at hp
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')
  push_cast
  rw [mul_pow, mul_div_cancel_left₀ _ hz]

/-- General-irrep `(p, q)` open-lattice matrix Wilson-loop area law (Wilson `exp(-S_W)`):
`(∫ d_{p,q}⁻¹ χ_{p,q}(rectWilsonLoop U) exp(-S_W(β, U)) dμ) / Z_W(β) =
(u_{p,q}(β))^(R * T)`. -/
theorem su3Haar_wilsonLoop_area_law_general (p q R T : ℕ) (β : ℝ) :
    (∫ U : LinkConfig R T,
        ((1 : ℂ) / (irrepDim p q : ℂ)) * su3MatChar p q (rectWilsonLoop U) *
          (Real.exp (-wilsonAction β U) : ℂ) ∂linkHaar R T) /
      (su3HaarWilsonZ R T β : ℂ) =
      (((su3CharRatio p q β ^ (R * T)) : ℝ) : ℂ) := by
  have hshift : ∀ U : LinkConfig R T,
      ((1 : ℂ) / (irrepDim p q : ℂ)) * su3MatChar p q (rectWilsonLoop U) *
          (Real.exp (-wilsonAction β U) : ℂ) =
        (Real.exp (-β * ((R * T : ℕ) : ℝ)) : ℂ) *
          (((1 : ℂ) / (irrepDim p q : ℂ)) * su3MatChar p q (rectWilsonLoop U) *
            (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T,
              (plaquette U r t).mat.trace.re) : ℂ)) := fun U => by
    have hre : Real.exp (-wilsonAction β U) = Real.exp (-β * ((R * T : ℕ) : ℝ)) *
        Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) := by
      rw [← Real.exp_add]; congr 1; unfold wilsonAction
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]; ring
    rw [hre, Complex.ofReal_mul]; ring
  simp_rw [hshift, integral_const_mul]
  rw [su3HaarWilsonZ_eq_mul_rectZ, Complex.ofReal_mul]
  have hexp_ne : (Real.exp (-β * ((R * T : ℕ) : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [mul_div_mul_left _ _ hexp_ne]
  exact su3Haar_rectWilsonLoop_area_law_general p q R T β

end

end BotgeAnalysisLean
