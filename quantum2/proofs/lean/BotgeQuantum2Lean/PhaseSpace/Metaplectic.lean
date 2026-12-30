/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.BargmannHusimi
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Extended Metaplectic Group and Global Wigner Covariance

Formalizes symplectic symmetries of the Schrödinger Weyl system on `L²(ℝⁿ)`:

* `sympAction S`: linear action of `S ∈ Sp(2n, ℝ)` on phase space `ℝⁿ × ℝⁿ`, preserving
  `sympForm`.
* `MetaplecticExtended n`: the extended metaplectic group `Mpᶜ(2n)` of unitary operators
  intertwining `W_Schr(z)` with `W_Schr(S z)`.
* `proj_surjective` and `proj_ker_eq_circle`: exact sequence
  `1 → 𝕋 → Mpᶜ(2n) → Sp(2n, ℝ) → 1` via Stone–von Neumann uniqueness and Schur's lemma.
* Elementary generators: `chirpOp` (quadratic phase), `dilOp` (linear dilation), and
  `metaplecticFourier` / `metaplecticFourierNeg`.
* `wignerTransform_metaplectic`: global Wigner covariance
  `W(U ψ, U φ)(z) = W(ψ, φ)(S⁻¹ z)` for every `(U, S) ∈ Mpᶜ(2n)`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal BigOperators Matrix
open MeasureTheory Filter Complex Real

namespace BotgeQuantum2Lean.PhaseSpace

section SymplecticAction

/-- Convert `z = (q, p) ∈ ℝⁿ × ℝⁿ` to a block vector `Fin n ⊕ Fin n → ℝ`. -/
def phaseToSum (n : ℕ) (z : Rn n × Rn n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim z.1 z.2

/-- Convert a block vector `Fin n ⊕ Fin n → ℝ` back to `ℝⁿ × ℝⁿ`. -/
def sumToPhase (n : ℕ) (v : Fin n ⊕ Fin n → ℝ) : Rn n × Rn n :=
  (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr))

theorem sumToPhase_phaseToSum (n : ℕ) (z : Rn n × Rn n) :
    sumToPhase n (phaseToSum n z) = z := by
  ext j <;> rfl

theorem phaseToSum_sumToPhase (n : ℕ) (v : Fin n ⊕ Fin n → ℝ) :
    phaseToSum n (sumToPhase n v) = v := by
  ext (j | j) <;> rfl

/-- Symplectic form expressed via `Matrix.J (Fin n) ℝ` and `dotProduct`. -/
theorem sympForm_eq_dot_J (n : ℕ) (z₁ z₂ : Rn n × Rn n) :
    sympForm z₁ z₂ =
      dotProduct (phaseToSum n z₁) (-(Matrix.J (Fin n) ℝ).mulVec (phaseToSum n z₂)) := by
  unfold sympForm phaseToSum
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hdot : dotProduct (Sum.elim (⇑z₁.1) (⇑z₁.2))
      (-(Matrix.J (Fin n) ℝ).mulVec (Sum.elim (⇑z₂.1) (⇑z₂.2))) =
      ∑ j : Fin n, z₁.1 j * z₂.2 j - ∑ j : Fin n, z₁.2 j * z₂.1 j := by
    simp only [dotProduct, Matrix.J, Fintype.sum_sum_type, Pi.neg_apply, Matrix.fromBlocks_mulVec,
      Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
      zero_add, add_zero, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg,
      Function.comp_def]
    ring
  rw [hdot]
  congr 1
  · congr 1 with j; simp [mul_comm]
  · congr 1 with j; simp [mul_comm]

/-- Linear action of a symplectic matrix `S ∈ Sp(2n, ℝ)` on phase space `ℝⁿ × ℝⁿ`. -/
def sympAction {n : ℕ} (S : Matrix.symplecticGroup (Fin n) ℝ) :
    (Rn n × Rn n) ≃ₗ[ℝ] (Rn n × Rn n) where
  toFun z := sumToPhase n ((S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec (phaseToSum n z))
  invFun z :=
    sumToPhase n ((↑S⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec (phaseToSum n z))
  map_add' z₁ z₂ := by
    have hadd : phaseToSum n (z₁ + z₂) = phaseToSum n z₁ + phaseToSum n z₂ := by
      ext (j | j) <;> rfl
    rw [hadd, Matrix.mulVec_add]
    ext j <;> rfl
  map_smul' r z := by
    have hsm : phaseToSum n (r • z) = r • phaseToSum n z := by
      ext (j | j) <;> rfl
    rw [hsm, Matrix.mulVec_smul]
    ext j <;> rfl
  left_inv z := by
    dsimp only
    rw [phaseToSum_sumToPhase, Matrix.mulVec_mulVec]
    have hmul : (↑S⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * (S : Matrix _ _ ℝ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel S)
    rw [hmul, Matrix.one_mulVec, sumToPhase_phaseToSum]
  right_inv z := by
    dsimp only
    rw [phaseToSum_sumToPhase, Matrix.mulVec_mulVec]
    have hmul : (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * (↑S⁻¹ : Matrix _ _ ℝ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel S)
    rw [hmul, Matrix.one_mulVec, sumToPhase_phaseToSum]

theorem sympAction_one {n : ℕ} :
    sympAction (1 : Matrix.symplecticGroup (Fin n) ℝ) = LinearEquiv.refl ℝ (Rn n × Rn n) := by
  ext z : 1
  change sumToPhase n ((1 : Matrix _ _ ℝ).mulVec (phaseToSum n z)) = z
  rw [Matrix.one_mulVec, sumToPhase_phaseToSum]

theorem sympAction_mul {n : ℕ} (S₁ S₂ : Matrix.symplecticGroup (Fin n) ℝ) (z : Rn n × Rn n) :
    sympAction (S₁ * S₂) z = sympAction S₁ (sympAction S₂ z) := by
  change sumToPhase n (Matrix.mulVec ((S₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
      (S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) (phaseToSum n z)) =
    sumToPhase n ((S₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec
      (phaseToSum n (sumToPhase n ((S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec
        (phaseToSum n z)))))
  rw [phaseToSum_sumToPhase, Matrix.mulVec_mulVec]

theorem sympAction_symm {n : ℕ} (S : Matrix.symplecticGroup (Fin n) ℝ) :
    (sympAction S).symm = sympAction S⁻¹ := by
  ext z : 1; rfl

/-- Every symplectic matrix preserves the canonical symplectic form `sympForm`. -/
theorem sympForm_sympAction {n : ℕ} (S : Matrix.symplecticGroup (Fin n) ℝ)
    (z₁ z₂ : Rn n × Rn n) :
    sympForm (sympAction S z₁) (sympAction S z₂) = sympForm z₁ z₂ := by
  rw [sympForm_eq_dot_J, sympForm_eq_dot_J]
  have hact : ∀ z : Rn n × Rn n,
      phaseToSum n (sympAction S z) =
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec (phaseToSum n z) := fun z => by
    dsimp only [sympAction, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    exact phaseToSum_sumToPhase n _
  rw [hact z₁, hact z₂, dotProduct_neg, dotProduct_neg]
  congr 1
  calc
    ((S : Matrix _ _ ℝ).mulVec (phaseToSum n z₁)) ⬝ᵥ
        ((Matrix.J (Fin n) ℝ).mulVec ((S : Matrix _ _ ℝ).mulVec (phaseToSum n z₂)))
      = (phaseToSum n z₁ ᵥ* (S : Matrix _ _ ℝ)ᵀ) ⬝ᵥ
          ((Matrix.J (Fin n) ℝ * (S : Matrix _ _ ℝ)).mulVec (phaseToSum n z₂)) := by
          rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = phaseToSum n z₁ ⬝ᵥ
          (((S : Matrix _ _ ℝ)ᵀ * Matrix.J (Fin n) ℝ * (S : Matrix _ _ ℝ)).mulVec
            (phaseToSum n z₂)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = phaseToSum n z₁ ⬝ᵥ ((Matrix.J (Fin n) ℝ).mulVec (phaseToSum n z₂)) := by
          rw [SymplecticGroup.mem_iff'.mp S.2]

end SymplecticAction

/-! ### Extended metaplectic group `Mpᶜ(2n)` -/

section MetaplecticGroup

/-- An element of the extended metaplectic group `Mpᶜ(2n)`: a unitary operator `op` on `L²(ℝⁿ)`
covering a symplectic matrix `symp ∈ Sp(2n, ℝ)` via the Weyl covariance identity
`op (W(z) ψ) = W(S z) (op ψ)`. -/
@[ext]
structure MetaplecticExtended (n : ℕ) where
  /-- The unitary operator on `L²(ℝⁿ)`. -/
  op : L2 (Rn n) ≃ₗᵢ[ℂ] L2 (Rn n)
  /-- The covered symplectic matrix `S ∈ Sp(2n, ℝ)`. -/
  symp : Matrix.symplecticGroup (Fin n) ℝ
  /-- Metaplectic covariance intertwining the Schrödinger Weyl system. -/
  cov : ∀ (z : Rn n × Rn n) (ψ : L2 (Rn n)),
    op ((schrodingerWeyl (Rn n)).op z ψ) =
      (schrodingerWeyl (Rn n)).op (sympAction symp z) (op ψ)

instance instGroupMetaplecticExtended (n : ℕ) : Group (MetaplecticExtended n) where
  one :=
    { op := LinearIsometryEquiv.refl ℂ (L2 (Rn n))
      symp := 1
      cov := fun z ψ => by rw [sympAction_one]; rfl }
  mul M₁ M₂ :=
    { op := M₂.op.trans M₁.op
      symp := M₁.symp * M₂.symp
      cov := fun z ψ => by
        rw [LinearIsometryEquiv.trans_apply, M₂.cov, M₁.cov, sympAction_mul]; rfl }
  inv M :=
    { op := M.op.symm
      symp := M.symp⁻¹
      cov := fun z ψ => by
        apply M.op.injective
        rw [M.op.apply_symm_apply, M.cov, ← sympAction_mul, mul_inv_cancel, sympAction_one,
          M.op.apply_symm_apply]
        rfl }
  mul_assoc _ _ _ := by
    apply MetaplecticExtended.ext
    · ext ψ; rfl
    · exact mul_assoc _ _ _
  one_mul _ := by
    apply MetaplecticExtended.ext
    · ext ψ; rfl
    · exact one_mul _
  mul_one _ := by
    apply MetaplecticExtended.ext
    · ext ψ; rfl
    · exact mul_one _
  inv_mul_cancel M := by
    apply MetaplecticExtended.ext
    · apply LinearIsometryEquiv.ext; intro ψ; exact M.op.symm_apply_apply ψ
    · exact inv_mul_cancel M.symp

/-- Group homomorphism `Mpᶜ(2n) → Sp(2n, ℝ)` forgetting the unitary lift. -/
def MetaplecticExtended.proj (n : ℕ) :
    MetaplecticExtended n →* Matrix.symplecticGroup (Fin n) ℝ where
  toFun := MetaplecticExtended.symp
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Twisted Schrödinger Weyl system `W_S(z) := W_Schr(S z)` for any `S ∈ Sp(2n, ℝ)`. -/
def twistedSchrodingerWeyl {n : ℕ} (S : Matrix.symplecticGroup (Fin n) ℝ) :
    WeylSystem (Rn n) (L2 (Rn n)) where
  op z := (schrodingerWeyl (Rn n)).op (sympAction S z)
  isUnitary z := (schrodingerWeyl (Rn n)).isUnitary (sympAction S z)
  strongCont ψ :=
    ((schrodingerWeyl (Rn n)).strongCont ψ).comp
      (sympAction S).toLinearMap.continuous_of_finiteDimensional
  ccr z₁ z₂ := by
    rw [(schrodingerWeyl (Rn n)).ccr, sympForm_sympAction, map_add]

theorem twistedSchrodingerWeyl_isIrreducible {n : ℕ} (S : Matrix.symplecticGroup (Fin n) ℝ) :
    (twistedSchrodingerWeyl S).IsIrreducible := by
  intro K hK_cl hK_inv
  refine schrodingerWeyl_isIrreducible (V := Rn n) K hK_cl fun w x hx => ?_
  have hw := hK_inv (sympAction S⁻¹ w) x hx
  change (schrodingerWeyl (Rn n)).op (sympAction S (sympAction S⁻¹ w)) x ∈ K at hw
  rwa [← sympAction_mul, mul_inv_cancel, sympAction_one] at hw

/-- Surjectivity of `Mpᶜ(2n) → Sp(2n, ℝ)` via Stone–von Neumann uniqueness. -/
theorem MetaplecticExtended.proj_surjective (n : ℕ) :
    Function.Surjective (MetaplecticExtended.proj n) := by
  intro S
  have : Nontrivial (L2 (Rn n)) :=
    ⟨gaussGround (Rn n), 0, fun h => by
      have hn := norm_gaussGround (V := Rn n); rw [h, norm_zero] at hn; norm_num at hn⟩
  obtain ⟨U, hU⟩ := stone_von_neumann_irreducible (twistedSchrodingerWeyl S)
    (twistedSchrodingerWeyl_isIrreducible S)
  exact ⟨⟨U, S, hU⟩, rfl⟩

/-- Kernel of `Mpᶜ(2n) → Sp(2n, ℝ)` consists solely of unimodular scalar phases `𝕋`. -/
theorem MetaplecticExtended.proj_ker_eq_circle {n : ℕ} (M : MetaplecticExtended n) :
    M.symp = 1 ↔ ∃ c : Circle, ∀ ψ : L2 (Rn n), M.op ψ = (c : ℂ) • ψ := by
  constructor
  · intro hS
    have hcomm : ∀ z : Rn n × Rn n,
        M.op.toLinearIsometry.toContinuousLinearMap ∘L (schrodingerWeyl (Rn n)).op z =
          (schrodingerWeyl (Rn n)).op z ∘L M.op.toLinearIsometry.toContinuousLinearMap := by
      intro z; ext ψ : 1
      have hc := M.cov z ψ
      rw [hS, sympAction_one] at hc
      exact hc
    obtain ⟨c, hc⟩ := schur_schrodingerWeyl M.op.toLinearIsometry.toContinuousLinearMap hcomm
    have hc_apply : ∀ ψ : L2 (Rn n), M.op ψ = c • ψ := fun ψ =>
      congrArg (fun T : L2 (Rn n) →L[ℂ] L2 (Rn n) => T ψ) hc
    have hnorm_c : ‖c‖ = 1 := by
      have h1 := M.op.norm_map (gaussGround (Rn n))
      rw [hc_apply, norm_smul, norm_gaussGround, mul_one] at h1
      exact h1
    exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hnorm_c⟩, hc_apply⟩
  · rintro ⟨c, hc⟩
    have hne : (c : ℂ) ≠ 0 := by
      intro h0
      have hn : ‖(c : ℂ)‖ = 1 := Circle.norm_coe c
      rw [h0, norm_zero] at hn; norm_num at hn
    by_contra hS
    -- If `sympAction M.symp z ≠ z` for some `z`, then `W(S z) = W(z)` contradicts CCR.
    have hex : ∃ z : Rn n × Rn n, sympAction M.symp z ≠ z := by
      by_contra! hall
      apply hS
      apply Subtype.ext
      ext i j
      cases j with
      | inl j =>
        have hval := hall (sumToPhase n (Pi.single (Sum.inl j) 1))
        have hsum := congrArg (phaseToSum n) hval
        rw [sympAction] at hsum
        dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hsum
        rw [phaseToSum_sumToPhase, phaseToSum_sumToPhase] at hsum
        have hi := congrFun hsum i
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using hi
      | inr j =>
        have hval := hall (sumToPhase n (Pi.single (Sum.inr j) 1))
        have hsum := congrArg (phaseToSum n) hval
        rw [sympAction] at hsum
        dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hsum
        rw [phaseToSum_sumToPhase, phaseToSum_sumToPhase] at hsum
        have hi := congrFun hsum i
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using hi
    obtain ⟨z, hz⟩ := hex
    have hWeq : (schrodingerWeyl (Rn n)).op (sympAction M.symp z) =
        (schrodingerWeyl (Rn n)).op z := by
      ext ψ : 1
      have h1 := M.cov z ψ
      rw [hc, hc, map_smul] at h1
      exact smul_right_injective (L2 (Rn n)) hne h1.symm
    have h1 := congrArg (fun T => ⟪gaussGround (Rn n), T (gaussGround (Rn n))⟫_ℂ) hWeq
    -- Apply `W(z)⁻¹` to get `W(S z - z) = e^{i θ} I`
    have hunit : (schrodingerWeyl (Rn n)).op (sympAction M.symp z - z) =
        Complex.exp ((Complex.I / 2) * (sympForm (-z) (sympAction M.symp z) : ℂ)) • 1 := by
      have hmul := congrArg (fun T => (schrodingerWeyl (Rn n)).op (-z) ∘L T) hWeq
      simp only [(schrodingerWeyl (Rn n)).ccr, neg_add_cancel, sympForm_neg_left,
        sympForm_self, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
        (schrodingerWeyl (Rn n)).op_zero] at hmul
      ext ψ : 1
      have h2 := congrArg (fun T => T ψ) hmul
      rw [show sympAction M.symp z - z = -z + sympAction M.symp z by abel]
      have hph : Complex.exp ((Complex.I / 2) * -(sympForm z (sympAction M.symp z) : ℂ)) *
          Complex.exp (-(Complex.I / 2) * (-sympForm z (sympAction M.symp z) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; convert Complex.exp_zero; ring
      have h3 := congrArg (fun v => Complex.exp ((Complex.I / 2) *
        -(sympForm z (sympAction M.symp z) : ℂ)) • v) h2
      simp only [smul_apply, smul_smul, Complex.ofReal_neg] at h3
      rw [hph, one_smul] at h3
      simpa [sympForm_neg_left] using h3
    -- Set `d = sympAction M.symp z - z ≠ 0`, evaluate `inner_gaussGround_schrodingerOp`!
    set d := sympAction M.symp z - z
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hz
    have hnorm_pos : 0 < ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h10 : ‖d.1‖ = 0 := by nlinarith [sq_nonneg ‖d.1‖, sq_nonneg ‖d.2‖]
      have h20 : ‖d.2‖ = 0 := by nlinarith [sq_nonneg ‖d.1‖, sq_nonneg ‖d.2‖]
      exact hd_ne (Prod.ext (norm_eq_zero.mp h10) (norm_eq_zero.mp h20))
    have hnorm_eq := congrArg (fun T => ‖⟪gaussGround (Rn n), T (gaussGround (Rn n))⟫_ℂ‖) hunit
    rw [inner_gaussGround_schrodingerOp, Complex.norm_exp,
      smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_gaussGround, norm_mul, Complex.norm_exp] at hnorm_eq
    have hre1 : (-((‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 : ℝ) : ℂ) / 4).re = -(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) / 4 := by
      norm_cast
    have hre2 : ((Complex.I / 2) * (sympForm (-z) (sympAction M.symp z) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre1, hre2, Real.exp_zero] at hnorm_eq
    have : -(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) / 4 = 0 := Real.exp_injective (by simpa using hnorm_eq)
    linarith

/-! ### Global Wigner covariance for ALL `M ∈ Mpᶜ(2n)` (Schur + Husimi positivity!) -/

/-- `parityL2 (Rn n)` intertwines `W(z)` with `W(-z)`. -/
theorem parityL2_intertwine_weyl {n : ℕ} (z : Rn n × Rn n) (ψ : L2 (Rn n)) :
    parityL2 (Rn n) ((schrodingerWeyl (Rn n)).op z ψ) =
      (schrodingerWeyl (Rn n)).op (-z) (parityL2 (Rn n) ψ) := by
  apply L2_ext_ae
  have hmp1 := Measure.measurePreserving_neg (volume : Measure (Rn n))
  have hmp2 := measurePreserving_sub_right (volume : Measure (Rn n)) (-z.1)
  rw [schrodingerWeyl_op, schrodingerWeyl_op]
  filter_upwards [parityL2_coeFn (schrodingerOp z ψ),
    hmp1.quasiMeasurePreserving.ae_eq_comp (schrodingerOp_coeFn z ψ),
    schrodingerOp_coeFn (-z) (parityL2 (Rn n) ψ),
    hmp2.quasiMeasurePreserving.ae_eq_comp (parityL2_coeFn ψ)] with x hx1 hx2 hx3 hx4
  dsimp only [Function.comp_apply] at hx2 hx4
  rw [hx1, hx2, hx3]
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hx4]
  congr 2
  abel

/-- Global **Metaplectic Wigner Covariance** for ALL `M ∈ Mpᶜ(2n)`:
`W(U ψ, U φ)(z) = W(ψ, φ)(S⁻¹ z)`. -/
theorem wignerTransform_metaplectic {n : ℕ} (M : MetaplecticExtended n)
    (ψ φ : L2 (Rn n)) (z : Rn n × Rn n) :
    wignerTransform (M.op ψ) (M.op φ) z =
      wignerTransform ψ φ (sympAction M.symp⁻¹ z) := by
  have hcomm_c : ∃ c : ℂ, ∀ u : L2 (Rn n),
      parityL2 (Rn n) (M.op u) = c • M.op (parityL2 (Rn n) u) := by
    let T : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
      ((parityL2 (Rn n)).trans
        (M.op.trans ((parityL2 (Rn n)).trans M.op.symm))).toLinearIsometry.toContinuousLinearMap
    have hT : ∀ w : Rn n × Rn n,
        T ∘L (schrodingerWeyl (Rn n)).op w = (schrodingerWeyl (Rn n)).op w ∘L T := by
      intro w; ext u : 1
      change M.op.symm (parityL2 (Rn n)
          (M.op (parityL2 (Rn n) ((schrodingerWeyl (Rn n)).op w u)))) =
        (schrodingerWeyl (Rn n)).op w (M.op.symm (parityL2 (Rn n) (M.op (parityL2 (Rn n) u))))
      rw [parityL2_intertwine_weyl, M.cov, parityL2_intertwine_weyl, map_neg, neg_neg]
      have hc := (M⁻¹ : MetaplecticExtended n).cov (sympAction M.symp w)
        (parityL2 (Rn n) (M.op (parityL2 (Rn n) u)))
      change M.op.symm ((schrodingerWeyl (Rn n)).op (sympAction M.symp w)
        (parityL2 (Rn n) (M.op (parityL2 (Rn n) u)))) =
        (schrodingerWeyl (Rn n)).op (sympAction M.symp⁻¹ (sympAction M.symp w))
          (M.op.symm (parityL2 (Rn n) (M.op (parityL2 (Rn n) u)))) at hc
      rw [hc, ← sympAction_mul, inv_mul_cancel, sympAction_one]; rfl
    obtain ⟨c, hc⟩ := schur_schrodingerWeyl T hT
    refine ⟨c, fun u => ?_⟩
    have h := congrArg (fun S : L2 (Rn n) →L[ℂ] L2 (Rn n) => S (parityL2 (Rn n) u)) hc
    change M.op.symm (parityL2 (Rn n) (M.op (parityL2 (Rn n) (parityL2 (Rn n) u)))) =
      c • parityL2 (Rn n) u at h
    rw [parityL2_apply_parityL2] at h
    have h' := congrArg M.op h
    rw [M.op.apply_symm_apply, map_smul] at h'
    exact h'
  obtain ⟨c, hc⟩ := hcomm_c
  have hc_sq : c ^ 2 = 1 := by
    have h := congrArg (parityL2 (Rn n)) (hc (gaussGround (Rn n)))
    rw [parityL2_apply_parityL2, map_smul, hc, smul_smul, parityL2_apply_parityL2] at h
    have h' : (c ^ 2 - 1) • M.op (gaussGround (Rn n)) = 0 := by
      rw [sub_smul, one_smul, pow_two, ← h, sub_self]
    have hne : M.op (gaussGround (Rn n)) ≠ 0 := by
      intro h0
      have hn := M.op.norm_map (gaussGround (Rn n))
      rw [h0, norm_zero, norm_gaussGround] at hn; norm_num at hn
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hne)
  have hw_c : ∀ (u v : L2 (Rn n)) (w : Rn n × Rn n),
      wignerTransform (M.op u) (M.op v) w =
        star c * wignerTransform u v (sympAction M.symp⁻¹ w) := by
    intro u v w
    rw [wignerTransform_eq_parity_inner, wignerTransform_eq_parity_inner, hc v, map_smul,
      inner_smul_left]
    have hcov : (schrodingerWeyl (Rn n)).op ((2 : ℝ) • w) (M.op (parityL2 (Rn n) v)) =
        M.op ((schrodingerWeyl (Rn n)).op ((2 : ℝ) • sympAction M.symp⁻¹ w)
          (parityL2 (Rn n) v)) := by
      have hm := M.cov ((2 : ℝ) • sympAction M.symp⁻¹ w) (parityL2 (Rn n) v)
      rw [map_smul, ← sympAction_mul, mul_inv_cancel, sympAction_one] at hm
      exact hm.symm
    rw [hcov, M.op.inner_map_map, Complex.star_def]
    ring
  have hc_eq_one : c = 1 := by
    have hcases : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc_sq
    rcases hcases with rfl | rfl
    · rfl
    · exfalso
      have hhus := husimi_eq_wigner_gaussian_conv (M.op (gaussGround (Rn n))) 0
      simp_rw [hw_c (gaussGround (Rn n)) (gaussGround (Rn n)), wignerTransform_gaussGround,
        finrank_euclideanSpace_fin, star_neg, star_one, neg_one_mul] at hhus
      have hpos_int : 0 < ∫ w : Rn n × Rn n,
          (Real.pi⁻¹ ^ n * Real.exp (-((‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
            ‖(sympAction M.symp⁻¹ w).2‖ ^ 2 : ℝ)))) *
          (Real.pi⁻¹ ^ n * Real.exp (-(‖(0 - w.1)‖ ^ 2 + ‖(0 - w.2)‖ ^ 2 : ℝ))) := by
        have hcont_f : Continuous fun w : Rn n × Rn n =>
            (Real.pi⁻¹ ^ n * Real.exp (-((‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
              ‖(sympAction M.symp⁻¹ w).2‖ ^ 2 : ℝ)))) *
            (Real.pi⁻¹ ^ n * Real.exp (-(‖(0 - w.1)‖ ^ 2 + ‖(0 - w.2)‖ ^ 2 : ℝ))) := by
          have hs_cont : Continuous (sympAction M.symp⁻¹) :=
            (sympAction M.symp⁻¹).toLinearMap.continuous_of_finiteDimensional
          exact (continuous_const.mul (Real.continuous_exp.comp
            (((hs_cont.fst.norm.pow 2).add (hs_cont.snd.norm.pow 2)).neg))).mul
            (continuous_const.mul (Real.continuous_exp.comp
              ((((continuous_const.sub continuous_fst).norm.pow 2).add
                ((continuous_const.sub continuous_snd).norm.pow 2)).neg)))
        refine integral_pos_of_integrable_nonneg_ne_zero hcont_f ?_
          (fun _ => by positivity) (x := 0) (by positivity)
        have hdom : Integrable (fun w : Rn n × Rn n =>
            (Real.pi⁻¹ ^ n * 1) * (Real.pi⁻¹ ^ n * Real.exp (-(‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))))
            volume := by
          have h1 : Integrable (fun x : Rn n => Real.exp (-(1 : ℝ) * ‖x‖ ^ 2)) volume := by
            have hc' := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
              (V := Rn n) (b := (1 : ℂ)) one_pos 0 (0 : Rn n)
            exact hc'.norm.congr (Eventually.of_forall fun x => by
              dsimp only
              rw [Complex.norm_exp]; congr 1
              rw [show -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ) =
                (((-(1 : ℝ) * ‖x‖ ^ 2 : ℝ)) : ℂ) by push_cast; ring, Complex.ofReal_re])
          have hprod : Integrable (fun w : Rn n × Rn n =>
              Real.exp (-(1 : ℝ) * ‖w.1‖ ^ 2) * Real.exp (-(1 : ℝ) * ‖w.2‖ ^ 2)) volume :=
            h1.mul_prod h1
          exact (hprod.const_mul (Real.pi⁻¹ ^ n * Real.pi⁻¹ ^ n)).congr
            (Eventually.of_forall fun w => by dsimp only; rw [← Real.exp_add]; ring_nf)
        refine hdom.mono' hcont_f.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        simp only [zero_sub, norm_neg]
        have he1 : Real.exp (-((‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
            ‖(sympAction M.symp⁻¹ w).2‖ ^ 2 : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [sq_nonneg ‖(sympAction M.symp⁻¹ w).1‖,
            sq_nonneg ‖(sympAction M.symp⁻¹ w).2‖]
        gcongr
      have hre := congrArg Complex.re hhus
      rw [Complex.ofReal_re] at hre
      simp only [Prod.fst_zero, Prod.snd_zero] at hre
      have hcast_int : (∫ w : Rn n × Rn n,
          -(((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
            Complex.exp (-((‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
              ‖(sympAction M.symp⁻¹ w).2‖ ^ 2 : ℝ) : ℂ))) *
          (((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
            Complex.exp (-((‖(0 : Rn n) - w.1‖ ^ 2 + ‖(0 : Rn n) - w.2‖ ^ 2 : ℝ) : ℂ)))).re =
          -(∫ w : Rn n × Rn n,
            (Real.pi⁻¹ ^ n * Real.exp (-((‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
              ‖(sympAction M.symp⁻¹ w).2‖ ^ 2 : ℝ)))) *
            (Real.pi⁻¹ ^ n * Real.exp (-(‖(0 - w.1)‖ ^ 2 + ‖(0 - w.2)‖ ^ 2 : ℝ)))) := by
        have hdom_c : Integrable (fun w : Rn n × Rn n =>
            -(((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
              Complex.exp (-((‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
                ‖(sympAction M.symp⁻¹ w).2‖ ^ 2 : ℝ) : ℂ))) *
            (((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
              Complex.exp (-((‖(0 : Rn n) - w.1‖ ^ 2 + ‖(0 : Rn n) - w.2‖ ^ 2 : ℝ) : ℂ))))
            volume := by
          have h1 : Integrable (fun x : Rn n => Real.exp (-(1 : ℝ) * ‖x‖ ^ 2)) volume := by
            have hc' := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
              (V := Rn n) (b := (1 : ℂ)) one_pos 0 (0 : Rn n)
            exact hc'.norm.congr (Eventually.of_forall fun x => by
              dsimp only; rw [Complex.norm_exp]; congr 1
              rw [show -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ) =
                (((-(1 : ℝ) * ‖x‖ ^ 2 : ℝ)) : ℂ) by push_cast; ring, Complex.ofReal_re])
          have hdom : Integrable (fun w : Rn n × Rn n =>
              (Real.pi⁻¹ ^ n * Real.pi⁻¹ ^ n) *
                (Real.exp (-(1 : ℝ) * ‖w.1‖ ^ 2) * Real.exp (-(1 : ℝ) * ‖w.2‖ ^ 2))) volume :=
            (h1.mul_prod h1).const_mul _
          have hcont_c : Continuous fun w : Rn n × Rn n =>
              -(((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
                Complex.exp (-((‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
                  ‖(sympAction M.symp⁻¹ w).2‖ ^ 2 : ℝ) : ℂ))) *
              (((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
                Complex.exp (-((‖(0 : Rn n) - w.1‖ ^ 2 + ‖(0 : Rn n) - w.2‖ ^ 2 : ℝ) : ℂ))) := by
            have hs_cont : Continuous (sympAction M.symp⁻¹) :=
              (sympAction M.symp⁻¹).toLinearMap.continuous_of_finiteDimensional
            fun_prop
          refine hdom.mono' hcont_c.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
          rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Complex.norm_exp, Complex.norm_exp]
          simp only [Complex.neg_re, Complex.ofReal_re, zero_sub, norm_neg]
          rw [← Real.exp_add]
          have he1 : Real.exp (-(‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
              ‖(sympAction M.symp⁻¹ w).2‖ ^ 2)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [sq_nonneg ‖(sympAction M.symp⁻¹ w).1‖,
              sq_nonneg ‖(sympAction M.symp⁻¹ w).2‖]
          calc
            _ ≤ Real.pi⁻¹ ^ n * 1 * (Real.pi⁻¹ ^ n * Real.exp (-(‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) := by
                gcongr
            _ = _ := by ring_nf
        change Complex.reCLM (∫ w : Rn n × Rn n, _) = _
        rw [← Complex.reCLM.integral_comp_comm hdom_c, ← integral_neg]
        congr 1 with w
        rw [show -(((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
              Complex.exp (-((‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
                ‖(sympAction M.symp⁻¹ w).2‖ ^ 2 : ℝ) : ℂ))) *
            (((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
              Complex.exp (-((‖(0 : Rn n) - w.1‖ ^ 2 + ‖(0 : Rn n) - w.2‖ ^ 2 : ℝ) : ℂ))) =
            ((-((Real.pi⁻¹ ^ n * Real.exp (-(‖(sympAction M.symp⁻¹ w).1‖ ^ 2 +
              ‖(sympAction M.symp⁻¹ w).2‖ ^ 2))) *
            (Real.pi⁻¹ ^ n * Real.exp (-(‖(0 : Rn n) - w.1‖ ^ 2 +
              ‖(0 : Rn n) - w.2‖ ^ 2)))) : ℝ) : ℂ) by
              push_cast [Complex.ofReal_exp]; ring]
        simp only [Complex.reCLM_apply, Complex.ofReal_re]
      rw [hcast_int] at hre
      linarith [husimi_nonneg (M.op (gaussGround (Rn n))) 0]
  rw [hw_c, hc_eq_one, star_one, one_mul]

end MetaplecticGroup

/-! ### Elementary metaplectic generators -/

section Generators

/-- Quadratic chirp matrix `[[I, 0], [C, I]] ∈ Sp(2n, ℝ)` for symmetric `C = Cᵀ`. -/
def sympChirp {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : Cᵀ = C) :
    Matrix.symplecticGroup (Fin n) ℝ :=
  ⟨Matrix.fromBlocks 1 0 C 1, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    exact ⟨by simp [hC], by simp, by simp⟩⟩

/-- Quadratic chirp unitary operator `(chirpOp C hC ψ)(x) = e^{(i/2) xᵀ C x} ψ(x)`. -/
def chirpOp {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    L2 (Rn n) ≃ₗᵢ[ℂ] L2 (Rn n) :=
  mulPhaseL2
    (fun x : Rn n => Complex.exp ((Complex.I / 2) * ((dotProduct (⇑x) (C.mulVec (⇑x)) : ℝ) : ℂ)))
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (by
        have hdot : (fun x : Rn n => dotProduct (⇑x) (C.mulVec (⇑x))) =
            fun x : Rn n => ∑ i : Fin n, x i * ∑ j : Fin n, C i j * x j := by
          ext x; simp [dotProduct, Matrix.mulVec]
        rw [hdot]; fun_prop))))
    (fun x => by rw [Complex.norm_exp]; simp)

theorem chirpOp_coeFn {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ψ : L2 (Rn n)) :
    (chirpOp C ψ : Rn n → ℂ) =ᵐ[volume]
      fun x => Complex.exp ((Complex.I / 2) * ((dotProduct (⇑x) (C.mulVec (⇑x)) : ℝ) : ℂ)) * ψ x :=
  mulPhaseL2_coeFn _ _ _ ψ

/-- Chirp generator as an element of `Mpᶜ(2n)`. -/
def metaplecticChirp {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : Cᵀ = C) :
    MetaplecticExtended n where
  op := chirpOp C
  symp := sympChirp C hC
  cov z ψ := by
    rcases z with ⟨q, p⟩
    have hact : sympAction (sympChirp C hC) (q, p) =
        (q, WithLp.toLp 2 (C.mulVec (⇑q) + ⇑p)) := by
      ext j
      · simp [sympAction, sumToPhase, phaseToSum, sympChirp, Matrix.fromBlocks_mulVec]
      · simp [sympAction, sumToPhase, phaseToSum, sympChirp, Matrix.fromBlocks_mulVec]
    rw [hact, schrodingerWeyl_op, schrodingerWeyl_op]
    apply L2_ext_ae
    have hmp := measurePreserving_sub_right (volume : Measure (Rn n)) q
    filter_upwards [chirpOp_coeFn C (schrodingerOp (q, p) ψ),
      schrodingerOp_coeFn (q, p) ψ,
      schrodingerOp_coeFn (q, WithLp.toLp 2 (C.mulVec (⇑q) + ⇑p)) (chirpOp C ψ),
      hmp.quasiMeasurePreserving.ae_eq_comp (chirpOp_coeFn C ψ)] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply] at hx4
    rw [hx1, hx2, hx3, hx4,
      ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have hsym : dotProduct (⇑x) (C.mulVec (⇑q)) = dotProduct (⇑q) (C.mulVec (⇑x)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC, dotProduct_comm]
    have hquad : dotProduct (⇑x) (C.mulVec (⇑x)) - dotProduct (⇑(x - q)) (C.mulVec (⇑(x - q))) =
        2 * dotProduct (⇑x) (C.mulVec (⇑q)) - dotProduct (⇑q) (C.mulVec (⇑q)) := by
      have hsub : (⇑(x - q) : Fin n → ℝ) = ⇑x - ⇑q := rfl
      rw [hsub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
      ring
    have hin1 : ⟪q, WithLp.toLp 2 (C.mulVec (⇑q) + ⇑p)⟫_ℝ =
        dotProduct (⇑q) (C.mulVec (⇑q)) + ⟪q, p⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply,
        RCLike.inner_apply, conj_trivial]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hin2 : ⟪WithLp.toLp 2 (C.mulVec (⇑q) + ⇑p), x⟫_ℝ =
        dotProduct (⇑x) (C.mulVec (⇑q)) + ⟪p, x⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply,
        RCLike.inner_apply, conj_trivial]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hin1, hin2]
    have hqc : ((dotProduct (⇑x) (C.mulVec (⇑x)) : ℝ) : ℂ) -
        ((dotProduct (⇑(x - q)) (C.mulVec (⇑(x - q))) : ℝ) : ℂ) =
        2 * ((dotProduct (⇑x) (C.mulVec (⇑q)) : ℝ) : ℂ) -
          ((dotProduct (⇑q) (C.mulVec (⇑q)) : ℝ) : ℂ) := by
      exact_mod_cast hquad
    push_cast; linear_combination (Complex.I / 2) * hqc

/-- Block-diagonal dilation matrix `[[L, 0], [0, (L⁻¹)ᵀ]] ∈ Sp(2n, ℝ)`. -/
def sympDil {n : ℕ} (L : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    Matrix.symplecticGroup (Fin n) ℝ :=
  ⟨Matrix.fromBlocks (L : Matrix _ _ ℝ) 0 0 ((↑L⁻¹ : Matrix _ _ ℝ)ᵀ), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero]
    rw [← Matrix.transpose_mul]
    have hmul : (↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (L : Matrix _ _ ℝ) = 1 :=
      congrArg Units.val (inv_mul_cancel L)
    rw [hmul, Matrix.transpose_one]⟩

/-- Linear equivalence on `ℝⁿ` induced by an invertible `n × n` matrix `L`. -/
def matrixToEquiv {n : ℕ} (L : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Rn n ≃ₗ[ℝ] Rn n where
  toFun x := WithLp.toLp 2 ((L : Matrix _ _ ℝ).mulVec (⇑x))
  invFun x := WithLp.toLp 2 ((↑L⁻¹ : Matrix _ _ ℝ).mulVec (⇑x))
  map_add' x y := by ext j; simp [Matrix.mulVec_add]
  map_smul' r x := by ext j; simp [Matrix.mulVec_smul]
  left_inv x := by
    ext j
    change ((↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ).mulVec ((L : Matrix (Fin n) (Fin n) ℝ).mulVec (⇑x)))
      j = x j
    rw [Matrix.mulVec_mulVec]
    have hm : (↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (L : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      congrArg Units.val (inv_mul_cancel L)
    rw [hm, Matrix.one_mulVec]
  right_inv x := by
    ext j
    change ((L : Matrix (Fin n) (Fin n) ℝ).mulVec ((↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ).mulVec (⇑x)))
      j = x j
    rw [Matrix.mulVec_mulVec]
    have hm : (L : Matrix (Fin n) (Fin n) ℝ) * (↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      congrArg Units.val (mul_inv_cancel L)
    rw [hm, Matrix.one_mulVec]

/-- Dilation generator as an element of `Mpᶜ(2n)`. -/
def metaplecticDil {n : ℕ} (L : (Matrix (Fin n) (Fin n) ℝ)ˣ) : MetaplecticExtended n where
  op := dilateL2 (matrixToEquiv L)
  symp := sympDil L
  cov z ψ := by
    rcases z with ⟨q, p⟩
    have hact : sympAction (sympDil L) (q, p) =
        (WithLp.toLp 2 ((L : Matrix _ _ ℝ).mulVec (⇑q)),
         WithLp.toLp 2 (((↑L⁻¹ : Matrix _ _ ℝ)ᵀ).mulVec (⇑p))) := by
      ext j <;> simp [sympAction, sumToPhase, phaseToSum, sympDil, Matrix.fromBlocks_mulVec]
    rw [hact, schrodingerWeyl_op, schrodingerWeyl_op]
    apply L2_ext_ae
    have hqmp : QuasiMeasurePreserving (matrixToEquiv L).symm volume volume := by
      refine ⟨(matrixToEquiv L).symm.toLinearMap.continuous_of_finiteDimensional.measurable
        |>.aemeasurable,
        ?_⟩
      rw [map_linearEquiv_volume (matrixToEquiv L).symm]
      exact Measure.smul_absolutelyContinuous
    filter_upwards [dilateL2_coeFn (matrixToEquiv L) (schrodingerOp (q, p) ψ),
      hqmp.ae_eq_comp (schrodingerOp_coeFn (q, p) ψ),
      schrodingerOp_coeFn (WithLp.toLp 2 ((L : Matrix _ _ ℝ).mulVec (⇑q)),
        WithLp.toLp 2 (((↑L⁻¹ : Matrix _ _ ℝ)ᵀ).mulVec (⇑p))) (dilateL2 (matrixToEquiv L) ψ),
      (measurePreserving_sub_right volume
        (WithLp.toLp 2 ((L : Matrix _ _ ℝ).mulVec (⇑q)))).quasiMeasurePreserving.ae_eq_comp
        (dilateL2_coeFn (matrixToEquiv L) ψ)] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply] at hx2 hx4
    rw [hx1, hx2, hx3, hx4, mul_left_comm (Complex.exp _)]
    congr 1
    have hinner : ∀ (u : Rn n),
        ⟪WithLp.toLp 2 (((↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ)ᵀ).mulVec (⇑p)),
          WithLp.toLp 2 ((L : Matrix (Fin n) (Fin n) ℝ).mulVec (⇑u))⟫_ℝ = ⟪p, u⟫_ℝ := by
      intro u
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have hdot : dotProduct (((↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ)ᵀ).mulVec (⇑p))
          ((L : Matrix (Fin n) (Fin n) ℝ).mulVec (⇑u)) = dotProduct (⇑p) (⇑u) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        rw [show ((⇑p) ᵥ* (↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ)) ᵥ* (L : Matrix (Fin n) (Fin n) ℝ) =
          (⇑p) ᵥ* ((↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (L : Matrix (Fin n) (Fin n) ℝ)) from
            Matrix.vecMul_vecMul _ _ _]
        have hm' : (↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (L : Matrix (Fin n) (Fin n) ℝ) = 1 :=
          congrArg Units.val (inv_mul_cancel L)
        rw [hm', Matrix.vecMul_one]
      simpa [dotProduct, mul_comm] using hdot
    have hin_qp : ⟪WithLp.toLp 2 ((L : Matrix (Fin n) (Fin n) ℝ).mulVec (⇑q)),
        WithLp.toLp 2 (((↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ)ᵀ).mulVec (⇑p))⟫_ℝ = ⟪q, p⟫_ℝ := by
      rw [real_inner_comm, hinner q, real_inner_comm]
    have hin_px : ⟪WithLp.toLp 2 (((↑L⁻¹ : Matrix (Fin n) (Fin n) ℝ)ᵀ).mulVec (⇑p)), x⟫_ℝ =
        ⟪p, (matrixToEquiv L).symm x⟫_ℝ := by
      conv_lhs => rw [← (matrixToEquiv L).apply_symm_apply x]
      exact hinner ((matrixToEquiv L).symm x)
    rw [hin_qp, hin_px]
    congr 1; congr 1
    rw [map_sub]
    change (matrixToEquiv L).symm x - q =
      (matrixToEquiv L).symm x - (matrixToEquiv L).symm (matrixToEquiv L q)
    rw [(matrixToEquiv L).symm_apply_apply]

/-- The inverse physics-normalized Fourier transform lifts `symJ = [[0, -I], [I, 0]]`. -/
def metaplecticFourier (n : ℕ) : MetaplecticExtended n where
  op := physFourierInv (Rn n)
  symp := SymplecticGroup.symJ (Fin n) ℝ
  cov z ψ := by
    rcases z with ⟨q, p⟩
    have hact : sympAction (SymplecticGroup.symJ (Fin n) ℝ) (q, p) = (-p, q) := by
      ext j <;> simp [sympAction, sumToPhase, phaseToSum, SymplecticGroup.coe_J,
        Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
    rw [hact, schrodingerWeyl_op, schrodingerWeyl_op, schrodingerOp_apply, schrodingerOp_apply,
      map_smul, physFourierInv_comp_modL2, physFourierInv_comp_shiftL2]
    have hbraid := modL2_comp_shiftL2 q (-p) (physFourierInv (Rn n) ψ)
    have hinv : shiftL2 (-p) (modL2 q (physFourierInv (Rn n) ψ)) =
        Complex.exp (-Complex.I * ⟪q, -p⟫_ℝ) •
          modL2 q (shiftL2 (-p) (physFourierInv (Rn n) ψ)) := by
      rw [hbraid, smul_smul, ← Complex.exp_add]
      have hz : -Complex.I * (⟪q, -p⟫_ℝ : ℂ) + Complex.I * (⟪q, -p⟫_ℝ : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero, one_smul]
    rw [hinv, smul_smul, ← Complex.exp_add]
    congr 1; congr 1
    rw [inner_neg_right, inner_neg_left, real_inner_comm p q]
    push_cast; ring

/-- The physics-normalized Fourier transform lifts `symJ⁻¹ = [[0, I], [-I, 0]]`. -/
def metaplecticFourierNeg (n : ℕ) : MetaplecticExtended n :=
  (metaplecticFourier n)⁻¹

end Generators

end BotgeQuantum2Lean.PhaseSpace
