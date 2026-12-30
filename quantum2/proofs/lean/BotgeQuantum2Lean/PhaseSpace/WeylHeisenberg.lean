/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.FourierL2
public import BotgeQuantum2Lean.Core.UnitaryGroup

/-!
# Continuous Weyl–Heisenberg Operators and the Schrödinger Representation

Defines the canonical symplectic form `sympForm` on phase space `V × V`, the abstract structure
`WeylSystem V H` of a strongly continuous unitary projective representation satisfying the Weyl
canonical commutation relations (CCR), the concrete Schrödinger representation `schrodingerWeyl V`
on `L²(V)`, and the key analytic tools feeding Stone–von Neumann uniqueness:

* `coherent_plancherel` and `coherent_plancherel_inner`: exact orthogonality/ambiguity identity
  `(2π)^{-n} ∫_{V×V} star ⟪W z φ₁, ψ₁⟫ ⟪W z φ₂, ψ₂⟫ = ⟪φ₂, φ₁⟫ ⟪ψ₁, ψ₂⟫`.
* `inner_gaussGround_schrodingerOp`: Gaussian matrix coefficient
  `⟪g₀, W(q, p) g₀⟫ = exp(-(‖q‖² + ‖p‖²)/4)`.
* `dense_span_schrodingerWeyl_gaussGround`: cyclicity of the Gaussian ground state.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal
open MeasureTheory Filter Complex Real SchwartzMap

namespace BotgeQuantum2Lean.PhaseSpace

section SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Canonical symplectic form on `V × V`: `σ((q₁, p₁), (q₂, p₂)) = ⟪q₁, p₂⟫ - ⟪p₁, q₂⟫`. -/
def sympForm (z₁ z₂ : V × V) : ℝ :=
  ⟪z₁.1, z₂.2⟫_ℝ - ⟪z₁.2, z₂.1⟫_ℝ

/-- Standard complex structure / symplectic rotation `J(q, p) = (-p, q)` on `V × V`. -/
def sympJ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (V × V) ≃ₗᵢ[ℝ] (V × V) where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  map_add' z₁ z₂ := by ext <;> simp [add_comm]
  map_smul' r z := by ext <;> simp
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  norm_map' z := by
    simp [Prod.norm_def, max_comm]

theorem sympJ_apply (z : V × V) : sympJ V z = (-z.2, z.1) := rfl

theorem sympJ_symm_apply (z : V × V) : (sympJ V).symm z = (z.2, -z.1) := rfl

theorem sympJ_sympJ (z : V × V) : sympJ V (sympJ V z) = -z := by
  ext <;> simp [sympJ]

theorem sympForm_skew (z₁ z₂ : V × V) : sympForm z₁ z₂ = -sympForm z₂ z₁ := by
  unfold sympForm
  rw [real_inner_comm z₁.1 z₂.2, real_inner_comm z₁.2 z₂.1]
  ring

@[simp]
theorem sympForm_self (z : V × V) : sympForm z z = 0 := by
  unfold sympForm
  rw [real_inner_comm z.2 z.1, sub_self]

theorem sympForm_add_left (z₁ z₂ w : V × V) :
    sympForm (z₁ + z₂) w = sympForm z₁ w + sympForm z₂ w := by
  unfold sympForm
  simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

theorem sympForm_add_right (z w₁ w₂ : V × V) :
    sympForm z (w₁ + w₂) = sympForm z w₁ + sympForm z w₂ := by
  unfold sympForm
  simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

theorem sympForm_neg_left (z w : V × V) : sympForm (-z) w = -sympForm z w := by
  unfold sympForm
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left]
  ring

theorem sympForm_neg_right (z w : V × V) : sympForm z (-w) = -sympForm z w := by
  unfold sympForm
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right]
  ring

theorem sympForm_sub_left (z₁ z₂ w : V × V) :
    sympForm (z₁ - z₂) w = sympForm z₁ w - sympForm z₂ w := by
  rw [sub_eq_add_neg, sympForm_add_left, sympForm_neg_left, ← sub_eq_add_neg]

theorem sympForm_sub_right (z w₁ w₂ : V × V) :
    sympForm z (w₁ - w₂) = sympForm z w₁ - sympForm z w₂ := by
  rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, ← sub_eq_add_neg]

theorem sympForm_smul_left (r : ℝ) (z w : V × V) :
    sympForm (r • z) w = r * sympForm z w := by
  unfold sympForm
  simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, starRingEnd_apply, star_trivial]
  ring

theorem sympForm_smul_right (r : ℝ) (z w : V × V) :
    sympForm z (r • w) = r * sympForm z w := by
  unfold sympForm
  simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right]
  ring

theorem sympForm_zero_left (w : V × V) : sympForm 0 w = 0 := by simp [sympForm]

theorem sympForm_zero_right (z : V × V) : sympForm z 0 = 0 := by simp [sympForm]

theorem sympForm_eq_inner_sympJ (z₁ z₂ : V × V) :
    sympForm z₁ z₂ = ⟪(sympJ V z₁).1, z₂.1⟫_ℝ + ⟪(sympJ V z₁).2, z₂.2⟫_ℝ := by
  unfold sympForm
  simp only [sympJ_apply, inner_neg_left]
  ring

theorem sympForm_sympJ (z₁ z₂ : V × V) :
    sympForm (sympJ V z₁) (sympJ V z₂) = sympForm z₁ z₂ := by
  unfold sympForm
  simp only [sympJ_apply, inner_neg_left, inner_neg_right]
  ring

end SymplecticForm

/-! ### Abstract Weyl systems -/

/-- A strongly continuous unitary Weyl system over phase space `V × V` acting on a complex Hilbert
space `H`, satisfying the Weyl canonical commutation relations:
`W(z₁) W(z₂) = e^{-i σ(z₁, z₂) / 2} W(z₁ + z₂)`. -/
structure WeylSystem (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The Weyl displacement operator `W(z) ∈ B(H)` at phase-space point `z = (q, p)`. -/
  op : V × V → (H →L[ℂ] H)
  /-- Every `W(z)` is unitary. -/
  isUnitary : ∀ z : V × V, (op z).adjoint ∘L op z = 1 ∧ op z ∘L (op z).adjoint = 1
  /-- Strong continuity of `z ↦ W(z) ψ` for every `ψ ∈ H`. -/
  strongCont : ∀ ψ : H, Continuous fun z : V × V => op z ψ
  /-- Weyl canonical commutation relations (CCR). -/
  ccr : ∀ z₁ z₂ : V × V,
    op z₁ ∘L op z₂ = Complex.exp (-(Complex.I / 2) * sympForm z₁ z₂) • op (z₁ + z₂)

namespace WeylSystem

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem op_apply_ccr (W : WeylSystem V H) (z₁ z₂ : V × V) (ψ : H) :
    W.op z₁ (W.op z₂ ψ) =
      Complex.exp (-(Complex.I / 2) * sympForm z₁ z₂) • W.op (z₁ + z₂) ψ := by
  have h := congrArg (fun T : H →L[ℂ] H => T ψ) (W.ccr z₁ z₂)
  simpa using h

theorem op_zero (W : WeylSystem V H) : W.op 0 = 1 := by
  have h0 : W.op 0 ∘L W.op 0 = W.op 0 := by
    simpa [sympForm_zero_left] using W.ccr 0 0
  calc
    W.op 0 = ((W.op 0).adjoint ∘L W.op 0) ∘L W.op 0 := by
      rw [(W.isUnitary 0).1]; rfl
    _ = (W.op 0).adjoint ∘L (W.op 0 ∘L W.op 0) := ContinuousLinearMap.comp_assoc _ _ _
    _ = (W.op 0).adjoint ∘L W.op 0 := by rw [h0]
    _ = 1 := (W.isUnitary 0).1

theorem adjoint_op (W : WeylSystem V H) (z : V × V) : (W.op z).adjoint = W.op (-z) := by
  have hmul : W.op z ∘L W.op (-z) = 1 := by
    have h := W.ccr z (-z)
    rw [sympForm_neg_right, sympForm_self, neg_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_smul, add_neg_cancel, W.op_zero] at h
    exact h
  calc
    (W.op z).adjoint = (W.op z).adjoint ∘L (W.op z ∘L W.op (-z)) := by
      rw [hmul]; rfl
    _ = ((W.op z).adjoint ∘L W.op z) ∘L W.op (-z) := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = W.op (-z) := by rw [(W.isUnitary z).1]; rfl

theorem inner_op_left (W : WeylSystem V H) (z : V × V) (u v : H) :
    ⟪W.op z u, v⟫_ℂ = ⟪u, W.op (-z) v⟫_ℂ := by
  rw [← W.adjoint_op z, ContinuousLinearMap.adjoint_inner_right]

theorem inner_op_right (W : WeylSystem V H) (z : V × V) (u v : H) :
    ⟪u, W.op z v⟫_ℂ = ⟪W.op (-z) u, v⟫_ℂ := by
  rw [← W.adjoint_op z, ContinuousLinearMap.adjoint_inner_left]

theorem inner_op_op (W : WeylSystem V H) (z₁ z₂ : V × V) (u v : H) :
    ⟪W.op z₁ u, W.op z₂ v⟫_ℂ =
      Complex.exp ((Complex.I / 2) * sympForm z₁ z₂) * ⟪u, W.op (z₂ - z₁) v⟫_ℂ := by
  rw [W.inner_op_left, W.op_apply_ccr, inner_smul_right]
  congr 1
  · congr 1
    rw [sympForm_neg_left]
    push_cast; ring
  · rw [neg_add_eq_sub]

theorem L2_gen_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : MeasureTheory.Lp (α := α) ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x : α, ‖f x‖ ^ 2 ∂μ := by
  have h : (‖f‖ ^ 2 : ℂ) = ∫ x : α, (‖f x‖ ^ 2 : ℂ) ∂μ := by
    have hi : ⟪f, f⟫_ℂ = ∫ x : α, ⟪f x, f x⟫_ℂ ∂μ := L2.inner_def f f
    have h1 : ⟪f, f⟫_ℂ = (‖f‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
    rw [← h1, hi]
    congr 1 with x
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)
  rw [← Complex.ofReal_inj]
  have hcast : ((∫ x : α, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ x : α, (‖f x‖ ^ 2 : ℂ) ∂μ := by
    rw [show (fun x : α => (‖f x‖ ^ 2 : ℂ)) = fun x => Complex.ofRealLI (‖f x‖ ^ 2) by
      ext x; simp]
    exact (Complex.ofRealLI.integral_comp_comm _).symm
  rw [Complex.ofReal_pow, hcast]
  exact h

theorem norm_op_apply (W : WeylSystem V H) (z : V × V) (ψ : H) : ‖W.op z ψ‖ = ‖ψ‖ := by
  have hsq : ‖W.op z ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h : ⟪W.op z ψ, W.op z ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [W.inner_op_op, sympForm_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        sub_self, W.op_zero]
      rfl
    have h' : ((‖W.op z ψ‖ : ℂ) ^ 2) = ((‖ψ‖ : ℂ) ^ 2) := by
      have h1 : ⟪W.op z ψ, W.op z ψ⟫_ℂ = (‖W.op z ψ‖ : ℂ) ^ 2 :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      have h2 : ⟪ψ, ψ⟫_ℂ = (‖ψ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      rw [← h1, ← h2]
      exact h
    exact_mod_cast h'
  nlinarith [norm_nonneg (W.op z ψ), norm_nonneg ψ]

theorem op_conj_phase (W : WeylSystem V H) (b z : V × V) (ψ : H) :
    W.op (-b) (W.op z (W.op b ψ)) =
      Complex.exp (Complex.I * sympForm b z) • W.op z ψ := by
  rw [W.op_apply_ccr, W.op_apply_ccr, smul_smul, ← Complex.exp_add]
  have hadd : -b + z + b = z := by abel
  rw [hadd]
  congr 2
  rw [sympForm_neg_left, sympForm_add_left, sympForm_neg_left, sympForm_self, neg_zero, zero_add]
  have hskew : sympForm z b = -sympForm b z := sympForm_skew z b
  rw [hskew]
  push_cast; ring

/-- Irreducibility of a Weyl system: the only closed `W`-invariant subspaces are `⊥` and `⊤`. -/
def IsIrreducible (W : WeylSystem V H) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ z : V × V, ∀ x ∈ K, W.op z x ∈ K) →
    K = ⊥ ∨ K = ⊤

/-- The closed cyclic subspace generated by applying `W` to a vector `v`. -/
def cyclicSubspace (W : WeylSystem V H) (v : H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range fun z : V × V => W.op z v)).topologicalClosure

theorem mem_cyclicSubspace_self (W : WeylSystem V H) (v : H) : v ∈ W.cyclicSubspace v := by
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨0, by change W.op 0 v = v; rw [W.op_zero]; exact one_apply_eq_self v⟩

theorem op_mem_cyclicSubspace (W : WeylSystem V H) (v : H) (z : V × V) :
    W.op z v ∈ W.cyclicSubspace v := by
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨z, rfl⟩

theorem cyclicSubspace_invariant (W : WeylSystem V H) (v : H) (z : V × V)
    {x : H} (hx : x ∈ W.cyclicSubspace v) : W.op z x ∈ W.cyclicSubspace v := by
  have hsub : Submodule.span ℂ (Set.range fun w : V × V => W.op w v) ≤
      (W.cyclicSubspace v).comap (W.op z).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    change W.op z (W.op w v) ∈ W.cyclicSubspace v
    rw [W.op_apply_ccr]
    exact (W.cyclicSubspace v).smul_mem _ (W.op_mem_cyclicSubspace v (z + w))
  have hcl : IsClosed ((W.cyclicSubspace v).comap (W.op z).toLinearMap : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage (W.op z).continuous
  exact (Submodule.topologicalClosure_minimal (s := Submodule.span ℂ
    (Set.range fun w : V × V => W.op w v)) hsub hcl) hx

end WeylSystem

/-! ### The Schrödinger Weyl system on `L²(V)` -/

section Schrodinger

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Concrete Schrödinger Weyl operator `W(q, p) = e^{-i ⟪q, p⟫ / 2} M_p T_q` on `L²(V)`. -/
def schrodingerOp (z : V × V) : L2 V →L[ℂ] L2 V :=
  Complex.exp (-(Complex.I / 2) * (⟪z.1, z.2⟫_ℝ : ℂ)) •
    ((modL2 z.2).toLinearIsometry.toContinuousLinearMap ∘L
      (shiftL2 z.1).toLinearIsometry.toContinuousLinearMap)

theorem schrodingerOp_apply (z : V × V) (ψ : L2 V) :
    schrodingerOp z ψ =
      Complex.exp (-(Complex.I / 2) * (⟪z.1, z.2⟫_ℝ : ℂ)) • modL2 z.2 (shiftL2 z.1 ψ) :=
  rfl

theorem schrodingerOp_coeFn (z : V × V) (ψ : L2 V) :
    (schrodingerOp z ψ : V → ℂ) =ᵐ[volume]
      fun x => Complex.exp (-(Complex.I / 2) * (⟪z.1, z.2⟫_ℝ : ℂ) + Complex.I * (⟪z.2, x⟫_ℝ : ℂ)) *
        ψ (x - z.1) := by
  rw [schrodingerOp_apply]
  filter_upwards [
    Lp.coeFn_smul (Complex.exp (-(Complex.I / 2) * (⟪z.1, z.2⟫_ℝ : ℂ)))
      (modL2 z.2 (shiftL2 z.1 ψ)),
    modL2_coeFn z.2 (shiftL2 z.1 ψ),
    shiftL2_coeFn z.1 ψ] with x hx1 hx2 hx3
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx3, ← mul_assoc, ← Complex.exp_add]

theorem schrodingerOp_norm (z : V × V) (ψ : L2 V) : ‖schrodingerOp z ψ‖ = ‖ψ‖ := by
  rw [schrodingerOp_apply, norm_smul, (modL2 z.2).norm_map, (shiftL2 z.1).norm_map]
  have hnorm : ‖Complex.exp (-(Complex.I / 2) * (⟪z.1, z.2⟫_ℝ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hnorm, one_mul]

theorem schrodingerOp_ccr (z₁ z₂ : V × V) :
    schrodingerOp z₁ ∘L schrodingerOp z₂ =
      Complex.exp (-(Complex.I / 2) * (sympForm z₁ z₂ : ℂ)) • schrodingerOp (z₁ + z₂) := by
  ext ψ : 1
  simp only [ContinuousLinearMap.comp_apply, smul_apply, schrodingerOp_apply, map_smul, smul_smul]
  have hbraid : shiftL2 z₁.1 (modL2 z₂.2 (shiftL2 z₂.1 ψ)) =
      Complex.exp (-Complex.I * (⟪z₂.2, z₁.1⟫_ℝ : ℂ)) •
        modL2 z₂.2 (shiftL2 z₁.1 (shiftL2 z₂.1 ψ)) := by
    have h := modL2_comp_shiftL2 z₂.2 z₁.1 (shiftL2 z₂.1 ψ)
    rw [h, smul_smul, ← Complex.exp_add]
    have hzero : -Complex.I * (⟪z₂.2, z₁.1⟫_ℝ : ℂ) + Complex.I * (⟪z₂.2, z₁.1⟫_ℝ : ℂ) = 0 := by
      ring
    rw [hzero, Complex.exp_zero, one_smul]
  rw [hbraid, map_smul, smul_smul, ← modL2_add, ← shiftL2_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; congr 1
  unfold sympForm
  simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
  rw [real_inner_comm z₁.2 z₂.1, real_inner_comm z₂.2 z₁.1]
  push_cast; ring

theorem schrodingerOp_adjoint (z : V × V) : (schrodingerOp z).adjoint = schrodingerOp (-z) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (schrodingerOp (-z)) (schrodingerOp z)).mpr
    fun u v => ?_
  rw [L2_inner_eq_integral_mul, L2_inner_eq_integral_mul]
  have h1 : ∫ x : V, star ((schrodingerOp (-z) u) x) * v x =
      ∫ x : V, Complex.exp ((Complex.I / 2) * ⟪z.1, z.2⟫_ℝ + Complex.I * ⟪z.2, x⟫_ℝ) *
        star (u (x + z.1)) * v x := by
    apply integral_congr_ae
    filter_upwards [schrodingerOp_coeFn (-z) u] with x hx
    rw [hx, star_mul, Complex.star_def, ← Complex.exp_conj]
    simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right, neg_neg, sub_neg_eq_add,
      map_add, map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg, neg_mul]
    ring_nf
  have h2 : ∫ x : V, star (u x) * (schrodingerOp z v) x =
      ∫ x : V, star (u x) *
        (Complex.exp (-(Complex.I / 2) * ⟪z.1, z.2⟫_ℝ + Complex.I * ⟪z.2, x⟫_ℝ) *
          v (x - z.1)) := by
    apply integral_congr_ae
    filter_upwards [schrodingerOp_coeFn z v] with x hx
    rw [hx]
  rw [h1, h2]
  have hchg : ∫ x : V, Complex.exp ((Complex.I / 2) * ⟪z.1, z.2⟫_ℝ + Complex.I * ⟪z.2, x⟫_ℝ) *
        star (u (x + z.1)) * v x =
      ∫ y : V, Complex.exp ((Complex.I / 2) * ⟪z.1, z.2⟫_ℝ + Complex.I * ⟪z.2, y - z.1⟫_ℝ) *
        star (u y) * v (y - z.1) := by
    simpa [sub_add_cancel] using
      (integral_sub_right_eq_self (fun y : V =>
        Complex.exp ((Complex.I / 2) * ⟪z.1, z.2⟫_ℝ + Complex.I * ⟪z.2, y - z.1⟫_ℝ) *
          star (u y) * v (y - z.1)) (-z.1))
  rw [hchg]
  congr 1 with y
  have hexp : (Complex.I / 2) * (⟪z.1, z.2⟫_ℝ : ℂ) + Complex.I * (⟪z.2, y - z.1⟫_ℝ : ℂ) =
      -(Complex.I / 2) * (⟪z.1, z.2⟫_ℝ : ℂ) + Complex.I * (⟪z.2, y⟫_ℝ : ℂ) := by
    rw [inner_sub_right, real_inner_comm z.2 z.1]; push_cast; ring
  rw [hexp]; ring

theorem schrodingerOp_strongCont (ψ : L2 V) : Continuous fun z : V × V => schrodingerOp z ψ := by
  have hphase : Continuous fun z : V × V => Complex.exp (-(Complex.I / 2) * (⟪z.1, z.2⟫_ℝ : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)))
  have hcomp : Continuous fun z : V × V => modL2 z.2 (shiftL2 z.1 ψ) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ z : V × V, ‖modL2 z.2 (shiftL2 z.1 ψ) - modL2 z₀.2 (shiftL2 z₀.1 ψ)‖ ≤
        ‖shiftL2 z.1 ψ - shiftL2 z₀.1 ψ‖ +
          ‖modL2 z.2 (shiftL2 z₀.1 ψ) - modL2 z₀.2 (shiftL2 z₀.1 ψ)‖ :=
      fun z => by
        calc
          _ = ‖(modL2 z.2 (shiftL2 z.1 ψ) - modL2 z.2 (shiftL2 z₀.1 ψ)) +
                (modL2 z.2 (shiftL2 z₀.1 ψ) - modL2 z₀.2 (shiftL2 z₀.1 ψ))‖ := by
              congr 1; abel
          _ ≤ ‖modL2 z.2 (shiftL2 z.1 ψ) - modL2 z.2 (shiftL2 z₀.1 ψ)‖ +
                ‖modL2 z.2 (shiftL2 z₀.1 ψ) - modL2 z₀.2 (shiftL2 z₀.1 ψ)‖ := norm_add_le _ _
          _ = _ := by rw [← map_sub, (modL2 z.2).norm_map]
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have h1 : Tendsto (fun z : V × V => ‖shiftL2 z.1 ψ - shiftL2 z₀.1 ψ‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (((continuous_shiftL2 ψ).comp continuous_fst).continuousAt.tendsto (x := z₀))
    have h2 : Tendsto (fun z : V × V => ‖modL2 z.2 (shiftL2 z₀.1 ψ) -
        modL2 z₀.2 (shiftL2 z₀.1 ψ)‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (((continuous_modL2 (shiftL2 z₀.1 ψ)).comp continuous_snd).continuousAt.tendsto (x := z₀))
    simpa using h1.add h2
  exact hphase.smul hcomp

/-- The Schrödinger Weyl system on `L²(V)`. -/
def schrodingerWeyl (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : WeylSystem V (L2 V) where
  op := schrodingerOp
  isUnitary z := by
    constructor
    · rw [schrodingerOp_adjoint, schrodingerOp_ccr, sympForm_neg_left, sympForm_self,
        neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, neg_add_cancel]
      ext ψ : 1
      simp [schrodingerOp_apply, modL2_zero, shiftL2_zero]
    · rw [schrodingerOp_adjoint, schrodingerOp_ccr, sympForm_neg_right, sympForm_self,
        neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, add_neg_cancel]
      ext ψ : 1
      simp [schrodingerOp_apply, modL2_zero, shiftL2_zero]
  strongCont := schrodingerOp_strongCont
  ccr := schrodingerOp_ccr

theorem schrodingerWeyl_op (z : V × V) : (schrodingerWeyl V).op z = schrodingerOp z := rfl

/-! ### Coherent-state Plancherel (orthogonality) identity -/

/-- For Schwartz functions, the product `x ↦ star (φ (x - q)) * ψ x` is Schwartz. -/
theorem memLp_star_shift_mul_schwartz (φ ψ : 𝓢(V, ℂ)) (q : V) :
    MemLp (fun x : V => star (φ (x - q)) * ψ x) 2 volume := by
  have hbound : ∀ x : V, ‖star (φ (x - q)) * ψ x‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 φ) * ‖ψ x‖ := fun x => by
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (by simpa using φ.le_seminorm ℝ 0 0 (x - q)) (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun x : V => star (φ (x - q)) * ψ x) volume :=
    ((φ.continuous.comp (continuous_id.sub continuous_const)).star.mul
      ψ.continuous).aestronglyMeasurable
  exact ((ψ.memLp 2 volume).norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono' hmeas
    (Eventually.of_forall hbound)

/-- For Schwartz functions, `x ↦ star (φ (x - q)) * ψ x` is integrable. -/
theorem integrable_star_shift_mul_schwartz (φ ψ : 𝓢(V, ℂ)) (q : V) :
    Integrable (fun x : V => star (φ (x - q)) * ψ x) volume := by
  have hbound : ∀ x : V, ‖star (φ (x - q)) * ψ x‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 φ) * ‖ψ x‖ := fun x => by
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (by simpa using φ.le_seminorm ℝ 0 0 (x - q)) (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun x : V => star (φ (x - q)) * ψ x) volume :=
    ((φ.continuous.comp (continuous_id.sub continuous_const)).star.mul
      ψ.continuous).aestronglyMeasurable
  exact (ψ.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono' hmeas
    (Eventually.of_forall hbound)

/-- Coherent-state Plancherel identity on Schwartz functions. -/
theorem coherent_plancherel_schwartz (φ ψ : 𝓢(V, ℂ)) :
    Integrable (fun z : V × V =>
      ‖⟪(schrodingerWeyl V).op z (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2) volume ∧
    ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) *
      ∫ z : V × V, ‖⟪(schrodingerWeyl V).op z (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2 =
      ‖φ.toLp 2 volume‖ ^ 2 * ‖ψ.toLp 2 volume‖ ^ 2 := by
  have h2pi : 0 < (2 * Real.pi : ℝ) := by positivity
  set n := Module.finrank ℝ V
  let hq (q : V) : L2 V := (memLp_star_shift_mul_schwartz φ ψ q).toLp _
  have hcoeff : ∀ q p : V,
      ‖⟪(schrodingerWeyl V).op (q, p) (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2 =
        (2 * Real.pi) ^ n * ‖physFourierFun (hq q) p‖ ^ 2 := by
    intro q p
    rw [schrodingerWeyl_op, L2_inner_eq_integral_mul]
    have hcongr : ∫ x : V, star ((schrodingerOp (q, p) (φ.toLp 2 volume)) x) * (ψ.toLp 2 volume) x =
        Complex.exp ((Complex.I / 2) * ⟪q, p⟫_ℝ) *
          ∫ x : V, Complex.exp (-Complex.I * ⟪x, p⟫_ℝ) * (hq q) x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [schrodingerOp_coeFn (q, p) (φ.toLp 2 volume),
        (measurePreserving_sub_right volume q).quasiMeasurePreserving.ae_eq_comp
          (SchwartzMap.coeFn_toLp φ 2 volume),
        SchwartzMap.coeFn_toLp ψ 2 volume,
        MemLp.coeFn_toLp (memLp_star_shift_mul_schwartz φ ψ q)] with x hx1 hx2 hx3 hx4
      dsimp only [Function.comp_apply] at hx2
      rw [hx1, hx2, hx3, hx4, star_mul, Complex.star_def, ← Complex.exp_conj]
      simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        map_div₀, map_ofNat, neg_mul, real_inner_comm p x]
      rw [Complex.exp_add]
      ring_nf
    rw [hcongr, norm_mul,
      show ‖Complex.exp ((Complex.I / 2) * (⟪q, p⟫_ℝ : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp,
      one_mul]
    unfold physFourierFun
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      ← mul_assoc]
    have hcancel : (2 * Real.pi) ^ n * ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_natCast ((2 * Real.pi) ^ _),
        ← Real.rpow_mul h2pi.le, ← Real.rpow_add h2pi]
      convert Real.rpow_zero (2 * Real.pi)
      ring
    have hpow : (2 : ℝ) ^ n * Real.pi ^ n = (2 * Real.pi) ^ n := (mul_pow 2 Real.pi n).symm
    rw [hpow]
    change ‖∫ x : V, Complex.exp (-Complex.I * ⟪x, p⟫_ℝ) * (hq q) x‖ ^ 2 =
      (2 * Real.pi) ^ n * ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ^ 2 *
        ‖∫ x : V, Complex.exp (-Complex.I * ⟪x, p⟫_ℝ) * (hq q) x‖ ^ 2
    rw [hcancel, one_mul]
  have hhq_int : ∀ q : V, Integrable (hq q : V → ℂ) volume := fun q =>
    (integrable_star_shift_mul_schwartz φ ψ q).congr
      (MemLp.coeFn_toLp (memLp_star_shift_mul_schwartz φ ψ q)).symm
  have hslice : ∀ q : V,
      ∫ p : V, ‖⟪(schrodingerWeyl V).op (q, p) (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2 =
        (2 * Real.pi) ^ n * ∫ x : V, ‖φ (x - q)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    intro q
    simp_rw [hcoeff q]
    rw [integral_const_mul]
    congr 1
    have hF_ae : (physFourier V (hq q) : V → ℂ) =ᵐ[volume] physFourierFun (hq q) :=
      physFourier_coeFn_of_integrable (hq q) (hhq_int q)
    calc
      ∫ p : V, ‖physFourierFun (hq q) p‖ ^ 2
        = ∫ p : V, ‖(physFourier V (hq q)) p‖ ^ 2 := by
          apply integral_congr_ae; filter_upwards [hF_ae] with p hp; rw [hp]
      _ = ‖physFourier V (hq q)‖ ^ 2 := (L2_norm_sq_eq_integral _).symm
      _ = ‖hq q‖ ^ 2 := by rw [(physFourier V).norm_map]
      _ = ∫ x : V, ‖(hq q) x‖ ^ 2 := L2_norm_sq_eq_integral _
      _ = ∫ x : V, ‖φ (x - q)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
          apply integral_congr_ae
          filter_upwards [MemLp.coeFn_toLp (memLp_star_shift_mul_schwartz φ ψ q)] with x hx
          rw [hx, norm_mul, norm_star, mul_pow]
  have hcont : Continuous fun z : V × V =>
      ‖⟪(schrodingerWeyl V).op z (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2 :=
    ((((schrodingerWeyl V).strongCont (φ.toLp 2 volume)).inner continuous_const).norm).pow 2
  have hprod_int : Integrable (fun qx : V × V => ‖φ (qx.2 - qx.1)‖ ^ 2 * ‖ψ qx.2‖ ^ 2)
      (volume.prod volume) := by
    have hφ2 : Integrable (fun y : V => ‖φ y‖ ^ 2) volume := (φ.memLp 2 volume).norm.integrable_sq
    have hψ2 : Integrable (fun x : V => ‖ψ x‖ ^ 2) volume := (ψ.memLp 2 volume).norm.integrable_sq
    have hcont_p : Continuous (fun qx : V × V => ‖φ (qx.2 - qx.1)‖ ^ 2 * ‖ψ qx.2‖ ^ 2) := by
      fun_prop
    rw [integrable_prod_iff' hcont_p.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => (hφ2.comp_sub_left x).mul_const (‖ψ x‖ ^ 2), ?_⟩
    have heq : (fun x : V => ∫ q : V, ‖‖φ (x - q)‖ ^ 2 * ‖ψ x‖ ^ 2‖) =
        fun x : V => (∫ y : V, ‖φ y‖ ^ 2) * ‖ψ x‖ ^ 2 := by
      ext x
      simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_mul_const,
        integral_sub_left_eq_self (fun y : V => ‖φ y‖ ^ 2) volume x]
    rw [heq]
    exact hψ2.const_mul _
  have hint : Integrable (fun z : V × V =>
      ‖⟪(schrodingerWeyl V).op z (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2) volume := by
    change Integrable _ (volume.prod volume)
    rw [MeasureTheory.integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun q => ?_, ?_⟩
    · simp_rw [hcoeff q]
      have hF_ae := physFourier_coeFn_of_integrable (hq q) (hhq_int q)
      exact ((Lp.memLp (physFourier V (hq q))).norm.integrable_sq.congr
        (hF_ae.mono fun p hp => by dsimp only; rw [hp])).const_mul _
    · have hnorm_eq : (fun q => ∫ p : V,
          ‖‖⟪(schrodingerWeyl V).op (q, p) (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2‖) =
          fun q => (2 * Real.pi) ^ n * ∫ x : V, ‖φ (x - q)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
        ext q
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hslice q
      rw [hnorm_eq]
      exact (hprod_int.integral_prod_left).const_mul _
  refine ⟨hint, ?_⟩
  rw [show (volume : Measure (V × V)) = volume.prod volume from rfl] at hint
  rw [show (∫ z : V × V, ‖⟪(schrodingerWeyl V).op z (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2) =
      ∫ q : V, ∫ p : V,
        ‖⟪(schrodingerWeyl V).op (q, p) (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2 from
      MeasureTheory.integral_prod _ hint]
  simp_rw [hslice]
  rw [integral_const_mul, ← mul_assoc]
  have hcancel : (2 * Real.pi)⁻¹ ^ n * (2 * Real.pi) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h2pi.ne', one_pow]
  rw [hcancel, one_mul, integral_integral_swap hprod_int]
  have hinner : ∀ x : V, ∫ q : V, ‖φ (x - q)‖ ^ 2 * ‖ψ x‖ ^ 2 =
      ‖φ.toLp 2 volume‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    intro x
    rw [integral_mul_const]
    congr 1
    rw [integral_sub_left_eq_self (fun y : V => ‖φ y‖ ^ 2) volume x, L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp φ 2 volume] with y hy; rw [hy]
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  rw [L2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with x hx; rw [hx]

/-- Clean `ℂ`-linear `L²(V × V)` lift of `φ ↦ (2π)^{-n/2} ⟪ψ, W z φ⟫` for fixed `ψ ∈ L2 V`. -/
theorem ambigCoeFn_memLp (ψ φ : 𝓢(V, ℂ)) :
    MemLp (fun z : V × V =>
      (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z (φ.toLp 2 volume)⟫_ℂ) 2 volume := by
  have h2pi : 0 < (2 * Real.pi : ℝ) := by positivity
  set n := Module.finrank ℝ V
  set c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hcont : Continuous fun z : V × V =>
      (c : ℂ) * ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z (φ.toLp 2 volume)⟫_ℂ :=
    continuous_const.mul (continuous_const.inner ((schrodingerWeyl V).strongCont (φ.toLp 2 volume)))
  have hsq : Integrable (fun z : V × V =>
      ‖(c : ℂ) * ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z (φ.toLp 2 volume)⟫_ℂ‖ ^ 2) volume := by
    have hc2 : ∀ z : V × V,
        ‖(c : ℂ) * ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z (φ.toLp 2 volume)⟫_ℂ‖ ^ 2 =
          (2 * Real.pi)⁻¹ ^ n *
            ‖⟪(schrodingerWeyl V).op z (φ.toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2 := by
      intro z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        norm_inner_symm]
      congr 1
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
        inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le]
      congr 1; ring
    simp_rw [hc2]
    exact (coherent_plancherel_schwartz φ ψ).1.const_mul _
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hsq

/-- General coherent-state Plancherel identity on ALL of `L²(V)`:
`(2π)^{-n} ∫_{V×V} ‖⟪W(z) φ, ψ⟫‖² = ‖φ‖² ‖ψ‖²`. -/
theorem coherent_plancherel (φ ψ : L2 V) :
    Integrable (fun z : V × V => ‖⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ‖ ^ 2) volume ∧
    ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) *
      ∫ z : V × V, ‖⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ‖ ^ 2 =
      ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have h2pi : 0 < (2 * Real.pi : ℝ) := by positivity
  set n := Module.finrank ℝ V
  set c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  -- First prove for all `φ : L2 V` and `ψ : 𝓢(V, ℂ)` via `LinearMap.extendOfNorm` + Fatou/L².
  have hstep1 : ∀ (φ : L2 V) (ψ : 𝓢(V, ℂ)),
      Integrable (fun z : V × V => ‖⟪(schrodingerWeyl V).op z φ, ψ.toLp 2 volume⟫_ℂ‖ ^ 2) volume ∧
      ((2 * Real.pi)⁻¹ ^ n : ℝ) *
        ∫ z : V × V, ‖⟪(schrodingerWeyl V).op z φ, ψ.toLp 2 volume⟫_ℂ‖ ^ 2 =
        ‖φ‖ ^ 2 * ‖ψ.toLp 2 volume‖ ^ 2 := by
    intro φ₀ ψ
    obtain ⟨φs, hφs_mem, hφs_lim⟩ := mem_closure_iff_seq_limit.mp (hdense φ₀)
    have hseq : ∀ k, ∃ g : 𝓢(V, ℂ), g.toLp 2 volume = φs k := fun k => by
      obtain ⟨g, hg⟩ := hφs_mem k; exact ⟨g, hg⟩
    choose g hg using hseq
    have hnorm_lim : Tendsto (fun k => ‖(g k).toLp 2 volume‖) atTop (𝓝 ‖φ₀‖) := by
      simpa [hg] using hφs_lim.norm
    have hlin : Tendsto (fun k => (g k).toLp 2 volume) atTop (𝓝 φ₀) := by
      simpa [hg] using hφs_lim
    -- Use `eLpNorm` + Cauchy completeness of `L²(V × V)` to identify the `L²` limit pointwise!
    let F (k : ℕ) : L2 (V × V) := (ambigCoeFn_memLp ψ (g k)).toLp _
    have hF_norm : ∀ k, ‖F k‖ = ‖(g k).toLp 2 volume‖ * ‖ψ.toLp 2 volume‖ := by
      intro k
      have hsq : ‖F k‖ ^ 2 = (‖(g k).toLp 2 volume‖ * ‖ψ.toLp 2 volume‖) ^ 2 := by
        rw [WeylSystem.L2_gen_norm_sq_eq_integral, mul_pow,
          ← (coherent_plancherel_schwartz (g k) ψ).2]
        have hcongr : ∫ z : V × V, ‖(F k) z‖ ^ 2 =
            ∫ z : V × V, (2 * Real.pi)⁻¹ ^ n *
              ‖⟪(schrodingerWeyl V).op z ((g k).toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2 := by
          apply integral_congr_ae
          filter_upwards [MemLp.coeFn_toLp (ambigCoeFn_memLp ψ (g k))] with z hz
          rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
            norm_inner_symm]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
            inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le]
          congr 1; ring
        rw [hcongr, integral_const_mul]
      nlinarith [norm_nonneg (F k),
        mul_nonneg (norm_nonneg ((g k).toLp 2 volume)) (norm_nonneg (ψ.toLp 2 volume))]
    have hF_sub : ∀ k m,
        ‖F k - F m‖ = ‖(g k).toLp 2 volume - (g m).toLp 2 volume‖ * ‖ψ.toLp 2 volume‖ := by
      intro k m
      have hsub : F k - F m = (ambigCoeFn_memLp ψ (g k - g m)).toLp _ := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (F k) (F m),
          MemLp.coeFn_toLp (ambigCoeFn_memLp ψ (g k)),
          MemLp.coeFn_toLp (ambigCoeFn_memLp ψ (g m)),
          MemLp.coeFn_toLp (ambigCoeFn_memLp ψ (g k - g m))] with z hz1 hz2 hz3 hz4
        rw [hz1, Pi.sub_apply, hz2, hz3, hz4, ← mul_sub, ← inner_sub_right, ← map_sub]
        rfl
      rw [hsub]
      -- same norm calc as hF_norm
      have hsq : ‖(ambigCoeFn_memLp ψ (g k - g m)).toLp _‖ ^ 2 =
          (‖(g k - g m).toLp 2 volume‖ * ‖ψ.toLp 2 volume‖) ^ 2 := by
        rw [WeylSystem.L2_gen_norm_sq_eq_integral, mul_pow,
          ← (coherent_plancherel_schwartz (g k - g m) ψ).2]
        have hcongr : ∫ z : V × V, ‖((ambigCoeFn_memLp ψ (g k - g m)).toLp _) z‖ ^ 2 =
            ∫ z : V × V, (2 * Real.pi)⁻¹ ^ n *
              ‖⟪(schrodingerWeyl V).op z ((g k - g m).toLp 2 volume), ψ.toLp 2 volume⟫_ℂ‖ ^ 2 := by
          apply integral_congr_ae
          filter_upwards [MemLp.coeFn_toLp (ambigCoeFn_memLp ψ (g k - g m))] with z hz
          rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
            norm_inner_symm]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
            inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le]
          congr 1; ring
        rw [hcongr, integral_const_mul]
      have hto : (g k - g m).toLp 2 volume = (g k).toLp 2 volume - (g m).toLp 2 volume := by
        exact (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume).map_sub (g k) (g m)
      have hsq' : ‖(ambigCoeFn_memLp ψ (g k - g m)).toLp _‖ ^ 2 =
          (‖(g k).toLp 2 volume - (g m).toLp 2 volume‖ * ‖ψ.toLp 2 volume‖) ^ 2 := by
        rw [hsq, hto]
      nlinarith [norm_nonneg ((ambigCoeFn_memLp ψ (g k - g m)).toLp _),
        mul_nonneg (norm_nonneg ((g k).toLp 2 volume - (g m).toLp 2 volume))
          (norm_nonneg (ψ.toLp 2 volume))]
    have hcauchy : CauchySeq F := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hpos : 0 < ‖ψ.toLp 2 volume‖ + 1 := by positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlin.cauchySeq (ε / (‖ψ.toLp 2 volume‖ + 1))
        (div_pos hε hpos)
      refine ⟨N, fun k hk m hm => ?_⟩
      rw [dist_eq_norm, hF_sub]
      calc ‖(g k).toLp 2 volume - (g m).toLp 2 volume‖ * ‖ψ.toLp 2 volume‖
          ≤ ‖(g k).toLp 2 volume - (g m).toLp 2 volume‖ * (‖ψ.toLp 2 volume‖ + 1) := by
            gcongr; linarith
        _ < (ε / (‖ψ.toLp 2 volume‖ + 1)) * (‖ψ.toLp 2 volume‖ + 1) := by
            have := hN k hk m hm; rw [dist_eq_norm] at this; gcongr
        _ = ε := div_mul_cancel₀ ε hpos.ne'
    obtain ⟨Flim, hFlim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hFlim_ae : (Flim : V × V → ℂ) =ᵐ[volume]
        fun z => (c : ℂ) * ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z φ₀⟫_ℂ := by
      obtain ⟨φsub, hmono, hsub_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hFlim).exists_seq_tendsto_ae
      have hpt : ∀ z : V × V, Tendsto (fun j =>
          (c : ℂ) * ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z ((g (φsub j)).toLp 2 volume)⟫_ℂ)
          atTop
          (𝓝 ((c : ℂ) * ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z φ₀⟫_ℂ)) := fun z =>
        ((continuous_const.mul (continuous_const.inner
          ((schrodingerWeyl V).op z).continuous)).continuousAt.tendsto).comp
          (hlin.comp hmono.tendsto_atTop)
      have hae_all : ∀ᵐ z : V × V ∂volume, ∀ j,
          (F (φsub j)) z = (c : ℂ) *
            ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z ((g (φsub j)).toLp 2 volume)⟫_ℂ :=
        ae_all_iff.mpr fun j => MemLp.coeFn_toLp (ambigCoeFn_memLp ψ (g (φsub j)))
      filter_upwards [hsub_ae, hae_all] with z hz1 hz2
      exact tendsto_nhds_unique (hz1.congr hz2) (hpt z)
    have hc2_eq : ∀ z : V × V,
        ‖(c : ℂ) * ⟪ψ.toLp 2 volume, (schrodingerWeyl V).op z φ₀⟫_ℂ‖ ^ 2 =
          (2 * Real.pi)⁻¹ ^ n * ‖⟪(schrodingerWeyl V).op z φ₀, ψ.toLp 2 volume⟫_ℂ‖ ^ 2 := by
      intro z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        norm_inner_symm]
      congr 1; dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
        inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le]
      congr 1; ring
    have hFlim_sq : Integrable (fun z : V × V =>
        (2 * Real.pi)⁻¹ ^ n * ‖⟪(schrodingerWeyl V).op z φ₀, ψ.toLp 2 volume⟫_ℂ‖ ^ 2) volume :=
      (Lp.memLp Flim).norm.integrable_sq.congr
        (hFlim_ae.mono fun z hz => by dsimp only; rw [hz, hc2_eq])
    refine ⟨by
      have hmul := hFlim_sq.const_mul ((2 * Real.pi) ^ n)
      refine hmul.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2pi.ne', one_pow, one_mul], ?_⟩
    rw [← integral_const_mul]
    calc
      ∫ z : V × V, (2 * Real.pi)⁻¹ ^ n * ‖⟪(schrodingerWeyl V).op z φ₀, ψ.toLp 2 volume⟫_ℂ‖ ^ 2
        = ∫ z : V × V, ‖Flim z‖ ^ 2 := by
          apply integral_congr_ae; filter_upwards [hFlim_ae] with z hz; rw [hz, hc2_eq]
      _ = ‖Flim‖ ^ 2 := (WeylSystem.L2_gen_norm_sq_eq_integral Flim).symm
      _ = (‖φ₀‖ * ‖ψ.toLp 2 volume‖) ^ 2 := by
          have hl : Tendsto (fun k => ‖F k‖) atTop (𝓝 ‖Flim‖) := hFlim.norm
          have hr : Tendsto (fun k => ‖F k‖) atTop (𝓝 (‖φ₀‖ * ‖ψ.toLp 2 volume‖)) := by
            simp_rw [hF_norm]; exact hnorm_lim.mul_const _
          rw [tendsto_nhds_unique hl hr]
      _ = ‖φ₀‖ ^ 2 * ‖ψ.toLp 2 volume‖ ^ 2 := mul_pow _ _ _
  -- Step 2: extend in `ψ` from `𝓢(V, ℂ)` to all of `L2 V` by the same `L²` Cauchy argument.
  obtain ⟨ψs, hψs_mem, hψs_lim⟩ := mem_closure_iff_seq_limit.mp (hdense ψ)
  have hseq2 : ∀ k, ∃ h : 𝓢(V, ℂ), h.toLp 2 volume = ψs k := fun k => by
    obtain ⟨h, hh⟩ := hψs_mem k; exact ⟨h, hh⟩
  choose h hh using hseq2
  have hψ_lim : Tendsto (fun k => (h k).toLp 2 volume) atTop (𝓝 ψ) := by simpa [hh] using hψs_lim
  have hG_mem_fn : ∀ u : 𝓢(V, ℂ),
        MemLp (fun z : V × V => (c : ℂ) * ⟪(schrodingerWeyl V).op z φ, u.toLp 2 volume⟫_ℂ)
          2 volume := by
      intro u
      have hcont : Continuous fun z : V × V =>
          (c : ℂ) * ⟪(schrodingerWeyl V).op z φ, u.toLp 2 volume⟫_ℂ :=
        continuous_const.mul (((schrodingerWeyl V).strongCont φ).inner continuous_const)
      have hsq : Integrable (fun z : V × V =>
          ‖(c : ℂ) * ⟪(schrodingerWeyl V).op z φ, u.toLp 2 volume⟫_ℂ‖ ^ 2) volume := by
        have hc2 : ∀ z : V × V,
            ‖(c : ℂ) * ⟪(schrodingerWeyl V).op z φ, u.toLp 2 volume⟫_ℂ‖ ^ 2 =
              (2 * Real.pi)⁻¹ ^ n * ‖⟪(schrodingerWeyl V).op z φ, u.toLp 2 volume⟫_ℂ‖ ^ 2 := by
          intro z; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
          congr 1; dsimp only [c]
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
            inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le]
          congr 1; ring
        simp_rw [hc2]; exact (hstep1 φ u).1.const_mul _
      exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hsq
  let G (k : ℕ) : L2 (V × V) := (hG_mem_fn (h k)).toLp _
  have hG_norm_eq : ∀ u : 𝓢(V, ℂ),
      ‖(hG_mem_fn u).toLp _‖ = ‖φ‖ * ‖u.toLp 2 volume‖ := by
    intro u
    have hsq : ‖(hG_mem_fn u).toLp _‖ ^ 2 = (‖φ‖ * ‖u.toLp 2 volume‖) ^ 2 := by
      rw [WeylSystem.L2_gen_norm_sq_eq_integral, mul_pow, ← (hstep1 φ u).2]
      have hcongr : ∫ z : V × V, ‖((hG_mem_fn u).toLp _) z‖ ^ 2 =
          ∫ z : V × V, (2 * Real.pi)⁻¹ ^ n *
            ‖⟪(schrodingerWeyl V).op z φ, u.toLp 2 volume⟫_ℂ‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp (hG_mem_fn u)] with z hz
        rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        congr 1; dsimp only [c]
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
          inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le]
        congr 1; ring
      rw [hcongr, integral_const_mul]
    nlinarith [norm_nonneg ((hG_mem_fn u).toLp _),
      mul_nonneg (norm_nonneg φ) (norm_nonneg (u.toLp 2 volume))]
  have hG_norm : ∀ k, ‖G k‖ = ‖φ‖ * ‖(h k).toLp 2 volume‖ := fun k => hG_norm_eq (h k)
  have hG_sub : ∀ k m, ‖G k - G m‖ = ‖φ‖ * ‖(h k).toLp 2 volume - (h m).toLp 2 volume‖ := by
    intro k m
    have heq : ‖G k - G m‖ ^ 2 = (‖φ‖ * ‖(h k - h m).toLp 2 volume‖) ^ 2 := by
      rw [WeylSystem.L2_gen_norm_sq_eq_integral, mul_pow, ← (hstep1 φ (h k - h m)).2]
      have hcongr : ∫ z : V × V, ‖(G k - G m) z‖ ^ 2 =
          ∫ z : V × V, (2 * Real.pi)⁻¹ ^ n *
            ‖⟪(schrodingerWeyl V).op z φ, (h k - h m).toLp 2 volume⟫_ℂ‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (G k) (G m),
          MemLp.coeFn_toLp (hG_mem_fn (h k)), MemLp.coeFn_toLp (hG_mem_fn (h m))] with z hz1 hz2 hz3
        have hto : (h k - h m).toLp 2 volume = (h k).toLp 2 volume - (h m).toLp 2 volume :=
          (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume).map_sub (h k) (h m)
        rw [hz1, Pi.sub_apply, hz2, hz3, ← mul_sub, ← inner_sub_right, ← hto,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        congr 1; dsimp only [c]
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
          inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le]
        congr 1; ring
      rw [hcongr, integral_const_mul]
    have hto : (h k - h m).toLp 2 volume = (h k).toLp 2 volume - (h m).toLp 2 volume :=
      (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume).map_sub (h k) (h m)
    rw [hto] at heq
    nlinarith [norm_nonneg (G k - G m),
      mul_nonneg (norm_nonneg φ) (norm_nonneg ((h k).toLp 2 volume - (h m).toLp 2 volume))]
  have hcauchy2 : CauchySeq G := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos : 0 < ‖φ‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hψ_lim.cauchySeq (ε / (‖φ‖ + 1)) (div_pos hε hpos)
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq_norm, hG_sub]
    calc ‖φ‖ * ‖(h k).toLp 2 volume - (h m).toLp 2 volume‖
        ≤ (‖φ‖ + 1) * ‖(h k).toLp 2 volume - (h m).toLp 2 volume‖ := by gcongr; linarith
      _ < (‖φ‖ + 1) * (ε / (‖φ‖ + 1)) := by
          have := hN k hk m hm; rw [dist_eq_norm] at this; gcongr
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  obtain ⟨Glim, hGlim⟩ := cauchySeq_tendsto_of_complete hcauchy2
  have hGlim_ae : (Glim : V × V → ℂ) =ᵐ[volume]
      fun z => (c : ℂ) * ⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ := by
    obtain ⟨ψsub, hmono, hsub_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hGlim).exists_seq_tendsto_ae
    have hpt : ∀ z : V × V, Tendsto (fun j =>
        (c : ℂ) * ⟪(schrodingerWeyl V).op z φ, (h (ψsub j)).toLp 2 volume⟫_ℂ) atTop
        (𝓝 ((c : ℂ) * ⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ)) := fun z =>
      ((continuous_const.mul (continuous_const.inner continuous_id)).continuousAt.tendsto).comp
        (hψ_lim.comp hmono.tendsto_atTop)
    have hae_all : ∀ᵐ z : V × V ∂volume, ∀ j,
        (G (ψsub j)) z = (c : ℂ) * ⟪(schrodingerWeyl V).op z φ, (h (ψsub j)).toLp 2 volume⟫_ℂ :=
      ae_all_iff.mpr fun j => MemLp.coeFn_toLp (hG_mem_fn (h (ψsub j)))
    filter_upwards [hsub_ae, hae_all] with z hz1 hz2
    exact tendsto_nhds_unique (hz1.congr hz2) (hpt z)
  have hc2_eq : ∀ z : V × V,
      ‖(c : ℂ) * ⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ‖ ^ 2 =
        (2 * Real.pi)⁻¹ ^ n * ‖⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ‖ ^ 2 := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    congr 1; dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le,
      inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le]
    congr 1; ring
  have hGlim_sq : Integrable (fun z : V × V =>
      (2 * Real.pi)⁻¹ ^ n * ‖⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ‖ ^ 2) volume :=
    (Lp.memLp Glim).norm.integrable_sq.congr
      (hGlim_ae.mono fun z hz => by dsimp only; rw [hz, hc2_eq])
  refine ⟨by
    have hmul := hGlim_sq.const_mul ((2 * Real.pi) ^ n)
    refine hmul.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2pi.ne', one_pow, one_mul], ?_⟩
  rw [← integral_const_mul]
  calc
    ∫ z : V × V, (2 * Real.pi)⁻¹ ^ n * ‖⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ‖ ^ 2
      = ∫ z : V × V, ‖Glim z‖ ^ 2 := by
        apply integral_congr_ae; filter_upwards [hGlim_ae] with z hz; rw [hz, hc2_eq]
    _ = ‖Glim‖ ^ 2 := (WeylSystem.L2_gen_norm_sq_eq_integral Glim).symm
    _ = (‖φ‖ * ‖ψ‖) ^ 2 := by
        have hl : Tendsto (fun k => ‖G k‖) atTop (𝓝 ‖Glim‖) := hGlim.norm
        have hr : Tendsto (fun k => ‖G k‖) atTop (𝓝 (‖φ‖ * ‖ψ‖)) := by
          simp_rw [hG_norm]; exact hψ_lim.norm.const_mul _
        rw [tendsto_nhds_unique hl hr]
    _ = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := mul_pow _ _ _

/-- `MemLp 2` for the coherent-state matrix coefficient `z ↦ ⟪W z φ, ψ⟫`. -/
theorem memLp_coherent_coeff (φ ψ : L2 V) :
    MemLp (fun z : V × V => ⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ) 2 volume := by
  have hcont : Continuous fun z : V × V => ⟪(schrodingerWeyl V).op z φ, ψ⟫_ℂ :=
    ((schrodingerWeyl V).strongCont φ).inner continuous_const
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    (coherent_plancherel φ ψ).1

/-- Integrability of `z ↦ star ⟪W z φ₁, ψ₁⟫ * ⟪W z φ₂, ψ₂⟫`. -/
theorem integrable_coherent_mul (φ₁ ψ₁ φ₂ ψ₂ : L2 V) :
    Integrable (fun z : V × V =>
      star ⟪(schrodingerWeyl V).op z φ₁, ψ₁⟫_ℂ *
        ⟪(schrodingerWeyl V).op z φ₂, ψ₂⟫_ℂ) volume := by
  have h1 := memLp_coherent_coeff φ₁ ψ₁
  have h2 := memLp_coherent_coeff φ₂ ψ₂
  exact h1.star.integrable_mul h2

/-- Polarized coherent-state Plancherel (Moyal/ambiguity orthogonality) identity:
`(2π)^{-n} ∫_{V×V} star ⟪W z φ₁, ψ₁⟫ * ⟪W z φ₂, ψ₂⟫ = ⟪φ₂, φ₁⟫ * ⟪ψ₁, ψ₂⟫`. -/
theorem coherent_plancherel_inner (φ₁ ψ₁ φ₂ ψ₂ : L2 V) :
    (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) *
      ∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ₁, ψ₁⟫_ℂ *
        ⟪(schrodingerWeyl V).op z φ₂, ψ₂⟫_ℂ =
      ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by
  set c : ℝ := (2 * Real.pi)⁻¹ ^ Module.finrank ℝ V
  have hpol_ψ : ∀ (φ : L2 V) (u v : L2 V),
      (c : ℂ) * ∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, u⟫_ℂ *
          ⟪(schrodingerWeyl V).op z φ, v⟫_ℂ =
        (‖φ‖ ^ 2 : ℂ) * ⟪u, v⟫_ℂ := by
    intro φ u v
    have hdiag : ∀ w : L2 V,
        (c : ℂ) * ∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, w⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, w⟫_ℂ =
          (‖φ‖ ^ 2 : ℂ) * (‖w‖ ^ 2 : ℂ) := by
      intro w
      have h := congrArg (Complex.ofReal : ℝ → ℂ) (coherent_plancherel φ w).2
      rw [Complex.ofReal_mul, Complex.ofReal_mul] at h
      have hcast : ((∫ z : V × V, ‖⟪(schrodingerWeyl V).op z φ, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
          ∫ z : V × V, (‖⟪(schrodingerWeyl V).op z φ, w⟫_ℂ‖ ^ 2 : ℂ) := by
        rw [show (fun z : V × V => (‖⟪(schrodingerWeyl V).op z φ, w⟫_ℂ‖ ^ 2 : ℂ)) =
          fun z => Complex.ofRealLI (‖⟪(schrodingerWeyl V).op z φ, w⟫_ℂ‖ ^ 2) by ext z; simp]
        exact (Complex.ofRealLI.integral_comp_comm _).symm
      rw [hcast] at h
      push_cast at h
      trans (c : ℂ) * ∫ z : V × V, (‖⟪(schrodingerWeyl V).op z φ, w⟫_ℂ‖ ^ 2 : ℂ)
      · congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Complex.star_def, mul_comm, Complex.mul_conj']
      · dsimp only [c]; push_cast; exact h
    have h1 := hdiag (u + v)
    have h2 := hdiag (u - v)
    have h3 := hdiag (u + Complex.I • v)
    have h4 := hdiag (u - Complex.I • v)
    have hint : ∀ a b : L2 V, Integrable (fun z : V × V =>
        star ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ * ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ) volume :=
      fun a b => integrable_coherent_mul φ a φ b
    have hexp : ∀ a b : L2 V,
        ∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, a + b⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, a + b⟫_ℂ =
          (∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ) +
          (∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ) +
          (∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ) +
          (∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ) := by
      intro a b
      simp_rw [inner_add_right, star_add, add_mul, mul_add]
      have h12 := integral_add (hint a a) (hint a b)
      have h34 := integral_add (hint b a) (hint b b)
      have h1234 := integral_add ((hint a a).add (hint a b)) ((hint b a).add (hint b b))
      simp only [Pi.add_apply] at h12 h34 h1234
      change ∫ z : V × V, (star ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ +
          star ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ * ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ) +
          (star ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ * ⟪(schrodingerWeyl V).op z φ, a⟫_ℂ +
          star ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ * ⟪(schrodingerWeyl V).op z φ, b⟫_ℂ) = _
      rw [h1234, h12, h34]
      ring
    have hcombo : (4 : ℂ) * ((c : ℂ) * ∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, u⟫_ℂ *
        ⟪(schrodingerWeyl V).op z φ, v⟫_ℂ) =
        (c : ℂ) * ((∫ z, star ⟪(schrodingerWeyl V).op z φ, u + v⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, u + v⟫_ℂ) -
          (∫ z, star ⟪(schrodingerWeyl V).op z φ, u - v⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, u - v⟫_ℂ) -
          Complex.I * (∫ z, star ⟪(schrodingerWeyl V).op z φ, u + Complex.I • v⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, u + Complex.I • v⟫_ℂ) +
          Complex.I * (∫ z, star ⟪(schrodingerWeyl V).op z φ, u - Complex.I • v⟫_ℂ *
            ⟪(schrodingerWeyl V).op z φ, u - Complex.I • v⟫_ℂ)) := by
      have ha1 := hexp u v
      have ha2 := hexp u (-v)
      rw [← sub_eq_add_neg] at ha2
      simp only [inner_neg_right, star_neg, mul_neg, neg_mul, integral_neg, neg_neg] at ha2
      have ha3 := hexp u (Complex.I • v)
      simp only [inner_smul_right, star_mul, Complex.star_def, Complex.conj_I,
        integral_const_mul, mul_left_comm, mul_assoc] at ha3
      have ha4 := hexp u (-(Complex.I • v))
      rw [← sub_eq_add_neg] at ha4
      simp only [inner_neg_right, inner_smul_right, star_neg, star_mul,
        Complex.star_def, Complex.conj_I, integral_const_mul, integral_neg,
        mul_neg, neg_neg, mul_left_comm, mul_assoc] at ha4
      simp only [Complex.star_def] at ha1 ha2 ⊢
      rw [ha1, ha2, ha3, ha4]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hrhs : (4 : ℂ) * ((‖φ‖ ^ 2 : ℂ) * ⟪u, v⟫_ℂ) =
        (‖φ‖ ^ 2 : ℂ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 -
          Complex.I * ‖u + Complex.I • v‖ ^ 2 + Complex.I * ‖u - Complex.I • v‖ ^ 2 : ℂ) := by
      have hpc : (4 : ℂ) * ⟪u, v⟫_ℂ =
          (‖u + v‖ ^ 2 : ℂ) - (‖u - v‖ ^ 2 : ℂ) -
            Complex.I * (‖u + Complex.I • v‖ ^ 2 : ℂ) +
            Complex.I * (‖u - Complex.I • v‖ ^ 2 : ℂ) := by
        have h1' : (‖u + v‖ ^ 2 : ℂ) = ⟪u + v, u + v⟫_ℂ :=
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u + v)).symm
        have h2' : (‖u - v‖ ^ 2 : ℂ) = ⟪u - v, u - v⟫_ℂ :=
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - v)).symm
        have h3' : (‖u + Complex.I • v‖ ^ 2 : ℂ) = ⟪u + Complex.I • v, u + Complex.I • v⟫_ℂ :=
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u + Complex.I • v)).symm
        have h4' : (‖u - Complex.I • v‖ ^ 2 : ℂ) = ⟪u - Complex.I • v, u - Complex.I • v⟫_ℂ :=
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - Complex.I • v)).symm
        rw [h1', h2', h3', h4']
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [mul_left_comm, hpc]
    have h4eq : (4 : ℂ) * ((c : ℂ) * ∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ, u⟫_ℂ *
        ⟪(schrodingerWeyl V).op z φ, v⟫_ℂ) = (4 : ℂ) * ((‖φ‖ ^ 2 : ℂ) * ⟪u, v⟫_ℂ) := by
      rw [hcombo, hrhs]
      linear_combination h1 - h2 - Complex.I * h3 + Complex.I * h4
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4eq
  -- Now polarize in `φ` using `hpol_ψ` (note: conjugate-linear in `φ₂`, linear in `φ₁`!).
  have hint : ∀ a b : L2 V, Integrable (fun z : V × V =>
      star ⟪(schrodingerWeyl V).op z a, ψ₁⟫_ℂ * ⟪(schrodingerWeyl V).op z b, ψ₂⟫_ℂ) volume :=
    fun a b => integrable_coherent_mul a ψ₁ b ψ₂
  have hexp : ∀ a b : L2 V,
      ∫ z : V × V, star ⟪(schrodingerWeyl V).op z (a + b), ψ₁⟫_ℂ *
          ⟪(schrodingerWeyl V).op z (a + b), ψ₂⟫_ℂ =
        (∫ z, star ⟪(schrodingerWeyl V).op z a, ψ₁⟫_ℂ * ⟪(schrodingerWeyl V).op z a, ψ₂⟫_ℂ) +
        (∫ z, star ⟪(schrodingerWeyl V).op z a, ψ₁⟫_ℂ * ⟪(schrodingerWeyl V).op z b, ψ₂⟫_ℂ) +
        (∫ z, star ⟪(schrodingerWeyl V).op z b, ψ₁⟫_ℂ * ⟪(schrodingerWeyl V).op z a, ψ₂⟫_ℂ) +
        (∫ z, star ⟪(schrodingerWeyl V).op z b, ψ₁⟫_ℂ * ⟪(schrodingerWeyl V).op z b, ψ₂⟫_ℂ) := by
    intro a b
    simp_rw [map_add, inner_add_left, star_add, add_mul, mul_add]
    have h12 := integral_add (hint a a) (hint a b)
    have h34 := integral_add (hint b a) (hint b b)
    have h1234 := integral_add ((hint a a).add (hint a b)) ((hint b a).add (hint b b))
    simp only [Pi.add_apply] at h12 h34 h1234
    change ∫ z : V × V, ((star ⟪(schrodingerWeyl V).op z a, ψ₁⟫_ℂ *
          ⟪(schrodingerWeyl V).op z a, ψ₂⟫_ℂ +
        star ⟪(schrodingerWeyl V).op z a, ψ₁⟫_ℂ * ⟪(schrodingerWeyl V).op z b, ψ₂⟫_ℂ) +
        (star ⟪(schrodingerWeyl V).op z b, ψ₁⟫_ℂ * ⟪(schrodingerWeyl V).op z a, ψ₂⟫_ℂ +
        star ⟪(schrodingerWeyl V).op z b, ψ₁⟫_ℂ * ⟪(schrodingerWeyl V).op z b, ψ₂⟫_ℂ)) = _
    rw [h1234, h12, h34]
    ring
  have hcombo : (4 : ℂ) * ((c : ℂ) * ∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ₁, ψ₁⟫_ℂ *
      ⟪(schrodingerWeyl V).op z φ₂, ψ₂⟫_ℂ) =
      (c : ℂ) * ((∫ z, star ⟪(schrodingerWeyl V).op z (φ₂ + φ₁), ψ₁⟫_ℂ *
          ⟪(schrodingerWeyl V).op z (φ₂ + φ₁), ψ₂⟫_ℂ) -
        (∫ z, star ⟪(schrodingerWeyl V).op z (φ₂ - φ₁), ψ₁⟫_ℂ *
          ⟪(schrodingerWeyl V).op z (φ₂ - φ₁), ψ₂⟫_ℂ) -
        Complex.I * (∫ z, star ⟪(schrodingerWeyl V).op z (φ₂ + Complex.I • φ₁), ψ₁⟫_ℂ *
          ⟪(schrodingerWeyl V).op z (φ₂ + Complex.I • φ₁), ψ₂⟫_ℂ) +
        Complex.I * (∫ z, star ⟪(schrodingerWeyl V).op z (φ₂ - Complex.I • φ₁), ψ₁⟫_ℂ *
          ⟪(schrodingerWeyl V).op z (φ₂ - Complex.I • φ₁), ψ₂⟫_ℂ)) := by
    have ha1 := hexp φ₂ φ₁
    have ha2 := hexp φ₂ (-φ₁)
    rw [← sub_eq_add_neg] at ha2
    simp only [map_neg, inner_neg_left, star_neg, mul_neg, neg_mul, integral_neg, neg_neg] at ha2
    have ha3 := hexp φ₂ (Complex.I • φ₁)
    simp only [map_smul, inner_smul_left, star_mul, Complex.star_def, Complex.conj_I,
      map_neg, neg_neg, integral_const_mul, mul_left_comm, mul_assoc] at ha3
    have ha4 := hexp φ₂ (-(Complex.I • φ₁))
    rw [← sub_eq_add_neg] at ha4
    simp only [map_neg, map_smul, inner_neg_left, inner_smul_left,
      star_mul, Complex.star_def, Complex.conj_I, integral_const_mul, integral_neg,
      mul_neg, neg_mul, neg_neg, mul_left_comm, mul_assoc] at ha4
    simp only [Complex.star_def] at ha1 ha2 ⊢
    rw [ha1, ha2, ha3, ha4]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hpc : (4 : ℂ) * ⟪φ₂, φ₁⟫_ℂ =
      (‖φ₂ + φ₁‖ ^ 2 : ℂ) - (‖φ₂ - φ₁‖ ^ 2 : ℂ) -
        Complex.I * (‖φ₂ + Complex.I • φ₁‖ ^ 2 : ℂ) +
        Complex.I * (‖φ₂ - Complex.I • φ₁‖ ^ 2 : ℂ) := by
    have h1' : (‖φ₂ + φ₁‖ ^ 2 : ℂ) = ⟪φ₂ + φ₁, φ₂ + φ₁⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ₂ + φ₁)).symm
    have h2' : (‖φ₂ - φ₁‖ ^ 2 : ℂ) = ⟪φ₂ - φ₁, φ₂ - φ₁⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ₂ - φ₁)).symm
    have h3' : (‖φ₂ + Complex.I • φ₁‖ ^ 2 : ℂ) = ⟪φ₂ + Complex.I • φ₁, φ₂ + Complex.I • φ₁⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ₂ + Complex.I • φ₁)).symm
    have h4' : (‖φ₂ - Complex.I • φ₁‖ ^ 2 : ℂ) = ⟪φ₂ - Complex.I • φ₁, φ₂ - Complex.I • φ₁⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ₂ - Complex.I • φ₁)).symm
    rw [h1', h2', h3', h4']
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h4eq : (4 : ℂ) * ((c : ℂ) * ∫ z : V × V, star ⟪(schrodingerWeyl V).op z φ₁, ψ₁⟫_ℂ *
      ⟪(schrodingerWeyl V).op z φ₂, ψ₂⟫_ℂ) = (4 : ℂ) * (⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ) := by
    rw [hcombo, show (4 : ℂ) * (⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ) =
      ((4 : ℂ) * ⟪φ₂, φ₁⟫_ℂ) * ⟪ψ₁, ψ₂⟫_ℂ by ring, hpc]
    linear_combination
      hpol_ψ (φ₂ + φ₁) ψ₁ ψ₂ - hpol_ψ (φ₂ - φ₁) ψ₁ ψ₂ -
      Complex.I * hpol_ψ (φ₂ + Complex.I • φ₁) ψ₁ ψ₂ +
      Complex.I * hpol_ψ (φ₂ - Complex.I • φ₁) ψ₁ ψ₂
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4eq

/-! ### Gaussian matrix coefficient and cyclicity -/

/-- Exact Gaussian matrix coefficient:
`⟪g₀, W(q, p) g₀⟫ = exp(-(‖q‖² + ‖p‖²)/4)`. -/
theorem inner_gaussGround_schrodingerOp (z : V × V) :
    ⟪gaussGround V, (schrodingerWeyl V).op z (gaussGround V)⟫_ℂ =
      Complex.exp (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ) / 4) := by
  rcases z with ⟨q, p⟩
  rw [schrodingerWeyl_op, L2_inner_eq_integral_mul]
  have hcongr : ∫ x : V, star ((gaussGround V) x) * (schrodingerOp (q, p) (gaussGround V)) x =
      ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I / 2) * (⟪q, p⟫_ℝ : ℂ) - (‖q‖ ^ 2 : ℂ) / 2) *
        ∫ x : V, Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 + ((1 : ℂ) * (⟪q, x⟫_ℝ : ℂ) +
          Complex.I * (⟪p, x⟫_ℝ : ℂ))) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [gaussGround_coeFn (V := V),
      schrodingerOp_coeFn (q, p) (gaussGround V),
      (measurePreserving_sub_right volume q).quasiMeasurePreserving.ae_eq_comp
        (gaussGround_coeFn (V := V))] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx3
    rw [hx1, hx2, hx3]
    unfold gaussGroundFun
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]
    have hcoeff : ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
        ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) =
        ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]
      congr 2; ring
    have hnorm_sub : (‖x - q‖ ^ 2 : ℂ) = (‖x‖ ^ 2 : ℂ) - 2 * (⟪q, x⟫_ℝ : ℂ) + (‖q‖ ^ 2 : ℂ) := by
      norm_cast
      rw [norm_sub_sq_real, real_inner_comm x q]
    calc
      Complex.exp (-(‖x‖ ^ 2 : ℂ) / 2) *
          ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
          (Complex.exp (-(Complex.I / 2) * ↑⟪q, p⟫_ℝ + Complex.I * ↑⟪p, x⟫_ℝ) *
            (((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (-(‖x - q‖ ^ 2 : ℂ) / 2)))
        = (((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
            ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ)) *
          (Complex.exp (-(‖x‖ ^ 2 : ℂ) / 2) *
            Complex.exp (-(Complex.I / 2) * ↑⟪q, p⟫_ℝ + Complex.I * ↑⟪p, x⟫_ℝ) *
            Complex.exp (-(‖x - q‖ ^ 2 : ℂ) / 2)) := by ring
      _ = ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-(‖x‖ ^ 2 : ℂ) / 2 +
            (-(Complex.I / 2) * ↑⟪q, p⟫_ℝ + Complex.I * ↑⟪p, x⟫_ℝ) +
            -(‖x - q‖ ^ 2 : ℂ) / 2) := by
          rw [hcoeff, ← Complex.exp_add, ← Complex.exp_add]
      _ = _ := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          rw [hnorm_sub]
          ring
  rw [hcongr]
  -- Evaluate the Gaussian integral after shifting `x = v + q/2`.
  have hshift : ∫ x : V, Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 +
        ((1 : ℂ) * (⟪q, x⟫_ℝ : ℂ) + Complex.I * (⟪p, x⟫_ℝ : ℂ))) =
      Complex.exp ((‖q‖ ^ 2 : ℂ) / 4 + (Complex.I / 2) * (⟪q, p⟫_ℝ : ℂ)) *
        ∫ v : V, Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2 + Complex.I * (⟪p, v⟫_ℝ : ℂ)) := by
    have hsh1 := integral_add_right_eq_self (μ := volume)
      (fun v : V => Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2 +
        ((1 : ℂ) * (⟪q, v⟫_ℝ : ℂ) + Complex.I * (⟪p, v⟫_ℝ : ℂ))))
      ((1 / 2 : ℝ) • q)
    rw [← hsh1, ← integral_const_mul]
    congr 1 with v
    rw [← Complex.exp_add]
    congr 1
    have hn : (‖v + (1 / 2 : ℝ) • q‖ ^ 2 : ℂ) =
        (‖v‖ ^ 2 : ℂ) + (⟪q, v⟫_ℝ : ℂ) + (‖q‖ ^ 2 : ℂ) / 4 := by
      norm_cast
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
        real_inner_comm v q]
      ring
    rw [hn, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm p q]
    push_cast; ring
  rw [hshift, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (1 : ℂ)) one_pos Complex.I p]
  have hpi_cancel : ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (1 : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) = 1 := by
    rw [div_one, show ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) =
      (Real.pi : ℂ) ^ (-(Module.finrank ℝ V : ℝ) / 2 : ℂ) from by
        rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl]
    rw [← Complex.cpow_add _ _ (by exact_mod_cast Real.pi_pos.ne')]
    convert Complex.cpow_zero (Real.pi : ℂ)
    push_cast; ring
  calc
    ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I / 2) * ↑⟪q, p⟫_ℝ - (‖q‖ ^ 2 : ℂ) / 2) *
        (Complex.exp ((‖q‖ ^ 2 : ℂ) / 4 + (Complex.I / 2) * ↑⟪q, p⟫_ℝ) *
          (((Real.pi : ℂ) / 1) ^ (Module.finrank ℝ V / 2 : ℂ) *
            Complex.exp (Complex.I ^ 2 * (‖p‖ ^ 2 : ℂ) / (4 * 1))))
      = (((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
          ((Real.pi : ℂ) / 1) ^ (Module.finrank ℝ V / 2 : ℂ)) *
        (Complex.exp (-(Complex.I / 2) * ↑⟪q, p⟫_ℝ - (‖q‖ ^ 2 : ℂ) / 2) *
          Complex.exp ((‖q‖ ^ 2 : ℂ) / 4 + (Complex.I / 2) * ↑⟪q, p⟫_ℝ) *
          Complex.exp (Complex.I ^ 2 * (‖p‖ ^ 2 : ℂ) / (4 * 1))) := by ring
    _ = Complex.exp (-((‖q‖ ^ 2 + ‖p‖ ^ 2 : ℝ) : ℂ) / 4) := by
        rw [hpi_cancel, one_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [Complex.I_sq]
        push_cast; ring

/-- The Gaussian ground state is cyclic for the Schrödinger Weyl system on `L²(V)`. -/
theorem dense_span_schrodingerWeyl_gaussGround :
    (schrodingerWeyl V).cyclicSubspace (gaussGround V) = ⊤ := by
  rw [Submodule.eq_top_iff']
  have hcl : ((schrodingerWeyl V).cyclicSubspace (gaussGround V))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ψ hψ
    have horth : ∀ z : V × V, ⟪(schrodingerWeyl V).op z (gaussGround V), ψ⟫_ℂ = 0 :=
      fun z => hψ _ ((schrodingerWeyl V).op_mem_cyclicSubspace (gaussGround V) z)
    have hplan := (coherent_plancherel (gaussGround V) ψ).2
    simp_rw [horth, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero,
      norm_gaussGround, one_pow, one_mul] at hplan
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hplan.symm)
  have : CompleteSpace ((schrodingerWeyl V).cyclicSubspace (gaussGround V)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  intro x
  have h := (Submodule.orthogonal_orthogonal ((schrodingerWeyl V).cyclicSubspace (gaussGround V)))
  rw [hcl, Submodule.bot_orthogonal_eq_top] at h
  rw [← h]
  exact Submodule.mem_top

end Schrodinger

end BotgeQuantum2Lean.PhaseSpace

