/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Spectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace

/-!
# Explicit `SU(3)` Unitary Irrep Spaces `V_{p,q}` via Traceless Symmetric Tensors

Constructs the concrete finite-dimensional Hilbert spaces `irrepSpace p q` inside
`TensorSpace p q := EuclideanSpace ℂ ((Fin p → Fin 3) × (Fin q → Fin 3))`:

1. `tensorActionIso p q U : TensorSpace p q ≃ₗᵢ[ℂ] TensorSpace p q` with unitarity from
   `U.conjTranspose_mul_self`.
2. Symmetric tensors `SymTensor p q`, explicit composition basis `symBasis p q`, dimension
   `((p+1)(p+2)/2) · ((q+1)(q+2)/2)`, and character `Tr(symAction p q U) = h_p(U) h_q(U⁻¹)`.
3. Traceless contraction `symContract p q : SymTensor (p + 1) (q + 1) →ₗ[ℂ] SymTensor p q`,
   surjectivity via positive-definiteness of `symContract ∘ symInsert`, exact dimension
   `irrepDim p q`, and character `Tr(irrepAction p q U) = su3MatChar p q U`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix
open scoped InnerProductSpace

/-! ### Part 1: Ambient Tensor Hilbert Space and Unitary `SU(3)` Action -/

/-- Multi-index `(σ, τ)` for contravariant `p`-tensors and covariant `q`-tensors over `ℂ³`. -/
abbrev TensorIdx (p q : ℕ) : Type := (Fin p → Fin 3) × (Fin q → Fin 3)

/-- Finite-dimensional `ℓ²` tensor Hilbert space `ℂ^{3^p × 3^q}`. -/
abbrev TensorSpace (p q : ℕ) : Type := EuclideanSpace ℂ (TensorIdx p q)

/-- Entrywise matrix kernel `(∏_a U_{σ_a, σ'_a}) (∏_b conj U_{τ_b, τ'_b})` of `U` on
`TensorIdx p q`. -/
def tensorActionMat (p q : ℕ) (U : SU3) (x y : TensorIdx p q) : ℂ :=
  (∏ a : Fin p, U.mat (x.1 a) (y.1 a)) * (∏ b : Fin q, star (U.mat (x.2 b) (y.2 b)))

private theorem tensorActionMat_one (p q : ℕ) (x y : TensorIdx p q) :
    tensorActionMat p q 1 x y = if x = y then 1 else 0 := by
  unfold tensorActionMat
  have hm : ∀ (n : ℕ) (a b : Fin n → Fin 3),
      (∏ i : Fin n, (1 : SU3).mat (a i) (b i)) = if a = b then 1 else 0 := fun n a b => by
    by_cases h : a = b
    · simp [h, SU3.mat_one]
    · simp only [h, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, a i ≠ b i := by
        by_contra hnone; apply h; funext i; by_contra hne; exact hnone ⟨i, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [SU3.mat_one, hi])
  have h1 := hm p x.1 y.1
  have h2 : (∏ b : Fin q, star ((1 : SU3).mat (x.2 b) (y.2 b))) =
      if x.2 = y.2 then 1 else 0 := by
    have hst : (∏ b : Fin q, star ((1 : SU3).mat (x.2 b) (y.2 b))) =
        star (∏ b : Fin q, (1 : SU3).mat (x.2 b) (y.2 b)) :=
      (map_prod (starRingEnd ℂ) _ Finset.univ).symm
    rw [hst, hm q x.2 y.2]; split_ifs <;> simp
  rw [h1, h2]
  by_cases h1' : x.1 = y.1 <;> by_cases h2' : x.2 = y.2 <;>
    simp [h1', h2', show (x = y) ↔ x.1 = y.1 ∧ x.2 = y.2 from Prod.ext_iff]

private theorem tensorActionMat_mul (p q : ℕ) (U V : SU3) (x z : TensorIdx p q) :
    tensorActionMat p q (U * V) x z =
      ∑ y : TensorIdx p q, tensorActionMat p q U x y * tensorActionMat p q V y z := by
  unfold tensorActionMat
  have hp : (∏ a : Fin p, (U * V).mat (x.1 a) (z.1 a)) =
      ∑ σ' : Fin p → Fin 3,
        (∏ a : Fin p, U.mat (x.1 a) (σ' a)) * (∏ a : Fin p, V.mat (σ' a) (z.1 a)) := by
    have hmul : ∀ a : Fin p, (U * V).mat (x.1 a) (z.1 a) =
        ∑ k : Fin 3, U.mat (x.1 a) k * V.mat k (z.1 a) := fun a => by
      simp [SU3.mat_mul, Matrix.mul_apply]
    simp_rw [hmul, Fintype.prod_sum, Finset.prod_mul_distrib]
  have hq : (∏ b : Fin q, star ((U * V).mat (x.2 b) (z.2 b))) =
      ∑ τ' : Fin q → Fin 3,
        (∏ b : Fin q, star (U.mat (x.2 b) (τ' b))) *
          (∏ b : Fin q, star (V.mat (τ' b) (z.2 b))) := by
    have hmul : ∀ b : Fin q, star ((U * V).mat (x.2 b) (z.2 b)) =
        ∑ k : Fin 3, star (U.mat (x.2 b) k) * star (V.mat k (z.2 b)) := fun b => by
      simp [SU3.mat_mul, Matrix.mul_apply]
    simp_rw [hmul, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [hp, hq, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => by ring

private theorem tensorActionMat_conjTranspose (p q : ℕ) (U : SU3) (x y : TensorIdx p q) :
    star (tensorActionMat p q U y x) = tensorActionMat p q U⁻¹ x y := by
  have hp : ∀ f : Fin p → ℂ, star (∏ a, f a) = ∏ a, star (f a) :=
    fun f => map_prod (starRingEnd ℂ) f Finset.univ
  have hq : ∀ f : Fin q → ℂ, star (∏ b, f b) = ∏ b, star (f b) :=
    fun f => map_prod (starRingEnd ℂ) f Finset.univ
  unfold tensorActionMat
  rw [star_mul, hp, hq]
  simp only [star_star, SU3.mat_inv, Matrix.conjTranspose_apply]
  ring

private theorem sum_star_tensorActionMat_mul (p q : ℕ) (U : SU3) (y₁ y₂ : TensorIdx p q) :
    ∑ x : TensorIdx p q, star (tensorActionMat p q U x y₁) * tensorActionMat p q U x y₂ =
      if y₁ = y₂ then 1 else 0 := by
  have heq : ∀ x : TensorIdx p q,
      star (tensorActionMat p q U x y₁) * tensorActionMat p q U x y₂ =
        tensorActionMat p q U⁻¹ y₁ x * tensorActionMat p q U x y₂ := fun x => by
    rw [tensorActionMat_conjTranspose]
  simp_rw [heq, ← tensorActionMat_mul, inv_mul_cancel, tensorActionMat_one]

/-- Linear tensor action `ρ_{p,q}^{tens}(U)` on `TensorSpace p q`. -/
def tensorAction (p q : ℕ) (U : SU3) : TensorSpace p q →ₗ[ℂ] TensorSpace p q where
  toFun T := WithLp.toLp 2 fun x => ∑ y : TensorIdx p q, tensorActionMat p q U x y * T.ofLp y
  map_add' T₁ T₂ := by
    ext x; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring

theorem tensorAction_apply (p q : ℕ) (U : SU3) (T : TensorSpace p q) (x : TensorIdx p q) :
    (tensorAction p q U T).ofLp x = ∑ y : TensorIdx p q, tensorActionMat p q U x y * T.ofLp y :=
  rfl

theorem tensorAction_one (p q : ℕ) : tensorAction p q 1 = LinearMap.id := by
  ext T x
  simp [tensorAction_apply, tensorActionMat_one]

theorem tensorAction_mul (p q : ℕ) (U V : SU3) :
    tensorAction p q (U * V) = (tensorAction p q U).comp (tensorAction p q V) := by
  ext T x
  simp only [LinearMap.comp_apply, tensorAction_apply, tensorActionMat_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

theorem tensorAction_inner (p q : ℕ) (U : SU3) (T₁ T₂ : TensorSpace p q) :
    ⟪tensorAction p q U T₁, tensorAction p q U T₂⟫_ℂ = ⟪T₁, T₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, tensorAction_apply]
  have hexp : ∀ x : TensorIdx p q,
      (∑ y₂, tensorActionMat p q U x y₂ * T₂.ofLp y₂) *
          star (∑ y₁, tensorActionMat p q U x y₁ * T₁.ofLp y₁) =
        ∑ y₁, ∑ y₂,
          (star (tensorActionMat p q U x y₁) * tensorActionMat p q U x y₂) *
            (star (T₁.ofLp y₁) * T₂.ofLp y₂) := fun x => by
    rw [mul_comm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => by rw [star_mul]; ring
  rw [Finset.sum_congr rfl fun x _ => hexp x]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]
  have hpull : ∀ y₂ : TensorIdx p q,
      ∑ x : TensorIdx p q,
        (star (tensorActionMat p q U x y₁) * tensorActionMat p q U x y₂) *
          (star (T₁.ofLp y₁) * T₂.ofLp y₂) =
        (if y₁ = y₂ then 1 else 0) * (star (T₁.ofLp y₁) * T₂.ofLp y₂) := fun y₂ => by
    rw [← Finset.sum_mul, sum_star_tensorActionMat_mul]
  simp_rw [hpull]
  rw [Finset.sum_eq_single y₁]
  · simp only [↓reduceIte, one_mul, mul_comm]
  · intro y₂ _ hy; simp only [hy.symm, ↓reduceIte, zero_mul]
  · intro hy; exact absurd (Finset.mem_univ y₁) hy

theorem tensorAction_norm (p q : ℕ) (U : SU3) (T : TensorSpace p q) :
    ‖tensorAction p q U T‖ = ‖T‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hn : ∀ v : TensorSpace p q, ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := fun v => by
    have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v)
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h.symm
  rw [hn, hn, tensorAction_inner]

theorem tensorAction_inv_comp (p q : ℕ) (U : SU3) (T : TensorSpace p q) :
    tensorAction p q U⁻¹ (tensorAction p q U T) = T := by
  change ((tensorAction p q U⁻¹).comp (tensorAction p q U)) T = T
  rw [← tensorAction_mul, inv_mul_cancel, tensorAction_one]; rfl

theorem tensorAction_comp_inv (p q : ℕ) (U : SU3) (T : TensorSpace p q) :
    tensorAction p q U (tensorAction p q U⁻¹ T) = T := by
  change ((tensorAction p q U).comp (tensorAction p q U⁻¹)) T = T
  rw [← tensorAction_mul, mul_inv_cancel, tensorAction_one]; rfl

/-- Unitary linear isometry `tensorActionIso p q U : TensorSpace p q ≃ₗᵢ[ℂ] TensorSpace p q`. -/
noncomputable def tensorActionIso (p q : ℕ) (U : SU3) : TensorSpace p q ≃ₗᵢ[ℂ] TensorSpace p q where
  toLinearMap := tensorAction p q U
  invFun := tensorAction p q U⁻¹
  left_inv := tensorAction_inv_comp p q U
  right_inv := tensorAction_comp_inv p q U
  norm_map' := tensorAction_norm p q U

@[simp] theorem tensorActionIso_apply (p q : ℕ) (U : SU3) (T : TensorSpace p q) :
    tensorActionIso p q U T = tensorAction p q U T := rfl

/-! ### Part 2: Symmetric Tensors `SymTensor p q`, Composition Basis, and Trace -/

/-- Subspace of `S_p × S_q`-symmetric tensors in `TensorSpace p q`. -/
def SymTensor (p q : ℕ) : Submodule ℂ (TensorSpace p q) where
  carrier := {T | ∀ (π : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) σ τ,
    T.ofLp (σ ∘ π, τ ∘ ρ) = T.ofLp (σ, τ)}
  add_mem' h₁ h₂ π ρ σ τ := by simp [h₁ π ρ σ τ, h₂ π ρ σ τ]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c _ h π ρ σ τ := by simp [h π ρ σ τ]

theorem tensorAction_mem_symTensor {p q : ℕ} (U : SU3) {T : TensorSpace p q}
    (hT : T ∈ SymTensor p q) : tensorAction p q U T ∈ SymTensor p q := by
  intro π ρ σ τ
  simp only [tensorAction_apply]
  let e : TensorIdx p q ≃ TensorIdx p q :=
    ⟨fun y => (y.1 ∘ π, y.2 ∘ ρ), fun y => (y.1 ∘ π.symm, y.2 ∘ ρ.symm),
      fun y => by ext a <;> simp, fun y => by ext b <;> simp⟩
  refine (Equiv.sum_comp e fun y => tensorActionMat p q U (σ ∘ π, τ ∘ ρ) y * T.ofLp y).symm.trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmat : tensorActionMat p q U (σ ∘ π, τ ∘ ρ) (e y) = tensorActionMat p q U (σ, τ) y := by
    unfold tensorActionMat; dsimp [e]
    congr 1
    · exact Fintype.prod_equiv π (fun a => U.mat (σ (π a)) (y.1 (π a)))
        (fun a => U.mat (σ a) (y.1 a)) fun _ => rfl
    · exact Fintype.prod_equiv ρ (fun b => star (U.mat (τ (ρ b)) (y.2 (ρ b))))
        (fun b => star (U.mat (τ b) (y.2 b))) fun _ => rfl
  dsimp [e] at hmat ⊢
  rw [hmat, hT π ρ y.1 y.2]

/-- Unitary `SU(3)` action restricted to `SymTensor p q`. -/
noncomputable def symAction (p q : ℕ) (U : SU3) : SymTensor p q ≃ₗᵢ[ℂ] SymTensor p q where
  toFun T := ⟨tensorAction p q U T.1, tensorAction_mem_symTensor U T.2⟩
  invFun T := ⟨tensorAction p q U⁻¹ T.1, tensorAction_mem_symTensor U⁻¹ T.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv T := Subtype.ext (tensorAction_inv_comp p q U T.1)
  right_inv T := Subtype.ext (tensorAction_comp_inv p q U T.1)
  norm_map' T := tensorAction_norm p q U T.1

@[simp] theorem symAction_coe (p q : ℕ) (U : SU3) (T : SymTensor p q) :
    (symAction p q U T).1 = tensorAction p q U T.1 := rfl

theorem symAction_one (p q : ℕ) : symAction p q 1 = LinearIsometryEquiv.refl ℂ _ := by
  ext T x; simp [tensorAction_one]

theorem symAction_mul (p q : ℕ) (U V : SU3) :
    symAction p q (U * V) = (symAction p q V).trans (symAction p q U) := by
  ext T x; simp [tensorAction_mul]

/-- Weak 3-part compositions `c₀ + c₁ + c₂ = n` indexing the symmetric tensor basis. -/
abbrev Comp3 (n : ℕ) : Type := {c : Fin 3 → ℕ // c 0 + c 1 + c 2 = n}

/-- Equivalence between `Comp3 n` and triangular pairs `Σ a ≤ n, Fin (n + 1 - a)`. -/
def comp3EquivSigma (n : ℕ) : Comp3 n ≃ Σ a : Fin (n + 1), Fin (n + 1 - a.1) where
  toFun c := ⟨⟨c.1 0, by have := c.2; omega⟩, ⟨c.1 1, by simp only; have := c.2; omega⟩⟩
  invFun p := ⟨![p.1.1, p.2.1, n - p.1.1 - p.2.1], by
    have h1 := p.1.2; have h2 := p.2.2; simp; omega⟩
  left_inv c := by
    apply Subtype.ext; funext k; have := c.2
    fin_cases k
    · simp
    · simp
    · simp; omega
  right_inv p := by ext <;> simp

instance (n : ℕ) : Fintype (Comp3 n) := Fintype.ofEquiv _ (comp3EquivSigma n).symm

/-- Fiber count `c_k = #{i : σ i = k}` of a multi-index `σ : Fin n → Fin 3`. -/
def count3 {n : ℕ} (σ : Fin n → Fin 3) : Comp3 n :=
  ⟨fun k => (Finset.univ.filter fun i => σ i = k).card, by
    have hdisj : (Finset.univ.filter fun i => σ i = 0) ∪
        (Finset.univ.filter fun i => σ i = 1) ∪
        (Finset.univ.filter fun i => σ i = 2) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      match σ i with
      | 0 => simp
      | 1 => simp
      | 2 => simp
    have h01 : Disjoint (Finset.univ.filter fun i => σ i = 0)
        (Finset.univ.filter fun i => σ i = 1) := by
      rw [Finset.disjoint_filter]; intro i _ h0 h1; exact absurd (h0.symm.trans h1) (by decide)
    have h012 : Disjoint ((Finset.univ.filter fun i => σ i = 0) ∪
        (Finset.univ.filter fun i => σ i = 1)) (Finset.univ.filter fun i => σ i = 2) := by
      rw [Finset.disjoint_left]; intro i hi h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h2
      rcases hi with h0 | h1
      · exact absurd (h0.symm.trans h2) (by decide)
      · exact absurd (h1.symm.trans h2) (by decide)
    rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012, hdisj,
      Finset.card_univ, Fintype.card_fin]⟩

theorem count3_comp_perm {n : ℕ} (σ : Fin n → Fin 3) (π : Equiv.Perm (Fin n)) :
    count3 (σ ∘ π) = count3 σ := by
  apply Subtype.ext; funext k
  change (Finset.univ.filter fun i => σ (π i) = k).card =
    (Finset.univ.filter fun i => σ i = k).card
  exact Finset.card_bij (fun i _ => π i)
    (fun i hi => by simpa using hi)
    (fun _ _ _ _ h => π.injective h)
    (fun j hj => ⟨π.symm j, by simpa using hj, by simp⟩)

/-- Canonical non-decreasing multi-index `canon3 c : Fin n → Fin 3` with fiber counts `c`. -/
def canon3 {n : ℕ} (c : Comp3 n) : Fin n → Fin 3 :=
  fun i => if i.1 < c.1 0 then 0 else if i.1 < c.1 0 + c.1 1 then 1 else 2

private theorem count3_canon3 {n : ℕ} (c : Comp3 n) : count3 (canon3 c) = c := by
  have hc := c.2
  have hlt1 : ∀ i : Fin n, canon3 c i = 1 → ¬i.1 < c.1 0 ∧ i.1 < c.1 0 + c.1 1 := fun i hi => by
    unfold canon3 at hi
    split_ifs at hi with h1 h2
    · exact absurd hi (by decide)
    · exact ⟨h1, h2⟩
    · exact absurd hi (by decide)
  have hlt2 : ∀ i : Fin n, canon3 c i = 2 → ¬i.1 < c.1 0 + c.1 1 := fun i hi => by
    unfold canon3 at hi
    split_ifs at hi with h1 h2
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact h2
  apply Subtype.ext; funext k; fin_cases k
  · change (Finset.univ.filter fun i : Fin n => canon3 c i = 0).card = c.1 0
    rw [← Fintype.card_fin (c.1 0), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (i : Fin n) hi => ⟨i.1, by
        have h := (Finset.mem_filter.mp hi).2; unfold canon3 at h
        split_ifs at h with h1 h2 <;> [exact h1; exact absurd h (by decide);
          exact absurd h (by decide)]⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold canon3; simp only [j.2, ↓reduceIte]⟩, rfl⟩)
  · change (Finset.univ.filter fun i : Fin n => canon3 c i = 1).card = c.1 1
    rw [← Fintype.card_fin (c.1 1), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (i : Fin n) hi => ⟨i.1 - c.1 0, by have h := hlt1 i (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun (a : Fin n) ha (b : Fin n) hb h => by
        have ha1 := (hlt1 a (Finset.mem_filter.mp ha).2).1
        have hb1 := (hlt1 b (Finset.mem_filter.mp hb).2).1
        have hv := Fin.mk.inj h; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨c.1 0 + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold canon3
        simp only [show ¬(c.1 0 + j.1 < c.1 0) by omega,
          show c.1 0 + j.1 < c.1 0 + c.1 1 by omega, ↓reduceIte]⟩, by ext; simp⟩)
  · change (Finset.univ.filter fun i : Fin n => canon3 c i = 2).card = c.1 2
    rw [← Fintype.card_fin (c.1 2), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (i : Fin n) hi => ⟨i.1 - (c.1 0 + c.1 1), by
        have h := hlt2 i (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun (a : Fin n) ha (b : Fin n) hb h => by
        have ha2 := hlt2 a (Finset.mem_filter.mp ha).2
        have hb2 := hlt2 b (Finset.mem_filter.mp hb).2
        have hv := Fin.mk.inj h; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨c.1 0 + c.1 1 + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold canon3
        simp only [show ¬(c.1 0 + c.1 1 + j.1 < c.1 0) by omega,
          show ¬(c.1 0 + c.1 1 + j.1 < c.1 0 + c.1 1) by omega, ↓reduceIte]⟩, by ext; simp⟩)

private theorem exists_perm_of_count3_eq {n : ℕ} {σ₁ σ₂ : Fin n → Fin 3}
    (h : count3 σ₁ = count3 σ₂) : ∃ π : Equiv.Perm (Fin n), σ₁ ∘ π = σ₂ := by
  have heq : ∀ k : Fin 3,
      Fintype.card {i : Fin n // σ₂ i = k} = Fintype.card {i : Fin n // σ₁ i = k} := fun k => by
    have hk := congrFun (congrArg Subtype.val h) k
    simpa [count3, Fintype.card_subtype] using hk.symm
  let e : ∀ k : Fin 3, {i : Fin n // σ₂ i = k} ≃ {i : Fin n // σ₁ i = k} :=
    fun k => Fintype.equivOfCardEq (heq k)
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv σ₂).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv σ₁))
  refine ⟨π, funext fun i => ?_⟩
  change σ₁ ((Equiv.sigmaFiberEquiv σ₁)
    ((Equiv.sigmaCongrRight e) ((Equiv.sigmaFiberEquiv σ₂).symm i))) = σ₂ i
  have h1 : (Equiv.sigmaFiberEquiv σ₂).symm i = ⟨σ₂ i, ⟨i, rfl⟩⟩ := rfl
  have h2 : (Equiv.sigmaCongrRight e) ⟨σ₂ i, ⟨i, rfl⟩⟩ = ⟨σ₂ i, e (σ₂ i) ⟨i, rfl⟩⟩ := rfl
  have h3 : (Equiv.sigmaFiberEquiv σ₁) ⟨σ₂ i, e (σ₂ i) ⟨i, rfl⟩⟩ = (e (σ₂ i) ⟨i, rfl⟩).1 := rfl
  rw [h1, h2, h3]
  exact (e (σ₂ i) ⟨i, rfl⟩).2

/-- Composition indicator vector in `SymTensor p q` for `(c, d)`. -/
def symBasisVec {p q : ℕ} (c : Comp3 p) (d : Comp3 q) : SymTensor p q :=
  ⟨WithLp.toLp 2 fun x => if count3 x.1 = c ∧ count3 x.2 = d then 1 else 0,
    fun π ρ σ τ => by simp [count3_comp_perm]⟩

private theorem symTensor_sum_apply {p q : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → SymTensor p q) (x : TensorIdx p q) :
    (∑ i ∈ s, F i).1.ofLp x = ∑ i ∈ s, (F i).1.ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- Explicit `Comp3 p × Comp3 q`-indexed basis of `SymTensor p q`. -/
noncomputable def symBasis (p q : ℕ) : Module.Basis (Comp3 p × Comp3 q) ℂ (SymTensor p q) :=
  Module.Basis.mk
    (v := fun cd => symBasisVec cd.1 cd.2)
    (Fintype.linearIndependent_iff.mpr fun g hg cd => by
      have hx := congrArg (fun T : SymTensor p q => T.1.ofLp (canon3 cd.1, canon3 cd.2)) hg
      simp only [ZeroMemClass.coe_zero, PiLp.zero_apply] at hx
      have hsum : (∑ cd' : Comp3 p × Comp3 q, g cd' • symBasisVec cd'.1 cd'.2).1.ofLp
          (canon3 cd.1, canon3 cd.2) = g cd := by
        rw [symTensor_sum_apply, Finset.sum_eq_single cd]
        · simp [symBasisVec, count3_canon3]
        · intro cd' _ hne
          have hne' : ¬(cd.1 = cd'.1 ∧ cd.2 = cd'.2) := fun h => hne (Prod.ext h.1 h.2).symm
          simp [symBasisVec, count3_canon3, hne']
        · intro hc; exact absurd (Finset.mem_univ cd) hc
      rw [hsum] at hx; exact hx)
    (fun T _ => by
      have hcoord : ∀ (π : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) σ τ,
          T.1.ofLp (σ ∘ π, τ ∘ ρ) = T.1.ofLp (σ, τ) := T.2
      have heq : T = ∑ cd : Comp3 p × Comp3 q,
          T.1.ofLp (canon3 cd.1, canon3 cd.2) • symBasisVec cd.1 cd.2 := by
        apply Subtype.ext; ext ⟨σ, τ⟩
        rw [symTensor_sum_apply, Finset.sum_eq_single (count3 σ, count3 τ)]
        · obtain ⟨π, hπ⟩ := exists_perm_of_count3_eq (count3_canon3 (count3 σ)).symm
          obtain ⟨ρ, hρ⟩ := exists_perm_of_count3_eq (count3_canon3 (count3 τ)).symm
          have hT : T.1.ofLp (canon3 (count3 σ), canon3 (count3 τ)) = T.1.ofLp (σ, τ) := by
            have h1 := hcoord π ρ σ τ; rw [hπ, hρ] at h1; exact h1
          simp [symBasisVec, hT]
        · intro cd _ hne
          have hne' : ¬(count3 σ = cd.1 ∧ count3 τ = cd.2) :=
            fun h => hne (Prod.ext h.1 h.2).symm
          simp [symBasisVec, hne']
        · intro hc; exact absurd (Finset.mem_univ (count3 σ, count3 τ)) hc
      rw [heq]
      exact Submodule.sum_mem _ fun cd _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self cd)))

theorem symBasis_apply (p q : ℕ) (cd : Comp3 p × Comp3 q) :
    symBasis p q cd = symBasisVec cd.1 cd.2 := by
  simp [symBasis]

private theorem two_mul_div_two_mul_div_two (a b : ℕ) (ha : 2 ∣ a) (hb : 2 ∣ b) :
    4 * ((a / 2) * (b / 2)) = a * b := by
  calc 4 * ((a / 2) * (b / 2)) = (2 * (a / 2)) * (2 * (b / 2)) := by ring
    _ = a * b := by rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]

private theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ (n + 1) * (n + 2) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  · exact ⟨(k + 1) * (2 * k + 3), by ring⟩

theorem card_comp3 (n : ℕ) : Fintype.card (Comp3 n) = (n + 1) * (n + 2) / 2 := by
  rw [Fintype.card_congr (comp3EquivSigma n), Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    have hshift : (∑ i : Fin (n + 1), (n + 1 + 1 - (i.1 + 1))) =
        ∑ i : Fin (n + 1), (n + 1 - i.1) :=
      Finset.sum_congr rfl fun i _ => by omega
    rw [hshift, ih]
    rcases two_dvd_mul_succ n with ⟨a, ha⟩
    rcases two_dvd_mul_succ (n + 1) with ⟨b, hb⟩
    rw [ha, hb]
    have h2a : 2 * a = (n + 1) * (n + 2) := ha.symm
    have h2b : 2 * b = (n + 2) * (n + 3) := hb.symm
    have hmul : (n + 2) + a = b := by nlinarith
    omega

theorem symTensor_finrank (p q : ℕ) :
    Module.finrank ℂ (SymTensor p q) =
      ((p + 1) * (p + 2) / 2) * ((q + 1) * (q + 2) / 2) := by
  rw [Module.finrank_eq_card_basis (symBasis p q), Fintype.card_prod, card_comp3, card_comp3]

private theorem sum_comp3_monomial (k : ℕ) {z₁ z₂ z₃ : ℂ} (hprod : z₁ * z₂ * z₃ = 1) :
    ∑ c : Comp3 k, z₁ ^ (c.1 0) * z₂ ^ (c.1 1) * z₃ ^ (c.1 2) =
      su3HomPoly k (z₁ + z₂ + z₃) (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) := by
  let H : ℕ → ℂ := fun m => ∑ c : Comp3 m, z₁ ^ (c.1 0) * z₂ ^ (c.1 1) * z₃ ^ (c.1 2)
  let G : ℕ → ℂ := fun m => ∑ b : Fin (m + 1), z₂ ^ b.1 * z₃ ^ (m - b.1)
  have hH_sigma : ∀ m : ℕ, H m = ∑ a : Fin (m + 1), z₁ ^ a.1 * G (m - a.1) := fun m => by
    dsimp [H, G]
    rw [Fintype.sum_equiv (comp3EquivSigma m) _
      (fun p => z₁ ^ p.1.1 * z₂ ^ p.2.1 * z₃ ^ (m - p.1.1 - p.2.1))
      (fun c => by dsimp [comp3EquivSigma]; have := c.2; congr 2; omega),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (finCongr (by have := a.2; omega)) _
      (fun b => z₁ ^ a.1 * (z₂ ^ b.1 * z₃ ^ (m - a.1 - b.1)))
      fun b => by simp [finCongr, mul_assoc]
  have hH_step : ∀ m : ℕ, H (m + 1) = z₁ * H m + G (m + 1) := fun m => by
    rw [hH_sigma (m + 1), Fin.sum_univ_succ, hH_sigma m]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ]
    have hrest : (∑ i : Fin (m + 1), z₁ ^ (i.1 + 1) * G (m + 1 - (i.1 + 1))) =
        z₁ * ∑ a : Fin (m + 1), z₁ ^ a.1 * G (m - a.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : m + 1 - (i.1 + 1) = m - i.1 := by omega
      rw [hsub, pow_succ']; ring
    rw [hrest, add_comm]
  have hG_rec : ∀ m : ℕ, G (m + 2) = (z₂ + z₃) * G (m + 1) - z₂ * z₃ * G m := fun m => by
    have hsplit : ∀ k' : ℕ, G (k' + 1) = z₃ * G k' + z₂ ^ (k' + 1) := fun k' => by
      dsimp [G]
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : k' + 1 - i.1 = (k' - i.1) + 1 := by omega
      rw [hs, pow_succ']; ring
    rw [hsplit (m + 1), hsplit m]
    have hp : z₂ ^ (m + 2) = z₂ * z₂ ^ (m + 1) := by rw [pow_succ']
    rw [hp]; ring
  have hH0 : H 0 = 1 := by
    dsimp [H]
    have hterm : ∀ c : Comp3 0, z₁ ^ (c.1 0) * z₂ ^ (c.1 1) * z₃ ^ (c.1 2) = 1 := fun c => by
      have hc := c.2
      have h0 : c.1 0 = 0 := by omega
      have h1 : c.1 1 = 0 := by omega
      have h2 : c.1 2 = 0 := by omega
      simp [h0, h1, h2]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_comp3]; norm_num
  set e₁ : ℂ := z₁ + z₂ + z₃
  set e₂ : ℂ := z₁ * z₂ + z₂ * z₃ + z₃ * z₁
  change H k = su3HomPoly k e₁ e₂
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact hH0
    | 1 =>
      have hG1 : G 1 = z₂ + z₃ := by simp [G, Fin.sum_univ_two]; ring
      rw [hH_step 0, hH0, hG1, mul_one, su3HomPoly]
      dsimp [e₁]; ring
    | 2 =>
      have hG0 : G 0 = 1 := by simp [G]
      have hG1 : G 1 = z₂ + z₃ := by simp [G, Fin.sum_univ_two]; ring
      have hG2 : G 2 = z₂ ^ 2 + z₂ * z₃ + z₃ ^ 2 := by
        rw [hG_rec 0, hG1, hG0]; ring
      rw [hH_step 1, hH_step 0, hH0, hG1, hG2, su3HomPoly]
      dsimp [e₁, e₂]; ring
    | m + 3 =>
      have hrec : H (m + 3) = e₁ * H (m + 2) - e₂ * H (m + 1) + H m := by
        have hG2 : G (m + 2) = H (m + 2) - z₁ * H (m + 1) := by
          linear_combination -(hH_step (m + 1))
        have hG1 : G (m + 1) = H (m + 1) - z₁ * H m := by
          linear_combination -(hH_step m)
        have he2 : e₂ = z₁ * (z₂ + z₃) + z₂ * z₃ := by dsimp [e₂]; ring
        have he1 : e₁ = z₁ + (z₂ + z₃) := by dsimp [e₁]; ring
        rw [hH_step (m + 2), hG_rec (m + 1), hG2, hG1, he1, he2]
        linear_combination H m * hprod
      rw [hrec, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega), su3HomPoly]

private theorem symAction_su3Diag_on_basis (p q : ℕ) (θ₁ θ₂ : ℝ) (cd : Comp3 p × Comp3 q) :
    let z : Fin 3 → ℂ := ![Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂),
      Complex.exp (-Complex.I * (θ₁ + θ₂))]
    symAction p q (su3Diag θ₁ θ₂) (symBasis p q cd) =
      ((z 0 ^ cd.1.1 0 * z 1 ^ cd.1.1 1 * z 2 ^ cd.1.1 2) *
        (star (z 0) ^ cd.2.1 0 * star (z 1) ^ cd.2.1 1 * star (z 2) ^ cd.2.1 2)) •
        symBasis p q cd := by
  intro z
  rw [symBasis_apply]
  apply Subtype.ext; ext x
  simp only [symAction_coe, tensorAction_apply, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
  have hdiag : ∀ a b : Fin 3, (su3Diag θ₁ θ₂).mat a b = if a = b then z a else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [su3Diag, SU3.mat, z]
  have hmat : ∀ y : TensorIdx p q,
      tensorActionMat p q (su3Diag θ₁ θ₂) x y =
        if x = y then (∏ a : Fin p, z (x.1 a)) * (∏ b : Fin q, star (z (x.2 b))) else 0 := by
    intro y; unfold tensorActionMat
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
      congr 1
      · refine Finset.prod_congr rfl fun a _ => ?_; simp [hdiag]
      · refine Finset.prod_congr rfl fun b _ => ?_; simp [hdiag]
    · simp only [hxy, ↓reduceIte]
      have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
        by_contra hboth
        rw [not_or, not_not, not_not] at hboth
        exact hxy (Prod.ext hboth.1 hboth.2)
      rcases hne with h1 | h2
      · obtain ⟨a, ha⟩ : ∃ a : Fin p, x.1 a ≠ y.1 a := by
          by_contra hnone; apply h1; funext a; by_contra hne'; exact hnone ⟨a, hne'⟩
        have hz0 : (∏ a' : Fin p, (su3Diag θ₁ θ₂).mat (x.1 a') (y.1 a')) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hdiag, ha])
        rw [hz0, zero_mul]
      · obtain ⟨b, hb⟩ : ∃ b : Fin q, x.2 b ≠ y.2 b := by
          by_contra hnone; apply h2; funext b; by_contra hne'; exact hnone ⟨b, hne'⟩
        have hz0 : (∏ b' : Fin q, star ((su3Diag θ₁ θ₂).mat (x.2 b') (y.2 b'))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hdiag, hb])
        rw [hz0, mul_zero]
  simp_rw [hmat]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, symBasisVec]
    split_ifs with hcd
    · rcases hcd with ⟨h1, h2⟩
      have hp : (∏ a : Fin p, z (x.1 a)) = z 0 ^ cd.1.1 0 * z 1 ^ cd.1.1 1 * z 2 ^ cd.1.1 2 := by
        have hpart : (∏ a : Fin p, z (x.1 a)) = ∏ k : Fin 3, z k ^ (count3 x.1).1 k := by
          have hfin : (Finset.univ : Finset (Fin p)) =
              Finset.biUnion (Finset.univ : Finset (Fin 3))
                (fun k => Finset.univ.filter fun a => x.1 a = k) := by ext a; simp
          conv_lhs => rw [hfin]
          rw [Finset.prod_biUnion (fun k₁ _ k₂ _ hk =>
            Finset.disjoint_filter.mpr fun a _ ha1 ha2 => hk (ha1.symm.trans ha2))]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hcon : (∏ a ∈ Finset.univ.filter (fun a => x.1 a = k), z (x.1 a)) =
              ∏ _a ∈ Finset.univ.filter (fun a => x.1 a = k), z k :=
            Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
          rw [hcon, Finset.prod_const]; dsimp only [count3]
        rw [hpart, h1, Fin.prod_univ_three]
      have hq : (∏ b : Fin q, star (z (x.2 b))) =
          star (z 0) ^ cd.2.1 0 * star (z 1) ^ cd.2.1 1 * star (z 2) ^ cd.2.1 2 := by
        have hpart : (∏ b : Fin q, star (z (x.2 b))) =
            ∏ k : Fin 3, star (z k) ^ (count3 x.2).1 k := by
          have hfin : (Finset.univ : Finset (Fin q)) =
              Finset.biUnion (Finset.univ : Finset (Fin 3))
                (fun k => Finset.univ.filter fun b => x.2 b = k) := by ext b; simp
          conv_lhs => rw [hfin]
          rw [Finset.prod_biUnion (fun k₁ _ k₂ _ hk =>
            Finset.disjoint_filter.mpr fun b _ hb1 hb2 => hk (hb1.symm.trans hb2))]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hcon : (∏ b ∈ Finset.univ.filter (fun b => x.2 b = k), star (z (x.2 b))) =
              ∏ _b ∈ Finset.univ.filter (fun b => x.2 b = k), star (z k) :=
            Finset.prod_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
          rw [hcon, Finset.prod_const]; dsimp only [count3]
        rw [hpart, h2, Fin.prod_univ_three]
      rw [hp, hq]
    · simp
  · intro y _ hy; simp [hy.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

theorem symAction_trace (p q : ℕ) (U : SU3) :
    LinearMap.trace ℂ (SymTensor p q) (symAction p q U).toLinearMap =
      su3MatSym p U * su3MatSym q U⁻¹ := by
  obtain ⟨Q, θ₁, θ₂, hQ⟩ := U.exists_conj_su3Diag
  have hU_eq : U = Q⁻¹ * su3Diag θ₁ θ₂ * Q := by
    calc U = Q⁻¹ * (Q * U * Q⁻¹) * Q := by group
      _ = Q⁻¹ * su3Diag θ₁ θ₂ * Q := by rw [hQ]
  have htr_conj : LinearMap.trace ℂ (SymTensor p q) (symAction p q U).toLinearMap =
      LinearMap.trace ℂ (SymTensor p q) (symAction p q (su3Diag θ₁ θ₂)).toLinearMap := by
    have he : (symAction p q U).toLinearMap =
        (symAction p q Q⁻¹).toLinearEquiv.conj (symAction p q (su3Diag θ₁ θ₂)).toLinearMap := by
      ext T x
      simp only [LinearEquiv.conj_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, symAction_coe]
      change (tensorAction p q U T.1).ofLp x =
        (tensorAction p q Q⁻¹
          (tensorAction p q (su3Diag θ₁ θ₂) (tensorAction p q Q⁻¹⁻¹ T.1))).ofLp x
      rw [inv_inv]
      change (tensorAction p q U T.1).ofLp x =
        (((tensorAction p q Q⁻¹).comp (tensorAction p q (su3Diag θ₁ θ₂))).comp
          (tensorAction p q Q) T.1).ofLp x
      rw [← tensorAction_mul, ← tensorAction_mul, ← hU_eq]
    rw [he, LinearMap.trace_conj']
  rw [htr_conj]
  have hsym_conj : su3MatSym p U * su3MatSym q U⁻¹ =
      su3MatSym p (su3Diag θ₁ θ₂) * su3MatSym q (su3Diag θ₁ θ₂)⁻¹ := by
    have hinv : (su3Diag θ₁ θ₂)⁻¹ = Q * U⁻¹ * Q⁻¹ := by rw [← hQ]; group
    rw [← su3MatSym_conj p Q U, hQ, ← su3MatSym_conj q Q U⁻¹, ← hinv]
  rw [hsym_conj, LinearMap.trace_eq_matrix_trace ℂ (symBasis p q), Matrix.trace]
  let z : Fin 3 → ℂ := ![Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂),
    Complex.exp (-Complex.I * (θ₁ + θ₂))]
  have hdiag_entry : ∀ cd : Comp3 p × Comp3 q,
      LinearMap.toMatrix (symBasis p q) (symBasis p q)
        (symAction p q (su3Diag θ₁ θ₂)).toLinearMap cd cd =
      (z 0 ^ cd.1.1 0 * z 1 ^ cd.1.1 1 * z 2 ^ cd.1.1 2) *
        (star (z 0) ^ cd.2.1 0 * star (z 1) ^ cd.2.1 1 * star (z 2) ^ cd.2.1 2) := fun cd => by
    rw [LinearMap.toMatrix_apply]
    change ((symBasis p q).repr (symAction p q (su3Diag θ₁ θ₂) (symBasis p q cd))) cd = _
    rw [symAction_su3Diag_on_basis, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_eq_same]
  simp_rw [Matrix.diag, hdiag_entry]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hprod : z 0 * z 1 * z 2 = 1 := by
    dsimp [z]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hs : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) +
        -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = 0 := by ring
    rw [hs, Complex.exp_zero]
  have hprod_star : star (z 0) * star (z 1) * star (z 2) = 1 := by
    rw [← star_mul, ← star_mul]
    have hc : z 2 * (z 1 * z 0) = 1 := by linear_combination hprod
    rw [hc, star_one]
  have htr_diag : (su3Diag θ₁ θ₂).mat.trace = z 0 + z 1 + z 2 := by
    simp [su3Diag, SU3.mat, Matrix.trace, Fin.sum_univ_three, z]
  have htr_star : star (su3Diag θ₁ θ₂).mat.trace =
      z 0 * z 1 + z 1 * z 2 + z 2 * z 0 := by
    have hstar : ∀ w : ℂ, ‖w‖ = 1 → star w = w⁻¹ := fun w hw =>
      eq_inv_of_mul_eq_one_right (by rw [Complex.star_def, Complex.mul_conj', hw]; simp)
    have hn0 : ‖z 0‖ = 1 := by
      dsimp [z]; rw [mul_comm Complex.I (θ₁ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I θ₁
    have hn1 : ‖z 1‖ = 1 := by
      dsimp [z]; rw [mul_comm Complex.I (θ₂ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I θ₂
    have hn2 : ‖z 2‖ = 1 := by
      dsimp [z]
      rw [show -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hs0 : star (z 0) = z 1 * z 2 := by
      rw [hstar _ hn0]; exact (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
    have hs1 : star (z 1) = z 2 * z 0 := by
      rw [hstar _ hn1]; exact (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
    have hs2 : star (z 2) = z 0 * z 1 := by
      rw [hstar _ hn2]; exact (eq_inv_of_mul_eq_one_right (by linear_combination hprod)).symm
    rw [htr_diag, star_add, star_add, hs0, hs1, hs2]; ring
  have htr_star2 : star (z 0) * star (z 1) + star (z 1) * star (z 2) + star (z 2) * star (z 0) =
      z 0 + z 1 + z 2 := by
    have hcomm : star (z 0) * star (z 1) + star (z 1) * star (z 2) + star (z 2) * star (z 0) =
        star (z 0 * z 1 + z 1 * z 2 + z 2 * z 0) := by
      simp only [star_add, star_mul]; ring
    rw [hcomm, ← htr_star, star_star, htr_diag]
  rw [sum_comp3_monomial p hprod, sum_comp3_monomial q hprod_star]
  have hstar_sum : star (z 0) + star (z 1) + star (z 2) = star (z 0 + z 1 + z 2) := by
    simp only [star_add]
  have hstar_tr : star (z 0 + z 1 + z 2) = z 0 * z 1 + z 1 * z 2 + z 2 * z 0 := by
    rw [← htr_diag, htr_star]
  unfold su3MatSym
  rw [SU3.trace_inv, star_star, htr_diag, hstar_sum, htr_star2, hstar_tr]

/-! ### Part 3: Traceless Contraction, Surjectivity, and `irrepSpace p q` -/

/-- Index-`(0, 0)` trace contraction `TensorSpace (p + 1) (q + 1) →ₗ[ℂ] TensorSpace p q`. -/
def contractMap (p q : ℕ) : TensorSpace (p + 1) (q + 1) →ₗ[ℂ] TensorSpace p q where
  toFun T := WithLp.toLp 2 fun x => ∑ k : Fin 3, T.ofLp (Fin.cons k x.1, Fin.cons k x.2)
  map_add' T₁ T₂ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' c T := by ext x; simp [Finset.mul_sum]

theorem contractMap_apply (p q : ℕ) (T : TensorSpace (p + 1) (q + 1)) (x : TensorIdx p q) :
    (contractMap p q T).ofLp x = ∑ k : Fin 3, T.ofLp (Fin.cons k x.1, Fin.cons k x.2) := rfl

private def permLift {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j => (π j).succ)
  invFun := Fin.cases 0 (fun j => (π.symm j).succ)
  left_inv := Fin.cases rfl fun j => by simp
  right_inv := Fin.cases rfl fun j => by simp

theorem contractMap_mem_symTensor {p q : ℕ} {T : TensorSpace (p + 1) (q + 1)}
    (hT : T ∈ SymTensor (p + 1) (q + 1)) : contractMap p q T ∈ SymTensor p q := by
  intro π ρ σ τ
  simp only [contractMap_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show Fin.cons k (σ ∘ π) = (Fin.cons k σ) ∘ permLift π from
    funext (Fin.cases rfl fun _ => rfl),
    show Fin.cons k (τ ∘ ρ) = (Fin.cons k τ) ∘ permLift ρ from
    funext (Fin.cases rfl fun _ => rfl)]
  exact hT (permLift π) (permLift ρ) (Fin.cons k σ) (Fin.cons k τ)

/-- Contraction restricted to symmetric tensors `SymTensor (p + 1) (q + 1) →ₗ[ℂ] SymTensor p q`. -/
def symContract (p q : ℕ) : SymTensor (p + 1) (q + 1) →ₗ[ℂ] SymTensor p q where
  toFun T := ⟨contractMap p q T.1, contractMap_mem_symTensor T.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem contractMap_comm_tensorAction (p q : ℕ) (U : SU3) (T : TensorSpace (p + 1) (q + 1)) :
    contractMap p q (tensorAction (p + 1) (q + 1) U T) =
      tensorAction p q U (contractMap p q T) := by
  ext ⟨σ, τ⟩
  simp only [contractMap_apply, tensorAction_apply]
  have hsplit : ∀ k : Fin 3,
      (∑ y : TensorIdx (p + 1) (q + 1),
        tensorActionMat (p + 1) (q + 1) U (Fin.cons k σ, Fin.cons k τ) y * T.ofLp y) =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ y : TensorIdx p q,
        (U.mat k k₁ * star (U.mat k k₂)) *
          (tensorActionMat p q U (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₂ y.2)) := by
    intro k
    let e : (Fin 3 × Fin 3) × TensorIdx p q ≃ TensorIdx (p + 1) (q + 1) :=
      ⟨fun z => (Fin.cons z.1.1 z.2.1, Fin.cons z.1.2 z.2.2),
       fun y => ((y.1 0, y.2 0), (fun a => y.1 a.succ, fun b => y.2 b.succ)),
       fun ⟨⟨k₁, k₂⟩, ⟨σ', τ'⟩⟩ => by ext <;> simp,
       fun ⟨σ', τ'⟩ => by ext i <;> exact Fin.cases rfl (fun _ => rfl) i⟩
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
      Finset.sum_congr rfl fun y _ => ?_
    unfold tensorActionMat
    dsimp [e]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hcomm2 : (∑ x : Fin 3, ∑ x_1 : Fin 3, ∑ x_2 : Fin 3, ∑ x_3 : TensorIdx p q,
      U.mat x_1 x * star (U.mat x_1 x_2) *
        (tensorActionMat p q U (σ, τ) x_3 * T.ofLp (Fin.cons x x_3.1, Fin.cons x_2 x_3.2))) =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ y : TensorIdx p q,
        (∑ k : Fin 3, U.mat k k₁ * star (U.mat k k₂)) *
          (tensorActionMat p q U (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₂ y.2)) := by
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
  rw [hcomm2]
  have hunit : ∀ k₁ k₂ : Fin 3,
      (∑ k : Fin 3, U.mat k k₁ * star (U.mat k k₂)) = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    have h := congrFun (congrFun U.conjTranspose_mul_self k₂) k₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, mul_comm]
      using h
  simp_rw [hunit]
  have hdiag : (∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ y : TensorIdx p q,
      (if k₁ = k₂ then (1 : ℂ) else 0) *
        (tensorActionMat p q U (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₂ y.2))) =
      ∑ k₁ : Fin 3, ∑ y : TensorIdx p q,
        tensorActionMat p q U (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₁ y.2) := by
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro k₂ _ hk; simp [hk.symm]
    · intro hk; exact absurd (Finset.mem_univ k₁) hk
  rw [hdiag, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]

theorem symContract_comm (p q : ℕ) (U : SU3) (T : SymTensor (p + 1) (q + 1)) :
    symContract p q (symAction (p + 1) (q + 1) U T) =
      symAction p q U (symContract p q T) :=
  Subtype.ext (contractMap_comm_tensorAction p q U T.1)

private theorem symInsert_mem {p q : ℕ} (S : SymTensor p q) :
    (WithLp.toLp 2 fun x : TensorIdx (p + 1) (q + 1) =>
      ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        (if x.1 i = x.2 j then (1 : ℂ) else 0) *
          S.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove)) ∈ SymTensor (p + 1) (q + 1) := by
  intro π ρ σ τ
  dsimp only
  conv_rhs => rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if σ (π i) = τ (ρ j) then (1 : ℂ) else 0) *
      S.1.ofLp (fun a => σ (π (i.succAbove a)), fun b => τ (ρ (j.succAbove b))) =
    (if σ (π i) = τ (ρ j) then (1 : ℂ) else 0) *
      S.1.ofLp (σ ∘ (π i).succAbove, τ ∘ (ρ j).succAbove)
  congr 1
  have hpi : ∀ a : Fin p, ∃ a' : Fin p, (π i).succAbove a' = π (i.succAbove a) := fun a =>
    Fin.exists_succAbove_eq fun hc => Fin.succAbove_ne i a (π.injective hc)
  have hrj : ∀ b : Fin q, ∃ b' : Fin q, (ρ j).succAbove b' = ρ (j.succAbove b) := fun b =>
    Fin.exists_succAbove_eq fun hc => Fin.succAbove_ne j b (ρ.injective hc)
  let π' : Equiv.Perm (Fin p) := Equiv.ofBijective (fun a => (hpi a).choose)
    ((Finite.injective_iff_bijective).mp fun a₁ a₂ h => by
      have h1 := congrArg (π i).succAbove h
      rw [(hpi a₁).choose_spec, (hpi a₂).choose_spec] at h1
      exact i.succAbove_right_injective (π.injective h1))
  let ρ' : Equiv.Perm (Fin q) := Equiv.ofBijective (fun b => (hrj b).choose)
    ((Finite.injective_iff_bijective).mp fun b₁ b₂ h => by
      have h1 := congrArg (ρ j).succAbove h
      rw [(hrj b₁).choose_spec, (hrj b₂).choose_spec] at h1
      exact j.succAbove_right_injective (ρ.injective h1))
  have hp : (fun a => σ (π (i.succAbove a))) = (σ ∘ (π i).succAbove) ∘ π' :=
    funext fun a => congrArg σ (hpi a).choose_spec.symm
  have hq : (fun b => τ (ρ (j.succAbove b))) = (τ ∘ (ρ j).succAbove) ∘ ρ' :=
    funext fun b => congrArg τ (hrj b).choose_spec.symm
  rw [hp, hq]
  exact S.2 π' ρ' (σ ∘ (π i).succAbove) (τ ∘ (ρ j).succAbove)

private def symInsert (p q : ℕ) : SymTensor p q →ₗ[ℂ] SymTensor (p + 1) (q + 1) where
  toFun S := ⟨WithLp.toLp 2 fun x =>
    ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      (if x.1 i = x.2 j then (1 : ℂ) else 0) * S.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove),
    symInsert_mem S⟩
  map_add' S₁ S₂ := by
    apply Subtype.ext; ext x
    change (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        (if x.1 i = x.2 j then (1 : ℂ) else 0) *
          (S₁.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove) +
            S₂.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove))) =
      (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        (if x.1 i = x.2 j then (1 : ℂ) else 0) *
          S₁.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove)) +
      (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        (if x.1 i = x.2 j then (1 : ℂ) else 0) *
          S₂.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove))
    simp_rw [mul_add, Finset.sum_add_distrib]
  map_smul' c S := by
    apply Subtype.ext; ext x
    change (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        (if x.1 i = x.2 j then (1 : ℂ) else 0) *
          (c * S.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove))) =
      c * ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        (if x.1 i = x.2 j then (1 : ℂ) else 0) *
          S.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem symTensor_perm_cons_bij {n : ℕ} (a : Fin (n + 1)) :
    Function.Bijective (Fin.cases a a.succAbove : Fin (n + 1) → Fin (n + 1)) := by
  refine (Finite.injective_iff_bijective).mp fun x y h => ?_
  induction x using Fin.cases with
  | zero =>
    induction y using Fin.cases with
    | zero => rfl
    | succ j => exact absurd h.symm (Fin.succAbove_ne a j)
  | succ i =>
    induction y using Fin.cases with
    | zero => exact absurd h (Fin.succAbove_ne a i)
    | succ j => exact congrArg Fin.succ (a.succAbove_right_injective h)

private noncomputable def permCons {n : ℕ} (a : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective _ (symTensor_perm_cons_bij a)

private theorem permCons_comp {n : ℕ} (a : Fin (n + 1)) (k : Fin 3) (σ' : Fin n → Fin 3) :
    (Fin.insertNth (α := fun _ => Fin 3) a k σ') ∘ permCons a = Fin.cons k σ' := by
  funext i
  induction i using Fin.cases with
  | zero => exact @Fin.insertNth_apply_same _ (fun _ => Fin 3) a k σ'
  | succ i' => exact @Fin.insertNth_apply_succAbove _ (fun _ => Fin 3) a k σ' i'

private theorem permCons_comp_self {n : ℕ} (a : Fin (n + 1)) (σ : Fin (n + 1) → Fin 3) :
    σ ∘ permCons a = Fin.cons (σ a) (σ ∘ a.succAbove) := by
  funext i; induction i using Fin.cases <;> rfl

private theorem symTensor_cons_eq_insertNth {n m : ℕ} (S : SymTensor (n + 1) m)
    (a : Fin (n + 1)) (k : Fin 3) (σ' : Fin n → Fin 3) (τ : Fin m → Fin 3) :
    S.1.ofLp (Fin.insertNth (α := fun _ => Fin 3) a k σ', τ) = S.1.ofLp (Fin.cons k σ', τ) := by
  rw [← permCons_comp a k σ']
  exact (S.2 (permCons a) (Equiv.refl _) (Fin.insertNth (α := fun _ => Fin 3) a k σ') τ).symm

private theorem symTensor_cons_eq_insertNth_right {n m : ℕ} (S : SymTensor n (m + 1))
    (b : Fin (m + 1)) (k : Fin 3) (σ : Fin n → Fin 3) (τ' : Fin m → Fin 3) :
    S.1.ofLp (σ, Fin.insertNth (α := fun _ => Fin 3) b k τ') = S.1.ofLp (σ, Fin.cons k τ') := by
  rw [← permCons_comp b k τ']
  exact (S.2 (Equiv.refl _) (permCons b) σ (Fin.insertNth (α := fun _ => Fin 3) b k τ')).symm

private def insertNthEquiv (n : ℕ) (a : Fin (n + 1)) :
    (Fin (n + 1) → Fin 3) ≃ Fin 3 × (Fin n → Fin 3) where
  toFun σ := (σ a, σ ∘ a.succAbove)
  invFun z := Fin.insertNth (α := fun _ => Fin 3) a z.1 z.2
  left_inv σ := funext fun i => by
    by_cases hi : i = a
    · rw [hi]; exact @Fin.insertNth_apply_same _ (fun _ => Fin 3) a (σ a) (σ ∘ a.succAbove)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact @Fin.insertNth_apply_succAbove _ (fun _ => Fin 3) a (σ a) (σ ∘ a.succAbove) j
  right_inv z := Prod.ext
    (@Fin.insertNth_apply_same _ (fun _ => Fin 3) a z.1 z.2)
    (funext (@Fin.insertNth_apply_succAbove _ (fun _ => Fin 3) a z.1 z.2))

private theorem symContract_apply {p q : ℕ} (T : SymTensor (p + 1) (q + 1)) (x : TensorIdx p q) :
    (symContract p q T).1.ofLp x = ∑ k : Fin 3, T.1.ofLp (Fin.cons k x.1, Fin.cons k x.2) := rfl

private theorem symInsert_apply {p q : ℕ} (S : SymTensor p q) (x : TensorIdx (p + 1) (q + 1)) :
    (symInsert p q S).1.ofLp x = ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      (if x.1 i = x.2 j then (1 : ℂ) else 0) * S.1.ofLp (x.1 ∘ i.succAbove, x.2 ∘ j.succAbove) :=
  rfl

private theorem fin_cons_zero_succAbove {n : ℕ} (k : Fin 3) (σ : Fin n → Fin 3) :
    Fin.cons (α := fun _ => Fin 3) k σ ∘ (0 : Fin (n + 1)).succAbove = σ := by
  ext _; rfl

private theorem fin_cons_succ_succAbove {n : ℕ} (k : Fin 3) (σ : Fin (n + 1) → Fin 3)
    (i : Fin (n + 1)) :
    Fin.cons (α := fun _ => Fin 3) k σ ∘ i.succ.succAbove = Fin.cons k (σ ∘ i.succAbove) := by
  funext j
  induction j using Fin.cases with
  | zero =>
    have h0 : i.succ.succAbove 0 = 0 := by
      simp only [Fin.succAbove, Fin.castSucc_zero, Fin.lt_def, Fin.val_zero, Fin.val_succ,
        Nat.zero_lt_succ, ↓reduceIte]
    change Fin.cons (α := fun _ => Fin 3) k σ (i.succ.succAbove 0) = k
    rw [h0, Fin.cons_zero]
  | succ j' =>
    have hs : i.succ.succAbove j'.succ = (i.succAbove j').succ := by
      simp only [Fin.succAbove]
      split_ifs with h1 h2 h2
      · ext; simp
      · exfalso; simp [Fin.lt_def] at h1 h2; omega
      · exfalso; simp [Fin.lt_def] at h1 h2; omega
      · ext; simp
    change Fin.cons (α := fun _ => Fin 3) k σ (i.succ.succAbove j'.succ) = σ (i.succAbove j')
    rw [hs, Fin.cons_succ]

private theorem symTensor_sum_right_eq {p q' : ℕ} (S : SymTensor p (q' + 1))
    (σ : Fin p → Fin 3) (τ : Fin (q' + 1) → Fin 3) :
    (∑ k : Fin 3, ∑ b : Fin (q' + 1), (if k = τ b then (1 : ℂ) else 0) *
        S.1.ofLp (σ, Fin.cons k (τ ∘ b.succAbove))) =
      ((q' + 1 : ℕ) : ℂ) * S.1.ofLp (σ, τ) := by
  rw [Finset.sum_comm]
  have hb : ∀ b : Fin (q' + 1), (∑ k : Fin 3, (if k = τ b then (1 : ℂ) else 0) *
      S.1.ofLp (σ, Fin.cons k (τ ∘ b.succAbove))) = S.1.ofLp (σ, τ) := fun b => by
    rw [Finset.sum_eq_single (τ b)]
    · simp only [↓reduceIte, one_mul]; rw [← permCons_comp_self b τ]
      exact S.2 (Equiv.refl _) (permCons b) σ τ
    · intro k _ hk; simp [hk]
    · intro hk; exact absurd (Finset.mem_univ (τ b)) hk
  simp_rw [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem symTensor_sum_left_eq {p' q : ℕ} (S : SymTensor (p' + 1) q)
    (σ : Fin (p' + 1) → Fin 3) (τ : Fin q → Fin 3) :
    (∑ k : Fin 3, ∑ a : Fin (p' + 1), (if σ a = k then (1 : ℂ) else 0) *
        S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), τ)) =
      ((p' + 1 : ℕ) : ℂ) * S.1.ofLp (σ, τ) := by
  rw [Finset.sum_comm]
  have ha : ∀ a : Fin (p' + 1), (∑ k : Fin 3, (if σ a = k then (1 : ℂ) else 0) *
      S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), τ)) = S.1.ofLp (σ, τ) := fun a => by
    rw [Finset.sum_eq_single (σ a)]
    · simp only [↓reduceIte, one_mul]; rw [← permCons_comp_self a σ]
      exact S.2 (permCons a) (Equiv.refl _) σ τ
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact absurd (Finset.mem_univ (σ a)) hk
  simp_rw [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem symContract_symInsert_zero_zero (S : SymTensor 0 0)
    (σ : Fin 0 → Fin 3) (τ : Fin 0 → Fin 3) :
    (symContract 0 0 (symInsert 0 0 S)).1.ofLp (σ, τ) = ((0 + 3 : ℕ) : ℂ) * S.1.ofLp (σ, τ) := by
  rw [symContract_apply]
  simp only [symInsert_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.cons_zero,
    ↓reduceIte, one_mul]
  simp only [show ∀ k : Fin 3, Fin.cons (α := fun _ => Fin 3) k σ ∘ (0 : Fin 1).succAbove = σ
    from fun _ => funext fun a => a.elim0,
    show ∀ k : Fin 3, Fin.cons (α := fun _ => Fin 3) k τ ∘ (0 : Fin 1).succAbove = τ
    from fun _ => funext fun b => b.elim0]
  simp; ring

private theorem symContract_symInsert_zero_left {q : ℕ} (S : SymTensor 0 q)
    (σ : Fin 0 → Fin 3) (τ : Fin q → Fin 3) :
    (symContract 0 q (symInsert 0 q S)).1.ofLp (σ, τ) = ((q + 3 : ℕ) : ℂ) * S.1.ofLp (σ, τ) := by
  cases q with
  | zero => exact symContract_symInsert_zero_zero S σ τ
  | succ q' =>
    rw [symContract_apply]; simp_rw [symInsert_apply]
    have hinner : ∀ k : Fin 3,
        (∑ i : Fin (0 + 1), ∑ j : Fin (q' + 1 + 1),
          (if Fin.cons (α := fun _ => Fin 3) k σ i = Fin.cons (α := fun _ => Fin 3) k τ j
            then (1 : ℂ) else 0) *
            S.1.ofLp (Fin.cons k σ ∘ i.succAbove, Fin.cons k τ ∘ j.succAbove)) =
        S.1.ofLp (σ, τ) + ∑ b : Fin (q' + 1), (if k = τ b then (1 : ℂ) else 0) *
          S.1.ofLp (σ, Fin.cons k (τ ∘ b.succAbove)) := fun k => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, ↓reduceIte, one_mul, Fin.cons_succ, fin_cons_zero_succAbove,
        fin_cons_succ_succAbove, show Fin.cons (α := fun _ => Fin 3) k σ ∘ (0 : Fin 1).succAbove = σ
          from funext fun a => a.elim0]
    simp_rw [hinner, Finset.sum_add_distrib]
    rw [show (∑ _k : Fin 3, S.1.ofLp (σ, τ)) = 3 * S.1.ofLp (σ, τ) by simp,
      symTensor_sum_right_eq]; push_cast; ring

private theorem symContract_symInsert_zero_right {p : ℕ} (S : SymTensor p 0)
    (σ : Fin p → Fin 3) (τ : Fin 0 → Fin 3) :
    (symContract p 0 (symInsert p 0 S)).1.ofLp (σ, τ) = ((p + 3 : ℕ) : ℂ) * S.1.ofLp (σ, τ) := by
  cases p with
  | zero => exact symContract_symInsert_zero_zero S σ τ
  | succ p' =>
    rw [symContract_apply]; simp_rw [symInsert_apply]
    have hinner : ∀ k : Fin 3,
        (∑ i : Fin (p' + 1 + 1), ∑ j : Fin (0 + 1),
          (if Fin.cons (α := fun _ => Fin 3) k σ i = Fin.cons (α := fun _ => Fin 3) k τ j
            then (1 : ℂ) else 0) *
            S.1.ofLp (Fin.cons k σ ∘ i.succAbove, Fin.cons k τ ∘ j.succAbove)) =
        S.1.ofLp (σ, τ) + ∑ a : Fin (p' + 1), (if σ a = k then (1 : ℂ) else 0) *
          S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), τ) := fun k => by
      have hj : ∀ i : Fin (p' + 2),
          (∑ j : Fin (0 + 1),
            (if Fin.cons (α := fun _ => Fin 3) k σ i = Fin.cons (α := fun _ => Fin 3) k τ j
              then (1 : ℂ) else 0) *
              S.1.ofLp (Fin.cons k σ ∘ i.succAbove, Fin.cons k τ ∘ j.succAbove)) =
          (if Fin.cons (α := fun _ => Fin 3) k σ i = k then (1 : ℂ) else 0) *
            S.1.ofLp (Fin.cons k σ ∘ i.succAbove, τ) := fun i => by
        rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.cons_zero,
          show Fin.cons (α := fun _ => Fin 3) k τ ∘ (0 : Fin 1).succAbove = τ
            from funext fun b => b.elim0]
      simp_rw [hj, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, ↓reduceIte, one_mul, Fin.cons_succ, fin_cons_zero_succAbove,
        fin_cons_succ_succAbove]
    simp_rw [hinner, Finset.sum_add_distrib]
    rw [show (∑ _k : Fin 3, S.1.ofLp (σ, τ)) = 3 * S.1.ofLp (σ, τ) by simp,
      symTensor_sum_left_eq]; push_cast; ring

private theorem symContract_symInsert_succ {p' q' : ℕ} (S : SymTensor (p' + 1) (q' + 1))
    (σ : Fin (p' + 1) → Fin 3) (τ : Fin (q' + 1) → Fin 3) :
    (symContract (p' + 1) (q' + 1) (symInsert (p' + 1) (q' + 1) S)).1.ofLp (σ, τ) =
      ((p' + 1 + (q' + 1) + 3 : ℕ) : ℂ) * S.1.ofLp (σ, τ) +
        ∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1),
          (if σ a = τ b then (1 : ℂ) else 0) *
            ∑ k : Fin 3, S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), Fin.cons k (τ ∘ b.succAbove)) := by
  rw [symContract_apply]; simp_rw [symInsert_apply]
  have hsplit : ∀ k : Fin 3,
      (∑ i : Fin (p' + 2), ∑ j : Fin (q' + 2),
        (if Fin.cons (α := fun _ => Fin 3) k σ i =
            Fin.cons (α := fun _ => Fin 3) k τ j then (1 : ℂ) else 0) *
          S.1.ofLp (Fin.cons k σ ∘ i.succAbove, Fin.cons k τ ∘ j.succAbove)) =
      S.1.ofLp (σ, τ) +
        (∑ b : Fin (q' + 1), (if k = τ b then (1 : ℂ) else 0) *
          S.1.ofLp (σ, Fin.cons k (τ ∘ b.succAbove))) +
        (∑ a : Fin (p' + 1), (if σ a = k then (1 : ℂ) else 0) *
          S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), τ)) +
        (∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1), (if σ a = τ b then (1 : ℂ) else 0) *
          S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), Fin.cons k (τ ∘ b.succAbove))) := fun k => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, fin_cons_zero_succAbove, fin_cons_succ_succAbove]
    have h0 : (∑ j : Fin (q' + 2),
        (if k = Fin.cons (α := fun _ => Fin 3) k τ j then (1 : ℂ) else 0) *
          S.1.ofLp (σ, Fin.cons k τ ∘ j.succAbove)) =
        S.1.ofLp (σ, τ) + ∑ b : Fin (q' + 1), (if k = τ b then (1 : ℂ) else 0) *
          S.1.ofLp (σ, Fin.cons k (τ ∘ b.succAbove)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, ↓reduceIte, one_mul, Fin.cons_succ, fin_cons_zero_succAbove,
        fin_cons_succ_succAbove]
    have hrest : (∑ a : Fin (p' + 1), ∑ j : Fin (q' + 2),
        (if σ a = Fin.cons (α := fun _ => Fin 3) k τ j then (1 : ℂ) else 0) *
          S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), Fin.cons k τ ∘ j.succAbove)) =
        (∑ a : Fin (p' + 1), (if σ a = k then (1 : ℂ) else 0) *
          S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), τ)) +
        ∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1), (if σ a = τ b then (1 : ℂ) else 0) *
          S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), Fin.cons k (τ ∘ b.succAbove)) := by
      have ha_eq : ∀ a : Fin (p' + 1),
          (∑ j : Fin (q' + 2),
            (if σ a = Fin.cons (α := fun _ => Fin 3) k τ j then (1 : ℂ) else 0) *
              S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), Fin.cons k τ ∘ j.succAbove)) =
          (if σ a = k then (1 : ℂ) else 0) * S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), τ) +
            ∑ b : Fin (q' + 1), (if σ a = τ b then (1 : ℂ) else 0) *
              S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), Fin.cons k (τ ∘ b.succAbove)) := fun a => by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, fin_cons_zero_succAbove, fin_cons_succ_succAbove]
      simp_rw [ha_eq, Finset.sum_add_distrib]
    rw [h0, hrest]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hterm3 : (∑ k : Fin 3, ∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1),
      (if σ a = τ b then (1 : ℂ) else 0) *
        S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), Fin.cons k (τ ∘ b.succAbove))) =
      ∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1), (if σ a = τ b then (1 : ℂ) else 0) *
        ∑ k : Fin 3, S.1.ofLp (Fin.cons k (σ ∘ a.succAbove), Fin.cons k (τ ∘ b.succAbove)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.mul_sum]
  rw [show (∑ _k : Fin 3, S.1.ofLp (σ, τ)) = 3 * S.1.ofLp (σ, τ) by simp,
    symTensor_sum_right_eq, symTensor_sum_left_eq, hterm3]; push_cast; ring

private theorem symContract_comp_symInsert_injective (p q : ℕ) :
    Function.Injective ((symContract p q).comp (symInsert p q)) := by
  rw [injective_iff_map_eq_zero]
  intro S hS
  have hinner : ⟪S.1, (symContract p q (symInsert p q S)).1⟫_ℂ = 0 := by
    have h0 : ((symContract p q).comp (symInsert p q)) S = 0 := hS
    change (symContract p q (symInsert p q S)) = 0 at h0
    rw [h0]; simp
  rw [PiLp.inner_apply] at hinner
  simp_rw [RCLike.inner_apply, starRingEnd_apply] at hinner
  have hnorm_sq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hge : ((p + q + 3 : ℕ) : ℝ) * ∑ x : TensorIdx p q, ‖S.1.ofLp x‖ ^ 2 ≤ 0 := by
    cases p with
    | zero =>
      have hre := congrArg Complex.re hinner
      have hlin : (∑ x : TensorIdx 0 q,
          (symContract 0 q (symInsert 0 q S)).1.ofLp x * star (S.1.ofLp x)) =
          ((0 + q + 3 : ℕ) : ℂ) * ∑ x : TensorIdx 0 q, ((‖S.1.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hzl := symContract_symInsert_zero_left S x.1 x.2
        change (symContract 0 q (symInsert 0 q S)).1.ofLp x = _ at hzl
        rw [hzl, zero_add, mul_assoc, mul_comm (S.1.ofLp x), hnorm_sq]
      rw [hlin, ← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.zero_re] at hre
      exact hre.le
    | succ p' =>
      cases q with
      | zero =>
        have hre := congrArg Complex.re hinner
        have hlin : (∑ x : TensorIdx (p' + 1) 0,
            (symContract (p' + 1) 0 (symInsert (p' + 1) 0 S)).1.ofLp x * star (S.1.ofLp x)) =
            ((p' + 1 + 0 + 3 : ℕ) : ℂ) *
              ∑ x : TensorIdx (p' + 1) 0, ((‖S.1.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hzr := symContract_symInsert_zero_right S x.1 x.2
          change (symContract (p' + 1) 0 (symInsert (p' + 1) 0 S)).1.ofLp x = _ at hzr
          rw [hzr, add_zero, mul_assoc, mul_comm (S.1.ofLp x), hnorm_sq]
        rw [hlin, ← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.zero_re] at hre
        exact hre.le
      | succ q' =>
        have hstep : ∀ x : TensorIdx (p' + 1) (q' + 1),
            (symContract (p' + 1) (q' + 1) (symInsert (p' + 1) (q' + 1) S)).1.ofLp x *
              star (S.1.ofLp x) =
            ((p' + 1 + (q' + 1) + 3 : ℕ) : ℂ) * S.1.ofLp x * star (S.1.ofLp x) +
              (∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1),
                (if x.1 a = x.2 b then (1 : ℂ) else 0) *
                  ∑ k : Fin 3, S.1.ofLp (Fin.cons k (x.1 ∘ a.succAbove),
                    Fin.cons k (x.2 ∘ b.succAbove))) * star (S.1.ofLp x) := fun x => by
          have hs := symContract_symInsert_succ S x.1 x.2
          change (symContract (p' + 1) (q' + 1) (symInsert (p' + 1) (q' + 1) S)).1.ofLp x = _ at hs
          rw [hs, add_mul]
        simp_rw [hstep, Finset.sum_add_distrib] at hinner
        have h1 : (∑ x : TensorIdx (p' + 1) (q' + 1),
            ((p' + 1 + (q' + 1) + 3 : ℕ) : ℂ) * S.1.ofLp x * star (S.1.ofLp x)) =
            ((p' + 1 + (q' + 1) + 3 : ℕ) : ℂ) *
              ∑ x : TensorIdx (p' + 1) (q' + 1), ((‖S.1.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [mul_assoc, mul_comm (S.1.ofLp x), hnorm_sq]
        have h2 : 0 ≤ (∑ x : TensorIdx (p' + 1) (q' + 1),
            (∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1),
              (if x.1 a = x.2 b then (1 : ℂ) else 0) *
                ∑ k : Fin 3, S.1.ofLp (Fin.cons k (x.1 ∘ a.succAbove),
                  Fin.cons k (x.2 ∘ b.succAbove))) * star (S.1.ofLp x)).re := by
          have hswap1 :
              (∑ x : TensorIdx (p' + 1) (q' + 1),
                (∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1),
                  (if x.1 a = x.2 b then (1 : ℂ) else 0) *
                    ∑ k : Fin 3, S.1.ofLp (Fin.cons k (x.1 ∘ a.succAbove),
                      Fin.cons k (x.2 ∘ b.succAbove))) * star (S.1.ofLp x)) =
              ∑ a : Fin (p' + 1), ∑ b : Fin (q' + 1),
                ∑ x : TensorIdx (p' + 1) (q' + 1),
                  star (S.1.ofLp x) * ((if x.1 a = x.2 b then (1 : ℂ) else 0) *
                    ∑ k : Fin 3, S.1.ofLp (Fin.cons k (x.1 ∘ a.succAbove),
                      Fin.cons k (x.2 ∘ b.succAbove))) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
          rw [hswap1, Complex.re_sum]
          refine Finset.sum_nonneg fun a _ => ?_
          rw [Complex.re_sum]
          refine Finset.sum_nonneg fun b _ => ?_
          let ea := insertNthEquiv p' a
          let eb := insertNthEquiv q' b
          let eSwap : (Fin 3 × (Fin p' → Fin 3)) × (Fin 3 × (Fin q' → Fin 3)) ≃
              (Fin 3 × Fin 3) × TensorIdx p' q' :=
            ⟨fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2)),
             fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2)), fun _ => rfl, fun _ => rfl⟩
          let e : TensorIdx (p' + 1) (q' + 1) ≃ (Fin 3 × Fin 3) × TensorIdx p' q' :=
            (ea.prodCongr eb).trans eSwap
          have hterm :
              (∑ x : TensorIdx (p' + 1) (q' + 1),
                star (S.1.ofLp x) * ((if x.1 a = x.2 b then (1 : ℂ) else 0) *
                  ∑ k : Fin 3, S.1.ofLp (Fin.cons k (x.1 ∘ a.succAbove),
                    Fin.cons k (x.2 ∘ b.succAbove)))) =
              ∑ y : TensorIdx p' q',
                ((‖∑ k : Fin 3, S.1.ofLp (Fin.cons k y.1, Fin.cons k y.2)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Fintype.sum_equiv e _
              (fun z => star (S.1.ofLp (Fin.insertNth (α := fun _ => Fin 3) a z.1.1 z.2.1,
                Fin.insertNth (α := fun _ => Fin 3) b z.1.2 z.2.2)) *
                ((if z.1.1 = z.1.2 then (1 : ℂ) else 0) *
                  ∑ k : Fin 3, S.1.ofLp (Fin.cons k z.2.1, Fin.cons k z.2.2)))
              (fun x => by
                have hx1 : Fin.insertNth (α := fun _ => Fin 3) a (x.1 a) (x.1 ∘ a.succAbove) =
                    x.1 := ea.left_inv x.1
                have hx2 : Fin.insertNth (α := fun _ => Fin 3) b (x.2 b) (x.2 ∘ b.succAbove) =
                    x.2 := eb.left_inv x.2
                change _ = star (S.1.ofLp (Fin.insertNth (α := fun _ => Fin 3) a (x.1 a)
                  (x.1 ∘ a.succAbove), Fin.insertNth (α := fun _ => Fin 3) b (x.2 b)
                  (x.2 ∘ b.succAbove))) * ((if x.1 a = x.2 b then (1 : ℂ) else 0) *
                    ∑ k : Fin 3, S.1.ofLp (Fin.cons k (x.1 ∘ a.succAbove),
                      Fin.cons k (x.2 ∘ b.succAbove)))
                rw [hx1, hx2]),
              Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Fintype.sum_prod_type]
            have hk_sum :
                (∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
                  star (S.1.ofLp (Fin.insertNth a k₁ y.1, Fin.insertNth b k₂ y.2)) *
                    ((if k₁ = k₂ then (1 : ℂ) else 0) *
                      ∑ k : Fin 3, S.1.ofLp (Fin.cons k y.1, Fin.cons k y.2))) =
                ∑ k₁ : Fin 3,
                  star (S.1.ofLp (Fin.cons k₁ y.1, Fin.cons k₁ y.2)) *
                    ∑ k : Fin 3, S.1.ofLp (Fin.cons k y.1, Fin.cons k y.2) := by
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.sum_eq_single k₁]
              · simp only [↓reduceIte, one_mul]
                rw [symTensor_cons_eq_insertNth S a k₁ y.1 (Fin.insertNth b k₁ y.2),
                  symTensor_cons_eq_insertNth_right S b k₁ (Fin.cons k₁ y.1) y.2]
              · intro k₂ _ hk; simp [hk.symm]
              · intro hk; exact absurd (Finset.mem_univ k₁) hk
            rw [hk_sum, ← Finset.sum_mul, ← star_sum, hnorm_sq]
          rw [hterm, Complex.re_sum]
          refine Finset.sum_nonneg fun y _ => by simp only [Complex.ofReal_re]; exact sq_nonneg _
        have hre := congrArg Complex.re hinner
        have hre1 : (∑ x : TensorIdx (p' + 1) (q' + 1),
            ((p' + 1 + (q' + 1) + 3 : ℕ) : ℂ) * S.1.ofLp x * star (S.1.ofLp x)).re =
            ((p' + 1 + (q' + 1) + 3 : ℕ) : ℝ) *
              ∑ x : TensorIdx (p' + 1) (q' + 1), ‖S.1.ofLp x‖ ^ 2 := by
          rw [h1, ← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        rw [Complex.add_re, hre1, Complex.zero_re] at hre
        linarith
  have hsum_zero : ∑ x : TensorIdx p q, ‖S.1.ofLp x‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ x : TensorIdx p q, ‖S.1.ofLp x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpos : (0 : ℝ) < ((p + q + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p + q + 3)
    nlinarith
  have hall : ∀ x : TensorIdx p q, S.1.ofLp x = 0 := fun x => by
    have hle : ‖S.1.ofLp x‖ ^ 2 ≤ ∑ y : TensorIdx p q, ‖S.1.ofLp y‖ ^ 2 :=
      Finset.single_le_sum (f := fun y : TensorIdx p q => ‖S.1.ofLp y‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    rw [hsum_zero] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  exact Subtype.ext (by ext x; exact hall x)

theorem symContract_surjective (p q : ℕ) : Function.Surjective (symContract p q) := by
  have hbij : Function.Bijective ((symContract p q).comp (symInsert p q)) :=
    ⟨symContract_comp_symInsert_injective p q,
      LinearMap.injective_iff_surjective.mp (symContract_comp_symInsert_injective p q)⟩
  intro y
  obtain ⟨x, hx⟩ := hbij.2 y
  exact ⟨symInsert p q x, hx⟩

/-- Concrete `(p, q)` unitary irrep space `V_{p,q}` realized as traceless symmetric tensors in
`TensorSpace p q`. -/
def irrepSpace : (p q : ℕ) → Submodule ℂ (TensorSpace p q)
  | 0, q => SymTensor 0 q
  | p + 1, 0 => SymTensor (p + 1) 0
  | p + 1, q + 1 => (LinearMap.ker (symContract p q)).map (SymTensor (p + 1) (q + 1)).subtype

theorem tensorAction_mem_irrepSpace {p q : ℕ} (U : SU3) {T : TensorSpace p q}
    (hT : T ∈ irrepSpace p q) : tensorAction p q U T ∈ irrepSpace p q := by
  cases p with
  | zero => exact tensorAction_mem_symTensor U hT
  | succ p' =>
    cases q with
    | zero => exact tensorAction_mem_symTensor U hT
    | succ q' =>
      rcases Submodule.mem_map.mp hT with ⟨S, hS_ker, rfl⟩
      refine Submodule.mem_map.mpr ⟨symAction (p' + 1) (q' + 1) U S, ?_, rfl⟩
      rw [LinearMap.mem_ker, symContract_comm, LinearMap.mem_ker.mp hS_ker, map_zero]

/-- Unitary representation `ρ_{p,q} : SU(3) → U(V_{p,q})`. -/
noncomputable def irrepAction (p q : ℕ) (U : SU3) : irrepSpace p q ≃ₗᵢ[ℂ] irrepSpace p q where
  toFun T := ⟨tensorAction p q U T.1, tensorAction_mem_irrepSpace U T.2⟩
  invFun T := ⟨tensorAction p q U⁻¹ T.1, tensorAction_mem_irrepSpace U⁻¹ T.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv T := Subtype.ext (tensorAction_inv_comp p q U T.1)
  right_inv T := Subtype.ext (tensorAction_comp_inv p q U T.1)
  norm_map' T := tensorAction_norm p q U T.1

@[simp] theorem irrepAction_coe (p q : ℕ) (U : SU3) (T : irrepSpace p q) :
    (irrepAction p q U T).1 = tensorAction p q U T.1 := rfl

theorem irrepAction_one (p q : ℕ) : irrepAction p q 1 = LinearIsometryEquiv.refl ℂ _ := by
  ext T x; simp [tensorAction_one]

theorem irrepAction_mul (p q : ℕ) (U V : SU3) :
    irrepAction p q (U * V) = (irrepAction p q V).trans (irrepAction p q U) := by
  ext T x; simp [tensorAction_mul]

theorem irrepSpace_finrank (p q : ℕ) : Module.finrank ℂ (irrepSpace p q) = irrepDim p q := by
  cases p with
  | zero =>
    rw [irrepSpace, symTensor_finrank]
    have h := two_mul_irrepDim 0 q
    have hd := two_mul_div_two_mul_div_two 2 ((q + 1) * (q + 2)) (by norm_num) (two_dvd_mul_succ q)
    have h1 : 1 = 2 / 2 := by norm_num
    have h4 : 4 * (1 * ((q + 1) * (q + 2) / 2)) = 4 * irrepDim 0 q := by
      calc 4 * (1 * ((q + 1) * (q + 2) / 2))
          = 4 * ((2 / 2) * ((q + 1) * (q + 2) / 2)) := by rw [← h1]
        _ = 2 * ((q + 1) * (q + 2)) := hd
        _ = 4 * irrepDim 0 q := by linarith
    omega
  | succ p' =>
    cases q with
    | zero =>
      rw [irrepSpace, symTensor_finrank]
      have h := two_mul_irrepDim (p' + 1) 0
      have hd := two_mul_div_two_mul_div_two ((p' + 2) * (p' + 3)) 2
        (two_dvd_mul_succ (p' + 1)) (by norm_num)
      have h1 : 1 = 2 / 2 := by norm_num
      have heq : (p' + 1 + 1) * (p' + 1 + 2) = (p' + 2) * (p' + 3) := by ring
      have h4 : 4 * (((p' + 2) * (p' + 3) / 2) * 1) = 4 * irrepDim (p' + 1) 0 := by
        calc 4 * (((p' + 2) * (p' + 3) / 2) * 1)
            = 4 * (((p' + 2) * (p' + 3) / 2) * (2 / 2)) := by rw [← h1]
          _ = (p' + 2) * (p' + 3) * 2 := hd
          _ = 4 * irrepDim (p' + 1) 0 := by linarith
      rw [heq]
      omega
    | succ q' =>
      have hinj : Function.Injective (SymTensor (p' + 1) (q' + 1)).subtype :=
        Submodule.subtype_injective _
      have hmap : Module.finrank ℂ (irrepSpace (p' + 1) (q' + 1)) =
          Module.finrank ℂ (LinearMap.ker (symContract p' q')) :=
        (Submodule.equivMapOfInjective _ hinj (LinearMap.ker (symContract p' q'))).symm.finrank_eq
      have hrn := LinearMap.finrank_range_add_finrank_ker (symContract p' q')
      have hrange : LinearMap.range (symContract p' q') = ⊤ :=
        LinearMap.range_eq_top.mpr (symContract_surjective p' q')
      rw [hrange, finrank_top] at hrn
      have h4 : 4 * (Module.finrank ℂ (SymTensor p' q') +
          Module.finrank ℂ (LinearMap.ker (symContract p' q'))) =
          4 * Module.finrank ℂ (SymTensor (p' + 1) (q' + 1)) := by rw [hrn]
      rw [symTensor_finrank, symTensor_finrank] at h4
      have hd1 := two_mul_div_two_mul_div_two ((p' + 2) * (p' + 3)) ((q' + 2) * (q' + 3))
        (two_dvd_mul_succ (p' + 1)) (two_dvd_mul_succ (q' + 1))
      have hd2 := two_mul_div_two_mul_div_two ((p' + 1) * (p' + 2)) ((q' + 1) * (q' + 2))
        (two_dvd_mul_succ p') (two_dvd_mul_succ q')
      have hdim := two_mul_irrepDim (p' + 1) (q' + 1)
      have heq1 : (p' + 1 + 1) * (p' + 1 + 2) = (p' + 2) * (p' + 3) := by ring
      have heq2 : (q' + 1 + 1) * (q' + 1 + 2) = (q' + 2) * (q' + 3) := by ring
      rw [heq1, heq2, mul_add, hd1, hd2] at h4
      have halg : 4 * Module.finrank ℂ (LinearMap.ker (symContract p' q')) =
          4 * irrepDim (p' + 1) (q' + 1) := by
        zify at h4 hdim ⊢
        linarith
      omega

private theorem trace_prodMap_eq {𝕜 V₁ V₂ : Type*} [Field 𝕜]
    [AddCommGroup V₁] [Module 𝕜 V₁] [Module.Finite 𝕜 V₁]
    [AddCommGroup V₂] [Module 𝕜 V₂] [Module.Finite 𝕜 V₂]
    (f₁ : V₁ →ₗ[𝕜] V₁) (f₂ : V₂ →ₗ[𝕜] V₂) :
    LinearMap.trace 𝕜 (V₁ × V₂) (LinearMap.prodMap f₁ f₂) =
      LinearMap.trace 𝕜 V₁ f₁ + LinearMap.trace 𝕜 V₂ f₂ := by
  let b₁ := Module.finBasis 𝕜 V₁
  let b₂ := Module.finBasis 𝕜 V₂
  let b := b₁.prod b₂
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b,
    LinearMap.trace_eq_matrix_trace 𝕜 b₁,
    LinearMap.trace_eq_matrix_trace 𝕜 b₂]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [b, Module.Basis.prod_apply]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [b, Module.Basis.prod_apply]

theorem irrepAction_trace (p q : ℕ) (U : SU3) :
    LinearMap.trace ℂ (irrepSpace p q) (irrepAction p q U).toLinearMap = su3MatChar p q U := by
  cases p with
  | zero =>
    change LinearMap.trace ℂ (SymTensor 0 q) (symAction 0 q U).toLinearMap = su3MatChar 0 q U
    have h0 : su3MatSym 0 U = 1 := rfl
    rw [symAction_trace, su3MatChar, h0, one_mul]
  | succ p' =>
    cases q with
    | zero =>
      change LinearMap.trace ℂ (SymTensor (p' + 1) 0) (symAction (p' + 1) 0 U).toLinearMap =
        su3MatChar (p' + 1) 0 U
      have h0 : su3MatSym 0 U⁻¹ = 1 := rfl
      rw [symAction_trace, su3MatChar, h0, mul_one]
    | succ q' =>
      let E := SymTensor (p' + 1) (q' + 1)
      let W : Submodule ℂ E := LinearMap.ker (symContract p' q')
      have hcomp : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
      have hW_inv : ∀ U' : SU3, ∀ x ∈ W, symAction (p' + 1) (q' + 1) U' x ∈ W := by
        intro U' x hx
        rw [LinearMap.mem_ker, symContract_comm, LinearMap.mem_ker.mp hx, map_zero]
      have hWo_inv : ∀ y ∈ Wᗮ, symAction (p' + 1) (q' + 1) U y ∈ Wᗮ := by
        intro y hy x hx
        have hx' : symAction (p' + 1) (q' + 1) U⁻¹ x ∈ W := hW_inv U⁻¹ x hx
        have hinner := hy (symAction (p' + 1) (q' + 1) U⁻¹ x) hx'
        have hunit : ⟪symAction (p' + 1) (q' + 1) U⁻¹ x, y⟫_ℂ =
            ⟪x, symAction (p' + 1) (q' + 1) U y⟫_ℂ := by
          have h := tensorAction_inner (p' + 1) (q' + 1) U
            (symAction (p' + 1) (q' + 1) U⁻¹ x).1 y.1
          simpa [tensorAction_comp_inv] using h.symm
        rw [← hunit, hinner]
      let f : E →ₗ[ℂ] E := (symAction (p' + 1) (q' + 1) U).toLinearMap
      let fW : W →ₗ[ℂ] W := f.restrict fun x hx => hW_inv U x hx
      let fWo : Wᗮ →ₗ[ℂ] Wᗮ := f.restrict hWo_inv
      let e := Submodule.prodEquivOfIsCompl W Wᗮ hcomp
      have hconj_eq : e.symm.conj f = LinearMap.prodMap fW fWo := by
        apply LinearMap.ext; rintro ⟨x, y⟩
        apply e.injective
        dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.prodMap_apply]
        rw [e.apply_symm_apply]
        exact map_add f x.1 y.1
      have htr_split : LinearMap.trace ℂ E f =
          LinearMap.trace ℂ W fW + LinearMap.trace ℂ Wᗮ fWo := by
        rw [← LinearMap.trace_conj' f e.symm, hconj_eq, trace_prodMap_eq]
      let eW : W ≃ₗ[ℂ] irrepSpace (p' + 1) (q' + 1) :=
        Submodule.equivMapOfInjective (SymTensor (p' + 1) (q' + 1)).subtype
          (Submodule.subtype_injective _) W
      have htr_W : LinearMap.trace ℂ W fW =
          LinearMap.trace ℂ (irrepSpace (p' + 1) (q' + 1))
            (irrepAction (p' + 1) (q' + 1) U).toLinearMap := by
        rw [← LinearMap.trace_conj' fW eW]
        congr 1
        apply LinearMap.ext; intro T
        obtain ⟨x, rfl⟩ := eW.surjective T
        apply Subtype.ext
        dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [eW.symm_apply_apply]
        rfl
      let g : Wᗮ →ₗ[ℂ] SymTensor p' q' := (symContract p' q').comp Wᗮ.subtype
      have hg_inj : Function.Injective g := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        exact Subtype.ext (Submodule.disjoint_def.mp hcomp.disjoint y.1 hy y.2)
      have hg_surj : Function.Surjective g := by
        intro z
        obtain ⟨x, hx⟩ := symContract_surjective p' q' z
        have hx_split : W.starProjection x ∈ W := by
          rw [Submodule.starProjection_apply]; exact (W.orthogonalProjectionOnto x).2
        have hx_orth : x - W.starProjection x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
        refine ⟨⟨x - W.starProjection x, hx_orth⟩, ?_⟩
        change symContract p' q' (x - W.starProjection x) = z
        rw [map_sub, LinearMap.mem_ker.mp hx_split, sub_zero, hx]
      let eWo : Wᗮ ≃ₗ[ℂ] SymTensor p' q' := LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
      have htr_Wo : LinearMap.trace ℂ Wᗮ fWo =
          LinearMap.trace ℂ (SymTensor p' q') (symAction p' q' U).toLinearMap := by
        rw [← LinearMap.trace_conj' fWo eWo]
        congr 1
        apply LinearMap.ext; intro z
        obtain ⟨y, rfl⟩ := eWo.surjective z
        dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [eWo.symm_apply_apply]
        change symContract p' q' (symAction (p' + 1) (q' + 1) U y.1) =
          symAction p' q' U (symContract p' q' y.1)
        exact symContract_comm p' q' U y.1
      have hsym_p1 := symAction_trace (p' + 1) (q' + 1) U
      have hsym_p := symAction_trace p' q' U
      change LinearMap.trace ℂ E f = su3MatSym (p' + 1) U * su3MatSym (q' + 1) U⁻¹ at hsym_p1
      rw [htr_split, htr_W, htr_Wo, hsym_p] at hsym_p1
      change LinearMap.trace ℂ (irrepSpace (p' + 1) (q' + 1))
          (irrepAction (p' + 1) (q' + 1) U).toLinearMap =
        su3MatSym (p' + 1) U * su3MatSym (q' + 1) U⁻¹ - su3MatSym p' U * su3MatSym q' U⁻¹
      exact eq_sub_of_add_eq hsym_p1

end

end BotgeAnalysisLean

