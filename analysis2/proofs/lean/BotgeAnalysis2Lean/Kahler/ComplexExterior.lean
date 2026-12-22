/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.Complexification
public import BotgeAnalysis2Lean.Flat.WedgeProduct

/-!
# Complex exterior algebra, `(p, q)`-decomposition, and pointwise Kähler identities on `ℂᵐ`

Builds the pointwise complex and Kähler linear algebra on `ℂᵐ ≅ ℝ^{2m}` with interleaved real
coordinates `x_a = 2a`, `y_a = 2a + 1` (`a : Fin m`), standard complex structure `J0 m`
(`J0 (dx_a) = dy_a`, `J0 (dy_a) = -dx_a`, `J0² = -1`), and complexified exterior powers
`CExtForm m k := Complexify (ExtForm (2 * m) k)`:

* `xIdx`, `yIdx`, `J0`, `J0_mul_J0`, `J0_transpose`, `J0_transpose_mul_J0`.
* `cExtFormCast`, `cWedge`, `cWedgeUnit`, `cInteriorUnit`, `cHodgeStar`, `barHodgeStar`.
* Holomorphic/antiholomorphic creation & annihilation operators `dzOp`, `dzbarOp`, `dzAdjoint`,
  `dzbarAdjoint` with all 7 CAR anticommutation identities.
* Orthonormal pair-factorized basis `holoBasisVec m p q P Q` of `FormPQ m p q`, proving
  `finrank ℂ (FormPQ m p q) = m.choose p * m.choose q`, pairwise orthogonality, completeness
  (`∑_{p+q=k} Λ^{p,q} = Λ^k`), conjugation `cconj : Λ^{p,q} → Λ^{q,p}`, and Hodge star
  `cHodgeStar : Λ^{p,q} → Λ^{m-q, m-p}`, `barHodgeStar : Λ^{p,q} → Λ^{m-p, m-q}`.
* Standard Kähler form `kahlerForm0 m`, Lefschetz operators `lefschetzOp` and `dualLefschetzOp`,
  pointwise `𝔰𝔩₂(ℂ)` relations `[Λ, L] = (m - k) id`, and all pointwise Kähler symbol identities
  (`kahler_symbol_Lambda_delBar`, `kahler_symbol_Lambda_del`, `kahler_symbol_L_delBarStar`,
  `kahler_symbol_L_delStar`, `kahler_symbol_laplacian_eq`, `kahler_symbol_del_delBarStar_anti`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part A: Interleaved coordinates and standard complex structure `J0` -/

/-- Real coordinate index `2a` corresponding to `x_a` on `ℝ^{2m}`. -/
def xIdx {m : ℕ} (a : Fin m) : Fin (2 * m) :=
  ⟨2 * a.1, by omega⟩

/-- Real coordinate index `2a + 1` corresponding to `y_a` on `ℝ^{2m}`. -/
def yIdx {m : ℕ} (a : Fin m) : Fin (2 * m) :=
  ⟨2 * a.1 + 1, by omega⟩

@[simp] theorem xIdx_val {m : ℕ} (a : Fin m) : (xIdx a).1 = 2 * a.1 := rfl
@[simp] theorem yIdx_val {m : ℕ} (a : Fin m) : (yIdx a).1 = 2 * a.1 + 1 := rfl

theorem xIdx_ne_yIdx {m : ℕ} (a b : Fin m) : xIdx a ≠ yIdx b := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem xIdx_lt_yIdx {m : ℕ} (a : Fin m) : xIdx a < yIdx a := by
  change (xIdx a).1 < (yIdx a).1; simp

theorem xIdx_injective {m : ℕ} : Function.Injective (xIdx (m := m)) := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega

theorem yIdx_injective {m : ℕ} : Function.Injective (yIdx (m := m)) := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega

/-- Pair index `a = j / 2` of a coordinate `j : Fin (2 * m)`. -/
def pairIdx {m : ℕ} (j : Fin (2 * m)) : Fin m :=
  ⟨j.1 / 2, by omega⟩

@[simp] theorem pairIdx_xIdx {m : ℕ} (a : Fin m) : pairIdx (xIdx a) = a := by
  apply Fin.ext; simp [pairIdx]

@[simp] theorem pairIdx_yIdx {m : ℕ} (a : Fin m) : pairIdx (yIdx a) = a := by
  apply Fin.ext; simp [pairIdx]; omega

theorem fin2m_eq_xIdx_or_yIdx {m : ℕ} (j : Fin (2 * m)) :
    j = xIdx (pairIdx j) ∨ j = yIdx (pairIdx j) := by
  by_cases h : j.1 % 2 = 0
  · left; apply Fin.ext; simp [pairIdx]; omega
  · right; apply Fin.ext; simp [pairIdx]; omega

/-- Standard complex structure `J0` on `ℝ^{2m}`: `J0 e_{x_a} = e_{y_a}`, `J0 e_{y_a} = -e_{x_a}`. -/
def J0 (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun i j =>
    if i.1 % 2 = 1 ∧ i.1 = j.1 + 1 then 1
    else if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then -1
    else 0

theorem J0_yIdx_xIdx {m : ℕ} (a : Fin m) : J0 m (yIdx a) (xIdx a) = 1 := by
  simp [J0]

theorem J0_xIdx_yIdx {m : ℕ} (a : Fin m) : J0 m (xIdx a) (yIdx a) = -1 := by
  simp [J0]

theorem J0_apply_eq_zero {m : ℕ} (i j : Fin (2 * m))
    (h1 : ¬(i.1 % 2 = 1 ∧ i.1 = j.1 + 1)) (h2 : ¬(i.1 % 2 = 0 ∧ j.1 = i.1 + 1)) :
    J0 m i j = 0 := by
  simp [J0, h1, h2]

theorem J0_transpose (m : ℕ) : (J0 m).transpose = -J0 m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, J0]
  by_cases h1 : i.1 % 2 = 1 ∧ i.1 = j.1 + 1
  · have h2 : ¬(j.1 % 2 = 1 ∧ j.1 = i.1 + 1) := by omega
    have h3 : j.1 % 2 = 0 ∧ i.1 = j.1 + 1 := by omega
    rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left h1]
  · by_cases h2 : i.1 % 2 = 0 ∧ j.1 = i.1 + 1
    · have h3 : j.1 % 2 = 1 ∧ j.1 = i.1 + 1 := by omega
      rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, neg_neg]
    · have h3 : ¬(j.1 % 2 = 1 ∧ j.1 = i.1 + 1) := by omega
      have h4 : ¬(j.1 % 2 = 0 ∧ i.1 = j.1 + 1) := by omega
      rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h1, ite_eq_right h2, neg_zero]

theorem J0_mul_J0 (m : ℕ) : J0 m * J0 m = -1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  rcases fin2m_eq_xIdx_or_yIdx i with hi | hi
  · rw [hi, Finset.sum_eq_single (yIdx (pairIdx i))]
    · rw [J0_xIdx_yIdx]
      rcases fin2m_eq_xIdx_or_yIdx j with hj | hj
      · rw [hj]
        by_cases hp : pairIdx i = pairIdx j
        · rw [hp, J0_yIdx_xIdx, ite_eq_left rfl]; norm_num
        · have hne_v : (pairIdx i).1 ≠ (pairIdx j).1 := fun h => hp (Fin.ext h)
          have h0 : J0 m (yIdx (pairIdx i)) (xIdx (pairIdx j)) = 0 :=
            J0_apply_eq_zero _ _ (by simp only [yIdx_val, xIdx_val]; omega)
              (by simp only [yIdx_val, xIdx_val]; omega)
          have hne_ij : xIdx (pairIdx i) ≠ xIdx (pairIdx j) := fun h => hp (xIdx_injective h)
          rw [h0, ite_eq_right hne_ij, mul_zero, neg_zero]
      · rw [hj]
        have h0 : J0 m (yIdx (pairIdx i)) (yIdx (pairIdx j)) = 0 :=
          J0_apply_eq_zero _ _ (by simp only [yIdx_val]; omega) (by simp only [yIdx_val]; omega)
        rw [h0, ite_eq_right (xIdx_ne_yIdx _ _), mul_zero, neg_zero]
    · intro k _ hk
      have hne_k : k.1 ≠ 2 * (pairIdx i).1 + 1 := fun h => hk (Fin.ext h)
      have h0 : J0 m (xIdx (pairIdx i)) k = 0 :=
        J0_apply_eq_zero _ _ (by simp only [xIdx_val]; omega) (by simp only [xIdx_val]; omega)
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hi, Finset.sum_eq_single (xIdx (pairIdx i))]
    · rw [J0_yIdx_xIdx]
      rcases fin2m_eq_xIdx_or_yIdx j with hj | hj
      · rw [hj]
        have h0 : J0 m (xIdx (pairIdx i)) (xIdx (pairIdx j)) = 0 :=
          J0_apply_eq_zero _ _ (by simp only [xIdx_val]; omega) (by simp only [xIdx_val]; omega)
        rw [h0, ite_eq_right (xIdx_ne_yIdx _ _).symm, mul_zero, neg_zero]
      · rw [hj]
        by_cases hp : pairIdx i = pairIdx j
        · rw [hp, J0_xIdx_yIdx, ite_eq_left rfl]; norm_num
        · have hne_v : (pairIdx i).1 ≠ (pairIdx j).1 := fun h => hp (Fin.ext h)
          have h0 : J0 m (xIdx (pairIdx i)) (yIdx (pairIdx j)) = 0 :=
            J0_apply_eq_zero _ _ (by simp only [xIdx_val, yIdx_val]; omega)
              (by simp only [xIdx_val, yIdx_val]; omega)
          have hne_ij : yIdx (pairIdx i) ≠ yIdx (pairIdx j) := fun h => hp (yIdx_injective h)
          rw [h0, ite_eq_right hne_ij, mul_zero, neg_zero]
    · intro k _ hk
      have hne_k : k.1 ≠ 2 * (pairIdx i).1 := fun h => hk (Fin.ext h)
      have h0 : J0 m (yIdx (pairIdx i)) k = 0 :=
        J0_apply_eq_zero _ _ (by simp only [yIdx_val]; omega) (by simp only [yIdx_val]; omega)
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem J0_transpose_mul_J0 (m : ℕ) : (J0 m).transpose * J0 m = 1 := by
  rw [J0_transpose, Matrix.neg_mul, J0_mul_J0, neg_neg]

/-! ### Part B: Complexified exterior algebra, wedge product, and Hodge star -/

/-- Real part distributes over finite sums in `Complexify V`. -/
theorem complexify_re_sum {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (f : ι → Complexify V) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (Complexify.reLM (V := V)) f s

/-- Imaginary part distributes over finite sums in `Complexify V`. -/
theorem complexify_im_sum {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (f : ι → Complexify V) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum (Complexify.imLM (V := V)) f s

/-- Real part of `Complexify.mapLinearIsometryEquiv e x`. -/
@[simp] theorem mapLinearIsometryEquiv_re {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (x : Complexify V) :
    (Complexify.mapLinearIsometryEquiv e x).re = e x.re := rfl

/-- Imaginary part of `Complexify.mapLinearIsometryEquiv e x`. -/
@[simp] theorem mapLinearIsometryEquiv_im {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (x : Complexify V) :
    (Complexify.mapLinearIsometryEquiv e x).im = e x.im := rfl

/-- Complexified `k`-form space `Λ^k(ℝ^{2m}) ⊗_ℝ ℂ`. -/
abbrev CExtForm (m k : ℕ) : Type :=
  Complexify (ExtForm (2 * m) k)

/-- Complex orthonormal basis of `CExtForm m k` indexed by `FormIdx (2 * m) k`. -/
def cExtBasis (m k : ℕ) : OrthonormalBasis (FormIdx (2 * m) k) ℂ (CExtForm m k) :=
  OrthonormalBasis.mk
    (v := fun I => Complexify.ofReal (extBasis (2 * m) k I))
    (by
      rw [orthonormal_iff_ite]
      intro I J
      apply Complex.ext
      · change ⟪extBasis (2 * m) k I, extBasis (2 * m) k J⟫_ℝ + ⟪(0 : ExtForm _ _), 0⟫_ℝ = _
        have h := orthonormal_iff_ite.mp (extBasis (2 * m) k).orthonormal I J
        by_cases hIJ : I = J <;> simp [hIJ] at h ⊢
      · change ⟪extBasis (2 * m) k I, (0 : ExtForm _ _)⟫_ℝ -
          ⟪(0 : ExtForm _ _), extBasis (2 * m) k J⟫_ℝ = _
        by_cases hIJ : I = J <;> simp [hIJ])
    (by
      intro α _
      have hre : α.re = ∑ I, (extBasis (2 * m) k).repr α.re I • extBasis (2 * m) k I :=
        ((extBasis (2 * m) k).sum_repr α.re).symm
      have him : α.im = ∑ I, (extBasis (2 * m) k).repr α.im I • extBasis (2 * m) k I :=
        ((extBasis (2 * m) k).sum_repr α.im).symm
      have hsum : α = ∑ I : FormIdx (2 * m) k,
          (⟨(extBasis (2 * m) k).repr α.re I, (extBasis (2 * m) k).repr α.im I⟩ : ℂ) •
            Complexify.ofReal (extBasis (2 * m) k I) := by
        apply Complexify.ext
        · rw [complexify_re_sum]
          conv_lhs => rw [hre]
          refine Finset.sum_congr rfl fun I _ => ?_
          change ((extBasis (2 * m) k).repr α.re).ofLp I • extBasis (2 * m) k I =
            ((extBasis (2 * m) k).repr α.re).ofLp I • extBasis (2 * m) k I -
              ((extBasis (2 * m) k).repr α.im).ofLp I • (0 : ExtForm (2 * m) k)
          rw [smul_zero, sub_zero]
        · rw [complexify_im_sum]
          conv_lhs => rw [him]
          refine Finset.sum_congr rfl fun I _ => ?_
          change ((extBasis (2 * m) k).repr α.im).ofLp I • extBasis (2 * m) k I =
            ((extBasis (2 * m) k).repr α.im).ofLp I • extBasis (2 * m) k I +
              ((extBasis (2 * m) k).repr α.re).ofLp I • (0 : ExtForm (2 * m) k)
          rw [smul_zero, add_zero]
      rw [hsum]
      exact Submodule.sum_mem _ fun I _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩))

@[simp] theorem cExtBasis_apply (m k : ℕ) (I : FormIdx (2 * m) k) :
    cExtBasis m k I = Complexify.ofReal (extBasis (2 * m) k I) := by
  simp [cExtBasis]

theorem cExtBasis_repr_eq {m k : ℕ} (α : CExtForm m k) (I : FormIdx (2 * m) k) :
    (cExtBasis m k).repr α I =
      ⟨(extBasis (2 * m) k).repr α.re I, (extBasis (2 * m) k).repr α.im I⟩ := by
  rw [OrthonormalBasis.repr_apply_apply, cExtBasis_apply]
  apply Complex.ext
  · change ⟪extBasis (2 * m) k I, α.re⟫_ℝ + ⟪(0 : ExtForm _ _), α.im⟫_ℝ =
      (extBasis (2 * m) k).repr α.re I
    simp [OrthonormalBasis.repr_apply_apply]
  · change ⟪extBasis (2 * m) k I, α.im⟫_ℝ - ⟪(0 : ExtForm _ _), α.re⟫_ℝ =
      (extBasis (2 * m) k).repr α.im I
    simp [OrthonormalBasis.repr_apply_apply]

theorem finrank_cExtForm (m k : ℕ) : Module.finrank ℂ (CExtForm m k) = (2 * m).choose k := by
  rw [Complexify.finrank_complexify, finrank_extForm]

/-- Isometric `ℂ`-linear degree cast `CExtForm m k₁ ≃ₗᵢ[ℂ] CExtForm m k₂`. -/
def cExtFormCast {m k₁ k₂ : ℕ} (h : k₁ = k₂) : CExtForm m k₁ ≃ₗᵢ[ℂ] CExtForm m k₂ :=
  Complexify.mapLinearIsometryEquiv (extFormCast h)

@[simp] theorem cExtFormCast_refl {m k : ℕ} (x : CExtForm m k) :
    cExtFormCast (rfl : k = k) x = x := by
  apply Complexify.ext <;> rfl

theorem cExtFormCast_cExtFormCast {m a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : CExtForm m a) :
    cExtFormCast h2 (cExtFormCast h1 x) = cExtFormCast (h1.trans h2) x := by
  subst h1; subst h2; simp

theorem cExtFormCast_basis {m k₁ k₂ : ℕ} (h : k₁ = k₂) (I : FormIdx (2 * m) k₁) :
    cExtFormCast h (cExtBasis m k₁ I) = cExtBasis m k₂ ⟨I.val, h ▸ I.prop⟩ := by
  subst h; rfl

theorem cExtFormCast_repr {m k₁ k₂ : ℕ} (h : k₁ = k₂) (α : CExtForm m k₁)
    (K : FormIdx (2 * m) k₂) :
    (cExtBasis m k₂).repr (cExtFormCast h α) K =
      (cExtBasis m k₁).repr α ⟨K.val, h.symm ▸ K.prop⟩ := by
  subst h; rfl

/-- Complexified bilinear exterior product
`CExtForm m p →ₗ[ℂ] CExtForm m q →ₗ[ℂ] CExtForm m (p + q)`. -/
def cWedge (m p q : ℕ) : CExtForm m p →ₗ[ℂ] CExtForm m q →ₗ[ℂ] CExtForm m (p + q) where
  toFun α :=
    { toFun := fun β =>
        ⟨wedgeForm (2 * m) p q α.re β.re - wedgeForm (2 * m) p q α.im β.im,
         wedgeForm (2 * m) p q α.re β.im + wedgeForm (2 * m) p q α.im β.re⟩
      map_add' := fun β γ => by apply Complexify.ext <;> simp [map_add] <;> abel
      map_smul' := fun z β => by
        apply Complexify.ext <;> simp [map_add, map_sub, map_smul, smul_sub, smul_add] <;> abel }
  map_add' α γ := by
    apply LinearMap.ext; intro β; apply Complexify.ext <;> simp [map_add] <;> abel
  map_smul' z α := by
    apply LinearMap.ext; intro β
    apply Complexify.ext <;> simp [map_add, map_sub, map_smul, smul_sub, smul_add] <;> abel

theorem cWedge_graded_comm {m p q : ℕ} (α : CExtForm m p) (β : CExtForm m q) :
    cWedge m q p β α =
      ((-1 : ℂ) ^ (p * q)) • cExtFormCast (Nat.add_comm p q) (cWedge m p q α β) := by
  have hsign : ((-1 : ℂ) ^ (p * q)) = (((-1 : ℝ) ^ (p * q) : ℝ) : ℂ) := by push_cast; rfl
  rw [hsign]
  apply Complexify.ext
  · simp only [cWedge, LinearMap.coe_mk, AddHom.coe_mk, Complexify.complex_smul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, cExtFormCast,
      mapLinearIsometryEquiv_re]
    rw [wedgeForm_graded_comm α.re β.re, wedgeForm_graded_comm α.im β.im, map_sub, smul_sub]
  · simp only [cWedge, LinearMap.coe_mk, AddHom.coe_mk, Complexify.complex_smul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add, cExtFormCast,
      mapLinearIsometryEquiv_im]
    rw [wedgeForm_graded_comm α.im β.re, wedgeForm_graded_comm α.re β.im, map_add, smul_add]
    exact add_comm _ _

theorem cWedge_assoc {m p q r : ℕ} (α : CExtForm m p) (β : CExtForm m q) (γ : CExtForm m r) :
    cWedge m (p + q) r (cWedge m p q α β) γ =
      cExtFormCast (Nat.add_assoc p q r).symm (cWedge m p (q + r) α (cWedge m q r β γ)) := by
  apply Complexify.ext
  · simp only [cWedge, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, cExtFormCast, mapLinearIsometryEquiv_re, wedgeForm_assoc]
    abel
  · simp only [cWedge, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, cExtFormCast, mapLinearIsometryEquiv_im, wedgeForm_assoc]
    abel

theorem cWedge_cconj {m p q : ℕ} (α : CExtForm m p) (β : CExtForm m q) :
    cWedge m p q (Complexify.cconj α) (Complexify.cconj β) =
      Complexify.cconj (cWedge m p q α β) := by
  apply Complexify.ext
  · change wedgeForm _ p q α.re β.re - wedgeForm _ p q (-α.im) (-β.im) =
      wedgeForm _ p q α.re β.re - wedgeForm _ p q α.im β.im
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  · change wedgeForm _ p q α.re (-β.im) + wedgeForm _ p q (-α.im) β.re =
      -(wedgeForm _ p q α.re β.im + wedgeForm _ p q α.im β.re)
    rw [map_neg, map_neg, LinearMap.neg_apply]; abel

/-- Complexified exterior multiplication `e_j ∧ ·`. -/
def cWedgeUnit (m k : ℕ) (j : Fin (2 * m)) : CExtForm m k →L[ℂ] CExtForm m (k + 1) :=
  Complexify.mapCLM (wedgeUnit (2 * m) k j)

/-- Complexified interior multiplication `ι_j`. -/
def cInteriorUnit (m k : ℕ) (j : Fin (2 * m)) : CExtForm m (k + 1) →L[ℂ] CExtForm m k :=
  Complexify.mapCLM (interiorUnit (2 * m) k j)

theorem cWedgeUnit_adjoint (m k : ℕ) (j : Fin (2 * m)) :
    (cWedgeUnit m k j).adjoint = cInteriorUnit m k j := by
  rw [cWedgeUnit, cInteriorUnit, Complexify.mapCLM_adjoint, wedgeUnit_adjoint_eq_interiorUnit]

theorem cWedgeUnit_repr {m k : ℕ} (j : Fin (2 * m)) (α : CExtForm m k)
    (J : FormIdx (2 * m) (k + 1)) :
    (cExtBasis m (k + 1)).repr (cWedgeUnit m k j α) J =
      if hj : j ∈ J.val then
        ((wedgeSign j (J.val.erase j) : ℝ) : ℂ) * (cExtBasis m k).repr α (eraseIdx J j hj)
      else 0 := by
  rw [cExtBasis_repr_eq]
  change (⟨(extBasis _ _).repr (wedgeUnit _ k j α.re) J,
    (extBasis _ _).repr (wedgeUnit _ k j α.im) J⟩ : ℂ) = _
  rw [wedgeUnit_repr, wedgeUnit_repr]
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, cExtBasis_repr_eq]
    apply Complex.ext <;> simp
  · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj]; rfl

theorem cInteriorUnit_repr {m k : ℕ} (j : Fin (2 * m)) (β : CExtForm m (k + 1))
    (I : FormIdx (2 * m) k) :
    (cExtBasis m k).repr (cInteriorUnit m k j β) I =
      if hj : j ∉ I.val then
        ((wedgeSign j I.val : ℝ) : ℂ) * (cExtBasis m (k + 1)).repr β (insertIdx I j hj)
      else 0 := by
  rw [cExtBasis_repr_eq]
  change (⟨(extBasis _ _).repr (interiorUnit _ k j β.re) I,
    (extBasis _ _).repr (interiorUnit _ k j β.im) I⟩ : ℂ) = _
  rw [interiorUnit_repr, interiorUnit_repr]
  by_cases hj : j ∉ I.val
  · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, cExtBasis_repr_eq]
    apply Complex.ext <;> simp
  · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj]; rfl

theorem cWedgeUnit_anticomm (m k : ℕ) (i j : Fin (2 * m)) (α : CExtForm m k) :
    cWedgeUnit m (k + 1) i (cWedgeUnit m k j α) +
    cWedgeUnit m (k + 1) j (cWedgeUnit m k i α) = 0 := by
  apply Complexify.ext
  · exact wedgeUnit_anticomm (2 * m) k i j α.re
  · exact wedgeUnit_anticomm (2 * m) k i j α.im

theorem cClifford_zero (m : ℕ) (i j : Fin (2 * m)) (α : CExtForm m 0) :
    cInteriorUnit m 0 j (cWedgeUnit m 0 i α) = if i = j then α else 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]; apply Complexify.ext
    · simpa [cInteriorUnit, cWedgeUnit] using clifford_anticomm_zero (2 * m) i i α.re
    · simpa [cInteriorUnit, cWedgeUnit] using clifford_anticomm_zero (2 * m) i i α.im
  · rw [ite_eq_right hij]; apply Complexify.ext
    · simpa [cInteriorUnit, cWedgeUnit, hij] using clifford_anticomm_zero (2 * m) i j α.re
    · simpa [cInteriorUnit, cWedgeUnit, hij] using clifford_anticomm_zero (2 * m) i j α.im

theorem cClifford_succ (m k : ℕ) (i j : Fin (2 * m)) (α : CExtForm m (k + 1)) :
    cWedgeUnit m k i (cInteriorUnit m k j α) +
    cInteriorUnit m (k + 1) j (cWedgeUnit m (k + 1) i α) =
      if i = j then α else 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]; apply Complexify.ext
    · simpa [cInteriorUnit, cWedgeUnit] using clifford_anticomm_succ (2 * m) k i i α.re
    · simpa [cInteriorUnit, cWedgeUnit] using clifford_anticomm_succ (2 * m) k i i α.im
  · rw [ite_eq_right hij]; apply Complexify.ext
    · simpa [cInteriorUnit, cWedgeUnit, hij] using clifford_anticomm_succ (2 * m) k i j α.re
    · simpa [cInteriorUnit, cWedgeUnit, hij] using clifford_anticomm_succ (2 * m) k i j α.im

theorem cInteriorUnit_anticomm (m k : ℕ) (i j : Fin (2 * m)) (α : CExtForm m (k + 2)) :
    cInteriorUnit m k i (cInteriorUnit m (k + 1) j α) +
    cInteriorUnit m k j (cInteriorUnit m (k + 1) i α) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint
    (show (cWedgeUnit m (k + 1) j).comp (cWedgeUnit m k i) +
        (cWedgeUnit m (k + 1) i).comp (cWedgeUnit m k j) = 0 from
      ContinuousLinearMap.ext fun x => cWedgeUnit_anticomm m k j i x)
  rw [map_add, map_zero, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    cWedgeUnit_adjoint, cWedgeUnit_adjoint] at h
  have ha := congrArg (fun T => T α) h
  rw [add_apply, comp_apply, comp_apply, zero_apply] at ha
  have hadj1 : (cWedgeUnit m k j).adjoint = cInteriorUnit m k j := cWedgeUnit_adjoint m k j
  have hadj2 : (cWedgeUnit m (k + 1) i).adjoint = cInteriorUnit m (k + 1) i :=
    cWedgeUnit_adjoint m (k + 1) i
  rw [hadj1, hadj2] at ha
  exact ha

/-- Complex-linear Hodge star `⋆ : CExtForm m k ≃ₗᵢ[ℂ] CExtForm m (2m - k)`. -/
def cHodgeStar {m k : ℕ} (hk : k ≤ 2 * m) : CExtForm m k ≃ₗᵢ[ℂ] CExtForm m (2 * m - k) :=
  Complexify.mapLinearIsometryEquiv (hodgeStar hk)

theorem cHodgeStar_cconj {m k : ℕ} (hk : k ≤ 2 * m) (α : CExtForm m k) :
    cHodgeStar hk (Complexify.cconj α) = Complexify.cconj (cHodgeStar hk α) := by
  apply Complexify.ext <;> simp [cHodgeStar]

/-- Conjugate-linear Hodge star `⋆̄ α := conj(⋆ α) : CExtForm m k → CExtForm m (2m - k)`. -/
def barHodgeStar {m k : ℕ} (hk : k ≤ 2 * m) (α : CExtForm m k) : CExtForm m (2 * m - k) :=
  Complexify.cconj (cHodgeStar hk α)

theorem barHodgeStar_apply {m k : ℕ} (hk : k ≤ 2 * m) (α : CExtForm m k) :
    barHodgeStar hk α = Complexify.cconj (cHodgeStar hk α) := rfl

theorem norm_barHodgeStar {m k : ℕ} (hk : k ≤ 2 * m) (α : CExtForm m k) :
    ‖barHodgeStar hk α‖ = ‖α‖ := by
  rw [barHodgeStar, Complexify.norm_cconj, (cHodgeStar hk).norm_map]

theorem barHodgeStar_barHodgeStar {m k : ℕ} (hk : k ≤ 2 * m) (α : CExtForm m k) :
    cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
      (barHodgeStar (show 2 * m - k ≤ 2 * m by omega) (barHodgeStar hk α)) =
    ((-1 : ℂ) ^ (k * (2 * m - k))) • α := by
  rw [barHodgeStar, barHodgeStar, cHodgeStar_cconj, Complexify.cconj_cconj]
  have hsign : ((-1 : ℂ) ^ (k * (2 * m - k))) = (((-1 : ℝ) ^ (k * (2 * m - k)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsign]
  have hr : ∀ u : ExtForm (2 * m) k,
      extFormCast (show 2 * m - (2 * m - k) = k by omega)
        (hodgeStar (show 2 * m - k ≤ 2 * m by omega) (hodgeStar hk u)) =
      ((-1 : ℝ) ^ (k * (2 * m - k))) • u := by
    intro u
    have h1 := hodgeStar_hodgeStar hk u
    apply (extBasis (2 * m) k).repr.injective; ext I
    rw [extFormCast_repr, hodgeStar, hodgeStarPair_repr]
    have h2 := congrArg ((extBasis (2 * m) k).repr · I) h1
    rw [hodgeStarPair_repr] at h2
    have hcast : ∀ {a b : ℕ} (h : a = b) (ha : (2 * m - k) + a = 2 * m)
        (hb : (2 * m - k) + b = 2 * m) (J : FormIdx (2 * m) a),
        (extBasis (2 * m) a).repr (hodgeStarPair ha (hodgeStar hk u)) J =
        (extBasis (2 * m) b).repr (hodgeStarPair hb (hodgeStar hk u)) ⟨J.val, h ▸ J.prop⟩ := by
      intro a b h ha hb J; subst h; rfl
    have hres := hcast (show 2 * m - (2 * m - k) = k by omega) (by omega) (by omega)
      ⟨I.val, (show 2 * m - (2 * m - k) = k by omega).symm ▸ I.prop⟩
    rw [hodgeStarPair_repr] at hres
    rw [hres, hodgeStarPair_repr] at *
    exact h2
  apply Complexify.ext
  · simp only [cExtFormCast, cHodgeStar, mapLinearIsometryEquiv_re, Complexify.complex_smul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
    exact hr α.re
  · simp only [cExtFormCast, cHodgeStar, mapLinearIsometryEquiv_im, Complexify.complex_smul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
    exact hr α.im

theorem cWedge_barHodgeStar_inner {m k : ℕ} (hk : k ≤ 2 * m) (α β : CExtForm m k) :
    cExtFormCast (Nat.add_sub_of_le hk) (cWedge m k (2 * m - k) α (barHodgeStar hk β)) =
      ⟪β, α⟫_ℂ • cExtBasis m (2 * m) ⟨Finset.univ, by
        change (Finset.univ : Finset (Fin (2 * m))).card = 2 * m
        rw [Finset.card_univ, Fintype.card_fin]⟩ := by
  have hw := @wedgeForm_hodgeStar_inner (2 * m) k hk
  apply Complexify.ext
  · simp only [cExtFormCast, mapLinearIsometryEquiv_re, cWedge, barHodgeStar, cHodgeStar,
      Complexify.cconj_re, Complexify.cconj_im, LinearMap.coe_mk, AddHom.coe_mk,
      Complexify.complex_smul_re, cExtBasis_apply, Complexify.ofReal_re, Complexify.ofReal_im,
      smul_zero, sub_zero, mapLinearIsometryEquiv_im]
    rw [map_neg, sub_neg_eq_add, map_add, hw α.re β.re, hw α.im β.im, ← add_smul]
    change (⟪α.re, β.re⟫_ℝ + ⟪α.im, β.im⟫_ℝ) • _ = (⟪β.re, α.re⟫_ℝ + ⟪β.im, α.im⟫_ℝ) • _
    rw [real_inner_comm α.re β.re, real_inner_comm α.im β.im]
  · simp only [cExtFormCast, mapLinearIsometryEquiv_im, cWedge, barHodgeStar, cHodgeStar,
      Complexify.cconj_re, Complexify.cconj_im, LinearMap.coe_mk, AddHom.coe_mk,
      Complexify.complex_smul_im, cExtBasis_apply, Complexify.ofReal_re, Complexify.ofReal_im,
      smul_zero, add_zero, mapLinearIsometryEquiv_re]
    rw [map_add, (wedgeForm (2 * m) k (2 * m - k) α.re).map_neg, map_neg,
      hw α.re β.im, hw α.im β.re, ← neg_smul, ← add_smul]
    change (-⟪α.re, β.im⟫_ℝ + ⟪α.im, β.re⟫_ℝ) • _ = (⟪β.re, α.im⟫_ℝ - ⟪β.im, α.re⟫_ℝ) • _
    rw [real_inner_comm α.re β.im, real_inner_comm α.im β.re, sub_eq_neg_add, add_comm]

/-! ### Part C: Holomorphic/antiholomorphic operators and CAR relations -/

/-- Holomorphic wedge operator `dz_a ∧ · = (dx_a + i dy_a) ∧ ·`. -/
def dzOp (m k : ℕ) (a : Fin m) : CExtForm m k →L[ℂ] CExtForm m (k + 1) :=
  cWedgeUnit m k (xIdx a) + Complex.I • cWedgeUnit m k (yIdx a)

/-- Antiholomorphic wedge operator `dz̄_a ∧ · = (dx_a - i dy_a) ∧ ·`. -/
def dzbarOp (m k : ℕ) (a : Fin m) : CExtForm m k →L[ℂ] CExtForm m (k + 1) :=
  cWedgeUnit m k (xIdx a) - Complex.I • cWedgeUnit m k (yIdx a)

/-- Adjoint `dz_a^* = ι_{x_a} - i ι_{y_a}`. -/
def dzAdjoint (m k : ℕ) (a : Fin m) : CExtForm m (k + 1) →L[ℂ] CExtForm m k :=
  cInteriorUnit m k (xIdx a) - Complex.I • cInteriorUnit m k (yIdx a)

/-- Adjoint `dz̄_a^* = ι_{x_a} + i ι_{y_a}`. -/
def dzbarAdjoint (m k : ℕ) (a : Fin m) : CExtForm m (k + 1) →L[ℂ] CExtForm m k :=
  cInteriorUnit m k (xIdx a) + Complex.I • cInteriorUnit m k (yIdx a)

theorem dzOp_adjoint (m k : ℕ) (a : Fin m) : (dzOp m k a).adjoint = dzAdjoint m k a := by
  rw [dzOp, dzAdjoint, ContinuousLinearMap.adjoint.map_add, ContinuousLinearMap.adjoint.map_smulₛₗ,
    cWedgeUnit_adjoint, cWedgeUnit_adjoint]
  change cInteriorUnit m k (xIdx a) + (conj Complex.I) • cInteriorUnit m k (yIdx a) = _
  rw [Complex.conj_I, neg_smul, sub_eq_add_neg]

theorem dzbarOp_adjoint (m k : ℕ) (a : Fin m) : (dzbarOp m k a).adjoint = dzbarAdjoint m k a := by
  rw [dzbarOp, dzbarAdjoint, ContinuousLinearMap.adjoint.map_sub,
    ContinuousLinearMap.adjoint.map_smulₛₗ, cWedgeUnit_adjoint, cWedgeUnit_adjoint]
  change cInteriorUnit m k (xIdx a) - (conj Complex.I) • cInteriorUnit m k (yIdx a) = _
  rw [Complex.conj_I, neg_smul, sub_neg_eq_add]

theorem dzOp_anticomm (m k : ℕ) (a b : Fin m) (α : CExtForm m k) :
    dzOp m (k + 1) a (dzOp m k b α) + dzOp m (k + 1) b (dzOp m k a α) = 0 := by
  simp only [dzOp, add_apply, smul_apply, map_add, map_smul,
    smul_add, smul_smul, Complex.I_mul_I]
  have h1 := cWedgeUnit_anticomm m k (xIdx a) (xIdx b) α
  have h2 := cWedgeUnit_anticomm m k (yIdx a) (yIdx b) α
  have h3 := cWedgeUnit_anticomm m k (xIdx a) (yIdx b) α
  have h4 := cWedgeUnit_anticomm m k (yIdx a) (xIdx b) α
  have hsum :
      (cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (xIdx b) α) +
        cWedgeUnit m (k + 1) (xIdx b) (cWedgeUnit m k (xIdx a) α)) -
      (cWedgeUnit m (k + 1) (yIdx a) (cWedgeUnit m k (yIdx b) α) +
        cWedgeUnit m (k + 1) (yIdx b) (cWedgeUnit m k (yIdx a) α)) +
      Complex.I • ((cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (yIdx b) α) +
          cWedgeUnit m (k + 1) (yIdx b) (cWedgeUnit m k (xIdx a) α)) +
        (cWedgeUnit m (k + 1) (yIdx a) (cWedgeUnit m k (xIdx b) α) +
          cWedgeUnit m (k + 1) (xIdx b) (cWedgeUnit m k (yIdx a) α))) = 0 := by
    rw [h1, h2, h3, h4]; simp
  rw [← hsum]; simp [smul_add]; abel

theorem dzbarOp_anticomm (m k : ℕ) (a b : Fin m) (α : CExtForm m k) :
    dzbarOp m (k + 1) a (dzbarOp m k b α) + dzbarOp m (k + 1) b (dzbarOp m k a α) = 0 := by
  simp only [dzbarOp, sub_apply, smul_apply, map_sub,
    map_smul, smul_sub, smul_smul, Complex.I_mul_I]
  have h1 := cWedgeUnit_anticomm m k (xIdx a) (xIdx b) α
  have h2 := cWedgeUnit_anticomm m k (yIdx a) (yIdx b) α
  have h3 := cWedgeUnit_anticomm m k (xIdx a) (yIdx b) α
  have h4 := cWedgeUnit_anticomm m k (yIdx a) (xIdx b) α
  have hsum :
      (cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (xIdx b) α) +
        cWedgeUnit m (k + 1) (xIdx b) (cWedgeUnit m k (xIdx a) α)) -
      (cWedgeUnit m (k + 1) (yIdx a) (cWedgeUnit m k (yIdx b) α) +
        cWedgeUnit m (k + 1) (yIdx b) (cWedgeUnit m k (yIdx a) α)) -
      Complex.I • ((cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (yIdx b) α) +
          cWedgeUnit m (k + 1) (yIdx b) (cWedgeUnit m k (xIdx a) α)) +
        (cWedgeUnit m (k + 1) (yIdx a) (cWedgeUnit m k (xIdx b) α) +
          cWedgeUnit m (k + 1) (xIdx b) (cWedgeUnit m k (yIdx a) α))) = 0 := by
    rw [h1, h2, h3, h4]; simp
  rw [← hsum]; simp [smul_add]; abel

theorem dzOp_dzbarOp_anticomm (m k : ℕ) (a b : Fin m) (α : CExtForm m k) :
    dzOp m (k + 1) a (dzbarOp m k b α) + dzbarOp m (k + 1) b (dzOp m k a α) = 0 := by
  simp only [dzOp, dzbarOp, add_apply, sub_apply,
    smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul,
    Complex.I_mul_I]
  have h1 := cWedgeUnit_anticomm m k (xIdx a) (xIdx b) α
  have h2 := cWedgeUnit_anticomm m k (yIdx a) (yIdx b) α
  have h3 := cWedgeUnit_anticomm m k (xIdx a) (yIdx b) α
  have h4 := cWedgeUnit_anticomm m k (yIdx a) (xIdx b) α
  have hsum :
      (cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (xIdx b) α) +
        cWedgeUnit m (k + 1) (xIdx b) (cWedgeUnit m k (xIdx a) α)) +
      (cWedgeUnit m (k + 1) (yIdx a) (cWedgeUnit m k (yIdx b) α) +
        cWedgeUnit m (k + 1) (yIdx b) (cWedgeUnit m k (yIdx a) α)) +
      Complex.I • ((cWedgeUnit m (k + 1) (yIdx a) (cWedgeUnit m k (xIdx b) α) +
          cWedgeUnit m (k + 1) (xIdx b) (cWedgeUnit m k (yIdx a) α)) -
        (cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (yIdx b) α) +
          cWedgeUnit m (k + 1) (yIdx b) (cWedgeUnit m k (xIdx a) α))) = 0 := by
    rw [h1, h2, h3, h4]; simp
  rw [← hsum]; simp [smul_add, smul_sub]; abel

theorem dzAdjoint_anticomm (m k : ℕ) (a b : Fin m) (α : CExtForm m (k + 2)) :
    dzAdjoint m k a (dzAdjoint m (k + 1) b α) +
    dzAdjoint m k b (dzAdjoint m (k + 1) a α) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint
    (show (dzOp m (k + 1) a).comp (dzOp m k b) +
        (dzOp m (k + 1) b).comp (dzOp m k a) = 0 from
      ContinuousLinearMap.ext fun x => dzOp_anticomm m k a b x)
  rw [map_add, map_zero, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    dzOp_adjoint, dzOp_adjoint, dzOp_adjoint, dzOp_adjoint] at h
  have ha := congrArg (fun T => T α) h
  rw [add_apply, comp_apply, comp_apply, zero_apply, add_comm] at ha
  exact ha

theorem dzbarAdjoint_anticomm (m k : ℕ) (a b : Fin m) (α : CExtForm m (k + 2)) :
    dzbarAdjoint m k a (dzbarAdjoint m (k + 1) b α) +
    dzbarAdjoint m k b (dzbarAdjoint m (k + 1) a α) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint
    (show (dzbarOp m (k + 1) a).comp (dzbarOp m k b) +
        (dzbarOp m (k + 1) b).comp (dzbarOp m k a) = 0 from
      ContinuousLinearMap.ext fun x => dzbarOp_anticomm m k a b x)
  rw [map_add, map_zero, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    dzbarOp_adjoint, dzbarOp_adjoint, dzbarOp_adjoint, dzbarOp_adjoint] at h
  have ha := congrArg (fun T => T α) h
  rw [add_apply, comp_apply, comp_apply, zero_apply, add_comm] at ha
  exact ha

theorem dzAdjoint_dzbarAdjoint_anticomm (m k : ℕ) (a b : Fin m) (α : CExtForm m (k + 2)) :
    dzAdjoint m k a (dzbarAdjoint m (k + 1) b α) +
    dzbarAdjoint m k b (dzAdjoint m (k + 1) a α) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint
    (show (dzOp m (k + 1) a).comp (dzbarOp m k b) +
        (dzbarOp m (k + 1) b).comp (dzOp m k a) = 0 from
      ContinuousLinearMap.ext fun x => dzOp_dzbarOp_anticomm m k a b x)
  rw [map_add, map_zero, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    dzOp_adjoint, dzbarOp_adjoint, dzbarOp_adjoint, dzOp_adjoint] at h
  have ha := congrArg (fun T => T α) h
  rw [add_apply, comp_apply, comp_apply, zero_apply, add_comm] at ha
  exact ha

theorem dzAdjoint_dzOp_zero (m : ℕ) (a b : Fin m) (α : CExtForm m 0) :
    dzAdjoint m 0 b (dzOp m 0 a α) = if a = b then (2 : ℂ) • α else 0 := by
  simp only [dzOp, dzAdjoint, add_apply, sub_apply,
    smul_apply, map_add, map_smul, smul_sub, smul_smul,
    Complex.I_mul_I, cClifford_zero, xIdx_ne_yIdx, (xIdx_ne_yIdx _ _).symm, ite_false]
  by_cases hab : a = b
  · subst hab
    simp [two_smul]
  · simp [hab, (show xIdx a ≠ xIdx b from fun h => hab (xIdx_injective h)),
      (show yIdx a ≠ yIdx b from fun h => hab (yIdx_injective h))]

theorem dzbarAdjoint_dzbarOp_zero (m : ℕ) (a b : Fin m) (α : CExtForm m 0) :
    dzbarAdjoint m 0 b (dzbarOp m 0 a α) = if a = b then (2 : ℂ) • α else 0 := by
  simp only [dzbarOp, dzbarAdjoint, add_apply, sub_apply,
    smul_apply, map_sub, map_smul,
    cClifford_zero, xIdx_ne_yIdx, (xIdx_ne_yIdx _ _).symm, ite_false]
  by_cases hab : a = b
  · subst hab
    simp [smul_smul, Complex.I_mul_I, two_smul]
  · simp [hab, (show xIdx a ≠ xIdx b from fun h => hab (xIdx_injective h)),
      (show yIdx a ≠ yIdx b from fun h => hab (yIdx_injective h))]

theorem dzbarAdjoint_dzOp_zero (m : ℕ) (a b : Fin m) (α : CExtForm m 0) :
    dzbarAdjoint m 0 b (dzOp m 0 a α) = 0 := by
  simp only [dzOp, dzbarAdjoint, add_apply, smul_apply,
    map_add, map_smul, smul_add, smul_smul, Complex.I_mul_I, cClifford_zero,
    xIdx_ne_yIdx, (xIdx_ne_yIdx _ _).symm, ite_false]
  by_cases hab : a = b
  · subst hab; simp
  · simp [(show xIdx a ≠ xIdx b from fun h => hab (xIdx_injective h)),
      (show yIdx a ≠ yIdx b from fun h => hab (yIdx_injective h))]

theorem dzAdjoint_dzbarOp_zero (m : ℕ) (a b : Fin m) (α : CExtForm m 0) :
    dzAdjoint m 0 b (dzbarOp m 0 a α) = 0 := by
  simp only [dzbarOp, dzAdjoint, sub_apply, smul_apply,
    map_sub, map_smul, smul_sub, smul_smul, Complex.I_mul_I, cClifford_zero,
    xIdx_ne_yIdx, (xIdx_ne_yIdx _ _).symm, ite_false]
  by_cases hab : a = b
  · subst hab; simp
  · simp [(show xIdx a ≠ xIdx b from fun h => hab (xIdx_injective h)),
      (show yIdx a ≠ yIdx b from fun h => hab (yIdx_injective h))]

theorem dz_car_succ (m k : ℕ) (a b : Fin m) (α : CExtForm m (k + 1)) :
    dzOp m k a (dzAdjoint m k b α) + dzAdjoint m (k + 1) b (dzOp m (k + 1) a α) =
      if a = b then (2 : ℂ) • α else 0 := by
  simp only [dzOp, dzAdjoint, add_apply, sub_apply,
    smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul,
    Complex.I_mul_I]
  have hxx := cClifford_succ m k (xIdx a) (xIdx b) α
  have hyy := cClifford_succ m k (yIdx a) (yIdx b) α
  have hxy := cClifford_succ m k (xIdx a) (yIdx b) α
  have hyx := cClifford_succ m k (yIdx a) (xIdx b) α
  have hsum :
      (cWedgeUnit m k (xIdx a) (cInteriorUnit m k (xIdx b) α) +
        cInteriorUnit m (k + 1) (xIdx b) (cWedgeUnit m (k + 1) (xIdx a) α)) +
      (cWedgeUnit m k (yIdx a) (cInteriorUnit m k (yIdx b) α) +
        cInteriorUnit m (k + 1) (yIdx b) (cWedgeUnit m (k + 1) (yIdx a) α)) +
      Complex.I • ((cWedgeUnit m k (yIdx a) (cInteriorUnit m k (xIdx b) α) +
          cInteriorUnit m (k + 1) (xIdx b) (cWedgeUnit m (k + 1) (yIdx a) α)) -
        (cWedgeUnit m k (xIdx a) (cInteriorUnit m k (yIdx b) α) +
          cInteriorUnit m (k + 1) (yIdx b) (cWedgeUnit m (k + 1) (xIdx a) α))) =
      if a = b then (2 : ℂ) • α else 0 := by
    rw [hxx, hyy, hxy, hyx]
    simp only [xIdx_ne_yIdx, (xIdx_ne_yIdx _ _).symm, ite_false]
    by_cases hab : a = b
    · subst hab; simp [two_smul]
    · simp [hab, (show xIdx a ≠ xIdx b from fun h => hab (xIdx_injective h)),
        (show yIdx a ≠ yIdx b from fun h => hab (yIdx_injective h))]
  rw [← hsum]; simp [smul_add, smul_sub]; abel

theorem dzbar_car_succ (m k : ℕ) (a b : Fin m) (α : CExtForm m (k + 1)) :
    dzbarOp m k a (dzbarAdjoint m k b α) + dzbarAdjoint m (k + 1) b (dzbarOp m (k + 1) a α) =
      if a = b then (2 : ℂ) • α else 0 := by
  simp only [dzbarOp, dzbarAdjoint, add_apply, sub_apply,
    smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul,
    Complex.I_mul_I]
  have hxx := cClifford_succ m k (xIdx a) (xIdx b) α
  have hyy := cClifford_succ m k (yIdx a) (yIdx b) α
  have hxy := cClifford_succ m k (xIdx a) (yIdx b) α
  have hyx := cClifford_succ m k (yIdx a) (xIdx b) α
  have hsum :
      (cWedgeUnit m k (xIdx a) (cInteriorUnit m k (xIdx b) α) +
        cInteriorUnit m (k + 1) (xIdx b) (cWedgeUnit m (k + 1) (xIdx a) α)) +
      (cWedgeUnit m k (yIdx a) (cInteriorUnit m k (yIdx b) α) +
        cInteriorUnit m (k + 1) (yIdx b) (cWedgeUnit m (k + 1) (yIdx a) α)) +
      Complex.I • ((cWedgeUnit m k (xIdx a) (cInteriorUnit m k (yIdx b) α) +
          cInteriorUnit m (k + 1) (yIdx b) (cWedgeUnit m (k + 1) (xIdx a) α)) -
        (cWedgeUnit m k (yIdx a) (cInteriorUnit m k (xIdx b) α) +
          cInteriorUnit m (k + 1) (xIdx b) (cWedgeUnit m (k + 1) (yIdx a) α))) =
      if a = b then (2 : ℂ) • α else 0 := by
    rw [hxx, hyy, hxy, hyx]
    simp only [xIdx_ne_yIdx, (xIdx_ne_yIdx _ _).symm, ite_false]
    by_cases hab : a = b
    · subst hab; simp [two_smul]
    · simp [hab, (show xIdx a ≠ xIdx b from fun h => hab (xIdx_injective h)),
        (show yIdx a ≠ yIdx b from fun h => hab (yIdx_injective h))]
  rw [← hsum]; simp [smul_add, smul_sub]; abel

theorem dz_dzbar_car_succ (m k : ℕ) (a b : Fin m) (α : CExtForm m (k + 1)) :
    dzOp m k a (dzbarAdjoint m k b α) + dzbarAdjoint m (k + 1) b (dzOp m (k + 1) a α) = 0 := by
  simp only [dzOp, dzbarAdjoint, add_apply, smul_apply,
    map_add, map_smul, smul_add, smul_smul, Complex.I_mul_I]
  have hxx := cClifford_succ m k (xIdx a) (xIdx b) α
  have hyy := cClifford_succ m k (yIdx a) (yIdx b) α
  have hxy := cClifford_succ m k (xIdx a) (yIdx b) α
  have hyx := cClifford_succ m k (yIdx a) (xIdx b) α
  have hsum :
      (cWedgeUnit m k (xIdx a) (cInteriorUnit m k (xIdx b) α) +
        cInteriorUnit m (k + 1) (xIdx b) (cWedgeUnit m (k + 1) (xIdx a) α)) -
      (cWedgeUnit m k (yIdx a) (cInteriorUnit m k (yIdx b) α) +
        cInteriorUnit m (k + 1) (yIdx b) (cWedgeUnit m (k + 1) (yIdx a) α)) +
      Complex.I • ((cWedgeUnit m k (xIdx a) (cInteriorUnit m k (yIdx b) α) +
          cInteriorUnit m (k + 1) (yIdx b) (cWedgeUnit m (k + 1) (xIdx a) α)) +
        (cWedgeUnit m k (yIdx a) (cInteriorUnit m k (xIdx b) α) +
          cInteriorUnit m (k + 1) (xIdx b) (cWedgeUnit m (k + 1) (yIdx a) α))) = 0 := by
    rw [hxx, hyy, hxy, hyx]
    simp only [xIdx_ne_yIdx, (xIdx_ne_yIdx _ _).symm, ite_false]
    by_cases hab : a = b
    · subst hab; simp
    · simp [(show xIdx a ≠ xIdx b from fun h => hab (xIdx_injective h)),
        (show yIdx a ≠ yIdx b from fun h => hab (yIdx_injective h))]
  rw [← hsum]; simp [smul_add]; abel

theorem dzbar_dz_car_succ (m k : ℕ) (a b : Fin m) (α : CExtForm m (k + 1)) :
    dzbarOp m k a (dzAdjoint m k b α) + dzAdjoint m (k + 1) b (dzbarOp m (k + 1) a α) = 0 := by
  have h1 : (dzbarAdjoint m k a).adjoint = dzbarOp m k a := by
    rw [← dzbarOp_adjoint]; exact ContinuousLinearMap.adjoint_adjoint _
  have h2 : (dzbarAdjoint m (k + 1) a).adjoint = dzbarOp m (k + 1) a := by
    rw [← dzbarOp_adjoint]; exact ContinuousLinearMap.adjoint_adjoint _
  have h := congrArg ContinuousLinearMap.adjoint
    (show (dzOp m k b).comp (dzbarAdjoint m k a) +
        (dzbarAdjoint m (k + 1) a).comp (dzOp m (k + 1) b) = 0 from
      ContinuousLinearMap.ext fun x => dz_dzbar_car_succ m k b a x)
  rw [map_add, map_zero, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    dzOp_adjoint, dzOp_adjoint, h1, h2] at h
  have ha := congrArg (fun T => T α) h
  rw [add_apply, comp_apply, comp_apply, zero_apply] at ha
  exact ha

/-! ### Part D: Orthonormal `(p, q)`-basis and bidegree decomposition -/

/-- Local complex amplitude of the `a`-th coordinate pair in `holoBasisVec m p q P Q`. -/
def slotCoeff (inP inQ hasX hasY : Bool) : ℂ :=
  match inP, inQ, hasX, hasY with
  | false, false, false, false => 1
  | true, false, true, false => ((Real.sqrt 2)⁻¹ : ℝ)
  | true, false, false, true => Complex.I * ((Real.sqrt 2)⁻¹ : ℝ)
  | false, true, true, false => ((Real.sqrt 2)⁻¹ : ℝ)
  | false, true, false, true => -Complex.I * ((Real.sqrt 2)⁻¹ : ℝ)
  | true, true, true, true => -Complex.I
  | _, _, _, _ => 0

theorem slotCoeff_ortho (inP inQ inP' inQ' : Bool) :
    (∑ hasX : Bool, ∑ hasY : Bool,
      conj (slotCoeff inP inQ hasX hasY) * slotCoeff inP' inQ' hasX hasY) =
    if inP = inP' ∧ inQ = inQ' then 1 else 0 := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  cases inP <;> cases inQ <;> cases inP' <;> cases inQ' <;>
    simp only [slotCoeff, Fintype.sum_bool, map_zero, map_one, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false] <;>
    apply Complex.ext <;> simp <;> nlinarith [hsq, hsq2]

theorem slotCoeff_zero_of_deg_ne (inP inQ hasX hasY : Bool)
    (hne : inP.toNat + inQ.toNat ≠ hasX.toNat + hasY.toNat) :
    slotCoeff inP inQ hasX hasY = 0 := by
  cases inP <;> cases inQ <;> cases hasX <;> cases hasY <;> simp [slotCoeff] at hne ⊢

/-- Orthonormal `(p, q)`-basis vector `e_{P, Q} ∈ CExtForm m (p + q)` factorized over pairs
`{x_a, y_a}` (`a : Fin m`). -/
def holoBasisVec (m p q : ℕ) (P : FormIdx m p) (Q : FormIdx m q) : CExtForm m (p + q) :=
  (cExtBasis m (p + q)).repr.symm (WithLp.toLp 2 fun K =>
    ∏ a : Fin m, slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
      (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)))

theorem holoBasisVec_repr (m p q : ℕ) (P : FormIdx m p) (Q : FormIdx m q)
    (K : FormIdx (2 * m) (p + q)) :
    (cExtBasis m (p + q)).repr (holoBasisVec m p q P Q) K =
      ∏ a : Fin m, slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
        (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) := by
  simp [holoBasisVec]

/-- Bijection between `FormIdx (2 * m) k` and pair-occupancy functions summing to `k`. -/
private def pairBitEquiv (m : ℕ) : Finset (Fin (2 * m)) ≃ (Fin m → Bool × Bool) where
  toFun K a := (decide (xIdx a ∈ K), decide (yIdx a ∈ K))
  invFun f := Finset.univ.filter fun j =>
    if j.1 % 2 = 0 then (f (pairIdx j)).1 = true else (f (pairIdx j)).2 = true
  left_inv K := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin2m_eq_xIdx_or_yIdx j with hj | hj
    · have hmod : j.1 % 2 = 0 := by rw [hj]; simp
      rw [ite_eq_left hmod]; simp [← hj]
    · have hmod : ¬(j.1 % 2 = 0) := by rw [hj]; simp
      rw [ite_eq_right hmod]; simp [← hj]
  right_inv f := by
    funext a
    apply Prod.ext
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, xIdx_val,
        Nat.mul_mod_right, ite_true, pairIdx_xIdx]
      cases (f a).1 <;> simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, yIdx_val,
        Nat.mul_add_mod, pairIdx_yIdx]
      cases (f a).2 <;> simp

private theorem card_eq_sum_pairBits {m : ℕ} (K : Finset (Fin (2 * m))) :
    K.card = ∑ a : Fin m,
      ((pairBitEquiv m K a).1.toNat + (pairBitEquiv m K a).2.toNat) := by
  have h1 : K.card = ∑ j : Fin (2 * m), (decide (j ∈ K)).toNat := by
    have : ∀ j : Fin (2 * m), (decide (j ∈ K)).toNat = if j ∈ K then 1 else 0 := fun j => by
      by_cases hj : j ∈ K <;> simp [hj]
    simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_eq_sum_ones]
  rw [h1]
  have h2 : ∑ j : Fin (2 * m), (decide (j ∈ K)).toNat =
      ∑ a : Fin m, ((decide (xIdx a ∈ K)).toNat + (decide (yIdx a ∈ K)).toNat) := by
    have hsplit : (Finset.univ : Finset (Fin (2 * m))) =
        (Finset.univ.image xIdx) ∪ (Finset.univ.image yIdx) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      rcases fin2m_eq_xIdx_or_yIdx j with h | h
      · exact Or.inl ⟨pairIdx j, h.symm⟩
      · exact Or.inr ⟨pairIdx j, h.symm⟩
    have hdisj : Disjoint (Finset.univ.image (xIdx (m := m))) (Finset.univ.image yIdx) := by
      rw [Finset.disjoint_left]
      rintro _ hx hy
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, hb⟩
      exact xIdx_ne_yIdx a b hb.symm
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => xIdx_injective h),
      Finset.sum_image (fun _ _ _ _ h => yIdx_injective h),
      Finset.sum_add_distrib]
  exact h2

/-- Inner product of two holomorphic basis vectors of the same total degree `k`. -/
theorem holoBasisVec_inner {m p q p' q' k : ℕ} (hpq : p + q = k) (hpq' : p' + q' = k)
    (P : FormIdx m p) (Q : FormIdx m q) (P' : FormIdx m p') (Q' : FormIdx m q') :
    ⟪cExtFormCast hpq (holoBasisVec m p q P Q),
      cExtFormCast hpq' (holoBasisVec m p' q' P' Q')⟫_ℂ =
    if P.val = P'.val ∧ Q.val = Q'.val then 1 else 0 := by
  rw [← (cExtBasis m k).repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Complex.star_def, Pi.star_apply, cExtFormCast_repr, holoBasisVec_repr]
  have hsum_all :
      (∑ K : FormIdx (2 * m) k,
        conj (∏ a : Fin m, slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
            (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val))) *
          ∏ a : Fin m, slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val))
            (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val))) =
      ∑ K : Finset (Fin (2 * m)),
        ∏ a : Fin m,
          conj (slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
              (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K))) *
            slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val))
              (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K)) := by
    have hprod_mul : ∀ K : Finset (Fin (2 * m)),
        conj (∏ a : Fin m, slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
            (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K))) *
          ∏ a : Fin m, slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val))
            (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K)) =
        ∏ a : Fin m,
          conj (slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
              (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K))) *
            slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val))
              (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K)) := by
      intro K; rw [map_prod, Finset.prod_mul_distrib]
    simp_rw [hprod_mul]
    have hsub : ∑ K : FormIdx (2 * m) k,
        ∏ a : Fin m,
          conj (slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
              (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val))) *
            slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val))
              (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) =
        ∑ K ∈ (Finset.univ.filter fun K : Finset (Fin (2 * m)) => K.card = k),
          ∏ a : Fin m,
            conj (slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
                (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K))) *
              slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val))
                (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K)) := by
      refine Finset.sum_bij (fun K _ => K.val)
        (fun K _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.prop⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun K hK => ⟨⟨K, (Finset.mem_filter.mp hK).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ _) fun K _ hK => ?_
    have hne : K.card ≠ k := fun hc => hK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hdegP : ∑ a : Fin m, ((decide (a ∈ P.val)).toNat + (decide (a ∈ Q.val)).toNat) = k := by
      rw [Finset.sum_add_distrib]
      have hP : ∑ a : Fin m, (decide (a ∈ P.val)).toNat = P.val.card := by
        have : ∀ a : Fin m, (decide (a ∈ P.val)).toNat = if a ∈ P.val then 1 else 0 := fun a => by
          by_cases ha : a ∈ P.val <;> simp [ha]
        simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_eq_sum_ones]
      have hQ : ∑ a : Fin m, (decide (a ∈ Q.val)).toNat = Q.val.card := by
        have : ∀ a : Fin m, (decide (a ∈ Q.val)).toNat = if a ∈ Q.val then 1 else 0 := fun a => by
          by_cases ha : a ∈ Q.val <;> simp [ha]
        simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_eq_sum_ones]
      rw [hP, hQ, P.prop, Q.prop, hpq]
    have hdegK := card_eq_sum_pairBits K
    have hex : ∃ a : Fin m,
        (decide (a ∈ P.val)).toNat + (decide (a ∈ Q.val)).toNat ≠
          (decide (xIdx a ∈ K)).toNat + (decide (yIdx a ∈ K)).toNat := by
      by_contra hall; push Not at hall
      apply hne
      rw [hdegK, ← hdegP]
      exact Finset.sum_congr rfl fun a _ => (hall a).symm
    rcases hex with ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by
      rw [slotCoeff_zero_of_deg_ne _ _ _ _ ha, map_zero, zero_mul])
  have hswap : (∑ K : Finset (Fin (2 * m)),
        ∏ a : Fin m,
          conj (slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
              (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K))) *
            slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val))
              (decide (xIdx a ∈ K)) (decide (yIdx a ∈ K))) =
      ∏ a : Fin m, ∑ b : Bool × Bool,
        conj (slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val)) b.1 b.2) *
          slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val)) b.1 b.2 := by
    rw [Fintype.prod_sum]
    exact Equiv.sum_comp (pairBitEquiv m) (fun f =>
      ∏ a : Fin m,
        conj (slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val)) (f a).1 (f a).2) *
          slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val)) (f a).1 (f a).2)
  simp_rw [mul_comm]
  rw [hsum_all, hswap]
  have hfactor : ∀ a : Fin m,
      (∑ b : Bool × Bool,
        conj (slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val)) b.1 b.2) *
          slotCoeff (decide (a ∈ P'.val)) (decide (a ∈ Q'.val)) b.1 b.2) =
      if decide (a ∈ P.val) = decide (a ∈ P'.val) ∧ decide (a ∈ Q.val) = decide (a ∈ Q'.val)
      then 1 else 0 := by
    intro a
    rw [Fintype.sum_prod_type]
    exact slotCoeff_ortho _ _ _ _
  simp_rw [hfactor]
  by_cases hPQ : P.val = P'.val ∧ Q.val = Q'.val
  · rw [ite_eq_left hPQ, Finset.prod_eq_one]
    intro a _; rw [ite_eq_left ⟨by simp [hPQ.1], by simp [hPQ.2]⟩]
  · rw [ite_eq_right hPQ]
    have hex : ∃ a : Fin m,
        ¬(decide (a ∈ P.val) = decide (a ∈ P'.val) ∧ decide (a ∈ Q.val) = decide (a ∈ Q'.val)) := by
      by_contra hall; push Not at hall
      apply hPQ
      constructor <;> ext a
      · simpa using (hall a).1
      · simpa using (hall a).2
    rcases hex with ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

/-- Subspace `Λ^{p,q}(ℂᵐ) ⊆ CExtForm m (p + q)` spanned by `holoBasisVec m p q P Q`. -/
def FormPQ (m p q : ℕ) : Submodule ℂ (CExtForm m (p + q)) :=
  Submodule.span ℂ (Set.range fun pq : FormIdx m p × FormIdx m q => holoBasisVec m p q pq.1 pq.2)

/-- Orthonormal basis of `FormPQ m p q` indexed by `FormIdx m p × FormIdx m q`. -/
def holoBasis (m p q : ℕ) : OrthonormalBasis (FormIdx m p × FormIdx m q) ℂ (FormPQ m p q) :=
  OrthonormalBasis.mk
    (v := fun pq => ⟨holoBasisVec m p q pq.1 pq.2, Submodule.subset_span ⟨pq, rfl⟩⟩)
    (by
      rw [orthonormal_iff_ite]
      intro pq pq'
      change ⟪holoBasisVec m p q pq.1 pq.2, holoBasisVec m p q pq'.1 pq'.2⟫_ℂ = _
      have h := holoBasisVec_inner (rfl : p + q = p + q) (rfl : p + q = p + q)
        pq.1 pq.2 pq'.1 pq'.2
      rw [cExtFormCast_refl, cExtFormCast_refl] at h
      have heq : (pq.1.val = pq'.1.val ∧ pq.2.val = pq'.2.val) ↔ pq = pq' :=
        ⟨fun ⟨h1, h2⟩ => Prod.ext (Subtype.ext h1) (Subtype.ext h2),
         fun h => ⟨congrArg (fun x => x.1.val) h, congrArg (fun x => x.2.val) h⟩⟩
      simpa [heq] using h)
    (by
      intro x _
      have hmem : x.1 ∈ Submodule.span ℂ
          (Set.range fun pq : FormIdx m p × FormIdx m q => holoBasisVec m p q pq.1 pq.2) := x.2
      have hlift : ∀ u : CExtForm m (p + q),
          ∀ hu : u ∈ FormPQ m p q,
            (⟨u, hu⟩ : FormPQ m p q) ∈ Submodule.span ℂ
              (Set.range fun pq : FormIdx m p × FormIdx m q =>
                (⟨holoBasisVec m p q pq.1 pq.2,
                  Submodule.subset_span ⟨pq, rfl⟩⟩ : FormPQ m p q)) := by
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨pq, rfl⟩; exact Submodule.subset_span ⟨pq, rfl⟩
        · exact Submodule.zero_mem _
        · intro a b ha hb iha ihb; exact Submodule.add_mem _ iha ihb
        · intro c a ha iha; exact Submodule.smul_mem _ c iha
      exact hlift x.1 hmem)

/-- Dimension formula `finrank ℂ (FormPQ m p q) = m.choose p * m.choose q`. -/
theorem finrank_formPQ (m p q : ℕ) :
    Module.finrank ℂ (FormPQ m p q) = m.choose p * m.choose q := by
  rw [Module.finrank_eq_card_basis (holoBasis m p q).toBasis, Fintype.card_prod,
    card_formIdx, card_formIdx]

/-- Subspace `FormPQAt m p q k ⊆ CExtForm m k` (equals `cExtFormCast (FormPQ m p q)` when
`p + q = k`, and `⊥` otherwise). -/
def FormPQAt (m p q k : ℕ) : Submodule ℂ (CExtForm m k) :=
  if h : p + q = k then (FormPQ m p q).map (cExtFormCast h).toLinearMap else ⊥

/-- Distinct `(p, q)`-subspaces of degree `k` are mutually orthogonal. -/
theorem formPQ_orthogonal {m p q p' q' k : ℕ} (hne : (p, q) ≠ (p', q'))
    {α β : CExtForm m k} (hα : α ∈ FormPQAt m p q k) (hβ : β ∈ FormPQAt m p' q' k) :
    ⟪α, β⟫_ℂ = 0 := by
  by_cases h1 : p + q = k
  · by_cases h2 : p' + q' = k
    · simp only [FormPQAt, dite_eq_left h1, dite_eq_left h2, Submodule.mem_map] at hα hβ
      rcases hα with ⟨α₀, hα₀, rfl⟩
      rcases hβ with ⟨β₀, hβ₀, rfl⟩
      have hα_span : α₀ ∈ Submodule.span ℂ _ := hα₀
      have hβ_span : β₀ ∈ Submodule.span ℂ _ := hβ₀
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hα_span
      · rintro _ ⟨⟨P, Q⟩, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hβ_span
        · rintro _ ⟨⟨P', Q'⟩, rfl⟩
          have h := holoBasisVec_inner h1 h2 P Q P' Q'
          have hnot : ¬(P.val = P'.val ∧ Q.val = Q'.val) := fun ⟨hP, hQ⟩ => by
            apply hne
            have hp : p = p' := by rw [← P.prop, ← P'.prop, hP]
            have hq : q = q' := by rw [← Q.prop, ← Q'.prop, hQ]
            exact Prod.ext hp hq
          simpa [hnot] using h
        · simp
        · intro u v _ _ hu hv
          change ⟪cExtFormCast h1 (holoBasisVec m p q P Q), cExtFormCast h2 u⟫_ℂ = 0 at hu
          change ⟪cExtFormCast h1 (holoBasisVec m p q P Q), cExtFormCast h2 v⟫_ℂ = 0 at hv
          change ⟪cExtFormCast h1 (holoBasisVec m p q P Q), cExtFormCast h2 (u + v)⟫_ℂ = 0
          rw [map_add, inner_add_right, hu, hv, add_zero]
        · intro c u _ hu
          change ⟪cExtFormCast h1 (holoBasisVec m p q P Q), cExtFormCast h2 u⟫_ℂ = 0 at hu
          change ⟪cExtFormCast h1 (holoBasisVec m p q P Q), cExtFormCast h2 (c • u)⟫_ℂ = 0
          rw [map_smul, inner_smul_right, hu, mul_zero]
      · simp
      · intro u v _ _ hu hv
        change ⟪cExtFormCast h1 u, cExtFormCast h2 β₀⟫_ℂ = 0 at hu
        change ⟪cExtFormCast h1 v, cExtFormCast h2 β₀⟫_ℂ = 0 at hv
        change ⟪cExtFormCast h1 (u + v), cExtFormCast h2 β₀⟫_ℂ = 0
        rw [map_add, inner_add_left, hu, hv, add_zero]
      · intro c u _ hu
        change ⟪cExtFormCast h1 u, cExtFormCast h2 β₀⟫_ℂ = 0 at hu
        change ⟪cExtFormCast h1 (c • u), cExtFormCast h2 β₀⟫_ℂ = 0
        rw [map_smul, inner_smul_left, hu, mul_zero]
    · simp [FormPQAt, h2] at hβ; simp [hβ]
  · simp [FormPQAt, h1] at hα; simp [hα]

/-- Orthogonal projection `π^{p,q} : CExtForm m (p + q) →L[ℂ] CExtForm m (p + q)` onto
`FormPQ m p q`. -/
def projPQ (m p q : ℕ) : CExtForm m (p + q) →L[ℂ] CExtForm m (p + q) :=
  ∑ pq : FormIdx m p × FormIdx m q,
    (innerSL ℂ (holoBasisVec m p q pq.1 pq.2)).smulRight (holoBasisVec m p q pq.1 pq.2)

theorem projPQ_apply (m p q : ℕ) (α : CExtForm m (p + q)) :
    projPQ m p q α =
      ∑ pq : FormIdx m p × FormIdx m q,
        ⟪holoBasisVec m p q pq.1 pq.2, α⟫_ℂ • holoBasisVec m p q pq.1 pq.2 := by
  simp [projPQ]

theorem projPQ_mem (m p q : ℕ) (α : CExtForm m (p + q)) :
    projPQ m p q α ∈ FormPQ m p q := by
  rw [projPQ_apply]
  exact Submodule.sum_mem _ fun pq _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨pq, rfl⟩)

theorem projPQ_eq_self_of_mem {m p q : ℕ} {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    projPQ m p q α = α := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨⟨P, Q⟩, rfl⟩
    rw [projPQ_apply, Finset.sum_eq_single (P, Q)]
    · have h := holoBasisVec_inner (rfl : p + q = p + q) (rfl : p + q = p + q) P Q P Q
      simp only [cExtFormCast_refl, and_self, ite_true] at h
      change ⟪holoBasisVec m p q P Q, holoBasisVec m p q P Q⟫_ℂ • holoBasisVec m p q P Q =
        holoBasisVec m p q P Q
      rw [h, one_smul]
    · intro pq _ hne
      have h := holoBasisVec_inner (rfl : p + q = p + q) (rfl : p + q = p + q) pq.1 pq.2 P Q
      rw [cExtFormCast_refl, cExtFormCast_refl] at h
      have hnot : ¬(pq.1.val = P.val ∧ pq.2.val = Q.val) := fun ⟨h1, h2⟩ =>
        hne (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      have hz : ⟪holoBasisVec m p q pq.1 pq.2, holoBasisVec m p q P Q⟫_ℂ = 0 := by
        simpa [hnot] using h
      rw [hz, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp
  · intro u v _ _ hu hv; rw [map_add, hu, hv]
  · intro c u _ hu; rw [map_smul, hu]

theorem projPQ_eq_zero_of_mem_other {m p q p' q' k : ℕ} (hpq : p + q = k) (_hpq' : p' + q' = k)
    (hne : (p, q) ≠ (p', q')) {α : CExtForm m k} (hα : α ∈ FormPQAt m p' q' k) :
    cExtFormCast hpq (projPQ m p q ((cExtFormCast hpq).symm α)) = 0 := by
  rw [projPQ_apply, map_sum, Finset.sum_eq_zero]
  intro pq _
  rw [map_smul]
  have hmem : cExtFormCast hpq (holoBasisVec m p q pq.1 pq.2) ∈ FormPQAt m p q k := by
    simp only [FormPQAt, dite_eq_left hpq]
    exact ⟨holoBasisVec m p q pq.1 pq.2, Submodule.subset_span ⟨pq, rfl⟩, rfl⟩
  have hz : ⟪holoBasisVec m p q pq.1 pq.2, (cExtFormCast hpq).symm α⟫_ℂ = 0 := by
    have h0 := formPQ_orthogonal hne hmem hα
    have h1 := (cExtFormCast hpq).inner_map_map (holoBasisVec m p q pq.1 pq.2)
      ((cExtFormCast hpq).symm α)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    exact h1.symm.trans h0
  rw [hz, zero_smul]

theorem projPQ_adjoint (m p q : ℕ) : (projPQ m p q).adjoint = projPQ m p q := by
  refine ContinuousLinearMap.ext fun α => ext_inner_left ℂ fun β => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, projPQ_apply, projPQ_apply, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]

theorem projPQ_idem (m p q : ℕ) : (projPQ m p q).comp (projPQ m p q) = projPQ m p q :=
  ContinuousLinearMap.ext fun α => projPQ_eq_self_of_mem (projPQ_mem m p q α)

/-- Completeness of the `(p, q)`-decomposition: `⨆_{p + q = k} Λ^{p,q} = ⊤`. -/
theorem formPQ_iSup_eq_top (m k : ℕ) :
    (⨆ p : Fin (k + 1), FormPQAt m p.1 (k - p.1) k) = ⊤ := by
  have : FiniteDimensional ℂ (CExtForm m k) := Complexify.finiteDimensional
  set S : Submodule ℂ (CExtForm m k) := ⨆ p : Fin (k + 1), FormPQAt m p.1 (k - p.1) k
  have hfin_ge : Module.finrank ℂ S ≥ (2 * m).choose k := by
    let b := fun (x : Σ p : Fin (k + 1), FormIdx m p.1 × FormIdx m (k - p.1)) =>
      cExtFormCast (show x.1.1 + (k - x.1.1) = k by omega)
        (holoBasisVec m x.1.1 (k - x.1.1) x.2.1 x.2.2)
    have horth : Orthonormal ℂ b := by
      rw [orthonormal_iff_ite]
      intro x y
      have h := holoBasisVec_inner (show x.1.1 + (k - x.1.1) = k by omega)
        (show y.1.1 + (k - y.1.1) = k by omega) x.2.1 x.2.2 y.2.1 y.2.2
      have heq : (x.2.1.val = y.2.1.val ∧ x.2.2.val = y.2.2.val) ↔ x = y := by
        constructor
        · rintro ⟨h1, h2⟩
          have hp : x.1 = y.1 := Fin.ext (by rw [← x.2.1.prop, ← y.2.1.prop, h1])
          cases x with | mk px vx =>
          cases y with | mk py vy =>
          simp only at hp h1 h2; subst hp
          exact congrArg (Sigma.mk px) (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
        · rintro rfl; exact ⟨rfl, rfl⟩
      simpa [b, heq] using h
    have hmem : ∀ x, b x ∈ S := fun x => by
      refine Submodule.mem_iSup_of_mem x.1 ?_
      simp only [FormPQAt, dite_eq_left (show x.1.1 + (k - x.1.1) = k by omega)]
      exact ⟨holoBasisVec m x.1.1 (k - x.1.1) x.2.1 x.2.2, Submodule.subset_span ⟨x.2, rfl⟩, rfl⟩
    have hli : LinearIndependent ℂ (fun x => (⟨b x, hmem x⟩ : S)) :=
      horth.linearIndependent.of_comp S.subtype
    have hcard : Fintype.card (Σ p : Fin (k + 1), FormIdx m p.1 × FormIdx m (k - p.1)) =
        (2 * m).choose k := by
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_prod, card_formIdx]
      have hv := Nat.add_choose_eq m m k
      rw [← two_mul] at hv
      rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * m.choose j)]
      rw [← Fin.sum_univ_eq_sum_range]
    calc Module.finrank ℂ S
        ≥ Fintype.card (Σ p : Fin (k + 1), FormIdx m p.1 × FormIdx m (k - p.1)) :=
          hli.fintype_card_le_finrank
      _ = (2 * m).choose k := hcard
  have hle : Module.finrank ℂ S ≤ Module.finrank ℂ (CExtForm m k) := Submodule.finrank_le S
  have heq : Module.finrank ℂ S = Module.finrank ℂ (CExtForm m k) := by
    rw [finrank_cExtForm] at hle ⊢; omega
  exact Submodule.eq_top_of_finrank_eq heq

/-- Resolution of the identity: `∑_{p + q = k} π^{p,q} = id`. -/
theorem sum_projPQ_eq_id (m k : ℕ) (α : CExtForm m k) :
    (∑ p : Fin (k + 1),
      cExtFormCast (show p.1 + (k - p.1) = k by omega)
        (projPQ m p.1 (k - p.1)
          ((cExtFormCast (show p.1 + (k - p.1) = k by omega)).symm α))) = α := by
  have htop := formPQ_iSup_eq_top m k
  have hmem : α ∈ ⨆ p : Fin (k + 1), FormPQAt m p.1 (k - p.1) k := by rw [htop]; trivial
  have hind : ∀ β : CExtForm m k, β ∈ (⨆ p : Fin (k + 1), FormPQAt m p.1 (k - p.1) k) →
      (∑ p : Fin (k + 1),
        cExtFormCast (show p.1 + (k - p.1) = k by omega)
          (projPQ m p.1 (k - p.1)
            ((cExtFormCast (show p.1 + (k - p.1) = k by omega)).symm β))) = β := by
    intro β hβ
    refine Submodule.iSup_induction (motive := fun β =>
      (∑ p : Fin (k + 1),
        cExtFormCast (show p.1 + (k - p.1) = k by omega)
          (projPQ m p.1 (k - p.1)
            ((cExtFormCast (show p.1 + (k - p.1) = k by omega)).symm β))) = β) _ hβ ?_ ?_ ?_
    · intro p₀ u hu
      rw [Finset.sum_eq_single p₀]
      · simp only [FormPQAt, dite_eq_left (show p₀.1 + (k - p₀.1) = k by omega),
          Submodule.mem_map] at hu
        rcases hu with ⟨u₀, hu₀, rfl⟩
        change cExtFormCast _ (projPQ m p₀.1 (k - p₀.1)
          ((cExtFormCast _).symm (cExtFormCast _ u₀))) = cExtFormCast _ u₀
        rw [LinearIsometryEquiv.symm_apply_apply, projPQ_eq_self_of_mem hu₀]
      · intro p _ hne
        exact projPQ_eq_zero_of_mem_other (show p.1 + (k - p.1) = k by omega)
          (show p₀.1 + (k - p₀.1) = k by omega)
          (fun heq => hne (Fin.ext (congrArg Prod.fst heq))) hu
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
    · intro u v hu hv
      simp only [map_add, Finset.sum_add_distrib, hu, hv]
  exact hind α hmem

/-- Conjugation maps `holoBasisVec m p q P Q` to `(-1)^{|P∩Q|} holoBasisVec m q p Q P`. -/
theorem cconj_holoBasisVec (m p q : ℕ) (P : FormIdx m p) (Q : FormIdx m q) :
    Complexify.cconj (holoBasisVec m p q P Q) =
      ((-1 : ℂ) ^ (P.val ∩ Q.val).card) •
        cExtFormCast (Nat.add_comm q p) (holoBasisVec m q p Q P) := by
  apply (cExtBasis m (p + q)).repr.injective; ext K
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cExtFormCast_repr, holoBasisVec_repr]
  have hcc : (cExtBasis m (p + q)).repr (Complexify.cconj (holoBasisVec m p q P Q)) K =
      conj ((cExtBasis m (p + q)).repr (holoBasisVec m p q P Q) K) := by
    rw [cExtBasis_repr_eq, cExtBasis_repr_eq]
    apply Complex.ext <;> simp [map_neg]
  rw [hcc, holoBasisVec_repr, map_prod]
  have hcard : ((-1 : ℂ) ^ (P.val ∩ Q.val).card) =
      ∏ a : Fin m, if a ∈ P.val ∧ a ∈ Q.val then (-1 : ℂ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2; ext a; simp [Finset.mem_inter]
  rw [hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases hP : a ∈ P.val <;> by_cases hQ : a ∈ Q.val <;>
    by_cases hX : xIdx a ∈ K.val <;> by_cases hY : yIdx a ∈ K.val <;>
    simp [slotCoeff, hP, hQ, hX, hY]

theorem cconj_mem_formPQ {m p q : ℕ} {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    cExtFormCast (Nat.add_comm p q) (Complexify.cconj α) ∈ FormPQ m q p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨⟨P, Q⟩, rfl⟩
    rw [cconj_holoBasisVec, map_smul]
    have hc : cExtFormCast (Nat.add_comm p q)
        (cExtFormCast (Nat.add_comm q p) (holoBasisVec m q p Q P)) = holoBasisVec m q p Q P := by
      rw [cExtFormCast_cExtFormCast]; exact cExtFormCast_refl _
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Q, P), rfl⟩)
  · simp
  · intro u v _ _ hu hv
    have hadd : Complexify.cconj (u + v) = Complexify.cconj u + Complexify.cconj v := by
      apply Complexify.ext <;> simp
    rw [hadd, map_add]; exact Submodule.add_mem _ hu hv
  · intro z u _ hu
    rw [Complexify.cconj_smul_complex, map_smul]; exact Submodule.smul_mem _ _ hu

end BotgeAnalysis2Lean.Kahler
