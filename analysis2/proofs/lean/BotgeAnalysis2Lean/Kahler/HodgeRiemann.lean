/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.HodgeRiemannSmooth

/-!
# Curved Hodge–Riemann Bilinear Relations & Hodge Index Theorem (Theorem 4.5)

Completes Part IV on `(𝕋^{2m}, J₀, g)` for every uniformly elliptic `ℤ^{2m}`-periodic smooth
Hermitian Kähler metric `g`:

* `constOneSmooth`, `curvedKahlerFormSmooth` (`ω_g = L_g(1)`), and `curvedKahlerVol` (`> 0`).
* `curvedHodgeRiemannForm_kahler_self`: `Q_g(ω_g, ω_g) = -m(m - 1) Vol_g < 0` for `2 ≤ m`.
* `curvedHodgeRiemannForm_kahler_primitive_orth`: `Q_g(ω_g, ᾱ) = 0` for `g`-primitive `(1,1)` `α`.
* `curvedHarmonic11Real`, `curvedPrimitive11HarmReal`, and exact orthogonal splitting
  `ℝ·ω_g ⊕ P^{1,1}_{g,ℝ}` giving signature `(1, m² - 1)` for `-Q_g`.
* **Theorem 4.5 (`thm_curved_hodge_riemann`)**: capstone bundle.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix ENNReal
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap MeasureTheory

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part 1: Constant 0-form, smooth Kähler form `ω_g`, and volume `Vol_g` -/

/-- Constant function `1` as a smooth complex `0`-form on `𝕋^{2m}`. -/
def constOneSmooth (m : ℕ) : ComplexSmoothForm m 0 :=
  ⟨fun _ => allSobolevConst (2 * m) 1, 0⟩

/-- Smooth curved Kähler form `ω_g = L_g(1) ∈ Ω²(𝕋^{2m})`. -/
def curvedKahlerFormSmooth {m : ℕ} (g : SmoothKahlerMetric m) : ComplexSmoothForm m 2 :=
  curvedSmoothL g 0 (constOneSmooth m)

/-- Riemannian volume `Vol_g = ∫_{𝕋^{2m}} 1 dV_g = ⟨1, 1⟩_{L²_g}` of `(𝕋^{2m}, g)`. -/
def curvedKahlerVol {m : ℕ} (g : SmoothKahlerMetric m) : ℝ :=
  (curvedSmoothInner g 0 (constOneSmooth m) (constOneSmooth m)).re

theorem constOneSmooth_ne_zero (m : ℕ) : constOneSmooth m ≠ 0 := by
  intro h
  let I₀ : FormIdx (2 * m) 0 := ⟨∅, rfl⟩
  have h1 := congrArg (fun ω : ComplexSmoothForm m 0 => ((ω.re I₀).atLevel 0).coeff 0) h
  have hc : ((allSobolevConst (2 * m) 1).atLevel 0).coeff 0 = 1 := by
    simp [allSobolevConst_coeff]
  change ((allSobolevConst (2 * m) 1).atLevel 0).coeff 0 = 0 at h1
  rw [hc] at h1
  exact one_ne_zero h1

theorem constOneSmooth_mem_formPQ (m : ℕ) : constOneSmooth m ∈ SmoothFormPQ m 0 0 := fun _ => by
  have h0 : FormPQ m 0 0 = ⊤ := by
    apply Submodule.eq_top_iff'.mpr; intro α
    let I₀ : FormIdx (2 * m) 0 := ⟨∅, rfl⟩
    let J₀ : FormIdx m 0 := ⟨∅, rfl⟩
    have hsp : α = (cExtBasis m 0).repr α I₀ • holoBasisVec m 0 0 J₀ J₀ := by
      apply (cExtBasis m 0).repr.injective; ext K
      have hK : K = I₀ := Subtype.ext (Finset.card_eq_zero.mp K.prop)
      subst hK
      have hrep := holoBasisVec_repr m 0 0 J₀ J₀ I₀
      rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hrep]
      have hprod : ∏ a : Fin m, slotCoeff (decide (a ∈ J₀.val)) (decide (a ∈ J₀.val))
          (decide (xIdx a ∈ I₀.val)) (decide (yIdx a ∈ I₀.val)) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [I₀, J₀, slotCoeff]
      rw [hprod, mul_one]
    rw [hsp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(J₀, J₀), rfl⟩)
  rw [h0]; exact Submodule.mem_top

private theorem complexSmoothCoeff_constOne {m : ℕ} (ν : Freq (2 * m)) :
    complexSmoothCoeff (constOneSmooth m) ν =
      if ν = 0 then cExtBasis m 0 ⟨∅, rfl⟩ else 0 := by
  apply (cExtBasis m 0).repr.injective; ext I
  have hI : I = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp I.prop)
  subst hI
  rw [complexSmoothCoeff, complexSobolevCoeff_repr]
  change ((allSobolevConst (2 * m) 1).atLevel 0).coeff ν + Complex.I * 0 = _
  rw [allSobolevConst_coeff]
  by_cases hν : ν = 0
  · subst hν; simp only [ite_true, mul_zero, add_zero, Complex.ofReal_one]
    rw [(cExtBasis m 0).repr_self]; simp
  · simp [hν]

theorem constOneSmooth_mem_harmonic {m : ℕ} (g : SmoothKahlerMetric m) :
    constOneSmooth m ∈ curvedComplexHarmonic g 0 := by
  rw [mem_curvedComplexHarmonic_iff_d_zero]
  refine complexSmoothCoeff_ext fun ν => ?_
  rw [cSmoothD_coeff, complexSmoothCoeff_zero, complexSmoothCoeff_constOne]
  by_cases hν : ν = 0
  · subst hν; simp [dSymbol]
  · simp [hν]

theorem curvedKahlerFormSmooth_mem_harmonic {m : ℕ} (g : SmoothKahlerMetric m) :
    curvedKahlerFormSmooth g ∈ curvedComplexHarmonic g 2 := by
  change curvedSmoothLaplacian g 2 (curvedSmoothL g 0 (constOneSmooth m)) = 0
  rw [curvedSmoothLaplacian_comm_L, constOneSmooth_mem_harmonic g, map_zero]

theorem curvedKahlerFormSmooth_mem_formPQ {m : ℕ} (g : SmoothKahlerMetric m) :
    curvedKahlerFormSmooth g ∈ SmoothFormPQ m 1 1 := by
  have h := curvedSmoothL_mem_formPQ g (constOneSmooth_mem_formPQ m)
  intro ν
  have hν := h ν
  rw [liftCExtSmooth_coeff] at hν
  change cExtFormCast (rfl : 2 = 2) _ ∈ FormPQ m 1 1 at hν
  rwa [cExtFormCast_refl] at hν

theorem curvedKahlerVol_pos {m : ℕ} (g : SmoothKahlerMetric m) : 0 < curvedKahlerVol g := by
  have h := curvedHodgeRiemannForm_primitive_pos g (p := 0) (q := 0) (by omega)
    (constOneSmooth_mem_formPQ m) (fun _ hk => by omega)
  have h0 := h.2.mpr (constOneSmooth_ne_zero m)
  rw [curvedHodgeRiemannForm_primitive_eq_inner g (by omega) (constOneSmooth_mem_formPQ m)
    (fun _ hk => by omega)] at h0
  exact h0

theorem curvedKahlerFormSmooth_cconj {m : ℕ} (g : SmoothKahlerMetric m) :
    Complexify.cconj (curvedKahlerFormSmooth g) = curvedKahlerFormSmooth g :=
  Complexify.ext rfl (by
    change -(smoothMatOp (curvedLefschetzSmooth g 0) 0) = smoothMatOp (curvedLefschetzSmooth g 0) 0
    rw [map_zero, neg_zero])

theorem curvedKahlerFormSmooth_ne_zero {m : ℕ} (g : SmoothKahlerMetric m) (hm : 1 ≤ m) :
    curvedKahlerFormSmooth g ≠ 0 := by
  intro h
  have h1 := congrArg (curvedSmoothLambda g 0) h
  rw [curvedKahlerFormSmooth, curvedSmoothLambda_L_zero, map_zero] at h1
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact constOneSmooth_ne_zero m ((smul_eq_zero.mp h1).resolve_left hm0)

private theorem curvedSmoothInner_constOne_eq_vol {m : ℕ} (g : SmoothKahlerMetric m) :
    curvedSmoothInner g 0 (constOneSmooth m) (constOneSmooth m) = (curvedKahlerVol g : ℂ) := by
  rw [curvedKahlerVol, curvedSmoothInner_eq_curvedL2, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem curvedSmoothInner_kahler_self {m : ℕ} (g : SmoothKahlerMetric m) :
    curvedSmoothInner g 2 (curvedKahlerFormSmooth g) (curvedKahlerFormSmooth g) =
      ((m : ℕ) : ℂ) * (curvedKahlerVol g : ℂ) := by
  rw [curvedKahlerFormSmooth, ← curvedSmoothLambda_adjoint, curvedSmoothLambda_L_zero,
    curvedSmoothInner_eq_curvedL2, map_smul, inner_smul_left, Complex.conj_natCast,
    ← curvedSmoothInner_eq_curvedL2, curvedSmoothInner_constOne_eq_vol]

/-! ### Part 2: Pointwise wedge identity for `curvedLefschetzMatrix` & `Q_g(ω_g, ω_g)` -/

private theorem curvedWedgeIntegral_smul_right' {m k : ℕ} (hk : k ≤ 2 * m) (c : ℂ)
    (α : ComplexSmoothForm m k) (β : ComplexSmoothForm m (2 * m - k)) :
    curvedWedgeIntegral hk α (c • β) = c * curvedWedgeIntegral hk α β := by
  unfold curvedWedgeIntegral
  have h1 : cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) (c • β) =
      conj c • cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) β :=
    map_smulₛₗ _ c β
  have h2 : complexSmoothToL2 m k
      (liftCExtSmooth
        (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
          ).toLinearIsometry.toContinuousLinearMap
        (conj c • cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) β)) =
      conj c • complexSmoothToL2 m k
        (liftCExtSmooth
          (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
            ).toLinearIsometry.toContinuousLinearMap
          (cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) β)) := by
    rw [show liftCExtSmooth
        (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
          ).toLinearIsometry.toContinuousLinearMap
        (conj c • cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) β) =
      conj c • liftCExtSmooth
        (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
          ).toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) β) from map_smul _ _ _]
    exact map_smul (complexSmoothToL2 m k) _ _
  have hsign_s : ∀ (x : ComplexL2Form m k),
      ⟪((-1 : ℂ) ^ (k * (2 * m - k))) • (conj c • x), complexSmoothToL2 m k α⟫_ℂ =
        c * ⟪((-1 : ℂ) ^ (k * (2 * m - k))) • x, complexSmoothToL2 m k α⟫_ℂ := fun x => by
    rw [smul_comm, inner_smul_left, Complex.conj_conj]
  rw [h1]
  have h2' := congrArg (fun x =>
    ⟪((-1 : ℂ) ^ (k * (2 * m - k))) • x, complexSmoothToL2 m k α⟫_ℂ) h2
  exact h2'.trans (hsign_s _)

private theorem wedgePairSign_singleton {n : ℕ} (j : Fin n) (B : Finset (Fin n)) :
    wedgePairSign ({j} : Finset (Fin n)) B = wedgeSign j B := by
  simp [wedgePairSign, wedgeSign, shuffleInv]

private theorem wedgeForm_unit_repr {n k : ℕ} (j : Fin n) (v : ExtForm n k)
    (J : FormIdx n (1 + k)) :
    (extBasis n (1 + k)).repr
      (wedgeForm n 1 k (extBasis n 1 ⟨{j}, Finset.card_singleton j⟩) v) J =
    if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) * (extBasis n k).repr v
        ⟨J.val.erase j, by
          have hc : J.val.card = 1 + k := J.prop
          change (J.val.erase j).card = k
          rw [Finset.card_erase_of_mem hj, hc]; omega⟩
    else 0 := by
  conv_lhs => rw [← (extBasis n k).sum_repr v]
  rw [map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hj : j ∈ J.val
  · let K₀ : FormIdx n k :=
      ⟨J.val.erase j, by
        have hc : J.val.card = 1 + k := J.prop
        change (J.val.erase j).card = k
        rw [Finset.card_erase_of_mem hj, hc]; omega⟩
    rw [dite_eq_left hj, Finset.sum_eq_single K₀]
    · rw [map_smul, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        wedgeForm_basis,
        dite_eq_left (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)),
        map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have he : unionIdx ⟨{j}, Finset.card_singleton j⟩ K₀
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)) = J := by
        apply Subtype.ext; change {j} ∪ J.val.erase j = J.val
        rw [Finset.singleton_union, Finset.insert_erase hj]
      rw [he, wedgePairSign_singleton, OrthonormalBasis.repr_self]
      have hK0val : K₀.val = J.val.erase j := rfl
      have hself : (EuclideanSpace.single J (1 : ℝ) :
          EuclideanSpace ℝ (FormIdx n (1 + k))).ofLp J = 1 := by
        simp [EuclideanSpace.single]
      rw [hK0val, hself, mul_one, mul_comm]
    · intro K _ hK
      rw [map_smul, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, wedgeForm_basis]
      by_cases hd : Disjoint ({j} : Finset (Fin n)) K.val
      · rw [dite_eq_left hd, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          OrthonormalBasis.repr_self]
        have hne : unionIdx ⟨{j}, Finset.card_singleton j⟩ K hd ≠ J :=
          fun heq => hK (Subtype.ext (by
            have hjK : j ∉ K.val := Finset.disjoint_singleton_left.mp hd
            have hval : {j} ∪ K.val = J.val := congrArg Subtype.val heq
            change K.val = J.val.erase j
            rw [← hval, Finset.singleton_union, Finset.erase_insert hjK]))
        simp [hne.symm]
      · rw [dite_eq_right hd, map_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun K _ => ?_
    rw [map_smul, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, wedgeForm_basis]
    by_cases hd : Disjoint ({j} : Finset (Fin n)) K.val
    · rw [dite_eq_left hd, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        OrthonormalBasis.repr_self]
      have hne : unionIdx ⟨{j}, Finset.card_singleton j⟩ K hd ≠ J := fun heq => hj (by
        have hval : {j} ∪ K.val = J.val := congrArg Subtype.val heq
        rw [← hval]; exact Finset.mem_union_left _ (Finset.mem_singleton_self j))
      simp [hne.symm]
    · rw [dite_eq_right hd, map_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero]

private theorem wedge_eq_cWedgeUnit {m k : ℕ} (j : Fin (2 * m)) (β : CExtForm m k) :
    cWedge m 1 k (cExtBasis m 1 ⟨{j}, Finset.card_singleton j⟩) β =
      cExtFormCast (show k + 1 = 1 + k by omega) (cWedgeUnit m k j β) := by
  apply (cExtBasis m (1 + k)).repr.injective; ext J
  have h1 : (cExtBasis m 1 ⟨{j}, Finset.card_singleton j⟩) =
      Complexify.mk (extBasis (2 * m) 1 ⟨{j}, Finset.card_singleton j⟩) 0 := by
    apply (cExtBasis m 1).repr.injective; ext K
    rw [OrthonormalBasis.repr_self, cExtBasis_repr_eq,
      show (Complexify.mk (extBasis (2 * m) 1 ⟨{j}, Finset.card_singleton j⟩) 0).re =
        extBasis (2 * m) 1 ⟨{j}, Finset.card_singleton j⟩ from rfl,
      show (Complexify.mk (extBasis (2 * m) 1 ⟨{j}, Finset.card_singleton j⟩) 0).im = 0 from rfl,
      OrthonormalBasis.repr_self, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
    change (EuclideanSpace.single ⟨{j}, Finset.card_singleton j⟩ (1 : ℂ)).ofLp K = _
    by_cases hK : K = ⟨{j}, Finset.card_singleton j⟩
    · subst hK; apply Complex.ext <;> simp [EuclideanSpace.single]
    · apply Complex.ext <;> simp [EuclideanSpace.single, hK]
  rw [h1, cExtBasis_repr_eq, cExtFormCast_repr, cWedgeUnit_repr]
  have hre : (cWedge m 1 k (Complexify.mk (extBasis (2 * m) 1 ⟨{j}, Finset.card_singleton j⟩) 0)
      β).re = wedgeForm (2 * m) 1 k (extBasis (2 * m) 1 ⟨{j}, Finset.card_singleton j⟩) β.re := by
    simp [cWedge, map_zero]
  have him : (cWedge m 1 k (Complexify.mk (extBasis (2 * m) 1 ⟨{j}, Finset.card_singleton j⟩) 0)
      β).im = wedgeForm (2 * m) 1 k (extBasis (2 * m) 1 ⟨{j}, Finset.card_singleton j⟩) β.im := by
    simp [cWedge, map_zero]
  rw [hre, him, wedgeForm_unit_repr j β.re J, wedgeForm_unit_repr j β.im J]
  by_cases hj : j ∈ J.val
  · simp only [dite_eq_left hj, cExtBasis_repr_eq, eraseIdx]
    apply Complex.ext <;> simp
  · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj]
    apply Complex.ext <;> simp

private theorem wedge_curvedKahler_pointwise {m k : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (γ : CExtForm m k) :
    cWedge m 2 k (cMatrixOp (curvedLefschetzMatrix 0 A) (cExtBasis m 0 ⟨∅, rfl⟩)) γ =
      cExtFormCast (show k + 2 = 2 + k by omega) (cMatrixOp (curvedLefschetzMatrix k A) γ) := by
  have h1 : ∀ (j : ℕ) (v : CExtForm m j),
      cMatrixOp (curvedLefschetzMatrix j A) v =
        (1 / 2 : ℂ) • ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
          (((J0 m)ᵀ * A) a b : ℂ) • cWedgeUnit m (j + 1) a (cWedgeUnit m j b v) := fun j v => by
    apply (cExtBasis m (j + 2)).repr.injective; ext I
    rw [cMatrixOp_repr, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [curvedLefschetzMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, wedgeUnitMatrix_mul_cExt]
    rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by push_cast; ring
  have hcast_w : ∀ {a b : ℕ} (he : a = b) (u : CExtForm m a) (v : CExtForm m k),
      cWedge m b k (cExtFormCast he u) v =
        cExtFormCast (show a + k = b + k by omega) (cWedge m a k u v) := by
    intro _ _ he _ _; subst he; rfl
  have hcast_w2 : ∀ {a b : ℕ} (he : a = b) (u : CExtForm m 1) (v : CExtForm m a),
      cWedge m 1 b u (cExtFormCast he v) =
        cExtFormCast (show 1 + a = 1 + b by omega) (cWedge m 1 a u v) := by
    intro _ _ he _ _; subst he; rfl
  have hcast_wu : ∀ {a b : ℕ} (he : a = b) (j : Fin (2 * m)) (v : CExtForm m a),
      cWedgeUnit m b j (cExtFormCast he v) =
        cExtFormCast (show a + 1 = b + 1 by omega) (cWedgeUnit m a j v) := by
    intro _ _ he _ _; subst he; rfl
  have hunit1 : ∀ b : Fin (2 * m),
      cWedgeUnit m 0 b (cExtBasis m 0 ⟨∅, rfl⟩) = cExtBasis m 1 ⟨{b}, Finset.card_singleton b⟩ :=
    fun b => by
      apply (cExtBasis m 1).repr.injective; ext J
      rw [cWedgeUnit_repr]
      by_cases hb : b ∈ J.val
      · rw [dite_eq_left hb]
        have hJ : J = ⟨{b}, Finset.card_singleton b⟩ := by
          apply Subtype.ext; have hc : J.val.card = 1 := J.prop
          exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hb, fun x hx => by
            by_contra hne
            have : 2 ≤ J.val.card := by
              have hs : ({x, b} : Finset _) ⊆ J.val := by
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> assumption
              simpa [Finset.card_pair hne] using Finset.card_le_card hs
            omega⟩
        subst hJ
        have hI : eraseIdx ⟨{b}, Finset.card_singleton b⟩ b hb = ⟨∅, rfl⟩ := by
          apply Subtype.ext; simp [eraseIdx]
        rw [hI, (cExtBasis m 0).repr_self, (cExtBasis m 1).repr_self]
        simp [wedgeSign]
      · rw [dite_eq_right hb]
        have hne : J ≠ ⟨{b}, Finset.card_singleton b⟩ := fun he => hb (by rw [he]; simp)
        rw [(cExtBasis m 1).repr_self]; simp [hne.symm]
  rw [h1 0, h1 k]
  simp only [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have h11 : cWedge m 1 1 (cExtBasis m 1 ⟨{a}, Finset.card_singleton a⟩)
      (cExtBasis m 1 ⟨{b}, Finset.card_singleton b⟩) =
      cWedgeUnit m 1 a (cExtBasis m 1 ⟨{b}, Finset.card_singleton b⟩) := by
    rw [wedge_eq_cWedgeUnit a _, cExtFormCast_refl]
  rw [hunit1 b, ← h11]
  have hw2 : ∀ (u : CExtForm m 1) (v : CExtForm m k),
      cWedge m 1 (k + 1) u (cExtFormCast (show 1 + k = k + 1 by omega) (cWedge m 1 k
        (cExtBasis m 1 ⟨{b}, Finset.card_singleton b⟩) v)) =
      cExtFormCast (show 1 + (1 + k) = 1 + (k + 1) by omega)
        (cWedge m 1 (1 + k) u (cWedge m 1 k
          (cExtBasis m 1 ⟨{b}, Finset.card_singleton b⟩) v)) :=
    fun u v => hcast_w2 (show 1 + k = k + 1 by omega) u _
  have hassoc := cWedge_assoc (m := m) (p := 1) (q := 1) (r := k)
    (cExtBasis m 1 ⟨{a}, Finset.card_singleton a⟩)
    (cExtBasis m 1 ⟨{b}, Finset.card_singleton b⟩) γ
  rw [hassoc, wedge_eq_cWedgeUnit b γ]
  congr 1
  rw [hcast_w2 (show k + 1 = 1 + k by omega) _ _, wedge_eq_cWedgeUnit a _]
  simp only [cExtFormCast_cExtFormCast]

private theorem curvedSmoothIterL_shift {m : ℕ} (g : SmoothKahlerMetric m) (r : ℕ) :
    liftCExtSmooth (cExtFormCast (show 2 + 2 * r = 0 + 2 * (r + 1) by omega)
        ).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothIterL g 2 r (curvedSmoothL g 0 (constOneSmooth m))) =
      curvedSmoothIterL g 0 (r + 1) (constOneSmooth m) := by
  induction r with
  | zero =>
    exact complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]; rfl
  | succ r ih =>
    have hcomm : ∀ {a b : ℕ} (he : a = b) (x : ComplexSmoothForm m a),
        curvedSmoothL g b (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap
          x) =
        liftCExtSmooth (cExtFormCast (show a + 2 = b + 2 by omega)
          ).toLinearIsometry.toContinuousLinearMap (curvedSmoothL g a x) := by
      intro _ _ he _; subst he
      have hs : ∀ {c : ℕ} (y : ComplexSmoothForm m c),
          liftCExtSmooth (cExtFormCast (rfl : c = c)).toLinearIsometry.toContinuousLinearMap y =
            y := fun y => complexSmoothCoeff_ext fun ν => by
              simp [liftCExtSmooth_coeff, cExtFormCast_refl]
      rw [hs, hs]
    rw [curvedSmoothIterL_succ, ← hcomm (show 2 + 2 * r = 0 + 2 * (r + 1) by omega), ih,
      curvedSmoothIterL_succ]
    refine complexSmoothCoeff_ext fun ν => ?_
    rfl

private theorem hrToTorusVal_constOne (m : ℕ) :
    hrToTorusVal (complexSmoothToL2 m 0 (constOneSmooth m))
      =ᵐ[torusMeasure (2 * m)] fun _ => cExtBasis m 0 ⟨∅, rfl⟩ := by
  let c0 : ComplexL2Form m 0 := complexSmoothToL2 m 0 (constOneSmooth m)
  have hre_eq : formToTorusLp c0.re ⟨∅, rfl⟩ =
      Lp.const 2 (torusMeasure (2 * m)) (1 : ℝ) := by
    apply (torusL2Equiv (2 * m)).injective
    rw [formToTorusLp, LinearIsometryEquiv.apply_symm_apply]
    ext ν
    have h1 : ((c0.re.ofLp ⟨∅, rfl⟩).coeff ν) = if ν = 0 then (1 : ℂ) else 0 := by
      change ((allSobolevConst (2 * m) 1).atLevel 0).coeff ν = _
      exact allSobolevConst_coeff (2 * m) 1 0 ν
    rw [h1, torusL2Equiv_coeff, torusFourierCoeff]
    calc (if ν = 0 then (1 : ℂ) else 0)
        = ∫ t, UnitAddTorus.mFourier (-ν) t • (1 : ℂ) ∂(torusMeasure (2 * m)) := by
          have hb : (torusFourierBasis (2 * m)).repr
              (Lp.const 2 (torusMeasure (2 * m)) (1 : ℂ)) ν = if ν = 0 then (1 : ℂ) else 0 := by
            have h0 : Lp.const 2 (torusMeasure (2 * m)) (1 : ℂ) =
                torusFourierBasis (2 * m) 0 := by
              have hc : (torusFourierBasis (2 * m) 0 : UnitAddTorus (Fin (2 * m)) → ℂ)
                  =ᵐ[torusMeasure (2 * m)] fun _ => (1 : ℂ) := by
                rw [coe_torusFourierBasis]
                filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ)
                  (torusMeasure (2 * m)) (UnitAddTorus.mFourier (0 : Freq (2 * m)))] with t ht
                change (ContinuousMap.toLp 2 (torusMeasure (2 * m)) ℂ
                  (UnitAddTorus.mFourier (0 : Freq (2 * m)))) t = 1
                rw [ht, UnitAddTorus.mFourier_zero]; rfl
              exact Lp.ext ((Lp.coeFn_const 2 (torusMeasure (2 * m)) (1 : ℂ)).trans hc.symm)
            rw [h0, HilbertBasis.repr_self]
            by_cases hν : ν = 0
            · subst hν; simp
            · simp [hν]
          rw [← hb, torusFourierBasis_repr, torusFourierCoeff]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_const 2 (torusMeasure (2 * m)) (1 : ℂ)] with t ht
          simp
      _ = ∫ t, UnitAddTorus.mFourier (-ν) t •
            (Complex.ofRealCLM.compLp (Lp.const 2 (torusMeasure (2 * m)) (1 : ℝ)) t)
            ∂(torusMeasure (2 * m)) := by
          refine integral_congr_ae ?_
          filter_upwards [Complex.ofRealCLM.coeFn_compLp
              (Lp.const 2 (torusMeasure (2 * m)) (1 : ℝ)),
            Lp.coeFn_const 2 (torusMeasure (2 * m)) (1 : ℝ)] with t h1t h2t
          rw [h1t, h2t]; simp
  have hre : (formToTorusLp c0.re ⟨∅, rfl⟩ : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] fun _ => (1 : ℝ) := by
    rw [hre_eq]; exact Lp.coeFn_const 2 (torusMeasure (2 * m)) (1 : ℝ)
  have him : (formToTorusLp c0.im ⟨∅, rfl⟩ : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] 0 := by
    change ((torusL2Equiv (2 * m)).symm 0 : UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] 0
    rw [map_zero]; exact Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))
  filter_upwards [hre, him] with t hr hi
  apply (cExtBasis m 0).repr.injective; ext I
  have hI : I = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp I.prop)
  subst hI
  rw [hrToTorusVal_repr, hr, hi, (cExtBasis m 0).repr_self]; simp

private theorem hrToTorusVal_cSmoothBarStarFlat {m k : ℕ} (hk : k ≤ 2 * m)
    (u : ComplexSmoothForm m k) :
    hrToTorusVal (complexSmoothToL2 m (2 * m - k) (cSmoothBarStarFlat hk u))
      =ᵐ[torusMeasure (2 * m)] fun t =>
        barHodgeStar hk (hrToTorusVal (complexSmoothToL2 m k u) t) := by
  let hsum : k + (2 * m - k) = 2 * m := Nat.add_sub_of_le hk
  have hre : ∀ I : FormIdx (2 * m) (2 * m - k),
      (formToTorusLp (complexSmoothToL2 m (2 * m - k) (cSmoothBarStarFlat hk u)).re I :
        UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[torusMeasure (2 * m)] fun t =>
        hodgeSign I.valᶜ * formToTorusLp (complexSmoothToL2 m k u).re
          ((complIdx hsum).symm I) t := fun I => by
    have h1 : (complexSmoothToL2 m (2 * m - k) (cSmoothBarStarFlat hk u)).re.ofLp I =
        hodgeSign I.valᶜ • (complexSmoothToL2 m k u).re.ofLp ((complIdx hsum).symm I) := by
      ext ν
      simp only [cSmoothBarStarFlat_apply, smoothHodgeStarPair, SobolevScalar.smul_coeff]
      rfl
    change ((torusL2Equiv (2 * m)).symm _ : UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] _
    rw [h1, map_smul]; exact Lp.coeFn_smul _ _
  have him : ∀ I : FormIdx (2 * m) (2 * m - k),
      (formToTorusLp (complexSmoothToL2 m (2 * m - k) (cSmoothBarStarFlat hk u)).im I :
        UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[torusMeasure (2 * m)] fun t =>
        -(hodgeSign I.valᶜ * formToTorusLp (complexSmoothToL2 m k u).im
          ((complIdx hsum).symm I) t) := fun I => by
    have h1 : (complexSmoothToL2 m (2 * m - k) (cSmoothBarStarFlat hk u)).im.ofLp I =
        -(hodgeSign I.valᶜ • (complexSmoothToL2 m k u).im.ofLp ((complIdx hsum).symm I)) := by
      ext ν
      simp only [cSmoothBarStarFlat_apply, smoothHodgeStarPair, SobolevScalar.neg_coeff,
        SobolevScalar.smul_coeff]
      rfl
    change ((torusL2Equiv (2 * m)).symm _ : UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] _
    rw [h1, map_neg, map_smul]
    let fLp := (torusL2Equiv (2 * m)).symm
      ((complexSmoothToL2 m k u).im.ofLp ((complIdx hsum).symm I))
    filter_upwards [Lp.coeFn_neg (hodgeSign I.valᶜ • fLp),
      Lp.coeFn_smul (hodgeSign I.valᶜ) fLp] with t hn hs
    rw [hn, Pi.neg_apply, hs, Pi.smul_apply, smul_eq_mul]; rfl
  have hstar_repr : ∀ (v : ExtForm (2 * m) k) (I : FormIdx (2 * m) (2 * m - k)),
      (extBasis (2 * m) (2 * m - k)).repr (hodgeStarPair hsum v) I =
        hodgeSign I.valᶜ * (extBasis (2 * m) k).repr v ((complIdx hsum).symm I) := fun v I => by
    have hs : hodgeStarPair hsum v =
        ∑ J, (extBasis (2 * m) k).repr v J •
          (hodgeSign J.val • extBasis (2 * m) (2 * m - k) (complIdx hsum J)) := by
      conv_lhs => rw [← (extBasis (2 * m) k).sum_repr v]
      change hodgeStarLM hsum _ = _
      rw [map_sum]; exact Finset.sum_congr rfl fun J _ => by rw [map_smul, hodgeStarLM_basis]
    rw [hs, map_sum, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single ((complIdx hsum).symm I)]
    · rw [map_smul, map_smul, Equiv.apply_symm_apply, OrthonormalBasis.repr_self]
      have hval : ((complIdx hsum).symm I).val = I.valᶜ := by
        have := congrArg Subtype.val ((complIdx hsum).apply_symm_apply I)
        exact (compl_eq_comm.mp (by rw [← this]; rfl)).symm
      simp [hval, mul_comm]
    · intro J _ hJ
      rw [map_smul, map_smul, OrthonormalBasis.repr_self]
      have hne : I ≠ complIdx hsum J :=
        fun he => hJ ((complIdx hsum).symm_apply_eq.mpr he).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  filter_upwards [ae_all_iff.mpr hre, ae_all_iff.mpr him] with t hrt hit
  apply (cExtBasis m (2 * m - k)).repr.injective; ext I
  rw [hrToTorusVal_repr, hrt I, hit I, cExtBasis_repr_eq]
  have hr_eq : (extBasis (2 * m) k).repr (hrToTorusVal (complexSmoothToL2 m k u) t).re
      ((complIdx hsum).symm I) =
      formToTorusLp (complexSmoothToL2 m k u).re ((complIdx hsum).symm I) t := by
    have h := congrArg Complex.re (hrToTorusVal_repr (complexSmoothToL2 m k u) t
      ((complIdx hsum).symm I))
    rw [cExtBasis_repr_eq] at h
    simpa using h
  have hi_eq : (extBasis (2 * m) k).repr (hrToTorusVal (complexSmoothToL2 m k u) t).im
      ((complIdx hsum).symm I) =
      formToTorusLp (complexSmoothToL2 m k u).im ((complIdx hsum).symm I) t := by
    have h := congrArg Complex.im (hrToTorusVal_repr (complexSmoothToL2 m k u) t
      ((complIdx hsum).symm I))
    rw [cExtBasis_repr_eq] at h
    simpa using h
  have hre_bs : (barHodgeStar hk (hrToTorusVal (complexSmoothToL2 m k u) t)).re =
      hodgeStarPair hsum (hrToTorusVal (complexSmoothToL2 m k u) t).re := by
    rw [barHodgeStar_apply]; rfl
  have him_bs : (barHodgeStar hk (hrToTorusVal (complexSmoothToL2 m k u) t)).im =
      -(hodgeStarPair hsum (hrToTorusVal (complexSmoothToL2 m k u) t).im) := by
    rw [barHodgeStar_apply]; rfl
  rw [hre_bs, him_bs, map_neg, WithLp.ofLp_neg, Pi.neg_apply, hstar_repr, hstar_repr,
    hr_eq, hi_eq]
  apply Complex.ext <;> simp

private theorem curvedSmoothIterL_zero_step {m : ℕ} (g : SmoothKahlerMetric m) (hm : 1 ≤ m) :
    curvedSmoothIterL g 0 m (constOneSmooth m) =
      liftCExtSmooth (cExtFormCast (show 0 + 2 * (m - 1) + 2 = 0 + 2 * m by omega)
        ).toLinearIsometry.toContinuousLinearMap
        (curvedSmoothL g (0 + 2 * (m - 1))
          (curvedSmoothIterL g 0 (m - 1) (constOneSmooth m))) := by
  cases m with
  | zero => omega
  | succ r =>
    rw [curvedSmoothIterL_succ]
    refine complexSmoothCoeff_ext fun ν => ?_
    rw [liftCExtSmooth_coeff]
    exact (cExtFormCast_refl _).symm

private theorem hrToTorusVal_cast_barStar_cast {m a b c : ℕ}
    (hab : a = b) (hb : b ≤ 2 * m) (hbc : 2 * m - b = c) (u : ComplexSmoothForm m a) :
    hrToTorusVal (complexSmoothToL2 m c
      (liftCExtSmooth (cExtFormCast hbc).toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat hb
          (liftCExtSmooth (cExtFormCast hab).toLinearIsometry.toContinuousLinearMap u))))
      =ᵐ[torusMeasure (2 * m)] fun t =>
        cExtFormCast hbc (barHodgeStar hb
          (cExtFormCast hab (hrToTorusVal (complexSmoothToL2 m a u) t))) := by
  let cl : CExtForm m a ≃ₗᵢ[ℂ] CExtForm m b := cExtFormCast hab
  let cb : CExtForm m (2 * m - b) ≃ₗᵢ[ℂ] CExtForm m c := cExtFormCast hbc
  filter_upwards [
    hrToTorusVal_liftCExtL2 cl.toLinearIsometry.toContinuousLinearMap (complexSmoothToL2 m a u),
    hrToTorusVal_cSmoothBarStarFlat hb
      (liftCExtSmooth cl.toLinearIsometry.toContinuousLinearMap u),
    hrToTorusVal_liftCExtL2 cb.toLinearIsometry.toContinuousLinearMap
      (complexSmoothToL2 m (2 * m - b)
        (cSmoothBarStarFlat hb
          (liftCExtSmooth cl.toLinearIsometry.toContinuousLinearMap u)))] with t h1 h2 h3
  rw [← hrLiftCExtL2_smooth, h3, h2, ← hrLiftCExtL2_smooth, h1]
  rfl

private theorem hrToTorusVal_iterL_step_ae {m : ℕ} (g : SmoothKahlerMetric m) (hm : 1 ≤ m) :
    hrToTorusVal (complexSmoothToL2 m (0 + 2 * m) (curvedSmoothIterL g 0 m (constOneSmooth m)))
      =ᵐ[torusMeasure (2 * m)] fun t =>
        cExtFormCast (show 0 + 2 * (m - 1) + 2 = 0 + 2 * m by omega)
          (cMatrixOp (curvedLefschetzMatrix (0 + 2 * (m - 1))
            (g.g (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1)))
            (hrToTorusVal (complexSmoothToL2 m (0 + 2 * (m - 1))
              (curvedSmoothIterL g 0 (m - 1) (constOneSmooth m))) t)) := by
  let cs : CExtForm m (0 + 2 * (m - 1) + 2) ≃ₗᵢ[ℂ] CExtForm m (0 + 2 * m) :=
    cExtFormCast (show 0 + 2 * (m - 1) + 2 = 0 + 2 * m by omega)
  let γs := curvedSmoothIterL g 0 (m - 1) (constOneSmooth m)
  have hstep := curvedSmoothIterL_zero_step g hm
  filter_upwards [
    hrToTorusVal_liftCExtL2 cs.toLinearIsometry.toContinuousLinearMap
      (complexSmoothToL2 m (0 + 2 * (m - 1) + 2) (curvedSmoothL g (0 + 2 * (m - 1)) γs)),
    hrToTorusVal_cSmoothMatOp (curvedLefschetzSmooth g (0 + 2 * (m - 1))) γs] with t h1 h2
  rw [hstep, ← hrLiftCExtL2_smooth, h1]
  change cs (hrToTorusVal (complexSmoothToL2 m (0 + 2 * (m - 1) + 2)
    (curvedSmoothL g (0 + 2 * (m - 1)) γs)) t) = _
  rw [curvedSmoothL, h2]
  rfl

private theorem cWedge_unit0_left {m k : ℕ} (x : CExtForm m k) :
    cWedge m 0 k (cExtBasis m 0 ⟨∅, rfl⟩) x =
      cExtFormCast (show k = 0 + k by omega) x := by
  have hxb : ∀ I : FormIdx (2 * m) k,
      cWedge m 0 k (cExtBasis m 0 ⟨∅, rfl⟩) (cExtBasis m k I) =
        cExtFormCast (show k = 0 + k by omega) (cExtBasis m k I) := fun I => by
    let I₀ : FormIdx (2 * m) 0 := ⟨∅, rfl⟩
    have hre : (cWedge m 0 k (cExtBasis m 0 I₀) (cExtBasis m k I)).re =
        wedgeForm (2 * m) 0 k (extBasis (2 * m) 0 I₀) (extBasis (2 * m) k I) := by
      simp [cWedge, cExtBasis, Complexify.ofReal]
    have him : (cWedge m 0 k (cExtBasis m 0 I₀) (cExtBasis m k I)).im = 0 := by
      simp [cWedge, cExtBasis, Complexify.ofReal]
    rw [wedgeForm_basis, dite_eq_left (Finset.disjoint_empty_left I.val)] at hre
    have hsgn : wedgePairSign I₀.val I.val = 1 := by
      simp [I₀, wedgePairSign, shuffleInv]
    rw [hsgn, one_smul] at hre
    have hun : unionIdx I₀ I (Finset.disjoint_empty_left I.val) =
        ⟨I.val, (show k = 0 + k by omega) ▸ I.prop⟩ := by
      apply Subtype.ext; simp [I₀, unionIdx]
    rw [hun] at hre
    apply (cExtBasis m (0 + k)).repr.injective; ext K
    rw [cExtBasis_repr_eq, hre, him, cExtFormCast_repr, cExtBasis_repr_eq]
    have hre_I : (cExtBasis m k I).re = extBasis (2 * m) k I := by
      simp [cExtBasis, Complexify.ofReal]
    have him_I : (cExtBasis m k I).im = 0 := by
      simp [cExtBasis, Complexify.ofReal]
    rw [hre_I, him_I, OrthonormalBasis.repr_self, OrthonormalBasis.repr_self]
    by_cases hK : K.val = I.val
    · have h1 : K = ⟨I.val, by change I.val.card = 0 + k; rw [zero_add]; exact I.prop⟩ :=
        Subtype.ext hK
      have h2 : (⟨K.val, by change K.val.card = k; have : K.val.card = 0 + k := K.prop; omega⟩ :
          FormIdx (2 * m) k) = I := Subtype.ext hK
      rw [h2, h1]; simp
    · have h1 : K ≠ ⟨I.val, by change I.val.card = 0 + k; rw [zero_add]; exact I.prop⟩ :=
        fun h => hK (congrArg Subtype.val h)
      have h2 : (⟨K.val, by change K.val.card = k; have : K.val.card = 0 + k := K.prop; omega⟩ :
          FormIdx (2 * m) k) ≠ I := fun h => hK (congrArg Subtype.val h)
      simp [h1, h2]
  conv_lhs => rw [← (cExtBasis m k).sum_repr x]
  conv_rhs => rw [← (cExtBasis m k).sum_repr x]
  simp only [map_sum, map_smul, hxb]

private theorem pointwise_kahler_iterL_inner {m : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (γ : CExtForm m (0 + 2 * (m - 1))) :
    ⟪cExtFormCast (show 2 * m - (2 * m - 2) = 2 by omega)
        (barHodgeStar (show 2 * m - 2 ≤ 2 * m by omega)
          (cExtFormCast (show 0 + 2 * (m - 1) = 2 * m - 2 by omega) γ)),
      cMatrixOp (curvedLefschetzMatrix 0 A) (cExtBasis m 0 ⟨∅, rfl⟩)⟫_ℂ =
    ⟪cExtFormCast (show 2 * m - (2 * m - 0) = 0 by omega)
        (barHodgeStar (show 2 * m - 0 ≤ 2 * m by omega)
          (cExtFormCast (show 0 + 2 * m = 2 * m - 0 by omega)
            (cExtFormCast (show 0 + 2 * (m - 1) + 2 = 0 + 2 * m by omega)
              (cMatrixOp (curvedLefschetzMatrix (0 + 2 * (m - 1)) A) γ)))),
      cExtBasis m 0 ⟨∅, rfl⟩⟫_ℂ := by
  have heven1' : (-1 : ℂ) ^ ((2 * m - 2) * (2 * m - (2 * m - 2))) = 1 := by
    rw [show 2 * m - (2 * m - 2) = 2 by omega, mul_comm, pow_mul,
      show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  have heven2' : (-1 : ℂ) ^ ((2 * m - 0) * (2 * m - (2 * m - 0))) = 1 := by simp
  have hbc : ∀ {a b : ℕ} (he : a = b) (hb : b ≤ 2 * m) (ha : a ≤ 2 * m) (x : CExtForm m a),
      barHodgeStar hb (cExtFormCast he x) =
        cExtFormCast (show 2 * m - a = 2 * m - b by omega) (barHodgeStar ha x) := by
    intro _ _ he _ _ _; subst he; rfl
  let c_l : CExtForm m (0 + 2 * (m - 1)) ≃ₗᵢ[ℂ] CExtForm m (2 * m - 2) :=
    cExtFormCast (show 0 + 2 * (m - 1) = 2 * m - 2 by omega)
  let c_r : CExtForm m (0 + 2 * m) ≃ₗᵢ[ℂ] CExtForm m (2 * m - 0) :=
    cExtFormCast (show 0 + 2 * m = 2 * m - 0 by omega)
  let c_step : CExtForm m (0 + 2 * (m - 1) + 2) ≃ₗᵢ[ℂ] CExtForm m (0 + 2 * m) :=
    cExtFormCast (show 0 + 2 * (m - 1) + 2 = 0 + 2 * m by omega)
  let c_b2 : CExtForm m (2 * m - (2 * m - 2)) ≃ₗᵢ[ℂ] CExtForm m 2 :=
    cExtFormCast (show 2 * m - (2 * m - 2) = 2 by omega)
  let c_b0 : CExtForm m (2 * m - (2 * m - 0)) ≃ₗᵢ[ℂ] CExtForm m 0 :=
    cExtFormCast (show 2 * m - (2 * m - 0) = 0 by omega)
  have hpt_l : ⟪c_b2 (barHodgeStar (by omega) (c_l γ)),
      cMatrixOp (curvedLefschetzMatrix 0 A) (cExtBasis m 0 ⟨∅, rfl⟩)⟫_ℂ =
    (cExtBasis m (2 * m)).repr
      (cExtFormCast (show 2 + (2 * m - 2) = 2 * m by omega)
        (cWedge m 2 (2 * m - 2)
          (cMatrixOp (curvedLefschetzMatrix 0 A) (cExtBasis m 0 ⟨∅, rfl⟩))
          (c_l γ))) (topFormIdx m) := by
    have h0 := cWedge_barHodgeStar_inner (show 2 ≤ 2 * m by omega)
      (cMatrixOp (curvedLefschetzMatrix 0 A) (cExtBasis m 0 ⟨∅, rfl⟩))
      (c_b2 (barHodgeStar (by omega) (c_l γ)))
    have hinv : barHodgeStar (show 2 ≤ 2 * m by omega)
        (c_b2 (barHodgeStar (by omega) (c_l γ))) = c_l γ := by
      dsimp only [c_b2]
      rw [hbc _ _ (by omega), barHodgeStar_barHodgeStar (by omega), heven1', one_smul]
    rw [hinv] at h0
    have hr := congrArg (fun z => (cExtBasis m (2 * m)).repr z (topFormIdx m)) h0
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, OrthonormalBasis.repr_self] at hr
    simpa [topFormIdx] using hr.symm
  have hpt_r : ⟪c_b0 (barHodgeStar (by omega)
      (c_r (c_step (cMatrixOp (curvedLefschetzMatrix (0 + 2 * (m - 1)) A) γ)))),
      cExtBasis m 0 ⟨∅, rfl⟩⟫_ℂ =
    (cExtBasis m (2 * m)).repr
      (cExtFormCast (show 0 + 2 * (m - 1) + 2 = 2 * m by omega)
        (cMatrixOp (curvedLefschetzMatrix (0 + 2 * (m - 1)) A) γ)) (topFormIdx m) := by
    have h0 := cWedge_barHodgeStar_inner (show 0 ≤ 2 * m by omega)
      (cExtBasis m 0 ⟨∅, rfl⟩)
      (c_b0 (barHodgeStar (by omega)
        (c_r (c_step (cMatrixOp (curvedLefschetzMatrix (0 + 2 * (m - 1)) A) γ)))))
    have hinv : barHodgeStar (show 0 ≤ 2 * m by omega)
        (c_b0 (barHodgeStar (by omega)
          (c_r (c_step (cMatrixOp (curvedLefschetzMatrix (0 + 2 * (m - 1)) A) γ))))) =
        c_r (c_step (cMatrixOp (curvedLefschetzMatrix (0 + 2 * (m - 1)) A) γ)) := by
      dsimp only [c_b0]
      rw [hbc _ _ (by omega), barHodgeStar_barHodgeStar (by omega), heven2', one_smul]
    rw [hinv] at h0
    have hr := congrArg (fun z => (cExtBasis m (2 * m)).repr z (topFormIdx m)) h0
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, OrthonormalBasis.repr_self] at hr
    rw [cWedge_unit0_left] at hr
    conv_lhs at hr => dsimp only [c_r, c_step]; simp only [cExtFormCast_cExtFormCast]
    simpa [topFormIdx] using hr.symm
  change ⟪c_b2 (barHodgeStar (by omega) (c_l γ)),
      cMatrixOp (curvedLefschetzMatrix 0 A) (cExtBasis m 0 ⟨∅, rfl⟩)⟫_ℂ =
    ⟪c_b0 (barHodgeStar (by omega)
      (c_r (c_step (cMatrixOp (curvedLefschetzMatrix (0 + 2 * (m - 1)) A) γ)))),
      cExtBasis m 0 ⟨∅, rfl⟩⟫_ℂ
  rw [hpt_l, hpt_r]
  have hw := wedge_curvedKahler_pointwise A (c_l γ)
  have hcc : ∀ {a b : ℕ} (he : a = b) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
      (x : CExtForm m a),
      cMatrixOp (curvedLefschetzMatrix b B) (cExtFormCast he x) =
        cExtFormCast (show a + 2 = b + 2 by omega)
          (cMatrixOp (curvedLefschetzMatrix a B) x) := by
    intro _ _ he _ _; subst he; rfl
  rw [hw, hcc, cExtFormCast_cExtFormCast, cExtFormCast_cExtFormCast]

private theorem curvedWedgeIntegral_kahler_iterL_eq {m : ℕ} (g : SmoothKahlerMetric m)
    (hm : 2 ≤ m) :
    curvedWedgeIntegral (by omega : 2 ≤ 2 * m) (curvedKahlerFormSmooth g)
      (liftCExtSmooth
        (cExtFormCast (show 0 + 2 * (m - 1) = 2 * m - 2 by omega)
          ).toLinearIsometry.toContinuousLinearMap
        (curvedSmoothIterL g 0 (m - 1) (constOneSmooth m))) =
      curvedWedgeIntegral (by omega : 0 ≤ 2 * m) (constOneSmooth m)
        (liftCExtSmooth
          (cExtFormCast (show 0 + 2 * m = 2 * m - 0 by omega)
            ).toLinearIsometry.toContinuousLinearMap
          (curvedSmoothIterL g 0 m (constOneSmooth m))) := by
  have heven1 : (-1 : ℂ) ^ (2 * (2 * m - 2)) = 1 := by
    rw [pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  have heven2 : (-1 : ℂ) ^ (0 * (2 * m - 0)) = 1 := by simp
  rw [curvedWedgeIntegral, curvedWedgeIntegral, heven1, heven2, one_smul, one_smul,
    complexL2_inner_eq_integral, complexL2_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [
    hrToTorusVal_constOne m,
    hrToTorusVal_cSmoothMatOp (curvedLefschetzSmooth g 0) (constOneSmooth m),
    hrToTorusVal_cast_barStar_cast
      (show 0 + 2 * (m - 1) = 2 * m - 2 by omega)
      (show 2 * m - 2 ≤ 2 * m by omega)
      (show 2 * m - (2 * m - 2) = 2 by omega)
      (curvedSmoothIterL g 0 (m - 1) (constOneSmooth m)),
    hrToTorusVal_cast_barStar_cast
      (show 0 + 2 * m = 2 * m - 0 by omega)
      (show 2 * m - 0 ≤ 2 * m by omega)
      (show 2 * m - (2 * m - 0) = 0 by omega)
      (curvedSmoothIterL g 0 m (constOneSmooth m)),
    hrToTorusVal_iterL_step_ae g (by omega)] with t h1 hω hL hR hstep
  have hmat0 : (Matrix.of fun I J =>
      periodicToTorusFun (curvedLefschetzSmooth g 0 I J).toFun t) =
      curvedLefschetzMatrix 0 (g.g (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1)) := by
    ext I J; simp [curvedLefschetzSmooth, periodicToTorusFun]
  rw [hL, hR, hstep, curvedKahlerFormSmooth, curvedSmoothL, hω, h1, hmat0]
  exact pointwise_kahler_iterL_inner hm _ _

private theorem curvedWedgeIntegral_constOne_iterL_top {m : ℕ} (g : SmoothKahlerMetric m) :
    curvedWedgeIntegral (by omega : 0 ≤ 2 * m) (constOneSmooth m)
      (liftCExtSmooth (cExtFormCast (show 0 + 2 * m = 2 * m - 0 by omega)
        ).toLinearIsometry.toContinuousLinearMap
        (curvedSmoothIterL g 0 m (constOneSmooth m))) =
      (m.factorial : ℂ) * (curvedKahlerVol g : ℂ) := by
  have hstar_one := curvedSmooth_weil_primitive_star g (p := 0) (q := 0) (by omega)
    (constOneSmooth_mem_formPQ m) (fun _ hk => by omega)
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [primitiveStarSign, weilFactor, zero_add, Nat.zero_div, pow_zero,
    mul_one, Nat.sub_zero] at hstar_one
  have hLm_one : liftCExtSmooth
      (cExtFormCast (show 0 + 2 * m = 2 * m - 0 by omega)
        ).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothIterL g 0 m (constOneSmooth m)) =
      (m.factorial : ℂ) • cSmoothCurvedHodgeStar g (by omega : 0 ≤ 2 * m) (constOneSmooth m) := by
    rw [hstar_one, smul_smul, show (m.factorial : ℂ) * (1 / (m.factorial : ℂ)) = 1 by
      field_simp [hfac_ne], one_smul]
    rfl
  have hc1 : Complexify.cconj (cSmoothCurvedHodgeStar g (by omega : 0 ≤ 2 * m)
      (constOneSmooth m)) = cSmoothCurvedHodgeStar g (by omega : 0 ≤ 2 * m)
        (constOneSmooth m) := by
    rw [cSmoothCurvedHodgeStar_apply]
    have hM_im : (cSmoothMetricWeight g 0 (constOneSmooth m)).im = 0 := by
      change smoothMatOp (g.metricWeightSmooth 0) 0 = 0; exact map_zero _
    exact Complexify.ext rfl (by
      change -(smoothHodgeStarPair _ (cSmoothMetricWeight g 0 (constOneSmooth m)).im) =
        smoothHodgeStarPair _ (cSmoothMetricWeight g 0 (constOneSmooth m)).im
      rw [hM_im, map_zero, neg_zero])
  rw [hLm_one, curvedWedgeIntegral_smul_right' (by omega), ← hc1,
    curvedWedgeIntegral_cconj_hodgeStar, curvedSmoothInner_constOne_eq_vol]

/-- **Curved Hodge Index self-pairing**: for `2 ≤ m`,
`Q_g(ω_g, ω_g) = -m(m - 1) Vol_g < 0`. -/
theorem curvedHodgeRiemannForm_kahler_self {m : ℕ} (g : SmoothKahlerMetric m) (hm : 2 ≤ m) :
    curvedHodgeRiemannForm g 2 hm (curvedKahlerFormSmooth g) (curvedKahlerFormSmooth g) =
      -(((m * (m - 1) : ℕ) : ℂ) * (curvedKahlerVol g : ℂ)) := by
  have hcast_eq : liftCExtSmooth
      (cExtFormCast (show 2 + 2 * (m - 2) = 2 * m - 2 by omega)
        ).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothIterL g 2 (m - 2) (curvedKahlerFormSmooth g)) =
      liftCExtSmooth
        (cExtFormCast (show 0 + 2 * (m - 1) = 2 * m - 2 by omega)
          ).toLinearIsometry.toContinuousLinearMap
        (curvedSmoothIterL g 0 (m - 1) (constOneSmooth m)) := by
    rw [curvedKahlerFormSmooth]
    have hshift := curvedSmoothIterL_shift g (m - 2)
    refine complexSmoothCoeff_ext fun ν => ?_
    have hs := congrArg (fun x => complexSmoothCoeff x ν) hshift
    rw [liftCExtSmooth_coeff] at hs
    rw [liftCExtSmooth_coeff, liftCExtSmooth_coeff]
    have hgen : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (h1 : 0 + 2 * r₁ = 2 * m - 2)
        (h2 : 0 + 2 * r₂ = 2 * m - 2),
        cExtFormCast h1 (complexSmoothCoeff (curvedSmoothIterL g 0 r₁ (constOneSmooth m)) ν) =
        cExtFormCast h2 (complexSmoothCoeff (curvedSmoothIterL g 0 r₂ (constOneSmooth m)) ν) := by
      intro _ _ hr _ _; subst hr; rfl
    calc cExtFormCast (show 2 + 2 * (m - 2) = 2 * m - 2 by omega) _
        = cExtFormCast (show 0 + 2 * (m - 2 + 1) = 2 * m - 2 by omega)
            (cExtFormCast (show 2 + 2 * (m - 2) = 0 + 2 * (m - 2 + 1) by omega) _) := by
          rw [cExtFormCast_cExtFormCast]
      _ = cExtFormCast (show 0 + 2 * (m - 2 + 1) = 2 * m - 2 by omega)
            (complexSmoothCoeff (curvedSmoothIterL g 0 (m - 2 + 1) (constOneSmooth m)) ν) :=
          congrArg _ hs
      _ = _ := hgen (by omega) _ _
  rw [curvedHodgeRiemannForm, hcast_eq, curvedWedgeIntegral_kahler_iterL_eq g hm,
    curvedWedgeIntegral_constOne_iterL_top g, hodgeRiemannSign_two]
  have hfac_ratio : (m.factorial : ℂ) = ((m * (m - 1) : ℕ) : ℂ) * ((m - 2).factorial : ℂ) := by
    have hm1 : m = (m - 1) + 1 := by omega
    have hm2 : m - 1 = (m - 2) + 1 := by omega
    have hnat : m.factorial = m * (m - 1) * (m - 2).factorial := by
      conv_lhs => rw [hm1, Nat.factorial_succ, ← hm1, hm2, Nat.factorial_succ, ← hm2]
      ring
    exact_mod_cast hnat
  have hfac2_ne : ((m - 2).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 2))
  rw [hfac_ratio]
  field_simp [hfac2_ne]

/-- Orthogonality of `ω_g` with every `g`-primitive `(1, 1)`-form under `Q_g`. -/
theorem curvedHodgeRiemannForm_kahler_primitive_orth {m : ℕ} (g : SmoothKahlerMetric m)
    (hm : 2 ≤ m) {α : ComplexSmoothForm m 2} (hα : α ∈ SmoothFormPQ m 1 1)
    (hprim : curvedSmoothLambda g 0 α = 0) :
    curvedHodgeRiemannForm g 2 hm (curvedKahlerFormSmooth g) (Complexify.cconj α) = 0 := by
  have hweil := curvedSmooth_weil_primitive_star g (p := 1) (q := 1) hm hα
    (fun k' hk => by
      have hk0 : k' = 0 := by omega
      subst hk0
      have hs : liftCExtSmooth (cExtFormCast (rfl : 2 = 2)).toLinearIsometry.toContinuousLinearMap
          α = α := complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
      simpa [hs] using hprim)
  have hfac_ne : ((m - 2).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 2))
  have hps2 : primitiveStarSign 2 = -1 := by norm_num [primitiveStarSign]
  rw [hps2, weilFactor_one_one, mul_one] at hweil
  have hinv : liftCExtSmooth
      (cExtFormCast (show 2 + 2 * (m - 2) = 2 * m - 2 by omega)
        ).toLinearIsometry.toContinuousLinearMap (curvedSmoothIterL g 2 (m - 2) α) =
      (-((m - 2).factorial : ℂ)) • cSmoothCurvedHodgeStar g (by omega : 2 ≤ 2 * m) α := by
    rw [hweil, smul_smul, show (-((m - 2).factorial : ℂ)) * (-1 / ((m - 2).factorial : ℂ)) = 1 by
      field_simp [hfac_ne], one_smul]
  have hcomm : ∀ {a b : ℕ} (he : a = b) (x : ComplexSmoothForm m a),
      liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap
        (Complexify.cconj x) =
      Complexify.cconj (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap
        x) := by
    intro _ _ he _; subst he
    have hs : ∀ {c : ℕ} (y : ComplexSmoothForm m c),
        liftCExtSmooth (cExtFormCast (rfl : c = c)).toLinearIsometry.toContinuousLinearMap y =
          y := fun y => complexSmoothCoeff_ext fun ν => by
            simp [liftCExtSmooth_coeff, cExtFormCast_refl]
    rw [hs, hs]
  rw [curvedHodgeRiemannForm, curvedSmoothIterL_cconj, hcomm, hinv, Complexify.cconj_smul_complex,
    curvedWedgeIntegral_smul_right', curvedWedgeIntegral_cconj_hodgeStar,
    curvedKahlerFormSmooth, ← curvedSmoothLambda_adjoint, hprim, curvedSmoothInner_eq_curvedL2,
    map_zero, inner_zero_left, mul_zero, mul_zero]

/-! ### Part 3: Real `(1,1)` harmonic splitting & Theorem 4.5 -/

/-- Space of real `(1, 1)` `Δ_g`-harmonic forms on `(𝕋^{2m}, J₀, g)`. -/
def curvedHarmonic11Real {m : ℕ} (g : SmoothKahlerMetric m) :
    Submodule ℝ (ComplexSmoothForm m 2) where
  carrier := {α | α ∈ curvedComplexHarmonic g 2 ∧ α ∈ SmoothFormPQ m 1 1 ∧ Complexify.cconj α = α}
  add_mem' := fun ha hb =>
    ⟨(curvedComplexHarmonic g 2).add_mem ha.1 hb.1,
     (SmoothFormPQ m 1 1).add_mem ha.2.1 hb.2.1,
     by rw [map_add, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, map_zero Complexify.cconj⟩
  smul_mem' := fun r α hα =>
    ⟨((curvedComplexHarmonic g 2).restrictScalars ℝ).smul_mem r hα.1,
     ((SmoothFormPQ m 1 1).restrictScalars ℝ).smul_mem r hα.2.1,
     Complexify.ext (congrArg (fun x => r • x.re) hα.2.2)
       (by
         have him : α.im = 0 := (Complexify.cconj_eq_self_iff α).mp hα.2.2
         change -(r • α.im) = r • α.im
         rw [him, smul_zero, neg_zero])⟩

/-- Space of real primitive `(1, 1)` `Δ_g`-harmonic forms on `(𝕋^{2m}, J₀, g)`. -/
def curvedPrimitive11HarmReal {m : ℕ} (g : SmoothKahlerMetric m) :
    Submodule ℝ (ComplexSmoothForm m 2) where
  carrier := {α | α ∈ curvedHarmonic11Real g ∧ curvedSmoothLambda g 0 α = 0}
  add_mem' := fun ha hb =>
    ⟨(curvedHarmonic11Real g).add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  smul_mem' := fun r α hα =>
    ⟨(curvedHarmonic11Real g).smul_mem r hα.1,
     ((LinearMap.ker (curvedSmoothLambda g 0)).restrictScalars ℝ).smul_mem r hα.2⟩

private theorem harmonic0_eq_smul_constOne {m : ℕ} (g : SmoothKahlerMetric m)
    {u : ComplexSmoothForm m 0} (hu : u ∈ curvedComplexHarmonic g 0) :
    ∃ z : ℂ, u = z • constOneSmooth m := by
  have hd : cSmoothD m 0 u = 0 := (mem_curvedComplexHarmonic_iff_d_zero g u).mp hu
  let I₀ : FormIdx (2 * m) 0 := ⟨∅, rfl⟩
  refine ⟨(cExtBasis m 0).repr (complexSmoothCoeff u 0) I₀, complexSmoothCoeff_ext fun ν => ?_⟩
  rw [complexSmoothCoeff_smul, complexSmoothCoeff_constOne]
  by_cases hν : ν = 0
  · subst hν; simp only [ite_true]
    apply (cExtBasis m 0).repr.injective; ext K
    have hK : K = I₀ := Subtype.ext (Finset.card_eq_zero.mp K.prop)
    subst hK
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, (cExtBasis m 0).repr_self]
    simp [I₀]
  · simp only [hν, ite_false, smul_zero]
    have hdu := congrArg (fun x => complexSmoothCoeff x ν) hd
    rw [cSmoothD_coeff, complexSmoothCoeff_zero] at hdu
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
    have hsym := (smul_eq_zero.mp hdu).resolve_left h2pi
    obtain ⟨j, hj⟩ : ∃ j : Fin (2 * m), ν j ≠ 0 := by
      by_contra hall; push Not at hall; exact hν (funext hall)
    let J₁ : FormIdx (2 * m) 1 := ⟨{j}, Finset.card_singleton j⟩
    have hr := congrArg (fun x => (cExtBasis m 1).repr x J₁) hsym
    rw [map_zero, WithLp.ofLp_zero, Pi.zero_apply] at hr
    have hval : (cExtBasis m 1).repr (dSymbol m 0 (fun i => (ν i : ℝ))
        (complexSmoothCoeff u ν)) J₁ =
        Complex.I * (ν j : ℂ) * (cExtBasis m 0).repr (complexSmoothCoeff u ν) I₀ := by
      unfold dSymbol
      rw [smul_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        sum_apply, map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · rw [smul_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          cWedgeUnit_repr]
        have hI : eraseIdx J₁ j (Finset.mem_singleton_self j) = I₀ := by
          apply Subtype.ext; simp [J₁, I₀, eraseIdx]
        rw [dite_eq_left (Finset.mem_singleton_self j), hI]
        simp [J₁, wedgeSign, mul_assoc]
      · intro i _ hij
        rw [smul_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          cWedgeUnit_repr, dite_eq_right (show i ∉ J₁.val by simp [J₁, hij]), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hval] at hr
    have hcoeff0 : (cExtBasis m 0).repr (complexSmoothCoeff u ν) I₀ = 0 :=
      (mul_eq_zero.mp hr).resolve_left (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hj))
    apply (cExtBasis m 0).repr.injective; ext K
    have hK : K = I₀ := Subtype.ext (Finset.card_eq_zero.mp K.prop)
    subst hK; simpa using hcoeff0

private theorem curvedHodgeRiemann_primitive11 {m : ℕ} (g : SmoothKahlerMetric m) (hm : 2 ≤ m)
    (α : curvedPrimitive11HarmReal g) :
    curvedHodgeRiemannForm g 2 hm (curvedKahlerFormSmooth g) α.1 = 0 ∧
    curvedHodgeRiemannForm g 2 hm α.1 α.1 = curvedSmoothInner g 2 α.1 α.1 ∧
    (0 < (curvedHodgeRiemannForm g 2 hm α.1 α.1).re ↔ α ≠ 0) := by
  have hreal : Complexify.cconj α.1 = α.1 := α.2.1.2.2
  have hpr : curvedSmoothLambda g 0 α.1 = 0 := α.2.2
  have hpq : α.1 ∈ SmoothFormPQ m 1 1 := α.2.1.2.1
  have horth := curvedHodgeRiemannForm_kahler_primitive_orth g hm hpq hpr
  rw [hreal] at horth
  have hp : ∀ k' (hk : 1 + 1 = k' + 2),
      curvedSmoothLambda g k'
        (liftCExtSmooth (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap α.1) =
      0 := fun k' hk => by
    have hk0 : k' = 0 := by omega
    subst hk0
    have hs : liftCExtSmooth (cExtFormCast (rfl : 2 = 2)).toLinearIsometry.toContinuousLinearMap
        α.1 = α.1 :=
      complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
    simpa [hs] using hpr
  have hpos_full := curvedHodgeRiemannForm_primitive_pos g (p := 1) (q := 1) hm hpq hp
  have heq := curvedHodgeRiemannForm_primitive_eq_inner g (p := 1) (q := 1) hm hpq hp
  rw [weilFactor_one_one, one_mul, hreal] at heq hpos_full
  exact ⟨horth, heq, hpos_full.2.trans
    ⟨fun hne h0 => hne (by simp [h0]), fun hne h0 => hne (Subtype.ext h0)⟩⟩

private theorem curvedHarmonic11Real_split {m : ℕ} (g : SmoothKahlerMetric m) (hm : 2 ≤ m)
    (h : curvedHarmonic11Real g) :
    ∃ (c : ℝ) (α : curvedPrimitive11HarmReal g),
      h.1 = (c : ℂ) • curvedKahlerFormSmooth g + α.1 ∧
      ∀ (c' : ℝ) (α' : curvedPrimitive11HarmReal g),
        h.1 = (c' : ℂ) • curvedKahlerFormSmooth g + α'.1 →
          c = c' ∧ α = α' := by
  have hh_harm : h.1 ∈ curvedComplexHarmonic g 2 := h.2.1
  have hh_pq : h.1 ∈ SmoothFormPQ m 1 1 := h.2.2.1
  have hh_real : Complexify.cconj h.1 = h.1 := h.2.2.2
  let Λh := curvedSmoothLambda g 0 h.1
  have hΛh_harm : Λh ∈ curvedComplexHarmonic g 0 := by
    rw [curvedComplexHarmonic, LinearMap.mem_ker, curvedSmoothLaplacian_comm_Lambda]
    rw [curvedComplexHarmonic, LinearMap.mem_ker] at hh_harm
    rw [hh_harm, map_zero]
  obtain ⟨z, hz⟩ := harmonic0_eq_smul_constOne g hΛh_harm
  have him : h.1.im = 0 := (Complexify.cconj_eq_self_iff h.1).mp hh_real
  have hΛh_im : Λh.im = 0 := by
    change smoothMatOp (curvedDualLefschetzSmooth g 0) h.1.im = 0
    rw [him, map_zero]
  have hΛh_real : Complexify.cconj Λh = Λh := (Complexify.cconj_eq_self_iff Λh).mpr hΛh_im
  have hz_real : conj z = z := by
    have hc1 : Complexify.cconj (constOneSmooth m) = constOneSmooth m :=
      (Complexify.cconj_eq_self_iff _).mpr rfl
    rw [hz, Complexify.cconj_smul_complex, hc1] at hΛh_real
    have hs : (conj z - z) • constOneSmooth m = 0 := by
      rw [sub_smul, hΛh_real, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right (constOneSmooth_ne_zero m))
  let c : ℝ := z.re / (m : ℝ)
  have hc_eq : (c : ℂ) = z / (m : ℂ) := by
    have hz_im : z.im = 0 := by
      have := congrArg Complex.im hz_real; simp at this; linarith
    have hzeq : (z.re : ℂ) = z := Complex.ext rfl (by simp [hz_im])
    simp [c, hzeq]
  let α_form : ComplexSmoothForm m 2 := h.1 - (c : ℂ) • curvedKahlerFormSmooth g
  have hα_harm : α_form ∈ curvedComplexHarmonic g 2 := by
    rw [curvedComplexHarmonic, LinearMap.mem_ker] at hh_harm ⊢
    have hω_harm : curvedSmoothLaplacian g 2 (curvedKahlerFormSmooth g) = 0 :=
      curvedKahlerFormSmooth_mem_harmonic g
    dsimp only [α_form]
    rw [map_sub, map_smul, hh_harm, hω_harm, smul_zero, sub_zero]
  have hα_pq : α_form ∈ SmoothFormPQ m 1 1 := fun ν => by
    dsimp only [α_form]
    rw [complexSmoothCoeff_sub, complexSmoothCoeff_smul]
    exact (FormPQ m 1 1).sub_mem (hh_pq ν)
      ((FormPQ m 1 1).smul_mem (c : ℂ) (curvedKahlerFormSmooth_mem_formPQ g ν))
  have hα_real : Complexify.cconj α_form = α_form := by
    change Complexify.cconj (h.1 - (c : ℂ) • curvedKahlerFormSmooth g) = _
    rw [map_sub, hh_real, Complexify.cconj_smul_complex, Complex.conj_ofReal,
      curvedKahlerFormSmooth_cconj]
  have hα_prim : curvedSmoothLambda g 0 α_form = 0 := by
    change curvedSmoothLambda g 0 (h.1 - (c : ℂ) • curvedKahlerFormSmooth g) = 0
    rw [map_sub, map_smul, curvedKahlerFormSmooth, curvedSmoothLambda_L_zero, smul_smul,
      show curvedSmoothLambda g 0 h.1 = z • constOneSmooth m from hz, hc_eq,
      div_mul_cancel₀ z (Nat.cast_ne_zero.mpr (by omega)), sub_self]
  have hα_mem : α_form ∈ curvedPrimitive11HarmReal g :=
    ⟨⟨hα_harm, hα_pq, hα_real⟩, hα_prim⟩
  have hsum_eq : h.1 = (c : ℂ) • curvedKahlerFormSmooth g + α_form := by
    dsimp only [α_form]; abel
  refine ⟨c, ⟨α_form, hα_mem⟩, hsum_eq, ?_⟩
  intro c' α' heq
  have hdiff : ((c - c' : ℝ) : ℂ) • curvedKahlerFormSmooth g = α'.1 - α_form := by
    have h0 : (c : ℂ) • curvedKahlerFormSmooth g + α_form =
        (c' : ℂ) • curvedKahlerFormSmooth g + α'.1 := hsum_eq.symm.trans heq
    rw [Complex.ofReal_sub, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm α'.1]
    exact h0
  have hΛd := congrArg (curvedSmoothLambda g 0) hdiff
  rw [map_smul, curvedKahlerFormSmooth, curvedSmoothLambda_L_zero, map_sub, hα_prim, α'.2.2,
    sub_zero, smul_smul] at hΛd
  have hcc : ((c - c' : ℝ) : ℂ) * (m : ℂ) = 0 :=
    (smul_eq_zero.mp hΛd).resolve_right (constOneSmooth_ne_zero m)
  have hceq : c = c' := by
    have := (mul_eq_zero.mp hcc).resolve_right (Nat.cast_ne_zero.mpr (by omega))
    exact sub_eq_zero.mp (by exact_mod_cast this)
  subst hceq
  rw [sub_self, Complex.ofReal_zero, zero_smul] at hdiff
  exact ⟨rfl, Subtype.ext (sub_eq_zero.mp hdiff.symm).symm⟩

/-- **Theorem 4.5 (Curved Hodge–Riemann Bilinear Relations & Hodge Index Theorem)**:
On `(𝕋^{2m}, J₀, g)` for every uniformly elliptic `ℤ^{2m}`-periodic smooth Hermitian Kähler
metric `g`:

1. **Smooth curved Weil primitive Hodge star identity**;
2. **First Hodge–Riemann relation** (bidegree orthogonality of `Q_g`);
3. **Second Hodge–Riemann relation** (`weilFactor p q * Q_g(α, ᾱ) = ‖α‖²_{L²_g} > 0` for `α ≠ 0`);
4. **Curved Hodge Index Theorem (`2 ≤ m`)**: `Q_g(ω_g, ω_g) = -m(m - 1) Vol_g < 0`,
   `Q_g(ω_g, α) = 0` and `Q_g(α, α) = ‖α‖²_{L²_g} > 0` on nonzero real primitive `(1,1)`-forms,
   and unique decomposition `H^{1,1}_{g,ℝ} = ℝ·ω_g ⊕ P^{1,1}_{g,ℝ}` (signature `(1, m² - 1)`). -/
theorem thm_curved_hodge_riemann {m : ℕ} (g : SmoothKahlerMetric m) :
    (∀ (p q : ℕ) (hkm : p + q ≤ m) (α : ComplexSmoothForm m (p + q)),
      α ∈ SmoothFormPQ m p q →
      (∀ k' : ℕ, (hk : p + q = k' + 2) →
        curvedSmoothLambda g k'
          (liftCExtSmooth (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap α) = 0) →
      cSmoothCurvedHodgeStar g (by omega : p + q ≤ 2 * m) α =
        (primitiveStarSign (p + q) * weilFactor p q / ((m - (p + q)).factorial : ℂ)) •
          liftCExtSmooth
            (cExtFormCast (show (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) by omega)
              ).toLinearIsometry.toContinuousLinearMap
            (curvedSmoothIterL g (p + q) (m - (p + q)) α)) ∧
    (∀ (p q p' q' k : ℕ) (hk : k ≤ m) (h1 : p + q = k) (h2 : p' + q' = k),
      (p, q) ≠ (p', q') →
      ∀ (α : ComplexSmoothForm m (p + q)) (β : ComplexSmoothForm m (p' + q')),
        α ∈ SmoothFormPQ m p q → β ∈ SmoothFormPQ m p' q' →
        curvedHodgeRiemannForm g k hk
          (liftCExtSmooth (cExtFormCast h1).toLinearIsometry.toContinuousLinearMap α)
          (liftCExtSmooth (cExtFormCast h2).toLinearIsometry.toContinuousLinearMap
            (Complexify.cconj β)) = 0) ∧
    (∀ (p q : ℕ) (hkm : p + q ≤ m) (α : ComplexSmoothForm m (p + q)),
      α ∈ SmoothFormPQ m p q →
      (∀ k' : ℕ, (hk : p + q = k' + 2) →
        curvedSmoothLambda g k'
          (liftCExtSmooth (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap α) = 0) →
      weilFactor p q * curvedHodgeRiemannForm g (p + q) hkm α (Complexify.cconj α) =
        curvedSmoothInner g (p + q) α α ∧
      (0 < (weilFactor p q *
          curvedHodgeRiemannForm g (p + q) hkm α (Complexify.cconj α)).re ↔ α ≠ 0)) ∧
    (∀ (hm : 2 ≤ m),
      curvedHodgeRiemannForm g 2 hm (curvedKahlerFormSmooth g) (curvedKahlerFormSmooth g) =
        -(((m * (m - 1) : ℕ) : ℂ) * (curvedKahlerVol g : ℂ)) ∧
      (curvedHodgeRiemannForm g 2 hm (curvedKahlerFormSmooth g) (curvedKahlerFormSmooth g)).re <
        0 ∧
      (∀ α : curvedPrimitive11HarmReal g,
        curvedHodgeRiemannForm g 2 hm (curvedKahlerFormSmooth g) α.1 = 0 ∧
        curvedHodgeRiemannForm g 2 hm α.1 α.1 = curvedSmoothInner g 2 α.1 α.1 ∧
        (0 < (curvedHodgeRiemannForm g 2 hm α.1 α.1).re ↔ α ≠ 0)) ∧
      (∀ h : curvedHarmonic11Real g,
        ∃ (c : ℝ) (α : curvedPrimitive11HarmReal g),
          h.1 = (c : ℂ) • curvedKahlerFormSmooth g + α.1 ∧
          ∀ (c' : ℝ) (α' : curvedPrimitive11HarmReal g),
            h.1 = (c' : ℂ) • curvedKahlerFormSmooth g + α'.1 →
              c = c' ∧ α = α')) := by
  refine ⟨fun p q hkm α hα hpr => curvedSmooth_weil_primitive_star g hkm hα hpr,
    fun p q p' q' k hk h1 h2 hne α β hα hβ =>
      curvedHodgeRiemannForm_formPQ_orth g hk h1 h2 hne hα hβ,
    fun p q hkm α hα hpr =>
      ⟨curvedHodgeRiemannForm_primitive_eq_inner g hkm hα hpr,
       (curvedHodgeRiemannForm_primitive_pos g hkm hα hpr).2⟩,
    fun hm => ?_⟩
  have hvol_pos := curvedKahlerVol_pos g
  have hself := curvedHodgeRiemannForm_kahler_self g hm
  have hneg : (curvedHodgeRiemannForm g 2 hm (curvedKahlerFormSmooth g)
      (curvedKahlerFormSmooth g)).re < 0 := by
    rw [hself]
    simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_lt_zero]
    have hmp : (0 : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    exact mul_pos hmp hvol_pos
  exact ⟨hself, hneg, curvedHodgeRiemann_primitive11 g hm, curvedHarmonic11Real_split g hm⟩

end BotgeAnalysis2Lean.Kahler
