/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.WedgeProduct

/-!
# Stokes' theorem, de Rham cup-product ring, and canonical Poincaré duality on `𝕋ⁿ`

Lifts the graded Leibniz rule from `Flat.WedgeProduct` to the smooth de Rham cohomology
`SmoothDeRham n k`:

* `topFormIdx n`: the unique top-degree index `Finset.univ : FormIdx n n`.
* `torusIntegral n`: canonical orientation integral `ω ↦ (ω̂_{top}(0)).re` on
  `AllSobolevForm n n`, matching the constant-form integral.
* `torusIntegral_smoothD_eq_zero`: **Stokes' theorem** `∫_{𝕋ⁿ} dη = 0` for all
  `η : AllSobolevForm n (n - 1)` (`1 ≤ n`).
* `deRhamCup`: bilinear cup product `SmoothDeRham n p →ₗ[ℝ] SmoothDeRham n q →ₗ[ℝ]
  SmoothDeRham n (p + q)`, proved graded-commutative and associative.
* `smoothDeRhamEquivExtForm_cup`: `SmoothDeRham n · ≃ₗ[ℝ] ExtForm n ·` intertwines `deRhamCup`
  with `wedgeForm` (graded algebra isomorphism `H*_dR(𝕋ⁿ) ≅ Λ*(ℝⁿ)`).
* `deRhamPoincarePairing` and `deRhamPoincareEquiv`: **canonical metric-independent wedge-integral
  Poincaré duality** `SmoothDeRham n k ≃ₗ[ℝ] Module.Dual ℝ (SmoothDeRham n ⟨n - k, _⟩)`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Finset Submodule

namespace BotgeAnalysis2Lean.Flat

/-! ### Part A: Top-degree index, torus integration, and Stokes' theorem -/

/-- The unique top-degree form index `{0, ..., n - 1} : FormIdx n n`. -/
def topFormIdx (n : ℕ) : FormIdx n n :=
  ⟨Finset.univ, by simp⟩

@[simp] theorem topFormIdx_val (n : ℕ) : (topFormIdx n).val = Finset.univ := rfl

theorem eq_topFormIdx {n : ℕ} (I : FormIdx n n) : I = topFormIdx n := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card I.val (by simp)

/-- Constant smooth periodic scalar function `r : ℝ` viewed in `AllSobolev n`. -/
def allSobolevConst (n : ℕ) (r : ℝ) : AllSobolev n where
  atLevel s := SobolevScalar.constCLM n s r
  compat {s t} hst := by
    ext m
    rw [sobolevEmbed_coeff, constCLM_coeff, constCLM_coeff]

theorem allSobolevConst_coeff (n : ℕ) (r : ℝ) (s : ℝ) (m : Freq n) :
    ((allSobolevConst n r).atLevel s).coeff m = if m = 0 then (r : ℂ) else 0 :=
  constCLM_coeff r m

/-- Canonical orientation integral `∫_{𝕋ⁿ} ω := (ω̂_{top}(0)).re` on smooth top forms. -/
def torusIntegral (n : ℕ) : AllSobolevForm n n →ₗ[ℝ] ℝ where
  toFun ω := ((ω (topFormIdx n)).atLevel 0).coeff 0 |>.re
  map_add' ω η := by
    change (((ω (topFormIdx n)).atLevel 0).coeff 0 + ((η (topFormIdx n)).atLevel 0).coeff 0).re = _
    exact Complex.add_re _ _
  map_smul' r ω := by
    change (((r : ℂ) * ((ω (topFormIdx n)).atLevel 0).coeff 0)).re =
      r * (((ω (topFormIdx n)).atLevel 0).coeff 0).re
    simp [Complex.mul_re]

theorem torusIntegral_smoothFormCast_eq {n a : ℕ} (ha₁ ha₂ : a = n)
    (ω : AllSobolevForm n a) :
    torusIntegral n (smoothFormCast ha₁ ω) = torusIntegral n (smoothFormCast ha₂ ω) := rfl

theorem torusIntegral_const {n : ℕ} (α : ExtForm n n) :
    torusIntegral n (fun I => allSobolevConst n ((extBasis n n).repr α I)) =
      (extBasis n n).repr α (topFormIdx n) := by
  change (((allSobolevConst n ((extBasis n n).repr α (topFormIdx n))).atLevel 0).coeff 0).re = _
  rw [allSobolevConst_coeff]; simp

/-- Zero-mode coefficient of any smooth partial derivative vanishes identically. -/
theorem allSobolevPartialDeriv_coeff_zero {n : ℕ} (j : Fin n) (u : AllSobolev n) (s : ℝ) :
    ((allSobolevPartialDeriv n j u).atLevel s).coeff 0 = 0 := by
  rw [allSobolevPartialDeriv_apply_coeff]
  simp

/-- **Stokes' theorem on `𝕋ⁿ`**: `∫_{𝕋ⁿ} dη = 0` for every smooth `(n - 1)`-form `η` (`1 ≤ n`). -/
theorem torusIntegral_smoothD_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (η : AllSobolevForm n (n - 1)) :
    torusIntegral n (smoothFormCast (show (n - 1) + 1 = n by omega) (smoothD n (n - 1) η)) = 0 := by
  let hdeg : (n - 1) + 1 = n := by omega
  let K : FormIdx n ((n - 1) + 1) := ⟨(topFormIdx n).val, hdeg.symm ▸ (topFormIdx n).prop⟩
  change ((((smoothFormCast hdeg (smoothD n (n - 1) η)) (topFormIdx n)).atLevel 0).coeff 0).re = 0
  rw [smoothFormCast_apply]
  change (((smoothD n (n - 1) η K).atLevel 0).coeff 0).re = 0
  rw [smoothD_eq_partialDeriv]
  have hzero : ((∑ j : Fin n,
      if hj : j ∈ K.val then
        wedgeSign j (K.val.erase j) • allSobolevPartialDeriv n j (η (eraseIdx K j hj))
      else 0 : AllSobolev n).atLevel 0).coeff 0 = 0 := by
    have hsum_eval : ∀ (f : Fin n → AllSobolev n),
        (∑ j : Fin n, f j).atLevel 0 = ∑ j : Fin n, (f j).atLevel 0 := fun f => by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => rfl
      | cons a s' ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
    rw [hsum_eval]
    have hsc : ∀ (f : Fin n → SobolevScalar n 0),
        (∑ j : Fin n, f j).coeff 0 = ∑ j : Fin n, (f j).coeff 0 := fun f => by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => rfl
      | cons a s' ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, SobolevScalar.add_coeff, ih]
    rw [hsc]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ K.val
    · rw [dite_eq_left hj]
      change wedgeSign j (K.val.erase j) *
        ((allSobolevPartialDeriv n j (η (eraseIdx K j hj))).atLevel 0).coeff 0 = 0
      rw [allSobolevPartialDeriv_coeff_zero, mul_zero]
    · rw [dite_eq_right hj]; rfl
  rw [hzero, Complex.zero_re]

/-- Stokes' theorem phrased directly with `smoothDIn` at top degree `Fin.last n`. -/
theorem torusIntegral_smoothDIn_last_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (η : smoothDegPred n (Fin.last n)) :
    torusIntegral n (smoothDIn n (Fin.last n) η) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    exact torusIntegral_smoothD_eq_zero (Nat.succ_pos m) η

private theorem allSobolev_sum_atLevel {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → AllSobolev n) (r : ℝ) :
    (∑ i ∈ s, f i).atLevel r = ∑ i ∈ s, (f i).atLevel r := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s' ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

private theorem sobolev_sum_coeff {n : ℕ} {r : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → SobolevScalar n r) (m : Freq n) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s' ha ih => rw [Finset.sum_cons, Finset.sum_cons, SobolevScalar.add_coeff, ih]

/-- Smooth product of constant functions equals the constant product. -/
theorem allSobolevMul_const_const {n : ℕ} (r s : ℝ) :
    allSobolevMul (allSobolevConst n r) (allSobolevConst n s) =
      allSobolevConst n (r * s) := by
  have hconst : ∀ c : ℝ, smoothToAllSobolev n (c • (1 : SmoothPeriodic n)) =
      allSobolevConst n c := fun c => by
    ext t m
    rw [allSobolevConst_coeff]
    change periodicFourierCoeff n (c • (1 : SmoothPeriodic n)).toFun m = _
    have hfc : periodicFourierCoeff n (c • (1 : SmoothPeriodic n)).toFun m =
        (c : ℂ) * ∫ x in unitCube n, torusChar n (-m) x := by
      rw [periodicFourierCoeff]
      have hfn : (fun x : Fin n → ℝ => ((c • (1 : SmoothPeriodic n)).toFun x : ℂ) *
          torusChar n (-m) x) = fun x => (c : ℂ) * torusChar n (-m) x := funext fun x => by
        change ((c * 1 : ℝ) : ℂ) * torusChar n (-m) x = _; simp
      rw [hfn, MeasureTheory.integral_const_mul]
    rw [hfc]
    have hchar : ∫ x in unitCube n, torusChar n (-m) x = if (-m) = 0 then 1 else 0 :=
      integral_torusChar n (-m)
    by_cases hm : m = 0
    · subst hm
      have hvol : MeasureTheory.volume (unitCube n) = 1 := by
        rw [unitCube, Real.volume_pi_Ioc]; simp
      simp [MeasureTheory.measureReal_def, hvol]
    · simp [hm, hchar]
  rw [← hconst r, ← hconst s, ← hconst (r * s), allSobolevMul]
  congr 1
  have hr : allSobolevToSmooth n (smoothToAllSobolev n (r • (1 : SmoothPeriodic n))) =
      r • (1 : SmoothPeriodic n) :=
    (smoothPeriodicEquivAllSobolev n).symm_apply_apply (r • (1 : SmoothPeriodic n))
  have hs : allSobolevToSmooth n (smoothToAllSobolev n (s • (1 : SmoothPeriodic n))) =
      s • (1 : SmoothPeriodic n) :=
    (smoothPeriodicEquivAllSobolev n).symm_apply_apply (s • (1 : SmoothPeriodic n))
  rw [hr, hs]; ext x; simp

/-- Constant-form embedding of `ExtForm n k` into `AllSobolevForm n k`. -/
def extFormToAllSobolev (n k : ℕ) : ExtForm n k →ₗ[ℝ] AllSobolevForm n k where
  toFun α I := allSobolevConst n ((extBasis n k).repr α I)
  map_add' α β := by
    funext I; ext s m
    change ((allSobolevConst n ((extBasis n k).repr (α + β) I)).atLevel s).coeff m =
      ((allSobolevConst n ((extBasis n k).repr α I)).atLevel s).coeff m +
        ((allSobolevConst n ((extBasis n k).repr β I)).atLevel s).coeff m
    simp only [allSobolevConst_coeff, map_add, WithLp.ofLp_add, Pi.add_apply]
    by_cases hm : m = 0 <;> simp [hm]
  map_smul' r α := by
    funext I; ext s m
    change ((allSobolevConst n ((extBasis n k).repr (r • α) I)).atLevel s).coeff m =
      (r : ℂ) * ((allSobolevConst n ((extBasis n k).repr α I)).atLevel s).coeff m
    simp only [allSobolevConst_coeff, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hm : m = 0 <;> simp [hm]

theorem extFormToAllSobolev_coeff (n k : ℕ) (α : ExtForm n k) (I : FormIdx n k)
    (s : ℝ) (m : Freq n) :
    ((extFormToAllSobolev n k α I).atLevel s).coeff m =
      if m = 0 then ((extBasis n k).repr α I : ℂ) else 0 :=
  allSobolevConst_coeff n _ s m

theorem smoothD_extFormToAllSobolev (n k : ℕ) (α : ExtForm n k) :
    smoothD n k (extFormToAllSobolev n k α) = 0 := by
  funext J
  rw [smoothD_eq_partialDeriv]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj]
    have hz : allSobolevPartialDeriv n j (extFormToAllSobolev n k α (eraseIdx J j hj)) = 0 := by
      ext s m
      rw [allSobolevPartialDeriv_apply_coeff, extFormToAllSobolev_coeff]
      by_cases hm : m = 0
      · subst hm; simp; rfl
      · simp [hm]; rfl
    rw [hz, smul_zero]
  · rw [dite_eq_right hj]

theorem smoothWedge_extFormToAllSobolev (n p q : ℕ) (α : ExtForm n p) (β : ExtForm n q) :
    smoothWedge n p q (extFormToAllSobolev n p α) (extFormToAllSobolev n q β) =
      extFormToAllSobolev n (p + q) (wedgeForm n p q α β) := by
  funext K; ext s m
  have hsum_eval : ∀ (f : FormIdx n p → AllSobolev n),
      ((∑ I : FormIdx n p, f I).atLevel s).coeff m =
        ∑ I : FormIdx n p, ((f I).atLevel s).coeff m := fun f => by
    rw [allSobolev_sum_atLevel, sobolev_sum_coeff]
  have hsc : ∀ (f : FormIdx n q → AllSobolev n),
      ((∑ J : FormIdx n q, f J).atLevel s).coeff m =
        ∑ J : FormIdx n q, ((f J).atLevel s).coeff m := fun f => by
    rw [allSobolev_sum_atLevel, sobolev_sum_coeff]
  rw [smoothWedge_apply, extFormToAllSobolev_coeff, wedgeForm_repr, hsum_eval]
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left rfl, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hsc, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hIJ : Disjoint I.val J.val ∧ I.val ∪ J.val = K.val
    · rw [ite_eq_left hIJ, ite_eq_left hIJ]
      change ((wedgePairSign I.val J.val : ℝ) : ℂ) *
        ((allSobolevMul (allSobolevConst n ((extBasis n p).repr α I))
          (allSobolevConst n ((extBasis n q).repr β J))).atLevel s).coeff 0 = _
      rw [allSobolevMul_const_const, allSobolevConst_coeff, ite_eq_left rfl]
      push_cast; ring
    · rw [ite_eq_right hIJ, ite_eq_right hIJ]; rfl
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [hsc]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hIJ : Disjoint I.val J.val ∧ I.val ∪ J.val = K.val
    · rw [ite_eq_left hIJ]
      change ((wedgePairSign I.val J.val : ℝ) : ℂ) *
        ((allSobolevMul (allSobolevConst n ((extBasis n p).repr α I))
          (allSobolevConst n ((extBasis n q).repr β J))).atLevel s).coeff m = 0
      rw [allSobolevMul_const_const, allSobolevConst_coeff, ite_eq_right hm, mul_zero]
    · rw [ite_eq_right hIJ]; rfl

theorem allSobolevFormToL2_extFormToAllSobolev (n k : ℕ) (α : ExtForm n k) :
    allSobolevFormToL2 (extFormToAllSobolev n k α) = extFormToSobolev n k 0 α := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  change ((extFormToAllSobolev n k α I).atLevel 0).coeff m = _
  rw [extFormToAllSobolev_coeff]
  change _ = (SobolevScalar.constCLM n 0 ((extBasis n k).repr α I)).coeff m
  rw [constCLM_coeff]

/-- Explicit constant-form representative of every de Rham cohomology class. -/
def smoothDeRhamEquivExtForm (n : ℕ) (k : Fin (n + 1)) :
    SmoothDeRham n k ≃ₗ[ℝ] ExtForm n k.1 :=
  (smoothDeRhamEquivFlatHarmonic n k).trans (flatHarmonicEquivExtForm n k).toLinearEquiv

theorem smoothDeRhamEquivExtForm_symm_apply (n : ℕ) (k : Fin (n + 1)) (α : ExtForm n k.1) :
    (smoothDeRhamEquivExtForm n k).symm α =
      Submodule.Quotient.mk ⟨extFormToAllSobolev n k.1 α,
        smoothD_extFormToAllSobolev n k.1 α⟩ := by
  have hval_eval : (smoothDeRhamEquivExtForm n k)
      (Submodule.Quotient.mk ⟨extFormToAllSobolev n k.1 α,
        smoothD_extFormToAllSobolev n k.1 α⟩) = α := by
    apply (extBasis n k.1).repr.injective; ext I
    rw [smoothDeRhamEquivExtForm, LinearEquiv.trans_apply]
    dsimp only [smoothDeRhamEquivFlatHarmonic, LinearEquiv.ofBijective_apply]
    change (extBasis n k.1).repr
      ((flatHarmonicEquivExtForm n k) ((flatHarmonicEquivExtForm n k).symm
        ((extBasis n k.1).repr.symm
          (WithLp.toLp 2 fun J => (((extFormToAllSobolev n k.1 α J).atLevel 0).coeff 0).re)))) I =
      _
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    change (((extFormToAllSobolev n k.1 α I).atLevel 0).coeff 0).re = _
    rw [extFormToAllSobolev_coeff]
    simp
  conv_lhs => rw [← hval_eval]
  exact (smoothDeRhamEquivExtForm n k).symm_apply_apply _

/-- Helper: every closed smooth form differs from its constant-form representative by an exact
smooth form. -/
theorem smooth_eq_extForm_add_exact (n : ℕ) (k : Fin (n + 1))
    (ω : LinearMap.ker (smoothD n k.1)) :
    let α := smoothDeRhamEquivExtForm n k (Submodule.Quotient.mk ω)
    ∃ η : smoothDegPred n k,
      ω.1 = extFormToAllSobolev n k.1 α + smoothDIn n k η := by
  intro α
  have hq : Submodule.Quotient.mk ω = (smoothDeRhamEquivExtForm n k).symm α :=
    ((smoothDeRhamEquivExtForm n k).symm_apply_apply _).symm
  rw [smoothDeRhamEquivExtForm_symm_apply] at hq
  have hmem : ω.1 - extFormToAllSobolev n k.1 α ∈ LinearMap.range (smoothDIn n k) := by
    have := (Submodule.Quotient.eq _).mp hq
    exact this
  rcases hmem with ⟨η, hη⟩
  exact ⟨η, by rw [hη]; abel⟩

/-! ### Part B: de Rham cup product and graded algebra isomorphism -/

/-- Auxiliary: exact form wedged with a closed form is exact. -/
theorem smoothWedge_exact_left {n : ℕ} (p : Fin (n + 1)) (q : ℕ) (hpq : p.1 + q ≤ n)
    (η : smoothDegPred n p) (β : AllSobolevForm n q) (hβ : smoothD n q β = 0) :
    smoothWedge n p.1 q (smoothDIn n p η) β ∈
      LinearMap.range (smoothDIn n ⟨p.1 + q, by omega⟩) := by
  rcases p with ⟨pv, hpv⟩
  cases pv with
  | zero =>
    change smoothWedge n 0 q 0 β ∈ _
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ p' =>
    let η' : AllSobolevForm n p' := η
    have hleib := smoothD_smoothWedge η' β
    rw [hβ, map_zero, map_zero, smul_zero, add_zero] at hleib
    have hpq' : p' + 1 + q ≤ n := hpq
    have hadd : (⟨p' + 1 + q, Nat.lt_succ_of_le hpq'⟩ : Fin (n + 1)) =
        ⟨(p' + q) + 1, Nat.lt_succ_of_le (by omega)⟩ :=
      Fin.ext (by dsimp; omega)
    have hgen : ∀ (k₁ k₂ : Fin (n + 1)) (hk : k₁ = k₂)
        (ω : AllSobolevForm n k₁.1),
        smoothFormCast (congrArg Fin.val hk) ω ∈ LinearMap.range (smoothDIn n k₂) →
        ω ∈ LinearMap.range (smoothDIn n k₁) := by
      rintro k₁ k₂ hk ω h; subst hk; exact h
    refine hgen ⟨p' + 1 + q, Nat.lt_succ_of_le hpq'⟩
      ⟨(p' + q) + 1, Nat.lt_succ_of_le (by omega)⟩ hadd
      (smoothWedge n (p' + 1) q (smoothD n p' η') β) ?_
    refine ⟨smoothWedge n p' q η' β, ?_⟩
    funext K
    rw [smoothFormCast_apply]
    have h1 := congrFun hleib ⟨K.val, by simp [show p' + q + 1 = p' + 1 + q by omega]⟩
    rw [smoothFormCast_apply] at h1
    exact h1

/-- Auxiliary: closed form wedged with an exact form is exact. -/
theorem smoothWedge_exact_right {n : ℕ} (p : ℕ) (q : Fin (n + 1)) (hpq : p + q.1 ≤ n)
    (α : AllSobolevForm n p) (hα : smoothD n p α = 0) (ζ : smoothDegPred n q) :
    smoothWedge n p q.1 α (smoothDIn n q ζ) ∈
      LinearMap.range (smoothDIn n ⟨p + q.1, by omega⟩) := by
  rcases q with ⟨qv, hqv⟩
  cases qv with
  | zero =>
    change smoothWedge n p 0 α 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | succ q' =>
    have hleib := smoothD_smoothWedge α (ζ : AllSobolevForm n q')
    rw [hα, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hleib
    refine ⟨(-1 : ℝ) ^ p • smoothFormCast (by omega : p + q' = p + q')
      (smoothWedge n p q' α (ζ : AllSobolevForm n q')), ?_⟩
    have hcast_d : ∀ {a b : ℕ} (hab : a = b) (x : AllSobolevForm n a),
        smoothFormCast (by omega : b + 1 = a + 1) (smoothD n b (smoothFormCast hab x)) =
          smoothD n a x := by
      intro _ _ hab x; subst hab; rfl
    change smoothD n (p + q') ((-1 : ℝ) ^ p • smoothFormCast (by omega : p + q' = p + q')
      (smoothWedge n p q' α (ζ : AllSobolevForm n q'))) = _
    rw [map_smul]
    funext K
    have hL : smoothD n (p + q') (smoothFormCast (by omega : p + q' = p + q')
        (smoothWedge n p q' α (ζ : AllSobolevForm n q'))) K =
        smoothD n (p + q') (smoothWedge n p q' α (ζ : AllSobolevForm n q')) K :=
      congrFun
        (hcast_d (by omega : p + q' = p + q') (smoothWedge n p q' α (ζ : AllSobolevForm n q'))) K
    rw [Pi.smul_apply, hL, hleib, Pi.smul_apply, smoothFormCast_apply, smul_smul,
      ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_smul]
    rfl

/-- **de Rham cup product** `H^p_{dR}(𝕋ⁿ) × H^q_{dR}(𝕋ⁿ) → H^{p+q}_{dR}(𝕋ⁿ)` induced by `∧`. -/
def deRhamCup (n : ℕ) (p q : Fin (n + 1)) (hpq : p.1 + q.1 ≤ n) :
    SmoothDeRham n p →ₗ[ℝ] SmoothDeRham n q →ₗ[ℝ] SmoothDeRham n ⟨p.1 + q.1, by omega⟩ :=
  let lift₁ : LinearMap.ker (smoothD n p.1) →ₗ[ℝ]
      LinearMap.ker (smoothD n q.1) →ₗ[ℝ] SmoothDeRham n ⟨p.1 + q.1, by omega⟩ :=
    { toFun := fun α =>
        { toFun := fun β =>
            Submodule.Quotient.mk ⟨smoothWedge n p.1 q.1 α.1 β.1,
              LinearMap.mem_ker.mpr (by
                rw [smoothD_smoothWedge, LinearMap.mem_ker.mp α.2, LinearMap.mem_ker.mp β.2]
                simp)⟩
          map_add' := fun β₁ β₂ => by
            rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; funext I
            exact congrFun (map_add (smoothWedge n p.1 q.1 α.1) β₁.1 β₂.1) I
          map_smul' := fun r β => by
            rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; funext I
            exact congrFun (map_smul (smoothWedge n p.1 q.1 α.1) r β.1) I }
      map_add' := fun α₁ α₂ => by
        ext β; rw [LinearMap.add_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Submodule.Quotient.mk_add]; congr 1
        apply Subtype.ext; funext I
        exact congrFun (LinearMap.congr_fun (map_add (smoothWedge n p.1 q.1) α₁.1 α₂.1) β.1) I
      map_smul' := fun r α => by
        ext β; rw [LinearMap.smul_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]; congr 1
        apply Subtype.ext; funext I
        exact congrFun (LinearMap.congr_fun (map_smul (smoothWedge n p.1 q.1) r α.1) β.1) I }
  let lift₂ : LinearMap.ker (smoothD n p.1) →ₗ[ℝ]
      SmoothDeRham n q →ₗ[ℝ] SmoothDeRham n ⟨p.1 + q.1, by omega⟩ :=
    { toFun := fun α => Submodule.liftQ _ (lift₁ α) fun β hβ => by
        rcases hβ with ⟨ζ, hζ⟩
        have hζ' : smoothDIn n q ζ = β.1 := hζ
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change smoothWedge n p.1 q.1 α.1 β.1 ∈ LinearMap.range (smoothDIn n ⟨p.1 + q.1, by omega⟩)
        rw [← hζ']
        exact smoothWedge_exact_right p.1 q hpq α.1 (LinearMap.mem_ker.mp α.2) ζ
      map_add' := fun α₁ α₂ => LinearMap.ext fun y => by
        obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact LinearMap.congr_fun (lift₁.map_add α₁ α₂) β
      map_smul' := fun r α => LinearMap.ext fun y => by
        obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact LinearMap.congr_fun (lift₁.map_smul r α) β }
  Submodule.liftQ _ lift₂ fun α hα => LinearMap.ext fun y => by
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rcases hα with ⟨η, hη⟩
    have hη' : smoothDIn n p η = α.1 := hη
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change smoothWedge n p.1 q.1 α.1 β.1 ∈ LinearMap.range (smoothDIn n ⟨p.1 + q.1, by omega⟩)
    rw [← hη']
    exact smoothWedge_exact_left p q.1 hpq η β.1 (LinearMap.mem_ker.mp β.2)

/-- `smoothDeRhamEquivExtForm` intertwines `deRhamCup` with pointwise `wedgeForm`
(graded algebra isomorphism `H*_dR(𝕋ⁿ) ≅ Λ*(ℝⁿ)`). -/
theorem smoothDeRhamEquivExtForm_cup {n : ℕ} (p q : Fin (n + 1)) (hpq : p.1 + q.1 ≤ n)
    (a : SmoothDeRham n p) (b : SmoothDeRham n q) :
    smoothDeRhamEquivExtForm n ⟨p.1 + q.1, by omega⟩ (deRhamCup n p q hpq a b) =
      wedgeForm n p.1 q.1
        (smoothDeRhamEquivExtForm n p a) (smoothDeRhamEquivExtForm n q b) := by
  let α := smoothDeRhamEquivExtForm n p a
  let β := smoothDeRhamEquivExtForm n q b
  have ha : a = Submodule.Quotient.mk
      ⟨extFormToAllSobolev n p.1 α, smoothD_extFormToAllSobolev n p.1 α⟩ := by
    rw [← smoothDeRhamEquivExtForm_symm_apply]
    exact ((smoothDeRhamEquivExtForm n p).symm_apply_apply a).symm
  have hb : b = Submodule.Quotient.mk
      ⟨extFormToAllSobolev n q.1 β, smoothD_extFormToAllSobolev n q.1 β⟩ := by
    rw [← smoothDeRhamEquivExtForm_symm_apply]
    exact ((smoothDeRhamEquivExtForm n q).symm_apply_apply b).symm
  change smoothDeRhamEquivExtForm n ⟨p.1 + q.1, by omega⟩ (deRhamCup n p q hpq a b) =
    wedgeForm n p.1 q.1 α β
  rw [ha, hb]
  let wker : LinearMap.ker (smoothD n (p.1 + q.1)) :=
    ⟨smoothWedge n p.1 q.1 (extFormToAllSobolev n p.1 α) (extFormToAllSobolev n q.1 β),
      LinearMap.mem_ker.mpr (by
        rw [smoothD_smoothWedge, smoothD_extFormToAllSobolev, smoothD_extFormToAllSobolev]
        simp)⟩
  have hcup : deRhamCup n p q hpq
      (Submodule.Quotient.mk ⟨extFormToAllSobolev n p.1 α,
        smoothD_extFormToAllSobolev n p.1 α⟩)
      (Submodule.Quotient.mk ⟨extFormToAllSobolev n q.1 β,
        smoothD_extFormToAllSobolev n q.1 β⟩) = Submodule.Quotient.mk wker := rfl
  rw [hcup]
  have hw : wker =
      ⟨extFormToAllSobolev n (p.1 + q.1) (wedgeForm n p.1 q.1 α β),
        smoothD_extFormToAllSobolev n (p.1 + q.1) (wedgeForm n p.1 q.1 α β)⟩ :=
    Subtype.ext (smoothWedge_extFormToAllSobolev n p.1 q.1 α β)
  have hsymm := smoothDeRhamEquivExtForm_symm_apply n ⟨p.1 + q.1, by omega⟩
    (wedgeForm n p.1 q.1 α β)
  rw [hw, ← hsymm, LinearEquiv.apply_symm_apply]

/-- Helper: degree cast on `SmoothDeRham`. -/
def smoothDeRhamCast {n : ℕ} {a b : Fin (n + 1)} (h : a = b) :
    SmoothDeRham n a ≃ₗ[ℝ] SmoothDeRham n b :=
  h ▸ LinearEquiv.refl ℝ (SmoothDeRham n a)

theorem smoothDeRhamCast_mk {n : ℕ} {a b : Fin (n + 1)} (h : a = b)
    (ω : LinearMap.ker (smoothD n a.1)) :
    smoothDeRhamCast h (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨smoothFormCast (congrArg Fin.val h) ω.1, by
        cases h; exact ω.2⟩ := by
  subst h; rfl

/-- Graded commutativity of the de Rham cup product. -/
theorem deRhamCup_graded_comm {n : ℕ} (p q : Fin (n + 1)) (hpq : p.1 + q.1 ≤ n)
    (a : SmoothDeRham n p) (b : SmoothDeRham n q) :
    deRhamCup n q p (by rw [add_comm]; exact hpq) b a =
      (-1 : ℝ) ^ (p.1 * q.1) •
        smoothDeRhamCast (Fin.ext (add_comm p.1 q.1) :
          (⟨p.1 + q.1, Nat.lt_succ_of_le hpq⟩ : Fin (n + 1)) =
            ⟨q.1 + p.1, Nat.lt_succ_of_le (by rw [add_comm]; exact hpq)⟩)
          (deRhamCup n p q hpq a b) := by
  have he : ∀ {k₁ k₂ : Fin (n + 1)} (h : k₁ = k₂) (x : SmoothDeRham n k₁),
      smoothDeRhamEquivExtForm n k₂ (smoothDeRhamCast h x) =
        extFormCast (congrArg Fin.val h) (smoothDeRhamEquivExtForm n k₁ x) := by
    intro _ _ h x; subst h; rfl
  let hpq' : q.1 + p.1 ≤ n := by rw [add_comm]; exact hpq
  apply (smoothDeRhamEquivExtForm n ⟨q.1 + p.1, Nat.lt_succ_of_le hpq'⟩).injective
  rw [map_smul, smoothDeRhamEquivExtForm_cup, he, smoothDeRhamEquivExtForm_cup]
  have hc := wedgeForm_graded_comm
    (smoothDeRhamEquivExtForm n p a) (smoothDeRhamEquivExtForm n q b)
  apply (extBasis n (q.1 + p.1)).repr.injective; ext K
  have := congrArg (fun x => (extBasis n (q.1 + p.1)).repr x K) hc
  simpa [extFormCast_repr] using this

/-- Associativity of the de Rham cup product. -/
theorem deRhamCup_assoc {n : ℕ} (p q r : Fin (n + 1)) (hpqr : p.1 + q.1 + r.1 ≤ n)
    (a : SmoothDeRham n p) (b : SmoothDeRham n q) (c : SmoothDeRham n r) :
    deRhamCup n ⟨p.1 + q.1, by omega⟩ r (by omega) (deRhamCup n p q (by omega) a b) c =
      smoothDeRhamCast (Fin.ext (Nat.add_assoc p.1 q.1 r.1).symm :
        (⟨p.1 + (q.1 + r.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) =
          ⟨p.1 + q.1 + r.1, Nat.lt_succ_of_le hpqr⟩)
      (deRhamCup n p ⟨q.1 + r.1, Nat.lt_succ_of_le (by omega)⟩
        (by change p.1 + (q.1 + r.1) ≤ n; omega) a
        (deRhamCup n q r (by omega) b c)) := by
  have he : ∀ {k₁ k₂ : Fin (n + 1)} (h : k₁ = k₂) (x : SmoothDeRham n k₁),
      smoothDeRhamEquivExtForm n k₂ (smoothDeRhamCast h x) =
        extFormCast (congrArg Fin.val h) (smoothDeRhamEquivExtForm n k₁ x) := by
    intro _ _ h x; subst h; rfl
  apply (smoothDeRhamEquivExtForm n ⟨p.1 + q.1 + r.1, Nat.lt_succ_of_le hpqr⟩).injective
  rw [smoothDeRhamEquivExtForm_cup ⟨p.1 + q.1, by omega⟩ r (by omega),
    smoothDeRhamEquivExtForm_cup p q (by omega),
    he, smoothDeRhamEquivExtForm_cup p ⟨q.1 + r.1, by omega⟩
      (by change p.1 + (q.1 + r.1) ≤ n; omega),
    smoothDeRhamEquivExtForm_cup q r (by omega)]
  have ha := wedgeForm_assoc (smoothDeRhamEquivExtForm n p a)
    (smoothDeRhamEquivExtForm n q b) (smoothDeRhamEquivExtForm n r c)
  apply (extBasis n (p.1 + q.1 + r.1)).repr.injective; ext K
  rw [extFormCast_repr]
  have := congrArg (fun x => (extBasis n (p.1 + q.1 + r.1)).repr x K) ha
  simpa [extFormCast_repr] using this

/-! ### Part C: Canonical metric-independent wedge-integral Poincaré duality -/

/-- Canonical wedge-integral pairing `H^k_{dR}(𝕋ⁿ) →ₗ[ℝ] (H^{n-k}_{dR}(𝕋ⁿ))*`
sending `([α], [β]) ↦ ∫_{𝕋ⁿ} α ∧ β`. -/
def deRhamPoincarePairing (n : ℕ) (k : Fin (n + 1)) :
    SmoothDeRham n k →ₗ[ℝ] Module.Dual ℝ (SmoothDeRham n ⟨n - k.1, by omega⟩) :=
  let evalTop : SmoothDeRham n ⟨n, Nat.lt_succ_self n⟩ →ₗ[ℝ] ℝ :=
    Submodule.liftQ _ ((torusIntegral n).comp (LinearMap.ker (smoothD n n)).subtype)
      fun ω hω => by
        rcases hω with ⟨η, hη⟩
        cases n with
        | zero =>
          change torusIntegral 0 ω.1 = 0
          have hz : ω.1 = 0 := hη.symm
          rw [hz, map_zero]
        | succ m =>
          change torusIntegral (m + 1) ω.1 = 0
          have heq : smoothDIn (m + 1) ⟨m + 1, by omega⟩ η = ω.1 := hη
          rw [← heq]
          exact torusIntegral_smoothDIn_last_eq_zero (Nat.succ_pos m) η
  let hsum : k.1 + (n - k.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)
  let topMap : SmoothDeRham n ⟨k.1 + (n - k.1), Nat.lt_succ_of_le (le_of_eq hsum)⟩ →ₗ[ℝ] ℝ :=
    evalTop.comp (smoothDeRhamCast
      (Fin.ext hsum : (⟨k.1 + (n - k.1), Nat.lt_succ_of_le (le_of_eq hsum)⟩ : Fin (n + 1)) =
        ⟨n, Nat.lt_succ_self n⟩)).toLinearMap
  { toFun := fun a => topMap.comp (deRhamCup n k ⟨n - k.1, by omega⟩ (le_of_eq hsum) a)
    map_add' := fun a₁ a₂ => LinearMap.ext fun b => by simp [map_add]
    map_smul' := fun r a => LinearMap.ext fun b => by simp [map_smul] }

/-- Evaluation formula for `deRhamPoincarePairing` on representatives. -/
theorem deRhamPoincarePairing_apply_mk {n : ℕ} (k : Fin (n + 1))
    (α : LinearMap.ker (smoothD n k.1))
    (β : LinearMap.ker (smoothD n (n - k.1))) :
    deRhamPoincarePairing n k (Submodule.Quotient.mk α) (Submodule.Quotient.mk β) =
      torusIntegral n
        (smoothFormCast (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2))
          (smoothWedge n k.1 (n - k.1) α.1 β.1)) := by
  let hsum : k.1 + (n - k.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)
  have hcl : smoothD n (k.1 + (n - k.1)) (smoothWedge n k.1 (n - k.1) α.1 β.1) = 0 := by
    rw [smoothD_smoothWedge, LinearMap.mem_ker.mp α.2, LinearMap.mem_ker.mp β.2]
    simp
  let ω : LinearMap.ker (smoothD n (k.1 + (n - k.1))) :=
    ⟨smoothWedge n k.1 (n - k.1) α.1 β.1, LinearMap.mem_ker.mpr hcl⟩
  let he : (⟨k.1 + (n - k.1), Nat.lt_succ_of_le (le_of_eq hsum)⟩ : Fin (n + 1)) =
      ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hsum
  have hmem_zero : ∀ ω' : LinearMap.ker (smoothD n n),
      ω' ∈ (LinearMap.range (smoothDIn n ⟨n, Nat.lt_succ_self n⟩)).comap
        (LinearMap.ker (smoothD n n)).subtype →
      torusIntegral n ω'.1 = 0 := by
    intro ω' hω'
    rcases hω' with ⟨η, hη⟩
    cases n with
    | zero =>
      have hz : ω'.1 = 0 := hη.symm
      rw [hz, map_zero]
    | succ m =>
      have heq : smoothDIn (m + 1) ⟨m + 1, by omega⟩ η = ω'.1 := hη
      rw [← heq]
      exact torusIntegral_smoothDIn_last_eq_zero (Nat.succ_pos m) η
  change Submodule.liftQ _ ((torusIntegral n).comp (LinearMap.ker (smoothD n n)).subtype)
      hmem_zero (smoothDeRhamCast he (Submodule.Quotient.mk ω)) = _
  rw [smoothDeRhamCast_mk]
  rfl

/-- Evaluation of `deRhamPoincarePairing` in terms of `ExtForm` representatives and Hodge star. -/
theorem deRhamPoincarePairing_extForm {n : ℕ} (k : Fin (n + 1))
    (a : SmoothDeRham n k) (b : SmoothDeRham n ⟨n - k.1, by omega⟩) :
    deRhamPoincarePairing n k a b =
      (extBasis n n).repr
        (extFormCast (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2))
          (wedgeForm n k.1 (n - k.1)
            (smoothDeRhamEquivExtForm n k a)
            (smoothDeRhamEquivExtForm n ⟨n - k.1, by omega⟩ b)))
        (topFormIdx n) := by
  let α := smoothDeRhamEquivExtForm n k a
  let β := smoothDeRhamEquivExtForm n ⟨n - k.1, by omega⟩ b
  let a' := (smoothDeRhamEquivExtForm n k).symm α
  let b' := (smoothDeRhamEquivExtForm n ⟨n - k.1, by omega⟩).symm β
  have ha_eq : a = a' := ((smoothDeRhamEquivExtForm n k).symm_apply_apply a).symm
  have hb_eq : b = b' :=
    ((smoothDeRhamEquivExtForm n ⟨n - k.1, by omega⟩).symm_apply_apply b).symm
  have h1 : a' = Submodule.Quotient.mk
      ⟨extFormToAllSobolev n k.1 α, smoothD_extFormToAllSobolev n k.1 α⟩ :=
    smoothDeRhamEquivExtForm_symm_apply n k α
  have h2 : b' = Submodule.Quotient.mk
      ⟨extFormToAllSobolev n (n - k.1) β, smoothD_extFormToAllSobolev n (n - k.1) β⟩ :=
    smoothDeRhamEquivExtForm_symm_apply n ⟨n - k.1, by omega⟩ β
  conv_lhs => rw [ha_eq, hb_eq, h1, h2]
  rw [deRhamPoincarePairing_apply_mk, smoothWedge_extFormToAllSobolev]
  have hc : smoothFormCast (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2))
      (extFormToAllSobolev n (k.1 + (n - k.1)) (wedgeForm n k.1 (n - k.1) α β)) =
      extFormToAllSobolev n n
        (extFormCast (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2))
          (wedgeForm n k.1 (n - k.1) α β)) := by
    funext K; ext s m
    rw [smoothFormCast_apply, extFormToAllSobolev_coeff, extFormToAllSobolev_coeff,
      extFormCast_repr]
  rw [hc]
  exact torusIntegral_const (extFormCast (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2))
    (wedgeForm n k.1 (n - k.1) α β))

/-- **Canonical metric-independent wedge-integral Poincaré duality on `𝕋ⁿ`**:
`H^k_{dR}(𝕋ⁿ) ≃ₗ[ℝ] (H^{n-k}_{dR}(𝕋ⁿ))*`. -/
def deRhamPoincareEquiv (n : ℕ) (k : Fin (n + 1)) :
    SmoothDeRham n k ≃ₗ[ℝ] Module.Dual ℝ (SmoothDeRham n ⟨n - k.1, by omega⟩) :=
  haveI : FiniteDimensional ℝ (SmoothDeRham n k) :=
    (smoothDeRhamEquivExtForm n k).symm.finiteDimensional
  haveI : FiniteDimensional ℝ (SmoothDeRham n ⟨n - k.1, by omega⟩) :=
    (smoothDeRhamEquivExtForm n ⟨n - k.1, by omega⟩).symm.finiteDimensional
  have hinj : Function.Injective (deRhamPoincarePairing n k) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    let α := smoothDeRhamEquivExtForm n k a
    let hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    let b := (smoothDeRhamEquivExtForm n ⟨n - k.1, by omega⟩).symm (hodgeStar hk α)
    have hval := LinearMap.congr_fun ha b
    rw [LinearMap.zero_apply, deRhamPoincarePairing_extForm,
      LinearEquiv.apply_symm_apply] at hval
    have hpair : (extBasis n n).repr
        (extFormCast (Nat.add_sub_of_le hk) (wedgeForm n k.1 (n - k.1) α (hodgeStar hk α)))
        (topFormIdx n) = ⟪α, α⟫ := by
      rw [wedgeForm_hodgeStar_inner hk α α, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, OrthonormalBasis.repr_self, PiLp.ofLp_single]
      have heq : (⟨Finset.univ, by simp⟩ : FormIdx n n) = topFormIdx n := rfl
      rw [heq, Pi.single_eq_same, mul_one]
    rw [hpair] at hval
    have hα0 : α = 0 := inner_self_eq_zero.mp hval
    exact (smoothDeRhamEquivExtForm n k).injective
      (hα0.trans (smoothDeRhamEquivExtForm n k).map_zero.symm)
  have hfr : Module.finrank ℝ (SmoothDeRham n k) =
      Module.finrank ℝ (Module.Dual ℝ (SmoothDeRham n ⟨n - k.1, by omega⟩)) := by
    rw [Subspace.dual_finrank_eq, (smoothDeRhamEquivExtForm n k).finrank_eq,
      (smoothDeRhamEquivExtForm n ⟨n - k.1, by omega⟩).finrank_eq,
      finrank_extForm, finrank_extForm, Nat.choose_symm (Nat.lt_succ_iff.mp k.2)]
  LinearEquiv.ofBijective (deRhamPoincarePairing n k)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-- **Flat de Rham ring & canonical Poincaré duality capstone** (companion to Theorem 2.3):
Stokes' theorem `∫_{𝕋ⁿ} dη = 0`, graded-commutative and associative cup product
`H*_dR(𝕋ⁿ) ≅ Λ*(ℝⁿ)`, and canonical metric-independent wedge-integral Poincaré duality
`H^k_dR(𝕋ⁿ) ≃ₗ[ℝ] (H^{n-k}_dR(𝕋ⁿ))*`. -/
theorem thm_flat_derham_ring_poincare (n : ℕ) :
    (∀ (hn : 1 ≤ n) (η : AllSobolevForm n (n - 1)),
      torusIntegral n (smoothFormCast (show (n - 1) + 1 = n by omega) (smoothD n (n - 1) η)) =
        0) ∧
    (∀ (p q : Fin (n + 1)) (hpq : p.1 + q.1 ≤ n)
      (a : SmoothDeRham n p) (b : SmoothDeRham n q),
      smoothDeRhamEquivExtForm n ⟨p.1 + q.1, by omega⟩ (deRhamCup n p q hpq a b) =
        wedgeForm n p.1 q.1
          (smoothDeRhamEquivExtForm n p a) (smoothDeRhamEquivExtForm n q b)) ∧
    (∀ (p q : Fin (n + 1)) (hpq : p.1 + q.1 ≤ n)
      (a : SmoothDeRham n p) (b : SmoothDeRham n q),
      deRhamCup n q p (by rw [add_comm]; exact hpq) b a =
        (-1 : ℝ) ^ (p.1 * q.1) •
          smoothDeRhamCast (Fin.ext (add_comm p.1 q.1) :
            (⟨p.1 + q.1, Nat.lt_succ_of_le hpq⟩ : Fin (n + 1)) =
              ⟨q.1 + p.1, Nat.lt_succ_of_le (by rw [add_comm]; exact hpq)⟩)
            (deRhamCup n p q hpq a b)) ∧
    (∀ (k : Fin (n + 1)),
      Nonempty (SmoothDeRham n k ≃ₗ[ℝ] Module.Dual ℝ (SmoothDeRham n ⟨n - k.1, by omega⟩))) :=
  ⟨fun hn η => torusIntegral_smoothD_eq_zero hn η,
    fun p q hpq a b => smoothDeRhamEquivExtForm_cup p q hpq a b,
    fun p q hpq a b => deRhamCup_graded_comm p q hpq a b,
    fun k => ⟨deRhamPoincareEquiv n k⟩⟩

end BotgeAnalysis2Lean.Flat
