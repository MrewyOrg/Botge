/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.SmoothComplexForms

/-!
# Flat complex torus Dolbeault Hodge theory, Hard Lefschetz, and `∂∂̄`-lemma (Theorems 4.1 & 4.2)

Proves the complete flat Kähler Hodge theory on `(𝕋^{2m}, J₀, g₀)`:

* **Theorem 4.1 (`thm_flat_dolbeault_hodge`):**
  - Compactness of `DomBoth.incl`, finite-dimensionality, closed ranges, orthogonal Dolbeault
    Hodge decomposition via `thm_complex_compactness_fredholm` and `thm_complex_closed_range_hodge`.
  - `dolbeaultHarmonicEquivFormPQ : harmonic^{p,q} ≃ₗᵢ[ℂ] FormPQ m p q`, Hodge numbers
    `h^{p,q} = m.choose p * m.choose q`, and `smoothDolbeaultEquivHarmonic`.
  - Hodge `(p, q)`-decomposition of `Complexify (SmoothDeRham (2 * m) k)` and Betti–Hodge sum
    formula.
  - Hodge symmetry `hodgeSymmetryEquiv : harmonic^{p,q} ≃ₗᵢ⋆[ℂ] harmonic^{q,p}`
    (`h^{p,q} = h^{q,p}`).
  - Serre duality `serreAntiEquiv : harmonic^{p,q} ≃ₗᵢ⋆[ℂ] harmonic^{m-p,m-q}`,
    `serrePairing`, and `serreDualityEquiv : harmonic^{p,q} ≃ₗ[ℂ] Dual ℂ harmonic^{m-p,m-q}`.
* **Theorem 4.2 (`thm_flat_hard_lefschetz`):**
  - `FlatHarmonicAt m k` and `flatHarmonicSL2Rep m : SL2Rep m (FlatHarmonicAt m)` transported from
    `pointwiseSL2Rep m`.
  - Hard Lefschetz isomorphism `L^{m-k} : ℌ^k ≃ₗ[ℂ] ℌ^{2m-k}` (`k ≤ m`), primitive decomposition,
    and dimension formula.
  - Explicit flat `∂∂̄`-lemma (`flat_ddbar_lemma`) and pure `(p, q)` corollary
    (`flat_ddbar_lemma_of_formPQ`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace LinearPMap BigOperators ENNReal
open Filter Topology Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat
open ComplexHilbertComplexAt

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part A: Dolbeault harmonics, Hodge numbers, and smooth Dolbeault cohomology -/

private theorem dolbeaultHarmonic_coeff_zero_of_ne_zero {m p q : ℕ}
    (h : (dolbeaultSegment m p q).harmonic) {ν : Freq (2 * m)} (hν : ν ≠ 0) :
    complexSobolevCoeff h.1.1 ν = 0 := by
  rcases mem_kerSubC_iff.mp h.2.1 with ⟨hdom1, hd1⟩
  rcases mem_kerSubC_iff.mp h.2.2 with ⟨hdom0, hd0⟩
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hl1 : ‖delBarSymbol m (p + q) (fun j => (ν j : ℝ)) (complexSobolevCoeff h.1.1 ν)‖ ^ 2 =
      0 := by
    have hz : complexSobolevCoeff (delBarOp m p q ⟨h.1, hdom1⟩).1 ν = 0 := by
      have h1 := congrArg (fun z : L2FormPQ m p (q + 1) => complexSobolevCoeff z.1 ν) hd1
      have hz0 : complexSobolevCoeff (0 : ComplexL2Form m (p + (q + 1))) ν = 0 := by
        apply (cExtBasis m _).repr.injective; ext I; simp
      exact h1.trans hz0
    rw [delBarOp_coeff] at hz
    have h0 := (smul_eq_zero.mp hz).resolve_left hpi
    rw [h0, norm_zero, sq, mul_zero]
  have hpos : 0 < (1 / 2 : ℝ) * freqNormSq ν := by
    have := freqNormSq_ge_one_of_ne_zero hν; linarith
  have hfn : ∑ j : Fin (2 * m), (ν j : ℝ) ^ 2 = freqNormSq ν := rfl
  have hnorm0 : ‖complexSobolevCoeff h.1.1 ν‖ ^ 2 = 0 := by
    cases q with
    | zero =>
      have hk := kahler_symbol_delBar_norm_sq_q0 (fun j => (ν j : ℝ)) (h.1.2 ν)
      rw [hfn, hl1] at hk
      exact (mul_eq_zero.mp hk.symm).resolve_left hpos.ne'
    | succ q' =>
      have hl0 : ‖delBarStarSymbol m (p + q') (fun j => (ν j : ℝ))
          (complexSobolevCoeff h.1.1 ν)‖ ^ 2 = 0 := by
        have hz : complexSobolevCoeff (((delBarOp m p q')† ⟨h.1, hdom0⟩).1) ν = 0 := by
          have h1 := congrArg (fun z : L2FormPQ m p q' => complexSobolevCoeff z.1 ν) hd0
          have hz0 : complexSobolevCoeff (0 : ComplexL2Form m (p + q')) ν = 0 := by
            apply (cExtBasis m _).repr.injective; ext I; simp
          exact h1.trans hz0
        rw [delBarOp_adjoint_coeff] at hz
        have h0 := (smul_eq_zero.mp hz).resolve_left hpi
        rw [h0, norm_zero, sq, mul_zero]
      have hk : ‖delBarSymbol m (p + (q' + 1)) (fun j => (ν j : ℝ))
            (complexSobolevCoeff h.1.1 ν)‖ ^ 2 +
          ‖delBarStarSymbol m (p + q') (fun j => (ν j : ℝ))
            (complexSobolevCoeff h.1.1 ν)‖ ^ 2 =
          (1 / 2 : ℝ) * freqNormSq ν * ‖complexSobolevCoeff h.1.1 ν‖ ^ 2 := by
        have h1 : ∀ (k : ℕ) (hk : k = p + q' + 1) (β : CExtForm m k),
            ‖delBarSymbol m k (fun j => (ν j : ℝ)) β‖ ^ 2 +
              ‖delBarStarSymbol m (p + q') (fun j => (ν j : ℝ)) (hk ▸ β)‖ ^ 2 =
              (1 / 2 : ℝ) * (∑ j : Fin (2 * m), (ν j : ℝ) ^ 2) * ‖β‖ ^ 2 := by
          rintro _ rfl β
          exact kahler_symbol_delBar_norm_sq m (p + q' + 1) (fun j => (ν j : ℝ)) β
        have h2 := h1 (p + (q' + 1)) rfl (complexSobolevCoeff h.1.1 ν)
        rwa [hfn] at h2
      rw [hl1, hl0, add_zero] at hk
      exact (mul_eq_zero.mp hk.symm).resolve_left hpos.ne'
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm0)

/-- Isometric `ℂ`-linear equivalence between Dolbeault harmonic `(p, q)`-forms and
`FormPQ m p q`. -/
def dolbeaultHarmonicEquivFormPQ (m p q : ℕ) :
    (dolbeaultSegment m p q).harmonic ≃ₗᵢ[ℂ] FormPQ m p q where
  toFun h := ⟨complexSobolevCoeff h.1.1 0, h.1.2 0⟩
  invFun α :=
    ⟨cModeFormPQ m p q 0 α, by
      constructor
      · refine mem_kerSubC_iff.mpr ⟨cModeFormPQ_mem_delBarOp_domain 0 α, ?_⟩
        apply Subtype.ext; apply (complexL2Equiv m (p + (q + 1))).injective
        apply lp.ext; funext ν
        rw [complexL2Equiv_apply, complexL2Equiv_apply,
          show complexSobolevCoeff ((dolbeaultSegment m p q).d₁
            ⟨cModeFormPQ m p q 0 α, cModeFormPQ_mem_delBarOp_domain 0 α⟩).1 ν =
            complexSobolevCoeff (delBarOp m p q
              ⟨cModeFormPQ m p q 0 α, cModeFormPQ_mem_delBarOp_domain 0 α⟩).1 ν from rfl,
          delBarOp_coeff, cModeFormPQ_coeff, Submodule.coe_zero,
          show complexSobolevCoeff (0 : ComplexL2Form m (p + (q + 1))) ν = 0 by
            apply (cExtBasis m _).repr.injective; ext I; simp]
        by_cases hν : ν = 0
        · subst hν; simp [delBarSymbol, freqHolo]
        · rw [ite_eq_right hν, map_zero, smul_zero]
      · cases q with
        | zero =>
          refine mem_kerSubC_iff.mpr ?_
          have hdom : cModeFormPQ m p 0 0 α ∈ ((dolbeaultD0 m p 0)†).domain := by
            refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun _ => ?_⟩
            exact (inner_zero_left _).trans (inner_zero_right _).symm
          refine ⟨hdom, ?_⟩
          have hsub : ∀ a b : EuclideanSpace ℂ (Fin 0), a = b := fun a b => by
            ext i; exact Fin.elim0 i
          exact hsub _ _
        | succ q' =>
          have hmem : cModeFormPQ m p (q' + 1) 0 α ∈ ((delBarOp m p q')†).domain := by
            rw [delBarOp_adjoint_iff]
            refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
            refine summable_of_ne_finset_zero (s := {0}) fun ν hν => ?_
            have hne : ν ≠ 0 := fun h => hν (Finset.mem_singleton.mpr h)
            rw [cModeFormPQ_coeff, ite_eq_right hne, map_zero, smul_zero, norm_zero,
              show (2 : ℝ≥0∞).toReal = 2 by norm_num]
            norm_num
          refine mem_kerSubC_iff.mpr ⟨hmem, ?_⟩
          apply Subtype.ext; apply (complexL2Equiv m (p + q')).injective
          apply lp.ext; funext ν
          rw [complexL2Equiv_apply, complexL2Equiv_apply,
            show complexSobolevCoeff (((dolbeaultSegment m p (q' + 1)).d₀†
              ⟨cModeFormPQ m p (q' + 1) 0 α, hmem⟩).1) ν =
              complexSobolevCoeff (((delBarOp m p q')†
                ⟨cModeFormPQ m p (q' + 1) 0 α, hmem⟩).1) ν from rfl,
            delBarOp_adjoint_coeff, cModeFormPQ_coeff,
            show ((0 : DolbeaultPrev m p (q' + 1)) : L2FormPQ m p q').1 =
              (0 : ComplexL2Form m (p + q')) from rfl,
            show complexSobolevCoeff (0 : ComplexL2Form m (p + q')) ν = 0 by
              apply (cExtBasis m _).repr.injective; ext I; simp]
          by_cases hν : ν = 0
          · subst hν; simp [delBarStarSymbol, freqHolo]
          · rw [ite_eq_right hν, map_zero, smul_zero]⟩
  left_inv h := by
    apply Subtype.ext; apply Subtype.ext
    apply (complexL2Equiv m (p + q)).injective; apply lp.ext; funext ν
    rw [complexL2Equiv_apply, complexL2Equiv_apply, cModeFormPQ_coeff]
    by_cases hν : ν = 0
    · subst hν; simp
    · rw [ite_eq_right hν, dolbeaultHarmonic_coeff_zero_of_ne_zero h hν]
  right_inv α := by
    apply Subtype.ext; change complexSobolevCoeff (cModeFormPQ m p q 0 α).1 0 = α.1
    rw [cModeFormPQ_coeff, ite_eq_left rfl]
  map_add' h₁ h₂ := Subtype.ext (complexSobolevCoeff_add h₁.1.1 h₂.1.1 0)
  map_smul' z h := Subtype.ext (complexSobolevCoeff_smul z h.1.1 0)
  norm_map' h := by
    have hsq : ‖complexSobolevCoeff h.1.1 0‖ ^ 2 = ‖h.1.1‖ ^ 2 := by
      rw [complexL2_norm_sq_eq_tsum, tsum_eq_single 0]
      intro ν hν
      rw [dolbeaultHarmonic_coeff_zero_of_ne_zero h hν, norm_zero, sq, mul_zero]
    change ‖complexSobolevCoeff h.1.1 0‖ = ‖h.1.1‖
    nlinarith [norm_nonneg (complexSobolevCoeff h.1.1 0), norm_nonneg h.1.1]

/-- Hodge numbers of the complex torus: `h^{p,q}(𝕋^{2m}) = m.choose p * m.choose q`. -/
theorem finrank_dolbeaultHarmonic (m p q : ℕ) :
    Module.finrank ℂ (dolbeaultSegment m p q).harmonic = m.choose p * m.choose q := by
  rw [(dolbeaultHarmonicEquivFormPQ m p q).toLinearEquiv.finrank_eq, finrank_formPQ]

/-- Auxiliary lemma: `cSmoothDelBarLaplacian` at degree `k + 1` unfolds to `∂̄∂̄* + ∂̄*∂̄`. -/
private theorem cSmoothDelBarLaplacian_succ_eq (m k : ℕ)
    (η : ComplexSmoothForm m (k + 1)) :
    cSmoothDelBarLaplacian m (k + 1) η =
      smoothDelBar m k (smoothDelBarStar m k η) +
        smoothDelBarStar m (k + 1) (smoothDelBar m (k + 1) η) := by
  rw [cSmoothDelBarLaplacian, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]

private theorem smoothDolbeault_exact_succ_k {m p q' : ℕ}
    (η : ComplexSmoothForm m (p + (q' + 1)))
    (hdb0 : smoothDelBar m (p + (q' + 1)) η = 0)
    (h0 : complexSmoothCoeff η 0 = 0) :
    smoothDelBar m (p + q')
      ((2 : ℂ) • smoothDelBarStar m (p + q') (cSmoothGreen m (p + (q' + 1)) η)) = η := by
  let k := p + q'
  refine complexSmoothCoeff_ext fun ν => ?_
  by_cases hν : ν = 0
  · subst hν
    rw [h0, smoothDelBar_coeff]; simp [delBarSymbol, freqHolo]
  · set ξ : Fin (2 * m) → ℝ := fun j => (ν j : ℝ)
    set lam : ℝ := (2 * Real.pi) ^ 2 * freqNormSq ν
    have hlam_pos : 0 < lam := by
      have h1 := freqNormSq_ge_one_of_ne_zero hν
      have h2 : 0 < (2 * Real.pi) ^ 2 := by positivity
      nlinarith
    have hfn : ∑ j : Fin (2 * m), ξ j ^ 2 = freqNormSq ν := rfl
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hdb_ν : delBarSymbol m (k + 1) ξ (complexSmoothCoeff η ν) = 0 := by
      have h := congrArg (fun x => complexSmoothCoeff x ν) hdb0
      rw [smoothDelBar_coeff, complexSmoothCoeff_zero] at h
      exact (smul_eq_zero.mp h).resolve_left hpi_ne
    have hsym : (2 : ℂ) • delBarSymbol m k ξ
        (delBarStarSymbol m k ξ (complexSmoothCoeff η ν)) =
        (freqNormSq ν : ℂ) • complexSmoothCoeff η ν := by
      have hd := dSymbol_laplacian_succ m k ξ (complexSmoothCoeff η ν)
      rw [hfn] at hd
      have hlap := (kahler_symbol_laplacian_eq_succ m k ξ (complexSmoothCoeff η ν)).2
      rw [hdb_ν, map_zero, add_zero] at hlap
      exact hlap.symm.trans hd
    rw [smoothDelBar_coeff, complexSmoothCoeff_smul, smoothDelBarStar_coeff]
    rw [cSmoothGreen_coeff (m := m) (k := p + (q' + 1)) η ν, greenScalar, ite_eq_right hν,
      map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul, smul_smul]
    have hre : (2 * (Real.pi : ℂ)) * (2 : ℂ) * (2 * (Real.pi : ℂ)) * ((lam⁻¹ : ℝ) : ℂ) =
        ((2 * (Real.pi : ℂ)) ^ 2 * ((lam⁻¹ : ℝ) : ℂ)) * (2 : ℂ) := by ring
    dsimp only [k] at hsym
    rw [hre, mul_smul, hsym, smul_smul]
    have hmul : ((2 * (Real.pi : ℂ)) ^ 2 * ((lam⁻¹ : ℝ) : ℂ)) * (freqNormSq ν : ℂ) = 1 := by
      have hinv : (lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hlam_pos.ne'
      have hlam_eq : (lam : ℂ) = (2 * (Real.pi : ℂ)) ^ 2 * (freqNormSq ν : ℂ) := by
        simp only [lam]; push_cast; ring
      calc ((2 * (Real.pi : ℂ)) ^ 2 * ((lam⁻¹ : ℝ) : ℂ)) * (freqNormSq ν : ℂ)
          = ((2 * (Real.pi : ℂ)) ^ 2 * (freqNormSq ν : ℂ)) * ((lam⁻¹ : ℝ) : ℂ) := by ring
        _ = (lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ) := by rw [← hlam_eq]
        _ = 1 := hinv
    rw [hmul, one_smul]

/-- Auxiliary lemma: if `ω` is a `∂̄`-closed smooth `(p, q)`-form with zero constant Fourier mode,
then `ω` is `∂̄`-exact in `SmoothFormPQ`. -/
theorem smoothDolbeault_exact_of_zero_mode (m p q : ℕ)
    (ω : SmoothFormPQ m p q) (hdb0 : smoothDelBar m (p + q) ω.1 = 0)
    (h0 : complexSmoothCoeff ω.1 0 = 0) :
    ω ∈ LinearMap.range (smoothDelBarPQIn m p q) := by
  cases q with
  | zero =>
    have hP0 : cSmoothHarmProj m (p + 0) ω.1 = 0 :=
      complexSmoothCoeff_ext fun ν => by
        rw [cSmoothHarmProj_coeff, complexSmoothCoeff_zero]
        by_cases hν : ν = 0 <;> simp [hν, h0]
    have hdec : ω.1 = (2 : ℂ) • cSmoothDelBarLaplacian m (p + 0)
        (cSmoothGreen m (p + 0) ω.1) := by
      have hg := cSmoothLaplacian_comp_green m (p + 0) ω.1
      rw [hP0, sub_zero, cSmoothLaplacian_eq_two_delBar] at hg
      exact hg.symm
    have hdb_g : smoothDelBar m (p + 0) (cSmoothGreen m (p + 0) ω.1) = 0 := by
      rw [cSmoothGreen_comm_smoothDelBar, hdb0, map_zero]
    have hω0 : ω.1 = 0 := by
      cases p with
      | zero =>
        rw [hdec]
        change (2 : ℂ) • smoothDelBarStar m 0 (smoothDelBar m 0 _) = 0
        rw [hdb_g, map_zero, smul_zero]
      | succ p' =>
        rw [hdec]
        have hl : cSmoothDelBarLaplacian m (p' + 1) (cSmoothGreen m (p' + 1) ω.1) =
            smoothDelBar m p' (smoothDelBarStar m p' (cSmoothGreen m (p' + 1) ω.1)) +
              smoothDelBarStar m (p' + 1) (smoothDelBar m (p' + 1)
                (cSmoothGreen m (p' + 1) ω.1)) :=
          cSmoothDelBarLaplacian_succ_eq m p' _
        have hst0 : smoothDelBarStar m p' (cSmoothGreen m (p' + 1) ω.1) = 0 :=
          complexSmoothCoeff_ext fun ν => by
            rw [smoothDelBarStar_coeff, cSmoothGreen_coeff, map_smul, complexSmoothCoeff_zero,
              delBarStarSymbol_eq_zero_of_formPQ_zero _ (ω.2 ν), smul_zero, smul_zero]
        rw [hl, hst0, map_zero, hdb_g, map_zero]
        exact (congrArg ((2 : ℂ) • ·) (add_zero (0 : ComplexSmoothForm m (p' + 1)))).trans
          (smul_zero (2 : ℂ))
    exact ⟨PUnit.unit, Subtype.ext hω0.symm⟩
  | succ q' =>
    have hmem_pre : (2 : ℂ) • smoothDelBarStar m (p + q')
        (cSmoothGreen m (p + (q' + 1)) ω.1) ∈ SmoothFormPQ m p q' := fun ν => by
      rw [complexSmoothCoeff_smul, smoothDelBarStar_coeff]
      rw [cSmoothGreen_coeff (m := m) (k := p + (q' + 1)) ω.1 ν, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (delBarStarSymbol_mem_formPQ _ (ω.2 ν))))
    refine ⟨⟨_, hmem_pre⟩, Subtype.ext ?_⟩
    exact smoothDolbeault_exact_succ_k ω.1 hdb0 h0

/-- Canonical `ℂ`-linear isomorphism `SmoothDolbeault m p q ≃ₗ[ℂ] harmonic^{p,q}`. -/
def smoothDolbeaultEquivHarmonic (m p q : ℕ) :
    SmoothDolbeault m p q ≃ₗ[ℂ] (dolbeaultSegment m p q).harmonic :=
  let toHarm : LinearMap.ker (smoothDelBarPQ m p q) →ₗ[ℂ] (dolbeaultSegment m p q).harmonic :=
    { toFun := fun ω =>
        (dolbeaultHarmonicEquivFormPQ m p q).symm ⟨complexSmoothCoeff ω.1.1 0, ω.1.2 0⟩
      map_add' := fun ω η =>
        (congrArg (dolbeaultHarmonicEquivFormPQ m p q).symm
          (Subtype.ext (complexSmoothCoeff_add ω.1.1 η.1.1 0))).trans
          ((dolbeaultHarmonicEquivFormPQ m p q).symm.map_add _ _)
      map_smul' := fun z ω =>
        (congrArg (dolbeaultHarmonicEquivFormPQ m p q).symm
          (Subtype.ext (complexSmoothCoeff_smul z ω.1.1 0))).trans
          ((dolbeaultHarmonicEquivFormPQ m p q).symm.map_smul _ _) }
  have hker : LinearMap.ker toHarm =
      (LinearMap.range (smoothDelBarPQIn m p q)).comap
        (LinearMap.ker (smoothDelBarPQ m p q)).subtype := by
    ext ω; constructor
    · intro hω
      have h0 : complexSmoothCoeff ω.1.1 0 = 0 := by
        have h1 : (dolbeaultHarmonicEquivFormPQ m p q (toHarm ω)).1 =
            (dolbeaultHarmonicEquivFormPQ m p q 0).1 :=
          congrArg (fun h => (dolbeaultHarmonicEquivFormPQ m p q h).1)
            (LinearMap.mem_ker.mp hω)
        have h2 : (dolbeaultHarmonicEquivFormPQ m p q (toHarm ω)).1 =
            complexSmoothCoeff ω.1.1 0 :=
          congrArg Subtype.val ((dolbeaultHarmonicEquivFormPQ m p q).apply_symm_apply
            ⟨complexSmoothCoeff ω.1.1 0, ω.1.2 0⟩)
        have h3 : (dolbeaultHarmonicEquivFormPQ m p q 0).1 = 0 :=
          congrArg Subtype.val (dolbeaultHarmonicEquivFormPQ m p q).map_zero
        exact h2.symm.trans (h1.trans h3)
      exact smoothDolbeault_exact_of_zero_mode m p q ω.1
        (congrArg Subtype.val (LinearMap.mem_ker.mp ω.2)) h0
    · rintro ⟨β, hβ⟩
      refine LinearMap.mem_ker.mpr ?_
      apply (dolbeaultHarmonicEquivFormPQ m p q).injective
      apply Subtype.ext
      have h2 : (dolbeaultHarmonicEquivFormPQ m p q (toHarm ω)).1 =
          complexSmoothCoeff ω.1.1 0 :=
        congrArg Subtype.val ((dolbeaultHarmonicEquivFormPQ m p q).apply_symm_apply
          ⟨complexSmoothCoeff ω.1.1 0, ω.1.2 0⟩)
      have h3 : (dolbeaultHarmonicEquivFormPQ m p q 0).1 = 0 :=
        congrArg Subtype.val (dolbeaultHarmonicEquivFormPQ m p q).map_zero
      refine h2.trans (Eq.trans ?_ h3.symm)
      have hω_eq : ω.1 = smoothDelBarPQIn m p q β := hβ.symm
      rw [hω_eq]
      cases q with
      | zero => exact complexSmoothCoeff_zero 0
      | succ q' =>
        change complexSmoothCoeff (smoothDelBar m (p + q') β.1) 0 = 0
        rw [smoothDelBar_coeff]; simp [delBarSymbol, freqHolo]
  have hsurj : Function.Surjective toHarm := fun h => by
    let α := dolbeaultHarmonicEquivFormPQ m p q h
    let ω := cModeSmoothPQ m p q 0 α
    have hcl : ω ∈ LinearMap.ker (smoothDelBarPQ m p q) := by
      refine LinearMap.mem_ker.mpr (Subtype.ext (complexSmoothCoeff_ext fun ν => ?_))
      rw [show (smoothDelBarPQ m p q ω).1 = smoothDelBar m (p + q) ω.1 from rfl,
        smoothDelBar_coeff, cModeSmoothPQ_coeff, Submodule.coe_zero, complexSmoothCoeff_zero]
      by_cases hν : ν = 0
      · subst hν; simp [delBarSymbol, freqHolo]
      · rw [ite_eq_right hν, map_zero, smul_zero]
    refine ⟨⟨ω, hcl⟩, ?_⟩
    apply (dolbeaultHarmonicEquivFormPQ m p q).injective
    apply Subtype.ext
    have h2 : (dolbeaultHarmonicEquivFormPQ m p q (toHarm ⟨ω, hcl⟩)).1 =
        complexSmoothCoeff ω.1 0 :=
      congrArg Subtype.val ((dolbeaultHarmonicEquivFormPQ m p q).apply_symm_apply
        ⟨complexSmoothCoeff ω.1 0, ω.2 0⟩)
    rw [h2, cModeSmoothPQ_coeff]
    simp only [↓reduceIte]
    rfl
  (Submodule.quotEquivOfEq _ _ hker).symm.trans (LinearMap.quotKerEquivOfSurjective toHarm hsurj)

/-! ### Part B: Hodge decomposition, Hodge symmetry, Serre duality, and Theorem 4.1 -/

/-- Lift a real linear equivalence `V ≃ₗ[ℝ] W` to `Complexify V ≃ₗ[ℂ] Complexify W`. -/
def complexifyLinearEquiv {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) : Complexify V ≃ₗ[ℂ] Complexify W where
  toFun := Complexify.mapLM e.toLinearMap
  invFun := Complexify.mapLM e.symm.toLinearMap
  left_inv x := by apply Complexify.ext <;> exact e.symm_apply_apply _
  right_inv y := by apply Complexify.ext <;> exact e.apply_symm_apply _
  map_add' x y := map_add _ x y
  map_smul' z x := map_smul _ z x

/-- Linear equivalence `CExtForm m k ≃ₗ[ℂ] Π p : Fin (k + 1), FormPQ m p (k - p)`. -/
def cExtFormEquivProdFormPQ (m k : ℕ) :
    CExtForm m k ≃ₗ[ℂ] ((p : Fin (k + 1)) → FormPQ m p.1 (k - p.1)) where
  toFun α p :=
    ⟨projPQ m p.1 (k - p.1) ((cExtFormCast (show p.1 + (k - p.1) = k by omega)).symm α),
     projPQ_mem m p.1 (k - p.1) _⟩
  invFun f := ∑ p : Fin (k + 1), cExtFormCast (show p.1 + (k - p.1) = k by omega) (f p).1
  left_inv α := sum_projPQ_eq_id m k α
  right_inv f := by
    funext p₀; apply Subtype.ext
    change projPQ m p₀.1 (k - p₀.1) ((cExtFormCast _).symm
      (∑ p : Fin (k + 1), cExtFormCast _ (f p).1)) = (f p₀).1
    rw [map_sum, map_sum, Finset.sum_eq_single p₀]
    · rw [LinearIsometryEquiv.symm_apply_apply, projPQ_eq_self_of_mem (f p₀).2]
    · intro p _ hne
      have hmem : cExtFormCast (show p.1 + (k - p.1) = k by omega) (f p).1 ∈
          FormPQAt m p.1 (k - p.1) k := by
        simp only [FormPQAt, dite_eq_left (show p.1 + (k - p.1) = k by omega)]
        exact ⟨(f p).1, (f p).2, rfl⟩
      have hz := projPQ_eq_zero_of_mem_other (show p₀.1 + (k - p₀.1) = k by omega)
        (show p.1 + (k - p.1) = k by omega)
        (fun heq => hne (Fin.ext (congrArg Prod.fst heq).symm)) hmem
      exact (cExtFormCast _).injective (by rwa [map_zero])
    · intro h; exact absurd (Finset.mem_univ _) h
  map_add' α β := by
    funext p; apply Subtype.ext; change projPQ _ _ _ ((cExtFormCast _).symm (α + β)) = _
    rw [map_add, map_add]; rfl
  map_smul' z α := by
    funext p; apply Subtype.ext; change projPQ _ _ _ ((cExtFormCast _).symm (z • α)) = _
    rw [map_smul, map_smul]; rfl

/-- Hodge `(p, q)`-decomposition of complexified smooth de Rham cohomology on `𝕋^{2m}`. -/
def flatHodgeDecompEquiv (m : ℕ) (k : Fin (2 * m + 1)) :
    Complexify (SmoothDeRham (2 * m) k) ≃ₗ[ℂ]
      ((p : Fin (k.1 + 1)) → (dolbeaultSegment m p.1 (k.1 - p.1)).harmonic) :=
  (complexifyLinearEquiv (smoothDeRhamEquivFlatHarmonic (2 * m) k)).trans
    ((Complexify.mapLinearIsometryEquiv (flatHarmonicEquivExtForm (2 * m) k)).toLinearEquiv.trans
      ((cExtFormEquivProdFormPQ m k.1).trans
        (LinearEquiv.piCongrRight fun p =>
          (dolbeaultHarmonicEquivFormPQ m p.1 (k.1 - p.1)).symm.toLinearEquiv)))

/-- Betti–Hodge sum identity `b_k = ∑_{p + q = k} h^{p,q}`. -/
theorem finrank_flatHodgeDecomp (m : ℕ) (k : Fin (2 * m + 1)) :
    Module.finrank ℂ (Complexify (flatSegment (2 * m) k).harmonic) =
      ∑ p : Fin (k.1 + 1), Module.finrank ℂ (dolbeaultSegment m p.1 (k.1 - p.1)).harmonic := by
  have : ∀ i : Fin (k.1 + 1),
      FiniteDimensional ℂ (dolbeaultSegment m i.1 (k.1 - i.1)).harmonic := fun i => by
    have : FiniteDimensional ℂ (CExtForm m (i.1 + (k.1 - i.1))) :=
      Module.Finite.of_basis (cExtBasis m _).toBasis
    exact (dolbeaultHarmonicEquivFormPQ m i.1 (k.1 - i.1)).symm.toLinearEquiv.finiteDimensional
  have e : Complexify (flatSegment (2 * m) k).harmonic ≃ₗ[ℂ]
      ((p : Fin (k.1 + 1)) → (dolbeaultSegment m p.1 (k.1 - p.1)).harmonic) :=
    (Complexify.mapLinearIsometryEquiv (flatHarmonicEquivExtForm (2 * m) k)).toLinearEquiv.trans
      ((cExtFormEquivProdFormPQ m k.1).trans
        (LinearEquiv.piCongrRight fun p =>
          (dolbeaultHarmonicEquivFormPQ m p.1 (k.1 - p.1)).symm.toLinearEquiv))
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-- Conjugate-linear Hodge symmetry `harmonic^{p,q} ≃ₗᵢ⋆[ℂ] harmonic^{q,p}`. -/
def hodgeSymmetryEquiv (m p q : ℕ) :
    (dolbeaultSegment m p q).harmonic ≃ₗᵢ⋆[ℂ] (dolbeaultSegment m q p).harmonic :=
  let conjFormPQ : FormPQ m p q ≃ₗᵢ⋆[ℂ] FormPQ m q p :=
    { toFun := fun α => ⟨cExtFormCast (Nat.add_comm p q) (Complexify.cconj α.1),
        cconj_mem_formPQ α.2⟩
      invFun := fun β => ⟨cExtFormCast (Nat.add_comm q p) (Complexify.cconj β.1),
        cconj_mem_formPQ β.2⟩
      left_inv := fun α => Subtype.ext (by
        have h : ∀ {a b : ℕ} (h1 : a = b) (x : CExtForm m a),
            cExtFormCast h1.symm (Complexify.cconj (cExtFormCast h1 x)) = Complexify.cconj x := by
          intro a b h1 x; subst h1; rfl
        dsimp only
        rw [h (Nat.add_comm p q), Complexify.cconj_cconj])
      right_inv := fun β => Subtype.ext (by
        have h : ∀ {a b : ℕ} (h1 : a = b) (x : CExtForm m a),
            cExtFormCast h1.symm (Complexify.cconj (cExtFormCast h1 x)) = Complexify.cconj x := by
          intro a b h1 x; subst h1; rfl
        dsimp only
        rw [h (Nat.add_comm q p), Complexify.cconj_cconj])
      map_add' := fun α β => Subtype.ext (by
        have hadd : Complexify.cconj (α.1 + β.1) = Complexify.cconj α.1 + Complexify.cconj β.1 :=
          by apply Complexify.ext <;> simp
        change cExtFormCast (Nat.add_comm p q) (Complexify.cconj (α.1 + β.1)) =
          cExtFormCast (Nat.add_comm p q) (Complexify.cconj α.1) +
            cExtFormCast (Nat.add_comm p q) (Complexify.cconj β.1)
        rw [hadd, map_add])
      map_smul' := fun z α => Subtype.ext (by
        change cExtFormCast (Nat.add_comm p q) (Complexify.cconj (z • α.1)) =
          conj z • cExtFormCast (Nat.add_comm p q) (Complexify.cconj α.1)
        rw [Complexify.cconj_smul_complex, map_smul])
      norm_map' := fun α => by
        change ‖cExtFormCast (Nat.add_comm p q) (Complexify.cconj α.1)‖ = ‖α.1‖
        rw [(cExtFormCast _).norm_map, Complexify.norm_cconj] }
  (dolbeaultHarmonicEquivFormPQ m p q).trans
    (conjFormPQ.trans (dolbeaultHarmonicEquivFormPQ m q p).symm)

/-- Hodge symmetry dimension equality `h^{p,q} = h^{q,p}`. -/
theorem hodgeSymmetry_finrank (m p q : ℕ) :
    Module.finrank ℂ (dolbeaultSegment m p q).harmonic =
      Module.finrank ℂ (dolbeaultSegment m q p).harmonic := by
  rw [finrank_dolbeaultHarmonic, finrank_dolbeaultHarmonic, mul_comm]

/-- Conjugate-linear Serre duality isometry `harmonic^{p,q} ≃ₗᵢ⋆[ℂ] harmonic^{m-p,m-q}`. -/
def serreAntiEquiv (m p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    (dolbeaultSegment m p q).harmonic ≃ₗᵢ⋆[ℂ] (dolbeaultSegment m (m - p) (m - q)).harmonic :=
  have hbar_add : ∀ {k : ℕ} (hk : k ≤ 2 * m) (x y : CExtForm m k),
      barHodgeStar hk (x + y) = barHodgeStar hk x + barHodgeStar hk y := fun hk x y => by
    rw [barHodgeStar, map_add, barHodgeStar, barHodgeStar]
    apply Complexify.ext
    · simp only [Complexify.cconj_re, Complexify.add_re]
    · simp only [Complexify.cconj_im, Complexify.add_im]; abel
  have hbar_smul : ∀ {k : ℕ} (hk : k ≤ 2 * m) (z : ℂ) (x : CExtForm m k),
      barHodgeStar hk (z • x) = conj z • barHodgeStar hk x := fun hk z x => by
    rw [barHodgeStar, map_smul, Complexify.cconj_smul_complex, barHodgeStar]
  let serreFormPQ : FormPQ m p q ≃ₗᵢ⋆[ℂ] FormPQ m (m - p) (m - q) :=
    { toFun := fun α =>
        ⟨cExtFormCast (show 2 * m - (p + q) = (m - p) + (m - q) by omega)
          (barHodgeStar (by omega) α.1), barHodgeStar_mem_formPQ hp hq α.2⟩
      invFun := fun β =>
        ⟨((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) •
          cExtFormCast (show 2 * m - ((m - p) + (m - q)) = p + q by omega)
            (barHodgeStar (by omega) β.1), by
          have hmem := barHodgeStar_mem_formPQ (show m - p ≤ m by omega)
            (show m - q ≤ m by omega) β.2
          have hcast : cExtFormCast (show 2 * m - ((m - p) + (m - q)) = p + q by omega)
              (barHodgeStar (by omega) β.1) =
              cExtFormCast (show (m - (m - p)) + (m - (m - q)) = p + q by omega)
                (cExtFormCast (show 2 * m - ((m - p) + (m - q)) =
                  (m - (m - p)) + (m - (m - q)) by omega)
                  (barHodgeStar (by omega) β.1)) := by
            rw [cExtFormCast_cExtFormCast]
          have hmem' : cExtFormCast (show 2 * m - ((m - p) + (m - q)) = p + q by omega)
              (barHodgeStar (by omega) β.1) ∈ FormPQ m p q := by
            rw [hcast]
            have hcast_pq : ∀ {p₁ p₂ q₁ q₂ : ℕ} (hp' : p₁ = p₂) (hq' : q₁ = q₂)
                {α : CExtForm m (p₁ + q₁)}, α ∈ FormPQ m p₁ q₁ →
                cExtFormCast (by rw [hp', hq']) α ∈ FormPQ m p₂ q₂ := by
              intro p₁ p₂ q₁ q₂ hp' hq' α hα; subst hp'; subst hq'; rwa [cExtFormCast_refl]
            exact hcast_pq (by omega) (by omega) hmem
          exact Submodule.smul_mem _ _ hmem'⟩
      left_inv := fun α => Subtype.ext (by
        have h1 : ∀ {a b : ℕ} (h : a = b) (hb : b ≤ 2 * m) (ha : a ≤ 2 * m) (x : CExtForm m a),
            barHodgeStar hb (cExtFormCast h x) =
              cExtFormCast (show 2 * m - a = 2 * m - b by omega) (barHodgeStar ha x) := by
          intro a b h hb ha x; subst h; rfl
        dsimp only
        rw [h1 _ _ (show 2 * m - (p + q) ≤ 2 * m by omega), cExtFormCast_cExtFormCast,
          barHodgeStar_barHodgeStar (by omega) α.1, smul_smul, ← mul_pow,
          show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul])
      right_inv := fun β => Subtype.ext (by
        have h1 : ∀ {a b : ℕ} (h : a = b) (hb : b ≤ 2 * m) (ha : a ≤ 2 * m) (x : CExtForm m a),
            barHodgeStar hb (cExtFormCast h x) =
              cExtFormCast (show 2 * m - a = 2 * m - b by omega) (barHodgeStar ha x) := by
          intro a b h hb ha x; subst h; rfl
        have hsign : conj ((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) =
            (-1 : ℂ) ^ (((m - p) + (m - q)) * (2 * m - ((m - p) + (m - q)))) := by
          have heq : (p + q) * (2 * m - (p + q)) =
              ((m - p) + (m - q)) * (2 * m - ((m - p) + (m - q))) := by
            have hsum : (m - p) + (m - q) = 2 * m - (p + q) := by omega
            have hsum2 : 2 * m - ((m - p) + (m - q)) = p + q := by omega
            rw [hsum2, hsum, mul_comm]
          rw [map_pow, map_neg, map_one, heq]
        dsimp only
        rw [hbar_smul, hsign, map_smul, h1 _ _ (show 2 * m - ((m - p) + (m - q)) ≤ 2 * m by omega),
          cExtFormCast_cExtFormCast, barHodgeStar_barHodgeStar (by omega) β.1, smul_smul,
          ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul])
      map_add' := fun α β => Subtype.ext (by
        change cExtFormCast _ (barHodgeStar _ (α.1 + β.1)) =
          cExtFormCast _ (barHodgeStar _ α.1) + cExtFormCast _ (barHodgeStar _ β.1)
        rw [hbar_add, map_add])
      map_smul' := fun z α => Subtype.ext (by
        change cExtFormCast _ (barHodgeStar _ (z • α.1)) =
          conj z • cExtFormCast _ (barHodgeStar _ α.1)
        rw [hbar_smul, map_smul])
      norm_map' := fun α => by
        change ‖cExtFormCast _ (barHodgeStar _ α.1)‖ = ‖α.1‖
        rw [(cExtFormCast _).norm_map, norm_barHodgeStar] }
  (dolbeaultHarmonicEquivFormPQ m p q).trans
    (serreFormPQ.trans (dolbeaultHarmonicEquivFormPQ m (m - p) (m - q)).symm)

/-- Serre duality dimension equality `h^{p,q} = h^{m-p,m-q}`. -/
theorem serreDuality_finrank (m p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    Module.finrank ℂ (dolbeaultSegment m p q).harmonic =
      Module.finrank ℂ (dolbeaultSegment m (m - p) (m - q)).harmonic := by
  rw [finrank_dolbeaultHarmonic, finrank_dolbeaultHarmonic,
    Nat.choose_symm hp, Nat.choose_symm hq]

/-- Top-form basis index `Finset.univ : FormIdx (2 * m) (2 * m)`. -/
def topFormIdx (m : ℕ) : FormIdx (2 * m) (2 * m) :=
  ⟨Finset.univ, by
    change (Finset.univ : Finset (Fin (2 * m))).card = 2 * m
    rw [Finset.card_univ, Fintype.card_fin]⟩

/-- Serre wedge pairing `H^{p,q} × H^{m-p,m-q} → ℂ` given by the top-form coefficient of `α ∧ β`. -/
def serrePairing (m p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    (dolbeaultSegment m p q).harmonic →ₗ[ℂ]
      (dolbeaultSegment m (m - p) (m - q)).harmonic →ₗ[ℂ] ℂ where
  toFun h₁ :=
    { toFun := fun h₂ =>
        let α := (dolbeaultHarmonicEquivFormPQ m p q h₁).1
        let β := (dolbeaultHarmonicEquivFormPQ m (m - p) (m - q) h₂).1
        (cExtBasis m (2 * m)).repr
          (cExtFormCast (show (p + q) + ((m - p) + (m - q)) = 2 * m by omega)
            (cWedge m (p + q) ((m - p) + (m - q)) α β)) (topFormIdx m)
      map_add' := fun h₂ h₂' => by
        simp only [map_add, Submodule.coe_add, WithLp.ofLp_add, Pi.add_apply]
      map_smul' := fun z h₂ => by
        simp only [map_smul, SetLike.val_smul, RingHom.id_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul] }
  map_add' h₁ h₁' := by
    apply LinearMap.ext; intro h₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      Submodule.coe_add, WithLp.ofLp_add, Pi.add_apply]
  map_smul' z h₁ := by
    apply LinearMap.ext; intro h₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      map_smul, SetLike.val_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- Injectivity of the Serre duality wedge-and-integrate pairing. -/
theorem serrePairing_injective (m p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    Function.Injective (serrePairing m p q hp hq) := by
  rw [injective_iff_map_eq_zero]
  intro h₁ hh₁
  let β := serreAntiEquiv m p q hp hq h₁
  have hval := congrArg (fun f => f β) hh₁
  change (cExtBasis m (2 * m)).repr
    (cExtFormCast (show (p + q) + ((m - p) + (m - q)) = 2 * m by omega)
      (cWedge m (p + q) ((m - p) + (m - q))
        (dolbeaultHarmonicEquivFormPQ m p q h₁).1
        (dolbeaultHarmonicEquivFormPQ m (m - p) (m - q) β).1)) (topFormIdx m) = 0 at hval
  have hβ_eq : (dolbeaultHarmonicEquivFormPQ m (m - p) (m - q) β).1 =
      cExtFormCast (show 2 * m - (p + q) = (m - p) + (m - q) by omega)
        (barHodgeStar (by omega) (dolbeaultHarmonicEquivFormPQ m p q h₁).1) := by
    dsimp only [β, serreAntiEquiv]
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hβ_eq] at hval
  have hcast : ∀ {a b : ℕ} (h : a = b) (ha : (p + q) + a = 2 * m) (hb : (p + q) + b = 2 * m)
      (x : CExtForm m (p + q)) (y : CExtForm m a),
      cExtFormCast hb (cWedge m (p + q) b x (cExtFormCast h y)) =
      cExtFormCast ha (cWedge m (p + q) a x y) := by
    intro a b h ha hb x y; subst h; rfl
  rw [hcast _ (Nat.add_sub_of_le (by omega : p + q ≤ 2 * m)) _,
    cWedge_barHodgeStar_inner (by omega : p + q ≤ 2 * m),
    map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    OrthonormalBasis.repr_self] at hval
  have h1top : (EuclideanSpace.single (topFormIdx m) (1 : ℂ)).ofLp (topFormIdx m) = 1 := by
    simp
  have hval' :
      @inner ℂ _ _ (dolbeaultHarmonicEquivFormPQ m p q h₁).1
        (dolbeaultHarmonicEquivFormPQ m p q h₁).1 = 0 := by
    have hmul :
        @inner ℂ _ _ (dolbeaultHarmonicEquivFormPQ m p q h₁).1
          (dolbeaultHarmonicEquivFormPQ m p q h₁).1 *
        (EuclideanSpace.single (topFormIdx m) (1 : ℂ)).ofLp (topFormIdx m) = 0 := by
      exact hval
    rwa [h1top, mul_one] at hmul
  have h0 := inner_self_eq_zero.mp hval'
  exact (dolbeaultHarmonicEquivFormPQ m p q).injective
    (Subtype.ext (h0.trans
      (congrArg Subtype.val (dolbeaultHarmonicEquivFormPQ m p q).map_zero).symm))

/-- Canonical `ℂ`-linear Serre duality isomorphism
`harmonic^{p,q} ≃ₗ[ℂ] Module.Dual ℂ harmonic^{m-p,m-q}`. -/
def serreDualityEquiv (m p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    (dolbeaultSegment m p q).harmonic ≃ₗ[ℂ]
      Module.Dual ℂ (dolbeaultSegment m (m - p) (m - q)).harmonic :=
  have hinj : Function.Injective (serrePairing m p q hp hq) :=
    serrePairing_injective m p q hp hq
  have : FiniteDimensional ℂ (CExtForm m (p + q)) :=
    Module.Finite.of_basis (cExtBasis m _).toBasis
  have : FiniteDimensional ℂ (CExtForm m ((m - p) + (m - q))) :=
    Module.Finite.of_basis (cExtBasis m _).toBasis
  have : FiniteDimensional ℂ (dolbeaultSegment m p q).harmonic :=
    (dolbeaultHarmonicEquivFormPQ m p q).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (dolbeaultSegment m (m - p) (m - q)).harmonic :=
    (dolbeaultHarmonicEquivFormPQ m (m - p) (m - q)).symm.toLinearEquiv.finiteDimensional
  LinearEquiv.ofBijective (serrePairing m p q hp hq)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, serreDuality_finrank m p q hp hq])).mp hinj
      |> fun hsurj => ⟨hinj, hsurj⟩)

/-- **Theorem 4.1 (Flat Complex Torus Dolbeault Hodge Theory, Symmetry, and Serre Duality)**:
for every complex dimension `m` and bidegree `(p, q)`, establishes compactness, closed ranges,
orthogonal Dolbeault Hodge decomposition, `SmoothDolbeault ≃ₗ[ℂ] harmonic`,
`Cohomology ≃ₗ[ℂ] harmonic`, `harmonic ≃ₗᵢ[ℂ] FormPQ`, Hodge numbers `m.choose p * m.choose q`,
Hodge `(p, q)`-decomposition of complexified smooth de Rham cohomology, Hodge symmetry, and
Serre duality. -/
theorem thm_flat_dolbeault_hodge (m : ℕ) :
    (∀ p q : ℕ,
      IsCompactOperator (ComplexHilbertComplexAt.DomBoth.incl (dolbeaultSegment m p q)) ∧
      FiniteDimensional ℂ (dolbeaultSegment m p q).harmonic ∧
      IsClosed ((dolbeaultSegment m p q).im₀ : Set (L2FormPQ m p q)) ∧
      IsClosed (rangeSubC (dolbeaultSegment m p q).d₁ : Set (L2FormPQ m p (q + 1))) ∧
      (∀ u : L2FormPQ m p q,
        ∃! t : (dolbeaultSegment m p q).harmonic × (dolbeaultSegment m p q).im₀ ×
            (dolbeaultSegment m p q).im₁Star,
          ⟪t.1.1, t.2.1.1⟫_ℂ = 0 ∧ ⟪t.1.1, t.2.2.1⟫_ℂ = 0 ∧ ⟪t.2.1.1, t.2.2.1⟫_ℂ = 0 ∧
          u = t.1.1 + t.2.1.1 + t.2.2.1 ∧
          ‖u‖ ^ 2 = ‖t.1.1‖ ^ 2 + ‖t.2.1.1‖ ^ 2 + ‖t.2.2.1‖ ^ 2) ∧
      Nonempty (SmoothDolbeault m p q ≃ₗ[ℂ] (dolbeaultSegment m p q).harmonic) ∧
      Nonempty ((dolbeaultSegment m p q).Cohomology ≃ₗ[ℂ] (dolbeaultSegment m p q).harmonic) ∧
      Nonempty ((dolbeaultSegment m p q).harmonic ≃ₗᵢ[ℂ] FormPQ m p q) ∧
      Module.finrank ℂ (dolbeaultSegment m p q).harmonic = m.choose p * m.choose q ∧
      Nonempty ((dolbeaultSegment m p q).harmonic ≃ₗᵢ⋆[ℂ] (dolbeaultSegment m q p).harmonic) ∧
      Module.finrank ℂ (dolbeaultSegment m p q).harmonic =
        Module.finrank ℂ (dolbeaultSegment m q p).harmonic) ∧
    (∀ p q : ℕ, p ≤ m → q ≤ m →
      Nonempty ((dolbeaultSegment m p q).harmonic ≃ₗᵢ⋆[ℂ]
        (dolbeaultSegment m (m - p) (m - q)).harmonic) ∧
      Nonempty ((dolbeaultSegment m p q).harmonic ≃ₗ[ℂ]
        Module.Dual ℂ (dolbeaultSegment m (m - p) (m - q)).harmonic) ∧
      Module.finrank ℂ (dolbeaultSegment m p q).harmonic =
        Module.finrank ℂ (dolbeaultSegment m (m - p) (m - q)).harmonic) ∧
    (∀ k : Fin (2 * m + 1),
      Nonempty (Complexify (SmoothDeRham (2 * m) k) ≃ₗ[ℂ]
        ((p : Fin (k.1 + 1)) → (dolbeaultSegment m p.1 (k.1 - p.1)).harmonic)) ∧
      Module.finrank ℂ (Complexify (flatSegment (2 * m) k).harmonic) =
        ∑ p : Fin (k.1 + 1), Module.finrank ℂ (dolbeaultSegment m p.1 (k.1 - p.1)).harmonic) := by
  refine ⟨fun p q => ?_, fun p q hp hq => ?_, fun k => ?_⟩
  · have hcomp := dolbeaultSegment_compact m p q
    have hfr := (dolbeaultSegment m p q).thm_complex_compactness_fredholm hcomp
    have hho := (dolbeaultSegment m p q).thm_complex_closed_range_hodge hfr.2.1 hfr.2.2.1
    exact ⟨hcomp, hfr.1, hfr.2.1, hfr.2.2.1, hho.2.2.1,
      ⟨smoothDolbeaultEquivHarmonic m p q⟩, hho.2.2.2.1,
      ⟨dolbeaultHarmonicEquivFormPQ m p q⟩, finrank_dolbeaultHarmonic m p q,
      ⟨hodgeSymmetryEquiv m p q⟩, hodgeSymmetry_finrank m p q⟩
  · exact ⟨⟨serreAntiEquiv m p q hp hq⟩, ⟨serreDualityEquiv m p q hp hq⟩,
      serreDuality_finrank m p q hp hq⟩
  · exact ⟨⟨flatHodgeDecompEquiv m k⟩, finrank_flatHodgeDecomp m k⟩

/-! ### Part C: Flat Hard Lefschetz, primitive decomposition, `∂∂̄`-lemma, and Theorem 4.2 -/

/-- Wrapper holding `Complexify (flatSegment (2 * m) ⟨k, hk⟩).harmonic` for `k ≤ 2 * m` and
`PUnit` above `2 * m` (avoiding `if`-instance diamonds in `SL2Rep`). -/
structure FlatHarmonicAt (m k : ℕ) where
  /-- Underlying harmonic form when `k ≤ 2 * m`. -/
  val : ∀ _ : k ≤ 2 * m, Complexify (flatSegment (2 * m) ⟨k, by omega⟩).harmonic

namespace FlatHarmonicAt

@[ext] theorem ext {m k : ℕ} {x y : FlatHarmonicAt m k} (h : ∀ hk, x.val hk = y.val hk) :
    x = y := by
  cases x; cases y; congr; funext hk; exact h hk

instance instAddCommGroup (m k : ℕ) : AddCommGroup (FlatHarmonicAt m k) where
  zero := ⟨fun _ => 0⟩
  add x y := ⟨fun hk => x.val hk + y.val hk⟩
  neg x := ⟨fun hk => -x.val hk⟩
  sub x y := ⟨fun hk => x.val hk - y.val hk⟩
  nsmul n x := ⟨fun hk => n • x.val hk⟩
  zsmul n x := ⟨fun hk => n • x.val hk⟩
  add_assoc _ _ _ := FlatHarmonicAt.ext fun _ => add_assoc _ _ _
  zero_add _ := FlatHarmonicAt.ext fun _ => zero_add _
  add_zero _ := FlatHarmonicAt.ext fun _ => add_zero _
  add_comm _ _ := FlatHarmonicAt.ext fun _ => add_comm _ _
  neg_add_cancel _ := FlatHarmonicAt.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := FlatHarmonicAt.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := FlatHarmonicAt.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := FlatHarmonicAt.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := FlatHarmonicAt.ext fun _ => zero_zsmul _
  zsmul_succ' _ _ := FlatHarmonicAt.ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := FlatHarmonicAt.ext fun _ => SubNegMonoid.zsmul_neg' _ _

instance instModuleComplex (m k : ℕ) : Module ℂ (FlatHarmonicAt m k) where
  smul z x := ⟨fun hk => z • x.val hk⟩
  one_smul _ := FlatHarmonicAt.ext fun _ => one_smul _ _
  mul_smul _ _ _ := FlatHarmonicAt.ext fun _ => mul_smul _ _ _
  smul_zero _ := FlatHarmonicAt.ext fun _ => smul_zero _
  smul_add _ _ _ := FlatHarmonicAt.ext fun _ => smul_add _ _ _
  add_smul _ _ _ := FlatHarmonicAt.ext fun _ => add_smul _ _ _
  zero_smul _ := FlatHarmonicAt.ext fun _ => zero_smul _ _

end FlatHarmonicAt

/-- `ℂ`-linear equivalence `FlatHarmonicAt m k ≃ₗ[ℂ] CExtForm m k` for every `k : ℕ`. -/
def flatHarmonicAtEquivCExt (m k : ℕ) : FlatHarmonicAt m k ≃ₗ[ℂ] CExtForm m k :=
  if hk : k ≤ 2 * m then
    let e := (Complexify.mapLinearIsometryEquiv
      (flatHarmonicEquivExtForm (2 * m) ⟨k, by omega⟩)).toLinearEquiv
    { toFun := fun x => e (x.val hk)
      invFun := fun α => ⟨fun _ => e.symm α⟩
      left_inv := fun x => FlatHarmonicAt.ext fun _ => e.symm_apply_apply _
      right_inv := fun α => e.apply_symm_apply α
      map_add' := fun x y => e.map_add (x.val hk) (y.val hk)
      map_smul' := fun z x => e.map_smul z (x.val hk) }
  else
    have hsub : Subsingleton (CExtForm m k) := by
      have : IsEmpty (FormIdx (2 * m) k) := ⟨fun I => by
        have h1 : I.val.card = k := I.prop
        have h2 : I.val.card ≤ 2 * m := by simpa using Finset.card_le_univ I.val
        omega⟩
      exact ⟨fun a b => (cExtBasis m k).repr.injective (by ext I; exact isEmptyElim I)⟩
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun x => FlatHarmonicAt.ext fun h => absurd h hk
      right_inv := fun α => hsub.elim _ _
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun _ _ => (smul_zero _).symm }

/-- `𝔰𝔩₂(ℂ)` representation on the flat torus complex harmonic forms `FlatHarmonicAt m`. -/
def flatHarmonicSL2Rep (m : ℕ) : SL2Rep m (FlatHarmonicAt m) where
  zero_above k hk := by
    exact ⟨fun x y => FlatHarmonicAt.ext fun h => by omega⟩
  L k := ((flatHarmonicAtEquivCExt m (k + 2)).symm.toLinearMap.comp
    ((lefschetzOp m k).toLinearMap.comp (flatHarmonicAtEquivCExt m k).toLinearMap))
  Λ k := ((flatHarmonicAtEquivCExt m k).symm.toLinearMap.comp
    ((dualLefschetzOp m k).toLinearMap.comp (flatHarmonicAtEquivCExt m (k + 2)).toLinearMap))
  comm_zero := fun x => by
    apply (flatHarmonicAtEquivCExt m 0).injective
    simpa [LinearMap.comp_apply] using lefschetz_comm_zero m (flatHarmonicAtEquivCExt m 0 x)
  comm_one := fun x => by
    apply (flatHarmonicAtEquivCExt m 1).injective
    simpa [LinearMap.comp_apply] using lefschetz_comm_one m (flatHarmonicAtEquivCExt m 1 x)
  comm_succ_succ k := fun x => by
    apply (flatHarmonicAtEquivCExt m (k + 2)).injective
    simpa [LinearMap.comp_apply] using
      lefschetz_comm_succ_succ m k (flatHarmonicAtEquivCExt m (k + 2) x)

/-- **Flat `∂∂̄`-lemma**: for any smooth `(k + 2)`-form `α` with `∂ α = 0` and `∂̄ α = 0`, if `α`
is `∂`-exact, `∂̄`-exact, or `d`-exact, then `α = ∂ ∂̄ β` for the explicit smooth form
`β = 4 ∂̄* ∂* G² α`. -/
theorem flat_ddbar_lemma {m k : ℕ} (α : ComplexSmoothForm m (k + 2))
    (hdel : smoothDel m (k + 2) α = 0)
    (hdelBar : smoothDelBar m (k + 2) α = 0)
    (hexact : (∃ η, smoothDel m (k + 1) η = α) ∨
              (∃ η, smoothDelBar m (k + 1) η = α) ∨
              (∃ η, cSmoothD m (k + 1) η = α)) :
    let β := (4 : ℂ) • smoothDelBarStar m k (smoothDelStar m (k + 1)
      (cSmoothGreen m (k + 2) (cSmoothGreen m (k + 2) α)))
    α = smoothDel m (k + 1) (smoothDelBar m k β) := by
  intro β
  have hzero_mode : complexSmoothCoeff α 0 = 0 := by
    rcases hexact with ⟨η, rfl⟩ | ⟨η, rfl⟩ | ⟨η, rfl⟩
    · rw [smoothDel_coeff]; simp [delSymbol, freqHolo]
    · rw [smoothDelBar_coeff]; simp [delBarSymbol, freqHolo]
    · rw [cSmoothD_coeff]; simp [dSymbol]
  refine complexSmoothCoeff_ext fun ν => ?_
  by_cases hν : ν = 0
  · subst hν
    rw [hzero_mode, smoothDel_coeff]; simp [delSymbol, freqHolo]
  · set ξ : Fin (2 * m) → ℝ := fun j => (ν j : ℝ)
    set lam : ℝ := (2 * Real.pi) ^ 2 * freqNormSq ν
    have hlam_pos : 0 < lam := by
      have h1 := freqNormSq_ge_one_of_ne_zero hν
      have h2 : 0 < (2 * Real.pi) ^ 2 := by positivity
      nlinarith
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    have hfn : ∑ j : Fin (2 * m), ξ j ^ 2 = freqNormSq ν := rfl
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hdel_ν : delSymbol m (k + 2) ξ (complexSmoothCoeff α ν) = 0 := by
      have h := congrArg (fun x => complexSmoothCoeff x ν) hdel
      rw [smoothDel_coeff, complexSmoothCoeff_zero] at h
      exact (smul_eq_zero.mp h).resolve_left hpi_ne
    have hdelBar_ν : delBarSymbol m (k + 2) ξ (complexSmoothCoeff α ν) = 0 := by
      have h := congrArg (fun x => complexSmoothCoeff x ν) hdelBar
      rw [smoothDelBar_coeff, complexSmoothCoeff_zero] at h
      exact (smul_eq_zero.mp h).resolve_left hpi_ne
    have hanti := kahler_symbol_delBar_delStar_anti_succ m (k + 1) ξ (complexSmoothCoeff α ν)
    rw [hdelBar_ν, map_zero, add_zero] at hanti
    have hlap_mid := kahler_symbol_laplacian_eq_succ m k ξ
      (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν))
    have hlap_mid_eq : (2 : ℂ) •
        delBarSymbol m k ξ (delBarStarSymbol m k ξ
          (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν))) =
        (freqNormSq ν : ℂ) • delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν) := by
      have hd := dSymbol_laplacian_succ m k ξ (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν))
      rw [hfn] at hd
      have h := hlap_mid.2.symm.trans hd
      rw [hanti, map_zero, add_zero] at h
      exact h
    have hlap_top := kahler_symbol_laplacian_eq_succ m (k + 1) ξ (complexSmoothCoeff α ν)
    have hlap_top_del :
        (2 : ℂ) • delSymbol m (k + 1) ξ (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν)) =
        (freqNormSq ν : ℂ) • complexSmoothCoeff α ν := by
      have hd := dSymbol_laplacian_succ m (k + 1) ξ (complexSmoothCoeff α ν)
      rw [hfn] at hd
      have h := (hlap_top.2.symm.trans hd)
      rw [← hlap_top.1, hdel_ν, map_zero, add_zero] at h
      exact h
    have hcoeff_β : complexSmoothCoeff (smoothDel m (k + 1) (smoothDelBar m k β)) ν =
        (((4 : ℂ) * ((2 * Real.pi) ^ 2 : ℂ) * ((2 * Real.pi) ^ 2 : ℂ) *
          (((lam : ℝ)⁻¹ : ℝ) : ℂ) * (((lam : ℝ)⁻¹ : ℝ) : ℂ))) •
          delSymbol m (k + 1) ξ (delBarSymbol m k ξ (delBarStarSymbol m k ξ
            (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν)))) := by
      rw [smoothDel_coeff, smoothDelBar_coeff, map_smul, complexSmoothCoeff_smul,
        smoothDelBarStar_coeff, smoothDelStar_coeff, cSmoothGreen_coeff, cSmoothGreen_coeff,
        greenScalar, ite_eq_right hν]
      simp only [map_smul, smul_smul]
      congr 1; simp only [lam]; push_cast; ring
    rw [hcoeff_β]
    have hstep1 : (4 : ℂ) •
        delSymbol m (k + 1) ξ (delBarSymbol m k ξ (delBarStarSymbol m k ξ
          (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν)))) =
        ((freqNormSq ν : ℂ) * (freqNormSq ν : ℂ)) • complexSmoothCoeff α ν := by
      calc (4 : ℂ) • delSymbol m (k + 1) ξ (delBarSymbol m k ξ (delBarStarSymbol m k ξ
              (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν))))
          = (2 : ℂ) • delSymbol m (k + 1) ξ ((2 : ℂ) • delBarSymbol m k ξ
              (delBarStarSymbol m k ξ (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν)))) := by
              rw [map_smul, smul_smul]; norm_num
        _ = (2 : ℂ) • delSymbol m (k + 1) ξ
              ((freqNormSq ν : ℂ) • delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν)) := by
              rw [hlap_mid_eq]
        _ = (freqNormSq ν : ℂ) • ((2 : ℂ) • delSymbol m (k + 1) ξ
              (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν))) := by
              rw [map_smul, smul_comm]
        _ = ((freqNormSq ν : ℂ) * (freqNormSq ν : ℂ)) • complexSmoothCoeff α ν := by
              rw [hlap_top_del, smul_smul]
    calc complexSmoothCoeff α ν
        = (((lam : ℂ)⁻¹ * (lam : ℂ)⁻¹) * ((lam : ℂ) * (lam : ℂ))) • complexSmoothCoeff α ν := by
            have : ((lam : ℂ)⁻¹ * (lam : ℂ)⁻¹) * ((lam : ℂ) * (lam : ℂ)) = 1 := by
              field_simp [hlam_ne]
            rw [this, one_smul]
      _ = (((2 * Real.pi) ^ 2 : ℂ) * ((2 * Real.pi) ^ 2 : ℂ) *
            (((lam : ℝ)⁻¹ : ℝ) : ℂ) * (((lam : ℝ)⁻¹ : ℝ) : ℂ)) •
            (((freqNormSq ν : ℂ) * (freqNormSq ν : ℂ)) • complexSmoothCoeff α ν) := by
            rw [smul_smul]; congr 1; simp only [lam]; push_cast; ring
      _ = (((2 * Real.pi) ^ 2 : ℂ) * ((2 * Real.pi) ^ 2 : ℂ) *
            (((lam : ℝ)⁻¹ : ℝ) : ℂ) * (((lam : ℝ)⁻¹ : ℝ) : ℂ)) •
            ((4 : ℂ) • delSymbol m (k + 1) ξ (delBarSymbol m k ξ (delBarStarSymbol m k ξ
              (delStarSymbol m (k + 1) ξ (complexSmoothCoeff α ν))))) := by rw [← hstep1]
      _ = _ := by rw [smul_smul]; congr 1; ring

/-- Pure `(p, q)` corollary of `flat_ddbar_lemma`: `d α = 0` alone suffices. -/
theorem flat_ddbar_lemma_of_formPQ {m p q k : ℕ} (hdeg : p + q = k + 2)
    (α : ComplexSmoothForm m (p + q)) (hα : α ∈ SmoothFormPQ m p q)
    (hd : cSmoothD m (p + q) α = 0)
    (hexact : (∃ η, smoothDel m (k + 1) η = cast (by rw [hdeg]) α) ∨
              (∃ η, smoothDelBar m (k + 1) η = cast (by rw [hdeg]) α) ∨
              (∃ η, cSmoothD m (k + 1) η = cast (by rw [hdeg]) α)) :
    ∃ β : ComplexSmoothForm m k,
      cast (by rw [hdeg]) α = smoothDel m (k + 1) (smoothDelBar m k β) := by
  have ⟨hdel, hdelBar⟩ :=
    (smoothDel_and_smoothDelBar_eq_zero_iff_cSmoothD_of_formPQ hα).mpr hd
  have hcast_del : smoothDel m (k + 2) (cast (by rw [hdeg]) α) = 0 := by
    have h : ∀ {a b : ℕ} (hab : a = b) (x : ComplexSmoothForm m a),
        smoothDel m a x = 0 → smoothDel m b (cast (by rw [hab]) x) = 0 := by
      intro a b hab x hx; subst hab; exact hx
    exact h hdeg α hdel
  have hcast_delBar : smoothDelBar m (k + 2) (cast (by rw [hdeg]) α) = 0 := by
    have h : ∀ {a b : ℕ} (hab : a = b) (x : ComplexSmoothForm m a),
        smoothDelBar m a x = 0 → smoothDelBar m b (cast (by rw [hab]) x) = 0 := by
      intro a b hab x hx; subst hab; exact hx
    exact h hdeg α hdelBar
  exact ⟨_, flat_ddbar_lemma (cast (by rw [hdeg]) α) hcast_del hcast_delBar hexact⟩

/-- **Theorem 4.2 (Flat Complex Torus Hard Lefschetz, Primitive Decomposition, and `∂∂̄`-Lemma)**:
bundles the `𝔰𝔩₂(ℂ)` representation on complex harmonic forms, Hard Lefschetz isomorphism
`L^{m-k} : ℌ^k ≃ₗ[ℂ] ℌ^{2m-k}`, Lefschetz primitive decomposition and dimension formula, and the
flat `∂∂̄`-lemma. -/
theorem thm_flat_hard_lefschetz (m : ℕ) :
    (∀ k : ℕ, k ≤ m →
      Nonempty (FlatHarmonicAt m k ≃ₗ[ℂ] FlatHarmonicAt m (2 * m - k))) ∧
    (∀ k : ℕ, k ≤ 2 * m →
      Nonempty ((∀ r : Finset.Icc (k - m) (k / 2),
        (flatHarmonicSL2Rep m).primitive (k - 2 * r.1)) ≃ₗ[ℂ] FlatHarmonicAt m k)) ∧
    (∀ (k : ℕ) (α : ComplexSmoothForm m (k + 2)),
      smoothDel m (k + 2) α = 0 →
      smoothDelBar m (k + 2) α = 0 →
      ((∃ η, smoothDel m (k + 1) η = α) ∨
       (∃ η, smoothDelBar m (k + 1) η = α) ∨
       (∃ η, cSmoothD m (k + 1) η = α)) →
      ∃ β : ComplexSmoothForm m k, α = smoothDel m (k + 1) (smoothDelBar m k β)) := by
  have : ∀ k : ℕ, FiniteDimensional ℂ (FlatHarmonicAt m k) := fun k => by
    have : FiniteDimensional ℂ (CExtForm m k) := Module.Finite.of_basis (cExtBasis m k).toBasis
    exact (flatHarmonicAtEquivCExt m k).symm.finiteDimensional
  refine ⟨fun k hk => ⟨(flatHarmonicSL2Rep m).hardLefschetzEquiv hk⟩,
    fun k hk => ⟨(flatHarmonicSL2Rep m).primitiveDecompEquiv hk⟩,
    fun k α hd hdb hex => ⟨_, flat_ddbar_lemma α hd hdb hex⟩⟩

end BotgeAnalysis2Lean.Kahler
