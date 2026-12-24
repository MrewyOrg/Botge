/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.DolbeaultComplex

/-!
# Smooth complex forms, Fourier symbol operators, and smooth Kähler identities on `𝕋^{2m}`

Builds the smooth complex layer above `Kahler.DolbeaultComplex`:

* `complexSmoothAtLevel`, `complexSmoothCoeff`, `complexSmoothCoeff_ext`, `complexSmoothToL2`.
* `SmoothFormPQ m p q`, `cModeSmooth`, `cModeSmoothPQ`.
* `smoothSymbolOp`: uniform order-`d` polynomial-bounded Fourier multiplier lifting any
  `F : Freq (2 * m) → (CExtForm m k₁ →L[ℂ] CExtForm m k₂)` with `‖F ν‖ ≤ C * sobolevWeight d ν`
  to `ComplexSmoothForm m k₁ →ₗ[ℂ] ComplexSmoothForm m k₂`.
* `liftCExtSmooth`, `cSmoothD`, `cSmoothCodiff`, `smoothDel`, `smoothDelBar`, `smoothDelStar`,
  `smoothDelBarStar`, `cSmoothGreen`, `cSmoothHarmProj`, and `cSmoothD_eq_complexify_smoothD`.
* Smooth Dolbeault complex `smoothDelBarPQ`, `smoothDelBarPQIn`, `SmoothDolbeault`.
* Smooth Kähler identities, Green commutators, and `cSmoothLaplacian_comp_green`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators ENNReal
open Filter Topology Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part A: Smooth complex Fourier coefficients and `(p, q)`-forms -/

/-- Level-`s` Sobolev representative of a smooth complex `k`-form. -/
def complexSmoothAtLevel {m k : ℕ} (s : ℝ) (ω : ComplexSmoothForm m k) :
    ComplexSobolevForm m k s where
  re := WithLp.toLp 2 fun I => (ω.re I).atLevel s
  im := WithLp.toLp 2 fun I => (ω.im I).atLevel s

/-- Fourier coefficient `c(ν) = u_ν + i v_ν ∈ CExtForm m k` of a smooth complex form. -/
def complexSmoothCoeff {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    CExtForm m k :=
  complexSobolevCoeff (complexSmoothAtLevel 0 ω) ν

theorem complexSmoothAtLevel_coeff {m k : ℕ} (s : ℝ) (ω : ComplexSmoothForm m k)
    (ν : Freq (2 * m)) :
    complexSobolevCoeff (complexSmoothAtLevel s ω) ν = complexSmoothCoeff ω ν := by
  apply (cExtBasis m k).repr.injective; ext I
  rw [complexSobolevCoeff_repr, complexSmoothCoeff, complexSobolevCoeff_repr]
  change ((ω.re I).atLevel s).coeff ν + Complex.I * ((ω.im I).atLevel s).coeff ν =
    ((ω.re I).atLevel 0).coeff ν + Complex.I * ((ω.im I).atLevel 0).coeff ν
  rw [allSobolevForm_coeff_eq ω.re I s 0 ν, allSobolevForm_coeff_eq ω.im I s 0 ν]

theorem complexSmoothCoeff_zero {m k : ℕ} (ν : Freq (2 * m)) :
    complexSmoothCoeff (0 : ComplexSmoothForm m k) ν = 0 := by
  apply (cExtBasis m k).repr.injective; ext I
  rw [complexSmoothCoeff, complexSobolevCoeff_repr, map_zero]
  change (0 : ℂ) + Complex.I * 0 = 0
  simp

theorem complexSmoothCoeff_add {m k : ℕ} (ω η : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (ω + η) ν = complexSmoothCoeff ω ν + complexSmoothCoeff η ν := by
  exact complexSobolevCoeff_add (complexSmoothAtLevel 0 ω) (complexSmoothAtLevel 0 η) ν

theorem complexSmoothCoeff_smul {m k : ℕ} (z : ℂ) (ω : ComplexSmoothForm m k)
    (ν : Freq (2 * m)) :
    complexSmoothCoeff (z • ω) ν = z • complexSmoothCoeff ω ν := by
  apply (cExtBasis m k).repr.injective; ext I
  rw [complexSmoothCoeff, complexSobolevCoeff_repr, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, complexSmoothCoeff, complexSobolevCoeff_repr]
  change ((z.re • ω.re - z.im • ω.im) I |>.atLevel 0).coeff ν +
      Complex.I * ((z.im • ω.re + z.re • ω.im) I |>.atLevel 0).coeff ν =
    z * (((ω.re I).atLevel 0).coeff ν + Complex.I * ((ω.im I).atLevel 0).coeff ν)
  have h1 : ((z.re • ω.re - z.im • ω.im) I |>.atLevel 0).coeff ν =
      (z.re : ℂ) * ((ω.re I).atLevel 0).coeff ν - (z.im : ℂ) * ((ω.im I).atLevel 0).coeff ν := rfl
  have h2 : ((z.im • ω.re + z.re • ω.im) I |>.atLevel 0).coeff ν =
      (z.im : ℂ) * ((ω.re I).atLevel 0).coeff ν + (z.re : ℂ) * ((ω.im I).atLevel 0).coeff ν := rfl
  rw [h1, h2]
  apply Complex.ext <;> simp <;> ring

theorem complexSmoothCoeff_neg {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (-ω) ν = -complexSmoothCoeff ω ν := by
  rw [show -ω = (-1 : ℂ) • ω by simp, complexSmoothCoeff_smul]; simp

theorem complexSmoothCoeff_sub {m k : ℕ} (ω η : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (ω - η) ν = complexSmoothCoeff ω ν - complexSmoothCoeff η ν := by
  rw [sub_eq_add_neg, complexSmoothCoeff_add, complexSmoothCoeff_neg, sub_eq_add_neg]

private theorem eq_of_add_I_eq {a b c d : ℂ}
    (h1 : a + Complex.I * b = c + Complex.I * d)
    (h2 : a - Complex.I * b = c - Complex.I * d) : a = c ∧ b = d := by
  constructor
  · linear_combination (h1 + h2) / 2
  · have hsub : 2 * Complex.I * (b - d) = 0 := by linear_combination h1 - h2
    have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne)

theorem complexSmoothCoeff_ext {m k : ℕ} {ω η : ComplexSmoothForm m k}
    (h : ∀ ν : Freq (2 * m), complexSmoothCoeff ω ν = complexSmoothCoeff η ν) : ω = η := by
  have h_re_im : ∀ I : FormIdx (2 * m) k, ∀ s : ℝ, ∀ ν : Freq (2 * m),
      ((ω.re I).atLevel s).coeff ν = ((η.re I).atLevel s).coeff ν ∧
      ((ω.im I).atLevel s).coeff ν = ((η.im I).atLevel s).coeff ν := fun I s ν => by
    have h1 := congrArg (fun α => (cExtBasis m k).repr α I) (h ν)
    have h2 := congrArg (fun α => (cExtBasis m k).repr α I) (h (-ν))
    rw [complexSmoothCoeff, complexSmoothCoeff, complexSobolevCoeff_repr,
      complexSobolevCoeff_repr] at h1 h2
    have h2c : conj (((ω.re I).atLevel 0).coeff (-ν) +
        Complex.I * ((ω.im I).atLevel 0).coeff (-ν)) =
      conj (((η.re I).atLevel 0).coeff (-ν) +
        Complex.I * ((η.im I).atLevel 0).coeff (-ν)) := congrArg conj h2
    change ((ω.re I).atLevel 0).coeff ν + Complex.I * ((ω.im I).atLevel 0).coeff ν =
      ((η.re I).atLevel 0).coeff ν + Complex.I * ((η.im I).atLevel 0).coeff ν at h1
    simp only [map_add, map_mul, Complex.conj_I,
      ((ω.re I).atLevel 0).herm ν, ((ω.im I).atLevel 0).herm ν,
      ((η.re I).atLevel 0).herm ν, ((η.im I).atLevel 0).herm ν,
      starRingEnd_self_apply] at h2c
    rw [show -Complex.I * ((ω.im I).atLevel 0).coeff ν =
          -(Complex.I * ((ω.im I).atLevel 0).coeff ν) by ring,
        show -Complex.I * ((η.im I).atLevel 0).coeff ν =
          -(Complex.I * ((η.im I).atLevel 0).coeff ν) by ring,
        ← sub_eq_add_neg, ← sub_eq_add_neg] at h2c
    rw [allSobolevForm_coeff_eq ω.re I s 0 ν, allSobolevForm_coeff_eq η.re I s 0 ν,
      allSobolevForm_coeff_eq ω.im I s 0 ν, allSobolevForm_coeff_eq η.im I s 0 ν]
    exact eq_of_add_I_eq h1 h2c
  apply Complexify.ext
  · funext I; ext s ν; exact (h_re_im I s ν).1
  · funext I; ext s ν; exact (h_re_im I s ν).2

/-- Inclusion `ComplexSmoothForm m k →ₗ[ℂ] ComplexL2Form m k` at Sobolev level `0`. -/
def complexSmoothToL2 (m k : ℕ) : ComplexSmoothForm m k →ₗ[ℂ] ComplexL2Form m k where
  toFun := complexSmoothAtLevel 0
  map_add' _ _ := rfl
  map_smul' z ω := by
    apply Complexify.ext
    · apply WithLp.ofLp_injective 2; funext I; rfl
    · apply WithLp.ofLp_injective 2; funext I; rfl

theorem complexSmoothToL2_coeff {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSobolevCoeff (complexSmoothToL2 m k ω) ν = complexSmoothCoeff ω ν := rfl

/-- Single Fourier mode `α · e^{2πi ν · x}` as a smooth complex `k`-form. -/
def cModeSmooth (m k : ℕ) (ν : Freq (2 * m)) (α : CExtForm m k) : ComplexSmoothForm m k :=
  have hmem : ∀ s : ℝ, Memℓp (fun μ : Freq (2 * m) =>
      if μ = ν then (sobolevWeight s ν : ℂ) • α else 0) 2 := fun s =>
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
      (summable_of_ne_finset_zero (s := {ν}) fun μ hμ => by
        have hne : μ ≠ ν := fun h => hμ (Finset.mem_singleton.mpr h)
        simp [hne])
  let atLvl : ∀ s : ℝ, ComplexSobolevForm m k s := fun s =>
    (complexSobolevEquiv m k s).symm ⟨_, hmem s⟩
  have hval : ∀ s : ℝ, ∀ μ : Freq (2 * m),
      complexSobolevCoeff (atLvl s) μ = if μ = ν then α else 0 := fun s μ => by
    have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m k) 2 => f.1 μ)
      ((complexSobolevEquiv m k s).apply_symm_apply ⟨_, hmem s⟩)
    change (sobolevWeight s μ : ℂ) • complexSobolevCoeff (atLvl s) μ =
      if μ = ν then (sobolevWeight s ν : ℂ) • α else 0 at h
    have hne : (sobolevWeight s μ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s μ).ne'
    by_cases hμ : μ = ν
    · subst hμ; rw [ite_eq_left rfl] at h ⊢; exact smul_right_injective _ hne h
    · rw [ite_eq_right hμ] at h ⊢; exact (smul_eq_zero.mp h).resolve_left hne
  have hcompat : ∀ {s t : ℝ} (hst : s ≤ t) (I : FormIdx (2 * m) k),
      sobolevEmbed hst ((atLvl t).re.ofLp I) = (atLvl s).re.ofLp I ∧
      sobolevEmbed hst ((atLvl t).im.ofLp I) = (atLvl s).im.ofLp I := fun {s t} hst I => by
    have hpair : ∀ μ : Freq (2 * m),
        ((atLvl t).re.ofLp I).coeff μ = ((atLvl s).re.ofLp I).coeff μ ∧
        ((atLvl t).im.ofLp I).coeff μ = ((atLvl s).im.ofLp I).coeff μ := fun μ => by
      have h1 := congrArg (fun β => (cExtBasis m k).repr β I) (hval t μ)
      have h2 := congrArg (fun β => (cExtBasis m k).repr β I) (hval s μ)
      have h3 := congrArg (fun β => (cExtBasis m k).repr β I) (hval t (-μ))
      have h4 := congrArg (fun β => (cExtBasis m k).repr β I) (hval s (-μ))
      rw [complexSobolevCoeff_repr] at h1 h2 h3 h4
      have h12 : (((atLvl t).re.ofLp I).coeff μ + Complex.I * ((atLvl t).im.ofLp I).coeff μ) =
          (((atLvl s).re.ofLp I).coeff μ + Complex.I * ((atLvl s).im.ofLp I).coeff μ) :=
        h1.trans h2.symm
      have h34 : conj (((atLvl t).re.ofLp I).coeff (-μ) +
            Complex.I * ((atLvl t).im.ofLp I).coeff (-μ)) =
          conj (((atLvl s).re.ofLp I).coeff (-μ) +
            Complex.I * ((atLvl s).im.ofLp I).coeff (-μ)) := congrArg conj (h3.trans h4.symm)
      simp only [map_add, map_mul, Complex.conj_I,
        ((atLvl t).re.ofLp I).herm μ, ((atLvl t).im.ofLp I).herm μ,
        ((atLvl s).re.ofLp I).herm μ, ((atLvl s).im.ofLp I).herm μ,
        starRingEnd_self_apply] at h34
      rw [show -Complex.I * ((atLvl t).im.ofLp I).coeff μ =
            -(Complex.I * ((atLvl t).im.ofLp I).coeff μ) by ring,
          show -Complex.I * ((atLvl s).im.ofLp I).coeff μ =
            -(Complex.I * ((atLvl s).im.ofLp I).coeff μ) by ring,
          ← sub_eq_add_neg, ← sub_eq_add_neg] at h34
      exact eq_of_add_I_eq h12 h34
    constructor <;> (ext μ; rw [sobolevEmbed_coeff])
    · exact (hpair μ).1
    · exact (hpair μ).2
  { re := fun I => { atLevel := fun s => (atLvl s).re.ofLp I, compat := fun h => (hcompat h I).1 }
    im := fun I => { atLevel := fun s => (atLvl s).im.ofLp I, compat := fun h => (hcompat h I).2 } }

theorem cModeSmooth_coeff {m k : ℕ} (ν μ : Freq (2 * m)) (α : CExtForm m k) :
    complexSmoothCoeff (cModeSmooth m k ν α) μ = if μ = ν then α else 0 := by
  have hmem : Memℓp (fun ξ : Freq (2 * m) =>
      if ξ = ν then (sobolevWeight 0 ν : ℂ) • α else 0) 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
      (summable_of_ne_finset_zero (s := {ν}) fun ξ hξ => by
        have hne : ξ ≠ ν := fun h => hξ (Finset.mem_singleton.mpr h)
        simp [hne])
  have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m k) 2 => f.1 μ)
    ((complexSobolevEquiv m k 0).apply_symm_apply ⟨_, hmem⟩)
  change (sobolevWeight 0 μ : ℂ) • complexSmoothCoeff (cModeSmooth m k ν α) μ =
    if μ = ν then (sobolevWeight 0 ν : ℂ) • α else 0 at h
  rw [sobolevWeight_zero, sobolevWeight_zero, Complex.ofReal_one, one_smul, one_smul] at h
  exact h

/-- Smooth complex `(p, q)`-forms on `𝕋^{2m}`. -/
def SmoothFormPQ (m p q : ℕ) : Submodule ℂ (ComplexSmoothForm m (p + q)) where
  carrier := {ω | ∀ ν : Freq (2 * m), complexSmoothCoeff ω ν ∈ FormPQ m p q}
  zero_mem' ν := by rw [complexSmoothCoeff_zero]; exact Submodule.zero_mem _
  add_mem' hω hη ν := by rw [complexSmoothCoeff_add]; exact Submodule.add_mem _ (hω ν) (hη ν)
  smul_mem' z _ hω ν := by rw [complexSmoothCoeff_smul]; exact Submodule.smul_mem _ z (hω ν)

/-- Constant/single-mode smooth `(p, q)`-form. -/
def cModeSmoothPQ (m p q : ℕ) (ν : Freq (2 * m)) (α : FormPQ m p q) : SmoothFormPQ m p q :=
  ⟨cModeSmooth m (p + q) ν α.1, fun μ => by
    rw [cModeSmooth_coeff]
    by_cases hμ : μ = ν
    · rw [ite_eq_left hμ]; exact α.2
    · rw [ite_eq_right hμ]; exact Submodule.zero_mem _⟩

theorem cModeSmoothPQ_coeff {m p q : ℕ} (ν μ : Freq (2 * m)) (α : FormPQ m p q) :
    complexSmoothCoeff (cModeSmoothPQ m p q ν α).1 μ = if μ = ν then α.1 else 0 :=
  cModeSmooth_coeff ν μ α.1

/-! ### Part B: Uniform polynomial-bounded Fourier multiplier lift -/

theorem smoothSymbolOp_memℓp {m k₁ k₂ : ℕ} (d C : ℝ) (_hC : 0 ≤ C)
    (F : Freq (2 * m) → (CExtForm m k₁ →L[ℂ] CExtForm m k₂))
    (hF : ∀ ν : Freq (2 * m), ‖F ν‖ ≤ C * sobolevWeight d ν)
    (ω : ComplexSmoothForm m k₁) (s : ℝ) :
    Memℓp (fun ν : Freq (2 * m) =>
      (sobolevWeight s ν : ℂ) • F ν (complexSmoothCoeff ω ν)) 2 := by
  have hω := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (lp.memℓp (complexSobolevEquiv m k₁ (s + d) (complexSmoothAtLevel (s + d) ω)))
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => ?_)
    ((hω.congr fun ν => by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]).mul_left (C ^ 2))
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  change ‖(sobolevWeight s ν : ℂ) • F ν (complexSmoothCoeff ω ν)‖ ^ 2 ≤
    C ^ 2 * ‖(sobolevWeight (s + d) ν : ℂ) • complexSobolevCoeff
      (complexSmoothAtLevel (s + d) ω) ν‖ ^ 2
  rw [complexSmoothAtLevel_coeff, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_pos s ν).le,
    Real.norm_of_nonneg (sobolevWeight_pos (s + d) ν).le,
    sobolevWeight_add]
  have h1 := (F ν).le_opNorm (complexSmoothCoeff ω ν)
  have h2 : ‖F ν (complexSmoothCoeff ω ν)‖ ≤
      C * sobolevWeight d ν * ‖complexSmoothCoeff ω ν‖ :=
    h1.trans (mul_le_mul_of_nonneg_right (hF ν) (norm_nonneg _))
  have h3 : sobolevWeight s ν * ‖F ν (complexSmoothCoeff ω ν)‖ ≤
      C * (sobolevWeight s ν * sobolevWeight d ν * ‖complexSmoothCoeff ω ν‖) := by
    nlinarith [sobolevWeight_pos s ν]
  calc (sobolevWeight s ν * ‖F ν (complexSmoothCoeff ω ν)‖) ^ 2
      ≤ (C * (sobolevWeight s ν * sobolevWeight d ν * ‖complexSmoothCoeff ω ν‖)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sobolevWeight_pos s ν).le (norm_nonneg _)) h3 2
    _ = C ^ 2 * (sobolevWeight s ν * sobolevWeight d ν * ‖complexSmoothCoeff ω ν‖) ^ 2 := by
        ring

/-- Lift any Fourier multiplier `F` of order `d` (`‖F ν‖ ≤ C * sobolevWeight d ν`) to a
`ℂ`-linear map `ComplexSmoothForm m k₁ →ₗ[ℂ] ComplexSmoothForm m k₂`. -/
def smoothSymbolOp {m k₁ k₂ : ℕ} (d : ℝ) (C : ℝ) (hC : 0 ≤ C)
    (F : Freq (2 * m) → (CExtForm m k₁ →L[ℂ] CExtForm m k₂))
    (hF : ∀ ν : Freq (2 * m), ‖F ν‖ ≤ C * sobolevWeight d ν) :
    ComplexSmoothForm m k₁ →ₗ[ℂ] ComplexSmoothForm m k₂ :=
  let atLvl : ∀ (ω : ComplexSmoothForm m k₁) (s : ℝ), ComplexSobolevForm m k₂ s :=
    fun ω s => (complexSobolevEquiv m k₂ s).symm ⟨_, smoothSymbolOp_memℓp d C hC F hF ω s⟩
  have hval : ∀ (ω : ComplexSmoothForm m k₁) (s : ℝ) (ν : Freq (2 * m)),
      complexSobolevCoeff (atLvl ω s) ν = F ν (complexSmoothCoeff ω ν) := fun ω s ν => by
    let g : lp (fun _ : Freq (2 * m) => CExtForm m k₂) 2 :=
      ⟨_, smoothSymbolOp_memℓp d C hC F hF ω s⟩
    have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m k₂) 2 => f.1 ν)
      ((complexSobolevEquiv m k₂ s).apply_symm_apply g)
    rw [complexSobolevEquiv_apply] at h
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s ν).ne') h
  have hcompat : ∀ (ω : ComplexSmoothForm m k₁) {s t : ℝ} (hst : s ≤ t)
      (I : FormIdx (2 * m) k₂),
      sobolevEmbed hst ((atLvl ω t).re.ofLp I) = (atLvl ω s).re.ofLp I ∧
      sobolevEmbed hst ((atLvl ω t).im.ofLp I) = (atLvl ω s).im.ofLp I := fun ω {s t} hst I => by
    have hpair : ∀ μ : Freq (2 * m),
        ((atLvl ω t).re.ofLp I).coeff μ = ((atLvl ω s).re.ofLp I).coeff μ ∧
        ((atLvl ω t).im.ofLp I).coeff μ = ((atLvl ω s).im.ofLp I).coeff μ := fun μ => by
      have h1 := congrArg (fun β => (cExtBasis m k₂).repr β I) (hval ω t μ)
      have h2 := congrArg (fun β => (cExtBasis m k₂).repr β I) (hval ω s μ)
      have h3 := congrArg (fun β => (cExtBasis m k₂).repr β I) (hval ω t (-μ))
      have h4 := congrArg (fun β => (cExtBasis m k₂).repr β I) (hval ω s (-μ))
      rw [complexSobolevCoeff_repr] at h1 h2 h3 h4
      have h12 : (((atLvl ω t).re.ofLp I).coeff μ + Complex.I * ((atLvl ω t).im.ofLp I).coeff μ) =
          (((atLvl ω s).re.ofLp I).coeff μ + Complex.I * ((atLvl ω s).im.ofLp I).coeff μ) :=
        h1.trans h2.symm
      have hc := congrArg conj (h3.trans h4.symm)
      simp only [map_add, map_mul, Complex.conj_I,
        ((atLvl ω t).re.ofLp I).herm μ, ((atLvl ω t).im.ofLp I).herm μ,
        ((atLvl ω s).re.ofLp I).herm μ, ((atLvl ω s).im.ofLp I).herm μ,
        starRingEnd_self_apply] at hc
      rw [show -Complex.I * ((atLvl ω t).im.ofLp I).coeff μ =
            -(Complex.I * ((atLvl ω t).im.ofLp I).coeff μ) by ring,
          show -Complex.I * ((atLvl ω s).im.ofLp I).coeff μ =
            -(Complex.I * ((atLvl ω s).im.ofLp I).coeff μ) by ring,
          ← sub_eq_add_neg, ← sub_eq_add_neg] at hc
      exact eq_of_add_I_eq h12 hc
    constructor <;> (ext μ; rw [sobolevEmbed_coeff])
    · exact (hpair μ).1
    · exact (hpair μ).2
  let toFun : ComplexSmoothForm m k₁ → ComplexSmoothForm m k₂ := fun ω =>
    { re := fun I => { atLevel := fun s => (atLvl ω s).re.ofLp I,
                       compat := fun h => (hcompat ω h I).1 }
      im := fun I => { atLevel := fun s => (atLvl ω s).im.ofLp I,
                       compat := fun h => (hcompat ω h I).2 } }
  have hcoeff : ∀ (ω : ComplexSmoothForm m k₁) (ν : Freq (2 * m)),
      complexSmoothCoeff (toFun ω) ν = F ν (complexSmoothCoeff ω ν) := fun ω ν => hval ω 0 ν
  { toFun := toFun
    map_add' := fun ω η => complexSmoothCoeff_ext fun ν => by
      rw [complexSmoothCoeff_add, hcoeff, hcoeff, hcoeff, complexSmoothCoeff_add, map_add]
    map_smul' := fun z ω => complexSmoothCoeff_ext fun ν => by
      rw [RingHom.id_apply, complexSmoothCoeff_smul, hcoeff, hcoeff, complexSmoothCoeff_smul,
        map_smul] }

theorem smoothSymbolOp_coeff {m k₁ k₂ : ℕ} (d C : ℝ) (hC : 0 ≤ C)
    (F : Freq (2 * m) → (CExtForm m k₁ →L[ℂ] CExtForm m k₂))
    (hF : ∀ ν : Freq (2 * m), ‖F ν‖ ≤ C * sobolevWeight d ν)
    (ω : ComplexSmoothForm m k₁) (ν : Freq (2 * m)) :
    complexSmoothCoeff (smoothSymbolOp d C hC F hF ω) ν = F ν (complexSmoothCoeff ω ν) := by
  let g : lp (fun _ : Freq (2 * m) => CExtForm m k₂) 2 :=
    ⟨_, smoothSymbolOp_memℓp d C hC F hF ω 0⟩
  have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m k₂) 2 => f.1 ν)
    ((complexSobolevEquiv m k₂ 0).apply_symm_apply g)
  rw [complexSobolevEquiv_apply] at h
  change (sobolevWeight 0 ν : ℂ) • complexSmoothCoeff (smoothSymbolOp d C hC F hF ω) ν =
    (sobolevWeight 0 ν : ℂ) • F ν (complexSmoothCoeff ω ν) at h
  rw [sobolevWeight_zero, Complex.ofReal_one, one_smul, one_smul] at h
  exact h

/-! ### Part C: Smooth complex lifts and differential/Green operators -/

/-- Lift any constant pointwise operator `T : CExtForm m k₁ →L[ℂ] CExtForm m k₂` to smooth forms. -/
def liftCExtSmooth {m k₁ k₂ : ℕ} (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂) :
    ComplexSmoothForm m k₁ →ₗ[ℂ] ComplexSmoothForm m k₂ :=
  smoothSymbolOp 0 ‖T‖ (norm_nonneg T) (fun _ => T) (fun ν => by rw [sobolevWeight_zero, mul_one])

theorem liftCExtSmooth_coeff {m k₁ k₂ : ℕ} (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂)
    (ω : ComplexSmoothForm m k₁) (ν : Freq (2 * m)) :
    complexSmoothCoeff (liftCExtSmooth T ω) ν = T (complexSmoothCoeff ω ν) :=
  smoothSymbolOp_coeff _ _ _ _ _ ω ν

private theorem cWedgeUnit_opNorm_le {m k : ℕ} (j : Fin (2 * m)) :
    ‖cWedgeUnit m k j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α => ?_
  rw [one_mul]
  have hsq : ‖cWedgeUnit m k j α‖ ^ 2 ≤ ‖α‖ ^ 2 := by
    rw [← (cExtBasis m (k + 1)).repr.norm_map, ← (cExtBasis m k).repr.norm_map,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun J : FormIdx (2 * m) (k + 1) => j ∈ J.val)]
    have hz : ∑ J ∈ Finset.univ.filter (fun J : FormIdx (2 * m) (k + 1) => j ∉ J.val),
        ‖(cExtBasis m (k + 1)).repr (cWedgeUnit m k j α) J‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun J hJ => by
        rw [cWedgeUnit_repr, dite_eq_right (Finset.mem_filter.mp hJ).2]; simp
    rw [hz, add_zero]
    have hbij : ∑ J ∈ Finset.univ.filter (fun J : FormIdx (2 * m) (k + 1) => j ∈ J.val),
        ‖(cExtBasis m (k + 1)).repr (cWedgeUnit m k j α) J‖ ^ 2 =
        ∑ I ∈ Finset.univ.filter (fun I : FormIdx (2 * m) k => j ∉ I.val),
          ‖(cExtBasis m k).repr α I‖ ^ 2 := by
      refine Finset.sum_bij
        (fun J hJ => eraseIdx J j (Finset.mem_filter.mp hJ).2)
        (fun J hJ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [eraseIdx_val]; exact Finset.notMem_erase j J.val⟩)
        (fun J₁ hJ₁ J₂ hJ₂ heq => by
          apply Subtype.ext
          have h1 := congrArg (fun I : FormIdx (2 * m) k => insert j I.val) heq
          rw [eraseIdx_val, eraseIdx_val,
            Finset.insert_erase (Finset.mem_filter.mp hJ₁).2,
            Finset.insert_erase (Finset.mem_filter.mp hJ₂).2] at h1
          exact h1)
        (fun I hI => ⟨insertIdx I j (Finset.mem_filter.mp hI).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [insertIdx_val]; exact Finset.mem_insert_self j I.val⟩,
          by apply Subtype.ext; rw [eraseIdx_val, insertIdx_val,
            Finset.erase_insert (Finset.mem_filter.mp hI).2]⟩)
        (fun J hJ => by
          have hj : j ∈ J.val := (Finset.mem_filter.mp hJ).2
          rw [cWedgeUnit_repr, dite_eq_left hj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hs : |wedgeSign j (J.val.erase j)| = 1 := by
            rw [wedgeSign, abs_pow, abs_neg, abs_one, one_pow]
          rw [hs, one_mul])
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  nlinarith [norm_nonneg (cWedgeUnit m k j α), norm_nonneg α]

private theorem cInteriorUnit_opNorm_le {m k : ℕ} (j : Fin (2 * m)) :
    ‖cInteriorUnit m k j‖ ≤ 1 := by
  rw [← cWedgeUnit_adjoint, ContinuousLinearMap.adjoint.norm_map]
  exact cWedgeUnit_opNorm_le j

private theorem freqHolo_norm_le {m : ℕ} (ν : Freq (2 * m)) (a : Fin m) :
    2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖ ≤ sobolevWeight 1 ν := by
  have hsq : (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) ^ 2 ≤ sobolevWeight 1 ν ^ 2 := by
    rw [sobolevWeight_one_sq, freqBracketSq, mul_pow, freqHolo]
    have hns : ‖(1 / 2 : ℂ) * (((ν (xIdx a) : ℝ) : ℂ) - Complex.I * ((ν (yIdx a) : ℝ) : ℂ))‖ ^ 2 =
        (1 / 4 : ℝ) * ((ν (xIdx a) : ℝ) ^ 2 + (ν (yIdx a) : ℝ) ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hns]
    have hle : (ν (xIdx a) : ℝ) ^ 2 + (ν (yIdx a) : ℝ) ^ 2 ≤ freqNormSq ν := by
      change (ν (xIdx a) : ℝ) ^ 2 + (ν (yIdx a) : ℝ) ^ 2 ≤ ∑ j : Fin (2 * m), (ν j : ℝ) ^ 2
      have hpair : ∑ j ∈ ({xIdx a, yIdx a} : Finset (Fin (2 * m))), (ν j : ℝ) ^ 2 =
          (ν (xIdx a) : ℝ) ^ 2 + (ν (yIdx a) : ℝ) ^ 2 := Finset.sum_pair (xIdx_ne_yIdx a a)
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    nlinarith [sq_nonneg (2 * Real.pi), freqNormSq_nonneg ν]
  nlinarith [sobolevWeight_pos 1 ν,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (norm_nonneg (freqHolo (fun j => (ν j : ℝ)) a))]

private theorem dzOp_opNorm_le {m k : ℕ} (a : Fin m) : ‖dzOp m k a‖ ≤ 2 := by
  calc ‖cWedgeUnit m k (xIdx a) + Complex.I • cWedgeUnit m k (yIdx a)‖
      ≤ ‖cWedgeUnit m k (xIdx a)‖ + ‖Complex.I • cWedgeUnit m k (yIdx a)‖ := norm_add_le _ _
    _ = ‖cWedgeUnit m k (xIdx a)‖ + ‖cWedgeUnit m k (yIdx a)‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 1 + 1 := add_le_add (cWedgeUnit_opNorm_le _) (cWedgeUnit_opNorm_le _)
    _ = 2 := by norm_num

private theorem dzbarOp_opNorm_le {m k : ℕ} (a : Fin m) : ‖dzbarOp m k a‖ ≤ 2 := by
  calc ‖cWedgeUnit m k (xIdx a) - Complex.I • cWedgeUnit m k (yIdx a)‖
      ≤ ‖cWedgeUnit m k (xIdx a)‖ + ‖Complex.I • cWedgeUnit m k (yIdx a)‖ := norm_sub_le _ _
    _ = ‖cWedgeUnit m k (xIdx a)‖ + ‖cWedgeUnit m k (yIdx a)‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 1 + 1 := add_le_add (cWedgeUnit_opNorm_le _) (cWedgeUnit_opNorm_le _)
    _ = 2 := by norm_num

/-- Smooth complex exterior derivative `d = 2π • dSymbol` on `ComplexSmoothForm m k`. -/
def cSmoothD (m k : ℕ) : ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m (k + 1) :=
  smoothSymbolOp 1 (2 * m : ℝ) (by positivity)
    (fun ν => (2 * Real.pi : ℂ) • dSymbol m k (fun j => (ν j : ℝ)))
    (fun ν => by
      rw [dSymbol, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        norm_smul, Complex.norm_I, one_mul]
      calc 2 * Real.pi * ‖∑ j : Fin (2 * m), (ν j : ℂ) • cWedgeUnit m k j‖
          ≤ 2 * Real.pi * ∑ j : Fin (2 * m), ‖(ν j : ℂ) • cWedgeUnit m k j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ j : Fin (2 * m), (2 * Real.pi * |(ν j : ℝ)|) * ‖cWedgeUnit m k j‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul]
            have hni : ‖((ν j : ℤ) : ℂ)‖ = |(ν j : ℝ)| := by
              rw [show ((ν j : ℤ) : ℂ) = (((ν j : ℤ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs]
            rw [hni]; ring
        _ ≤ ∑ _j : Fin (2 * m), sobolevWeight 1 ν :=
            Finset.sum_le_sum fun j _ => by
              calc (2 * Real.pi * |(ν j : ℝ)|) * ‖cWedgeUnit m k j‖
                  ≤ sobolevWeight 1 ν * 1 := mul_le_mul
                    (two_pi_mul_coord_le_sobolevWeight_one j ν) (cWedgeUnit_opNorm_le j)
                    (norm_nonneg _) (sobolevWeight_pos 1 ν).le
                _ = sobolevWeight 1 ν := mul_one _
        _ = (2 * m : ℝ) * sobolevWeight 1 ν := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl)

theorem cSmoothD_coeff {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (cSmoothD m k ω) ν =
      (2 * Real.pi : ℂ) • dSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν) :=
  smoothSymbolOp_coeff _ _ _ _ _ ω ν

/-- Smooth complex codifferential `d* = 2π • dStarSymbol`. -/
def cSmoothCodiff (m k : ℕ) : ComplexSmoothForm m (k + 1) →ₗ[ℂ] ComplexSmoothForm m k :=
  smoothSymbolOp 1 (2 * m : ℝ) (by positivity)
    (fun ν => (2 * Real.pi : ℂ) • dStarSymbol m k (fun j => (ν j : ℝ)))
    (fun ν => by
      rw [dStarSymbol, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        norm_smul, norm_neg, Complex.norm_I, one_mul]
      calc 2 * Real.pi * ‖∑ j : Fin (2 * m), (ν j : ℂ) • cInteriorUnit m k j‖
          ≤ 2 * Real.pi * ∑ j : Fin (2 * m), ‖(ν j : ℂ) • cInteriorUnit m k j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ j : Fin (2 * m), (2 * Real.pi * |(ν j : ℝ)|) * ‖cInteriorUnit m k j‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul]
            have hni : ‖((ν j : ℤ) : ℂ)‖ = |(ν j : ℝ)| := by
              rw [show ((ν j : ℤ) : ℂ) = (((ν j : ℤ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs]
            rw [hni]; ring
        _ ≤ ∑ _j : Fin (2 * m), sobolevWeight 1 ν :=
            Finset.sum_le_sum fun j _ => by
              calc (2 * Real.pi * |(ν j : ℝ)|) * ‖cInteriorUnit m k j‖
                  ≤ sobolevWeight 1 ν * 1 := mul_le_mul
                    (two_pi_mul_coord_le_sobolevWeight_one j ν) (cInteriorUnit_opNorm_le j)
                    (norm_nonneg _) (sobolevWeight_pos 1 ν).le
                _ = sobolevWeight 1 ν := mul_one _
        _ = (2 * m : ℝ) * sobolevWeight 1 ν := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl)

theorem cSmoothCodiff_coeff {m k : ℕ} (ω : ComplexSmoothForm m (k + 1)) (ν : Freq (2 * m)) :
    complexSmoothCoeff (cSmoothCodiff m k ω) ν =
      (2 * Real.pi : ℂ) • dStarSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν) :=
  smoothSymbolOp_coeff _ _ _ _ _ ω ν

/-- Smooth holomorphic differential `∂ = 2π • delSymbol`. -/
def smoothDel (m k : ℕ) : ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m (k + 1) :=
  smoothSymbolOp 1 (2 * m : ℝ) (by positivity)
    (fun ν => (2 * Real.pi : ℂ) • delSymbol m k (fun j => (ν j : ℝ)))
    (fun ν => by
      rw [delSymbol, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        norm_smul, Complex.norm_I, one_mul]
      calc 2 * Real.pi * ‖∑ a : Fin m, freqHolo (fun j => (ν j : ℝ)) a • dzOp m k a‖
          ≤ 2 * Real.pi * ∑ a : Fin m, ‖freqHolo (fun j => (ν j : ℝ)) a • dzOp m k a‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ a : Fin m, (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) * ‖dzOp m k a‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_smul]; ring
        _ ≤ ∑ _a : Fin m, (2 : ℝ) * sobolevWeight 1 ν :=
            Finset.sum_le_sum fun a _ => by
              calc (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) * ‖dzOp m k a‖
                  ≤ sobolevWeight 1 ν * 2 := mul_le_mul
                    (freqHolo_norm_le ν a) (dzOp_opNorm_le a)
                    (norm_nonneg _) (sobolevWeight_pos 1 ν).le
                _ = 2 * sobolevWeight 1 ν := mul_comm _ _
        _ = (2 * m : ℝ) * sobolevWeight 1 ν := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

theorem smoothDel_coeff {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (smoothDel m k ω) ν =
      (2 * Real.pi : ℂ) • delSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν) :=
  smoothSymbolOp_coeff _ _ _ _ _ ω ν

/-- Smooth antiholomorphic differential `∂̄ = 2π • delBarSymbol`. -/
def smoothDelBar (m k : ℕ) : ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m (k + 1) :=
  smoothSymbolOp 1 (2 * m : ℝ) (by positivity)
    (fun ν => (2 * Real.pi : ℂ) • delBarSymbol m k (fun j => (ν j : ℝ)))
    (fun ν => by
      rw [delBarSymbol, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        norm_smul, Complex.norm_I, one_mul]
      calc 2 * Real.pi * ‖∑ a : Fin m, conj (freqHolo (fun j => (ν j : ℝ)) a) • dzbarOp m k a‖
          ≤ 2 * Real.pi * ∑ a : Fin m,
              ‖conj (freqHolo (fun j => (ν j : ℝ)) a) • dzbarOp m k a‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ a : Fin m, (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) * ‖dzbarOp m k a‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_smul, Complex.norm_conj]; ring
        _ ≤ ∑ _a : Fin m, (2 : ℝ) * sobolevWeight 1 ν :=
            Finset.sum_le_sum fun a _ => by
              calc (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) * ‖dzbarOp m k a‖
                  ≤ sobolevWeight 1 ν * 2 := mul_le_mul
                    (freqHolo_norm_le ν a) (dzbarOp_opNorm_le a)
                    (norm_nonneg _) (sobolevWeight_pos 1 ν).le
                _ = 2 * sobolevWeight 1 ν := mul_comm _ _
        _ = (2 * m : ℝ) * sobolevWeight 1 ν := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

theorem smoothDelBar_coeff {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (smoothDelBar m k ω) ν =
      (2 * Real.pi : ℂ) • delBarSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν) :=
  smoothSymbolOp_coeff _ _ _ _ _ ω ν

/-- Smooth adjoint `∂* = 2π • delStarSymbol`. -/
def smoothDelStar (m k : ℕ) : ComplexSmoothForm m (k + 1) →ₗ[ℂ] ComplexSmoothForm m k :=
  smoothSymbolOp 1 (2 * m : ℝ) (by positivity)
    (fun ν => (2 * Real.pi : ℂ) • delStarSymbol m k (fun j => (ν j : ℝ)))
    (fun ν => by
      have hadj : ‖delStarSymbol m k (fun j => (ν j : ℝ))‖ =
          ‖delSymbol m k (fun j => (ν j : ℝ))‖ := by
        rw [← delSymbol_adjoint, ContinuousLinearMap.adjoint.norm_map]
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), hadj, delSymbol,
        norm_smul, Complex.norm_I, one_mul]
      calc 2 * Real.pi * ‖∑ a : Fin m, freqHolo (fun j => (ν j : ℝ)) a • dzOp m k a‖
          ≤ 2 * Real.pi * ∑ a : Fin m, ‖freqHolo (fun j => (ν j : ℝ)) a • dzOp m k a‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ a : Fin m, (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) * ‖dzOp m k a‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_smul]; ring
        _ ≤ ∑ _a : Fin m, (2 : ℝ) * sobolevWeight 1 ν :=
            Finset.sum_le_sum fun a _ => by
              calc (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) * ‖dzOp m k a‖
                  ≤ sobolevWeight 1 ν * 2 := mul_le_mul
                    (freqHolo_norm_le ν a) (dzOp_opNorm_le a)
                    (norm_nonneg _) (sobolevWeight_pos 1 ν).le
                _ = 2 * sobolevWeight 1 ν := mul_comm _ _
        _ = (2 * m : ℝ) * sobolevWeight 1 ν := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

theorem smoothDelStar_coeff {m k : ℕ} (ω : ComplexSmoothForm m (k + 1)) (ν : Freq (2 * m)) :
    complexSmoothCoeff (smoothDelStar m k ω) ν =
      (2 * Real.pi : ℂ) • delStarSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν) :=
  smoothSymbolOp_coeff _ _ _ _ _ ω ν

/-- Smooth adjoint `∂̄* = 2π • delBarStarSymbol`. -/
def smoothDelBarStar (m k : ℕ) : ComplexSmoothForm m (k + 1) →ₗ[ℂ] ComplexSmoothForm m k :=
  smoothSymbolOp 1 (2 * m : ℝ) (by positivity)
    (fun ν => (2 * Real.pi : ℂ) • delBarStarSymbol m k (fun j => (ν j : ℝ)))
    (fun ν => by
      have hadj : ‖delBarStarSymbol m k (fun j => (ν j : ℝ))‖ =
          ‖delBarSymbol m k (fun j => (ν j : ℝ))‖ := by
        rw [← delBarSymbol_adjoint, ContinuousLinearMap.adjoint.norm_map]
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), hadj, delBarSymbol,
        norm_smul, Complex.norm_I, one_mul]
      calc 2 * Real.pi * ‖∑ a : Fin m, conj (freqHolo (fun j => (ν j : ℝ)) a) • dzbarOp m k a‖
          ≤ 2 * Real.pi * ∑ a : Fin m,
              ‖conj (freqHolo (fun j => (ν j : ℝ)) a) • dzbarOp m k a‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ a : Fin m, (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) * ‖dzbarOp m k a‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_smul, Complex.norm_conj]; ring
        _ ≤ ∑ _a : Fin m, (2 : ℝ) * sobolevWeight 1 ν :=
            Finset.sum_le_sum fun a _ => by
              calc (2 * Real.pi * ‖freqHolo (fun j => (ν j : ℝ)) a‖) * ‖dzbarOp m k a‖
                  ≤ sobolevWeight 1 ν * 2 := mul_le_mul
                    (freqHolo_norm_le ν a) (dzbarOp_opNorm_le a)
                    (norm_nonneg _) (sobolevWeight_pos 1 ν).le
                _ = 2 * sobolevWeight 1 ν := mul_comm _ _
        _ = (2 * m : ℝ) * sobolevWeight 1 ν := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

theorem smoothDelBarStar_coeff {m k : ℕ} (ω : ComplexSmoothForm m (k + 1)) (ν : Freq (2 * m)) :
    complexSmoothCoeff (smoothDelBarStar m k ω) ν =
      (2 * Real.pi : ℂ) • delBarStarSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν) :=
  smoothSymbolOp_coeff _ _ _ _ _ ω ν

/-- Scalar Green multiplier `((2π)² |ν|²)⁻¹` for `ν ≠ 0`, `0` for `ν = 0`. -/
def greenScalar {m : ℕ} (ν : Freq (2 * m)) : ℂ :=
  if ν = 0 then 0 else (((2 * Real.pi) ^ 2 * freqNormSq ν)⁻¹ : ℝ)

/-- Smooth complex Green operator `G` inverting `Δ_d` on nonzero modes. -/
def cSmoothGreen (m k : ℕ) : ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k :=
  smoothSymbolOp 0 1 zero_le_one
    (fun ν => greenScalar ν • ContinuousLinearMap.id ℂ (CExtForm m k))
    (fun ν => by
      rw [sobolevWeight_zero, mul_one, norm_smul]
      by_cases hν : ν = 0
      · simp [greenScalar, hν]
      · have hge : 1 ≤ freqNormSq ν := freqNormSq_ge_one_of_ne_zero hν
        have hpi : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
        have hprod : 1 ≤ (2 * Real.pi) ^ 2 * freqNormSq ν := by nlinarith
        have hinv : ((2 * Real.pi) ^ 2 * freqNormSq ν)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ hprod
        have hn : ‖greenScalar ν‖ ≤ 1 := by
          rw [greenScalar, ite_eq_right hν, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact hinv
        calc ‖greenScalar ν‖ * ‖ContinuousLinearMap.id ℂ (CExtForm m k)‖
            ≤ 1 * 1 := mul_le_mul hn (ContinuousLinearMap.norm_id_le) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1)

theorem cSmoothGreen_coeff {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (cSmoothGreen m k ω) ν = greenScalar ν • complexSmoothCoeff ω ν :=
  smoothSymbolOp_coeff _ _ _ _ _ ω ν

/-- Smooth harmonic projection onto the zero Fourier mode. -/
def cSmoothHarmProj (m k : ℕ) : ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k :=
  smoothSymbolOp 0 1 zero_le_one
    (fun ν => if ν = 0 then ContinuousLinearMap.id ℂ (CExtForm m k) else 0)
    (fun ν => by
      rw [sobolevWeight_zero, mul_one]
      by_cases hν : ν = 0
      · simp [hν, ContinuousLinearMap.norm_id_le]
      · simp [hν])

theorem cSmoothHarmProj_coeff {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (cSmoothHarmProj m k ω) ν =
      if ν = 0 then complexSmoothCoeff ω 0 else 0 := by
  rw [cSmoothHarmProj, smoothSymbolOp_coeff]
  by_cases hν : ν = 0
  · subst hν; simp
  · simp [hν]

/-- Smooth complex `d` matches the complexification of `smoothD (2 * m) k`. -/
theorem cSmoothD_eq_complexify_smoothD (m k : ℕ) :
    cSmoothD m k = Complexify.mapLM (smoothD (2 * m) k) := by
  refine LinearMap.ext fun ω => complexSmoothCoeff_ext fun ν => ?_
  rw [cSmoothD_coeff]
  apply (cExtBasis m (k + 1)).repr.injective; ext J
  rw [dSymbol, smul_apply, sum_apply, map_smul, map_smul, map_sum, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  conv_rhs => rw [complexSmoothCoeff, complexSobolevCoeff_repr]
  have hre : ((smoothD (2 * m) k ω.re J).atLevel 0).coeff ν =
      ∑ j : Fin (2 * m), if hj : j ∈ J.val then
        (wedgeSign j (J.val.erase j) : ℂ) *
          (((2 * Real.pi * (ν j : ℝ) : ℝ) : ℂ) * Complex.I *
            ((ω.re (eraseIdx J j hj)).atLevel 0).coeff ν)
      else 0 := by
    change ((∑ j : Fin (2 * m), if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) • partialDeriv (2 * m) j 0 (0 + 1) (by linarith)
          ((ω.re (eraseIdx J j hj)).atLevel (0 + 1)) else 0 : SobolevScalar (2 * m) 0)).coeff ν
      = _
    rw [scalarSumCoeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
        allSobolevForm_coeff_eq ω.re (eraseIdx J j hj) (0 + 1) 0 ν]
    · simp [hj]
  have him : ((smoothD (2 * m) k ω.im J).atLevel 0).coeff ν =
      ∑ j : Fin (2 * m), if hj : j ∈ J.val then
        (wedgeSign j (J.val.erase j) : ℂ) *
          (((2 * Real.pi * (ν j : ℝ) : ℝ) : ℂ) * Complex.I *
            ((ω.im (eraseIdx J j hj)).atLevel 0).coeff ν)
      else 0 := by
    change ((∑ j : Fin (2 * m), if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) • partialDeriv (2 * m) j 0 (0 + 1) (by linarith)
          ((ω.im (eraseIdx J j hj)).atLevel (0 + 1)) else 0 : SobolevScalar (2 * m) 0)).coeff ν
      = _
    rw [scalarSumCoeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
        allSobolevForm_coeff_eq ω.im (eraseIdx J j hj) (0 + 1) 0 ν]
    · simp [hj]
  change _ = ((smoothD (2 * m) k ω.re J).atLevel 0).coeff ν +
    Complex.I * ((smoothD (2 * m) k ω.im J).atLevel 0).coeff ν
  rw [hre, him, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cWedgeUnit_repr]
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, complexSmoothCoeff,
      complexSobolevCoeff_repr]
    change 2 * ↑Real.pi * (Complex.I * (((ν j : ℤ) : ℂ) *
        ((wedgeSign j (J.val.erase j) : ℂ) *
          (((ω.re (eraseIdx J j hj)).atLevel 0).coeff ν +
            Complex.I * ((ω.im (eraseIdx J j hj)).atLevel 0).coeff ν)))) = _
    push_cast; ring
  · simp [hj]

/-! ### Part D: Smooth Dolbeault complex and Kähler identities -/

/-- Smooth `∂̄` restricted to `(p, q)`-forms. -/
def smoothDelBarPQ (m p q : ℕ) : SmoothFormPQ m p q →ₗ[ℂ] SmoothFormPQ m p (q + 1) where
  toFun ω := ⟨smoothDelBar m (p + q) ω.1, fun ν => by
    rw [smoothDelBar_coeff]
    exact Submodule.smul_mem _ _ (delBarSymbol_mem_formPQ _ (ω.2 ν))⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Predecessor smooth `(p, q)`-form space (`0` at `q = 0`). -/
def SmoothFormPQPrev (m p : ℕ) : ℕ → Type
  | 0 => PUnit.{1}
  | q' + 1 => SmoothFormPQ m p q'

instance instAddCommMonoidSmoothFormPQPrev (m p : ℕ) :
    (q : ℕ) → AddCommMonoid (SmoothFormPQPrev m p q)
  | 0 => inferInstanceAs (AddCommMonoid PUnit.{1})
  | q' + 1 => inferInstanceAs (AddCommMonoid (SmoothFormPQ m p q'))

instance instModuleSmoothFormPQPrev (m p : ℕ) :
    (q : ℕ) → Module ℂ (SmoothFormPQPrev m p q)
  | 0 => inferInstanceAs (Module ℂ PUnit.{1})
  | q' + 1 => inferInstanceAs (Module ℂ (SmoothFormPQ m p q'))

/-- Incoming smooth Dolbeault differential (`0` at `q = 0`). -/
def smoothDelBarPQIn (m p : ℕ) : (q : ℕ) → SmoothFormPQPrev m p q →ₗ[ℂ] SmoothFormPQ m p q
  | 0 => 0
  | q' + 1 => smoothDelBarPQ m p q'

/-- Smooth Dolbeault cohomology `H^{p,q}_{∂̄}(𝕋^{2m}) = ker ∂̄ / im ∂̄`. -/
abbrev SmoothDolbeault (m p q : ℕ) : Type :=
  LinearMap.ker (smoothDelBarPQ m p q) ⧸
    (LinearMap.range (smoothDelBarPQIn m p q)).comap (LinearMap.ker (smoothDelBarPQ m p q)).subtype

theorem smoothDel_add_smoothDelBar (m k : ℕ) (ω : ComplexSmoothForm m k) :
    smoothDel m k ω + smoothDelBar m k ω = cSmoothD m k ω :=
  complexSmoothCoeff_ext fun ν => by
    rw [complexSmoothCoeff_add, smoothDel_coeff, smoothDelBar_coeff, cSmoothD_coeff,
      ← smul_add, ← add_apply, delSymbol_add_delBarSymbol]

theorem smoothDel_sq (m k : ℕ) (ω : ComplexSmoothForm m k) :
    smoothDel m (k + 1) (smoothDel m k ω) = 0 :=
  complexSmoothCoeff_ext fun ν => by
    rw [smoothDel_coeff, smoothDel_coeff, map_smul, delSymbol_sq, smul_zero, smul_zero,
      complexSmoothCoeff_zero]

theorem smoothDelBar_sq (m k : ℕ) (ω : ComplexSmoothForm m k) :
    smoothDelBar m (k + 1) (smoothDelBar m k ω) = 0 :=
  complexSmoothCoeff_ext fun ν => by
    rw [smoothDelBar_coeff, smoothDelBar_coeff, map_smul, delBarSymbol_sq, smul_zero, smul_zero,
      complexSmoothCoeff_zero]

theorem smoothDel_smoothDelBar_anti (m k : ℕ) (ω : ComplexSmoothForm m k) :
    smoothDel m (k + 1) (smoothDelBar m k ω) + smoothDelBar m (k + 1) (smoothDel m k ω) = 0 :=
  complexSmoothCoeff_ext fun ν => by
    rw [complexSmoothCoeff_add, smoothDel_coeff, smoothDelBar_coeff, smoothDelBar_coeff,
      smoothDel_coeff, map_smul, map_smul, smul_smul, smul_smul, ← smul_add,
      delSymbol_delBarSymbol_anti, smul_zero, complexSmoothCoeff_zero]

theorem smoothDel_smoothDelBarStar_anti_succ (m k : ℕ) (ω : ComplexSmoothForm m (k + 1)) :
    smoothDel m k (smoothDelBarStar m k ω) +
    smoothDelBarStar m (k + 1) (smoothDel m (k + 1) ω) = 0 :=
  complexSmoothCoeff_ext fun ν => by
    rw [complexSmoothCoeff_add, smoothDel_coeff, smoothDelBarStar_coeff, smoothDelBarStar_coeff,
      smoothDel_coeff, map_smul, map_smul, smul_smul, smul_smul, ← smul_add,
      kahler_symbol_del_delBarStar_anti_succ, smul_zero, complexSmoothCoeff_zero]

theorem smoothDelBar_smoothDelStar_anti_succ (m k : ℕ) (ω : ComplexSmoothForm m (k + 1)) :
    smoothDelBar m k (smoothDelStar m k ω) +
    smoothDelStar m (k + 1) (smoothDelBar m (k + 1) ω) = 0 :=
  complexSmoothCoeff_ext fun ν => by
    rw [complexSmoothCoeff_add, smoothDelBar_coeff, smoothDelStar_coeff, smoothDelStar_coeff,
      smoothDelBar_coeff, map_smul, map_smul, smul_smul, smul_smul, ← smul_add,
      kahler_symbol_delBar_delStar_anti_succ, smul_zero, complexSmoothCoeff_zero]

theorem cSmoothGreen_comm_smoothDel (m k : ℕ) (ω : ComplexSmoothForm m k) :
    smoothDel m k (cSmoothGreen m k ω) = cSmoothGreen m (k + 1) (smoothDel m k ω) :=
  complexSmoothCoeff_ext fun ν => by
    rw [smoothDel_coeff, cSmoothGreen_coeff, cSmoothGreen_coeff, smoothDel_coeff,
      map_smul, smul_comm]

theorem cSmoothGreen_comm_smoothDelBar (m k : ℕ) (ω : ComplexSmoothForm m k) :
    smoothDelBar m k (cSmoothGreen m k ω) = cSmoothGreen m (k + 1) (smoothDelBar m k ω) :=
  complexSmoothCoeff_ext fun ν => by
    rw [smoothDelBar_coeff, cSmoothGreen_coeff, cSmoothGreen_coeff, smoothDelBar_coeff,
      map_smul, smul_comm]

theorem cSmoothGreen_comm_smoothDelStar (m k : ℕ) (ω : ComplexSmoothForm m (k + 1)) :
    smoothDelStar m k (cSmoothGreen m (k + 1) ω) = cSmoothGreen m k (smoothDelStar m k ω) :=
  complexSmoothCoeff_ext fun ν => by
    rw [smoothDelStar_coeff, cSmoothGreen_coeff, cSmoothGreen_coeff, smoothDelStar_coeff,
      map_smul, smul_comm]

theorem cSmoothGreen_comm_smoothDelBarStar (m k : ℕ) (ω : ComplexSmoothForm m (k + 1)) :
    smoothDelBarStar m k (cSmoothGreen m (k + 1) ω) = cSmoothGreen m k (smoothDelBarStar m k ω) :=
  complexSmoothCoeff_ext fun ν => by
    rw [smoothDelBarStar_coeff, cSmoothGreen_coeff, cSmoothGreen_coeff, smoothDelBarStar_coeff,
      map_smul, smul_comm]

/-- Smooth Hodge Laplacian `Δ_d = d d* + d* d` (`d* d` at degree `0`). -/
def cSmoothLaplacian (m : ℕ) : ∀ k : ℕ, ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k
  | 0 => (cSmoothCodiff m 0).comp (cSmoothD m 0)
  | k' + 1 => (cSmoothD m k').comp (cSmoothCodiff m k') +
      (cSmoothCodiff m (k' + 1)).comp (cSmoothD m (k' + 1))

/-- Smooth `∂̄`-Laplacian `Δ_{∂̄} = ∂̄ ∂̄* + ∂̄* ∂̄` (`∂̄* ∂̄` at degree `0`). -/
def cSmoothDelBarLaplacian (m : ℕ) : ∀ k : ℕ, ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k
  | 0 => (smoothDelBarStar m 0).comp (smoothDelBar m 0)
  | k' + 1 => (smoothDelBar m k').comp (smoothDelBarStar m k') +
      (smoothDelBarStar m (k' + 1)).comp (smoothDelBar m (k' + 1))

/-- Smooth `∂`-Laplacian `Δ_∂ = ∂ ∂* + ∂* ∂` (`∂* ∂` at degree `0`). -/
def cSmoothDelLaplacian (m : ℕ) : ∀ k : ℕ, ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k
  | 0 => (smoothDelStar m 0).comp (smoothDel m 0)
  | k' + 1 => (smoothDel m k').comp (smoothDelStar m k') +
      (smoothDelStar m (k' + 1)).comp (smoothDel m (k' + 1))

private theorem dSymbol_laplacian_zero (m : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m 0) :
    dStarSymbol m 0 ξ (dSymbol m 0 ξ α) = ((∑ j : Fin (2 * m), ξ j ^ 2 : ℝ) : ℂ) • α := by
  simp only [dStarSymbol, dSymbol, smul_apply, sum_apply, map_smul, map_sum,
    smul_smul, Finset.smul_sum, cClifford_zero]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_smul]
  refine congrArg (· • α) ?_
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have hI : Complex.I * (-Complex.I) = 1 := by simp
  calc Complex.I * (ξ j : ℂ) * (-Complex.I * (ξ j : ℂ))
      = (Complex.I * (-Complex.I)) * ((ξ j : ℂ) ^ 2) := by ring
    _ = (ξ j : ℂ) ^ 2 := by rw [hI, one_mul]

theorem dSymbol_laplacian_succ (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m (k + 1)) :
    dSymbol m k ξ (dStarSymbol m k ξ α) + dStarSymbol m (k + 1) ξ (dSymbol m (k + 1) ξ α) =
      ((∑ j : Fin (2 * m), ξ j ^ 2 : ℝ) : ℂ) • α := by
  have h1 : ∀ a b : ℝ, (-Complex.I * (a : ℂ)) * (Complex.I * (b : ℂ)) = (a : ℂ) * (b : ℂ) :=
    fun a b => by
      have hI : (-Complex.I) * Complex.I = 1 := by simp
      calc (-Complex.I * (a : ℂ)) * (Complex.I * (b : ℂ))
          = ((-Complex.I) * Complex.I) * ((a : ℂ) * (b : ℂ)) := by ring
        _ = (a : ℂ) * (b : ℂ) := by rw [hI, one_mul]
  have h2 : ∀ a b : ℝ, (Complex.I * (a : ℂ)) * (-Complex.I * (b : ℂ)) = (a : ℂ) * (b : ℂ) :=
    fun a b => by
      have hI : Complex.I * (-Complex.I) = 1 := by simp
      calc (Complex.I * (a : ℂ)) * (-Complex.I * (b : ℂ))
          = (Complex.I * (-Complex.I)) * ((a : ℂ) * (b : ℂ)) := by ring
        _ = (a : ℂ) * (b : ℂ) := by rw [hI, one_mul]
  simp only [dStarSymbol, dSymbol, smul_apply, sum_apply, map_smul, map_sum,
    smul_smul, Finset.smul_sum, h1, h2]
  have hmerge : ∀ j : Fin (2 * m),
      (∑ i : Fin (2 * m), ((ξ j : ℂ) * (ξ i : ℂ)) • cWedgeUnit m k j (cInteriorUnit m k i α)) +
      (∑ i : Fin (2 * m), ((ξ j : ℂ) * (ξ i : ℂ)) •
        cInteriorUnit m (k + 1) i (cWedgeUnit m (k + 1) j α)) =
      ∑ i : Fin (2 * m), ((ξ j : ℂ) * (ξ i : ℂ)) •
        (cWedgeUnit m k j (cInteriorUnit m k i α) +
         cInteriorUnit m (k + 1) i (cWedgeUnit m (k + 1) j α)) := fun j => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (smul_add _ _ _).symm
  have hswap1 :
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
          ((ξ i : ℂ) * (ξ j : ℂ)) • cWedgeUnit m k j (cInteriorUnit m k i α) =
      ∑ j : Fin (2 * m), ∑ i : Fin (2 * m),
          ((ξ j : ℂ) * (ξ i : ℂ)) • cWedgeUnit m k j (cInteriorUnit m k i α) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [mul_comm (ξ i : ℂ) (ξ j : ℂ)]
  have hswap2 :
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
          ((ξ i : ℂ) * (ξ j : ℂ)) • cInteriorUnit m (k + 1) j (cWedgeUnit m (k + 1) i α) =
      ∑ j : Fin (2 * m), ∑ i : Fin (2 * m),
          ((ξ j : ℂ) * (ξ i : ℂ)) • cInteriorUnit m (k + 1) i (cWedgeUnit m (k + 1) j α) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => rfl
  rw [hswap1, hswap2, ← Finset.sum_add_distrib]
  have htotal :
      ∑ j : Fin (2 * m),
        ((∑ i : Fin (2 * m), ((ξ j : ℂ) * (ξ i : ℂ)) • cWedgeUnit m k j (cInteriorUnit m k i α)) +
         (∑ i : Fin (2 * m), ((ξ j : ℂ) * (ξ i : ℂ)) •
           cInteriorUnit m (k + 1) i (cWedgeUnit m (k + 1) j α))) =
      ∑ j : Fin (2 * m), ∑ i : Fin (2 * m), ((ξ j : ℂ) * (ξ i : ℂ)) •
        (if j = i then α else 0) :=
    Finset.sum_congr rfl fun j _ => (hmerge j).trans
      (Finset.sum_congr rfl fun i _ => by rw [cClifford_succ])
  rw [htotal]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_smul]
  refine congrArg (· • α) ?_
  push_cast
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cSmoothLaplacian_coeff (m k : ℕ) (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (cSmoothLaplacian m k ω) ν =
      (((2 * Real.pi) ^ 2 * freqNormSq ν : ℝ) : ℂ) • complexSmoothCoeff ω ν := by
  have hpi : (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hfn : ∑ j : Fin (2 * m), (ν j : ℝ) ^ 2 = freqNormSq ν := rfl
  cases k with
  | zero =>
    change complexSmoothCoeff (cSmoothCodiff m 0 (cSmoothD m 0 ω)) ν = _
    rw [cSmoothCodiff_coeff, cSmoothD_coeff, map_smul, smul_smul, hpi,
      dSymbol_laplacian_zero, hfn, smul_smul]
    congr 1; push_cast; ring
  | succ k' =>
    change complexSmoothCoeff (cSmoothD m k' (cSmoothCodiff m k' ω) +
      cSmoothCodiff m (k' + 1) (cSmoothD m (k' + 1) ω)) ν = _
    rw [complexSmoothCoeff_add, cSmoothD_coeff, cSmoothCodiff_coeff, cSmoothCodiff_coeff,
      cSmoothD_coeff, map_smul, map_smul, smul_smul, smul_smul, ← smul_add, hpi,
      dSymbol_laplacian_succ, hfn, smul_smul]
    congr 1; push_cast; ring

theorem cSmoothLaplacian_eq_two_delBar (m k : ℕ) (ω : ComplexSmoothForm m k) :
    cSmoothLaplacian m k ω = (2 : ℂ) • cSmoothDelBarLaplacian m k ω :=
  complexSmoothCoeff_ext fun ν => by
    rw [complexSmoothCoeff_smul]
    cases k with
    | zero =>
      change complexSmoothCoeff (cSmoothCodiff m 0 (cSmoothD m 0 ω)) ν =
        (2 : ℂ) • complexSmoothCoeff (smoothDelBarStar m 0 (smoothDelBar m 0 ω)) ν
      rw [cSmoothCodiff_coeff, cSmoothD_coeff, smoothDelBarStar_coeff, smoothDelBar_coeff,
        map_smul, map_smul, smul_smul, smul_smul,
        (kahler_symbol_laplacian_eq_zero m (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν)).2,
        smul_smul, smul_smul]
      congr 1; ring
    | succ k' =>
      change complexSmoothCoeff (cSmoothD m k' (cSmoothCodiff m k' ω) +
          cSmoothCodiff m (k' + 1) (cSmoothD m (k' + 1) ω)) ν =
        (2 : ℂ) • complexSmoothCoeff (smoothDelBar m k' (smoothDelBarStar m k' ω) +
          smoothDelBarStar m (k' + 1) (smoothDelBar m (k' + 1) ω)) ν
      rw [complexSmoothCoeff_add, complexSmoothCoeff_add, cSmoothD_coeff, cSmoothCodiff_coeff,
        cSmoothCodiff_coeff, cSmoothD_coeff, smoothDelBar_coeff, smoothDelBarStar_coeff,
        smoothDelBarStar_coeff, smoothDelBar_coeff, map_smul, map_smul, map_smul, map_smul,
        smul_smul, smul_smul, smul_smul, smul_smul, ← smul_add, ← smul_add,
        (kahler_symbol_laplacian_eq_succ m k' (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν)).2,
        smul_smul, smul_smul]
      congr 1; ring

theorem cSmoothLaplacian_eq_two_del (m k : ℕ) (ω : ComplexSmoothForm m k) :
    cSmoothLaplacian m k ω = (2 : ℂ) • cSmoothDelLaplacian m k ω :=
  complexSmoothCoeff_ext fun ν => by
    rw [complexSmoothCoeff_smul]
    cases k with
    | zero =>
      change complexSmoothCoeff (cSmoothCodiff m 0 (cSmoothD m 0 ω)) ν =
        (2 : ℂ) • complexSmoothCoeff (smoothDelStar m 0 (smoothDel m 0 ω)) ν
      have hlap := kahler_symbol_laplacian_eq_zero m (fun j => (ν j : ℝ))
        (complexSmoothCoeff ω ν)
      rw [cSmoothCodiff_coeff, cSmoothD_coeff, smoothDelStar_coeff, smoothDel_coeff,
        map_smul, map_smul, smul_smul, smul_smul, hlap.2, ← hlap.1, smul_smul, smul_smul]
      congr 1; ring
    | succ k' =>
      change complexSmoothCoeff (cSmoothD m k' (cSmoothCodiff m k' ω) +
          cSmoothCodiff m (k' + 1) (cSmoothD m (k' + 1) ω)) ν =
        (2 : ℂ) • complexSmoothCoeff (smoothDel m k' (smoothDelStar m k' ω) +
          smoothDelStar m (k' + 1) (smoothDel m (k' + 1) ω)) ν
      have hlap := kahler_symbol_laplacian_eq_succ m k' (fun j => (ν j : ℝ))
        (complexSmoothCoeff ω ν)
      rw [complexSmoothCoeff_add, complexSmoothCoeff_add, cSmoothD_coeff, cSmoothCodiff_coeff,
        cSmoothCodiff_coeff, cSmoothD_coeff, smoothDel_coeff, smoothDelStar_coeff,
        smoothDelStar_coeff, smoothDel_coeff, map_smul, map_smul, map_smul, map_smul,
        smul_smul, smul_smul, smul_smul, smul_smul, ← smul_add, ← smul_add,
        hlap.2, ← hlap.1, smul_smul, smul_smul]
      congr 1; ring

theorem cSmoothLaplacian_comp_green (m k : ℕ) (ω : ComplexSmoothForm m k) :
    cSmoothLaplacian m k (cSmoothGreen m k ω) = ω - cSmoothHarmProj m k ω :=
  complexSmoothCoeff_ext fun ν => by
    rw [cSmoothLaplacian_coeff, cSmoothGreen_coeff, complexSmoothCoeff_sub,
      cSmoothHarmProj_coeff, smul_smul]
    by_cases hν : ν = 0
    · subst hν; simp [greenScalar]
    · have hpos : (2 * Real.pi) ^ 2 * freqNormSq ν ≠ 0 := by
        have h1 := freqNormSq_ge_one_of_ne_zero hν
        have h2 : 0 < (2 * Real.pi) ^ 2 := by positivity
        nlinarith
      rw [ite_eq_right hν, greenScalar, ite_eq_right hν, sub_zero]
      have hmul : (((2 * Real.pi) ^ 2 * freqNormSq ν : ℝ) : ℂ) *
          (((2 * Real.pi) ^ 2 * freqNormSq ν)⁻¹ : ℝ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hpos
      rw [hmul, one_smul]

/-- For a pure `(p, q)`-form, `d ω = 0` iff `∂ ω = 0` and `∂̄ ω = 0`. -/
theorem smoothDel_and_smoothDelBar_eq_zero_iff_cSmoothD_of_formPQ {m p q : ℕ}
    {ω : ComplexSmoothForm m (p + q)} (hω : ω ∈ SmoothFormPQ m p q) :
    (smoothDel m (p + q) ω = 0 ∧ smoothDelBar m (p + q) ω = 0) ↔ cSmoothD m (p + q) ω = 0 := by
  constructor
  · rintro ⟨hd, hdb⟩; rw [← smoothDel_add_smoothDelBar, hd, hdb, add_zero]
  · intro hd
    have hsum : smoothDel m (p + q) ω + smoothDelBar m (p + q) ω = 0 := by
      rw [smoothDel_add_smoothDelBar, hd]
    have horth : ∀ ν : Freq (2 * m),
        ⟪complexSmoothCoeff (smoothDel m (p + q) ω) ν,
          complexSmoothCoeff (smoothDelBar m (p + q) ω) ν⟫_ℂ = 0 := fun ν => by
      have h1 : cExtFormCast (show (p + q) + 1 = (p + 1) + q by omega)
          (complexSmoothCoeff (smoothDel m (p + q) ω) ν) ∈ FormPQ m (p + 1) q := by
        rw [smoothDel_coeff, map_smul]
        exact Submodule.smul_mem _ _ (delSymbol_mem_formPQ _ (hω ν))
      have h2 : complexSmoothCoeff (smoothDelBar m (p + q) ω) ν ∈ FormPQ m p (q + 1) := by
        rw [smoothDelBar_coeff]
        exact Submodule.smul_mem _ _ (delBarSymbol_mem_formPQ _ (hω ν))
      have h1_at : complexSmoothCoeff (smoothDel m (p + q) ω) ν ∈
          FormPQAt m (p + 1) q ((p + q) + 1) := by
        simp only [FormPQAt, dite_eq_left (show (p + 1) + q = (p + q) + 1 by omega)]
        exact ⟨_, h1, by
          change cExtFormCast _ (cExtFormCast _ _) = _
          rw [cExtFormCast_cExtFormCast, cExtFormCast_refl]⟩
      have h2_at : complexSmoothCoeff (smoothDelBar m (p + q) ω) ν ∈
          FormPQAt m p (q + 1) ((p + q) + 1) := by
        simp only [FormPQAt, dite_eq_left (show p + (q + 1) = (p + q) + 1 by omega)]
        exact ⟨_, h2, cExtFormCast_refl _⟩
      exact formPQ_orthogonal (fun h => by have := congrArg Prod.fst h; omega) h1_at h2_at
    constructor
    · refine complexSmoothCoeff_ext fun ν => ?_
      rw [complexSmoothCoeff_zero]
      have h0 : complexSmoothCoeff (smoothDel m (p + q) ω) ν =
          -complexSmoothCoeff (smoothDelBar m (p + q) ω) ν := by
        have := congrArg (fun x => complexSmoothCoeff x ν) hsum
        rw [complexSmoothCoeff_add, complexSmoothCoeff_zero] at this
        exact eq_neg_of_add_eq_zero_left this
      have hi : ⟪complexSmoothCoeff (smoothDel m (p + q) ω) ν,
          complexSmoothCoeff (smoothDel m (p + q) ω) ν⟫_ℂ = 0 := by
        rw [h0, inner_neg_right, ← h0, horth ν, neg_zero]
      exact inner_self_eq_zero.mp hi
    · refine complexSmoothCoeff_ext fun ν => ?_
      rw [complexSmoothCoeff_zero]
      have h0 : complexSmoothCoeff (smoothDelBar m (p + q) ω) ν =
          -complexSmoothCoeff (smoothDel m (p + q) ω) ν := by
        have := congrArg (fun x => complexSmoothCoeff x ν) hsum
        rw [complexSmoothCoeff_add, complexSmoothCoeff_zero] at this
        exact eq_neg_of_add_eq_zero_right this
      have hi : ⟪complexSmoothCoeff (smoothDelBar m (p + q) ω) ν,
          complexSmoothCoeff (smoothDelBar m (p + q) ω) ν⟫_ℂ = 0 := by
        rw [h0, inner_neg_left, ← h0, horth ν, neg_zero]
      exact inner_self_eq_zero.mp hi

end BotgeAnalysis2Lean.Kahler
