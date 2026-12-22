/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.KahlerSymbols
public import BotgeAnalysis2Lean.Flat.FlatHodge

/-!
# Complex Sobolev/L²/smooth forms and the Dolbeault Hilbert complex on `𝕋^{2m}`

Bridges the pointwise Kähler exterior algebra (`Kahler.ComplexExterior`, `Kahler.ComplexHodgeStar`,
`Kahler.KahlerSymbols`) to complexified periodic forms on `𝕋^{2m}`:

* `ComplexSobolevForm m k s := Complexify (SobolevForm (2 * m) k s)`,
  `ComplexL2Form m k := Complexify (L2Form (2 * m) k)`,
  `ComplexSmoothForm m k := Complexify (AllSobolevForm (2 * m) k)`.
* `complexSobolevEquiv m k s : ComplexSobolevForm m k s ≃ₗᵢ[ℂ] ℓ²(ℤ^{2m}, CExtForm m k)`:
  exact `ℂ`-linear isometric Fourier isomorphism (no Hermitian symmetry constraint!) with
  raw coefficient accessor `complexSobolevCoeff`.
* `liftCExtL2`, `liftCExtSmooth`: uniform functorial lifts of any pointwise operator
  `T : CExtForm m k₁ →L[ℂ] CExtForm m k₂` preserving composition and adjoints.
* `L2FormPQ m p q`, `SmoothFormPQ m p q`, `flatLefschetzL2`/`Smooth`,
  `flatDualLefschetzL2`/`Smooth`, `flatCStarL2`, `flatBarStarL2`/`Smooth`.
* `cDOp`, `cDelOp`, `cDelBarOp`, their adjoints, and `dolbeaultSegment m p q`
  (`ComplexHilbertComplexAt`) with `dolbeaultSegment_compact` proved from
  `kahler_symbol_delBar_norm_sq` and `flatFormEmbed_isCompact`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace LinearPMap BigOperators ENNReal
open Filter Topology Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part A: Complexified Sobolev, `L²`, and smooth forms -/

/-- Complex Sobolev `k`-forms `H^s(𝕋^{2m}; Λ^k ⊗ ℂ)`. -/
abbrev ComplexSobolevForm (m k : ℕ) (s : ℝ) : Type :=
  Complexify (SobolevForm (2 * m) k s)

/-- Complex `L²` `k`-forms `L²(𝕋^{2m}; Λ^k ⊗ ℂ)`. -/
abbrev ComplexL2Form (m k : ℕ) : Type :=
  Complexify (L2Form (2 * m) k)

/-- Complex smooth `k`-forms `Ω^k(𝕋^{2m}) ⊗ ℂ`. -/
abbrev ComplexSmoothForm (m k : ℕ) : Type :=
  Complexify (AllSobolevForm (2 * m) k)

/-- Raw complex Fourier coefficient `c(ν) = u_ν + i v_ν ∈ CExtForm m k`. -/
def complexSobolevCoeff {m k : ℕ} {s : ℝ} (ω : ComplexSobolevForm m k s)
    (ν : Freq (2 * m)) : CExtForm m k :=
  (cExtBasis m k).repr.symm (WithLp.toLp 2 fun I =>
    (ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν)

@[simp] theorem complexSobolevCoeff_repr {m k : ℕ} {s : ℝ} (ω : ComplexSobolevForm m k s)
    (ν : Freq (2 * m)) (I : FormIdx (2 * m) k) :
    (cExtBasis m k).repr (complexSobolevCoeff ω ν) I =
      (ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν := by
  simp [complexSobolevCoeff]

theorem complexSobolevCoeff_add {m k : ℕ} {s : ℝ} (ω η : ComplexSobolevForm m k s)
    (ν : Freq (2 * m)) :
    complexSobolevCoeff (ω + η) ν = complexSobolevCoeff ω ν + complexSobolevCoeff η ν := by
  apply (cExtBasis m k).repr.injective; ext I
  simp only [complexSobolevCoeff_repr, map_add, Pi.add_apply, Complexify.add_re,
    Complexify.add_im, WithLp.ofLp_add, SobolevScalar.add_coeff]
  ring

theorem complexSobolevCoeff_smul {m k : ℕ} {s : ℝ} (z : ℂ) (ω : ComplexSobolevForm m k s)
    (ν : Freq (2 * m)) :
    complexSobolevCoeff (z • ω) ν = z • complexSobolevCoeff ω ν := by
  apply (cExtBasis m k).repr.injective; ext I
  simp only [complexSobolevCoeff_repr, map_smul, Pi.smul_apply, smul_eq_mul,
    Complexify.complex_smul_re, Complexify.complex_smul_im,
    WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    SobolevScalar.sub_coeff, SobolevScalar.add_coeff, SobolevScalar.smul_coeff]
  apply Complex.ext <;> simp <;> ring

private theorem complexSobolevCoeff_weighted_norm_sq {m k : ℕ} {s : ℝ}
    (ω : ComplexSobolevForm m k s) (ν : Freq (2 * m)) :
    ‖(sobolevWeight s ν : ℂ) • complexSobolevCoeff ω ν‖ ^ 2 =
      ∑ I : FormIdx (2 * m) k,
        sobolevWeight s ν ^ 2 * ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2 :=
  by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos s ν).le, mul_pow,
      ← (cExtBasis m k).repr.norm_map, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by rw [complexSobolevCoeff_repr]

private theorem herm_pair_norm_sq (u v : ℂ) :
    ‖u + Complex.I * v‖ ^ 2 + ‖conj u + Complex.I * conj v‖ ^ 2 =
      2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp; ring

theorem complexSobolev_weighted_memℓp {m k : ℕ} {s : ℝ}
    (ω : ComplexSobolevForm m k s) :
    Memℓp (fun ν : Freq (2 * m) => (sobolevWeight s ν : ℂ) • complexSobolevCoeff ω ν) 2 := by
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
  have hsum : Summable (fun ν : Freq (2 * m) =>
      ∑ I : FormIdx (2 * m) k,
        sobolevWeight s ν ^ 2 *
          ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2) := by
    refine summable_sum fun I _ => ?_
    refine Summable.of_nonneg_of_le
      (fun ν => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun ν => ?_)
      (((SobolevScalar.summable_weighted_norm_sq (ω.re.ofLp I)).add
        (SobolevScalar.summable_weighted_norm_sq (ω.im.ofLp I))).mul_left 2)
    have htri : ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2 ≤
        2 * (‖(ω.re.ofLp I).coeff ν‖ ^ 2 + ‖(ω.im.ofLp I).coeff ν‖ ^ 2) := by
      have h1 : ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ≤
          ‖(ω.re.ofLp I).coeff ν‖ + ‖(ω.im.ofLp I).coeff ν‖ := by
        calc _ ≤ ‖(ω.re.ofLp I).coeff ν‖ + ‖Complex.I * (ω.im.ofLp I).coeff ν‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, Complex.norm_I, one_mul]
      nlinarith [sq_nonneg (‖(ω.re.ofLp I).coeff ν‖ - ‖(ω.im.ofLp I).coeff ν‖),
        norm_nonneg ((ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν),
        norm_nonneg ((ω.re.ofLp I).coeff ν), norm_nonneg ((ω.im.ofLp I).coeff ν)]
    nlinarith [sq_nonneg (sobolevWeight s ν)]
  exact hsum.congr fun ν => by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two,
      complexSobolevCoeff_weighted_norm_sq]

/-- Exact `ℂ`-linear isometric Fourier equivalence
`ComplexSobolevForm m k s ≃ₗᵢ[ℂ] ℓ²(ℤ^{2m}, CExtForm m k)`. -/
def complexSobolevEquiv (m k : ℕ) (s : ℝ) :
    ComplexSobolevForm m k s ≃ₗᵢ[ℂ] lp (fun _ : Freq (2 * m) => CExtForm m k) 2 where
  toFun ω := ⟨fun ν => (sobolevWeight s ν : ℂ) • complexSobolevCoeff ω ν,
    complexSobolev_weighted_memℓp ω⟩
  invFun c :=
    { re := WithLp.toLp 2 fun I =>
        { coeff := fun ν =>
            ((cExtBasis m k).repr (c.1 ν) I + conj ((cExtBasis m k).repr (c.1 (-ν)) I)) /
              (2 * (sobolevWeight s ν : ℂ))
          herm := fun ν => by
            rw [sobolevWeight_neg_freq, neg_neg, map_div₀, map_add, map_mul,
              Complex.conj_ofReal, map_ofNat, Complex.conj_conj, add_comm]
          memℓp := by
            have hne : ∀ ν : Freq (2 * m), (sobolevWeight s ν : ℂ) ≠ 0 := fun ν =>
              Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s ν).ne'
            change Memℓp (fun ν : Freq (2 * m) => (sobolevWeight s ν : ℂ) *
              (((cExtBasis m k).repr (c.1 ν) I + conj ((cExtBasis m k).repr (c.1 (-ν)) I)) /
                (2 * (sobolevWeight s ν : ℂ)))) 2
            have hsimp : (fun ν : Freq (2 * m) => (sobolevWeight s ν : ℂ) *
                (((cExtBasis m k).repr (c.1 ν) I + conj ((cExtBasis m k).repr (c.1 (-ν)) I)) /
                  (2 * (sobolevWeight s ν : ℂ)))) =
                fun ν : Freq (2 * m) => ((cExtBasis m k).repr (c.1 ν) I +
                  conj ((cExtBasis m k).repr (c.1 (-ν)) I)) / 2 := by
              funext ν; field_simp [hne ν]
            rw [hsimp]
            have hc1 : Memℓp (fun ν : Freq (2 * m) => (cExtBasis m k).repr (c.1 ν) I) 2 := by
              refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
              have hc := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp c)
              refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => ?_) hc
              rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.rpow_two]
              have hle : ‖(cExtBasis m k).repr (c.1 ν) I‖ ^ 2 ≤ ‖c.1 ν‖ ^ 2 := by
                rw [← (cExtBasis m k).repr.norm_map, EuclideanSpace.norm_sq_eq]
                exact Finset.single_le_sum (f := fun J => ‖(cExtBasis m k).repr (c.1 ν) J‖ ^ 2)
                  (fun J _ => sq_nonneg _) (Finset.mem_univ I)
              exact hle
            have hc2 : Memℓp (fun ν : Freq (2 * m) => conj ((cExtBasis m k).repr (c.1 (-ν)) I)) 2 :=
              by
                have hc1_s := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hc1
                refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
                have hneg := (Equiv.neg (Freq (2 * m))).summable_iff.mpr hc1_s
                exact hneg.congr fun ν => by simp
            have hadd := (hc1.add hc2).const_smul (1 / 2 : ℂ)
            refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
            have hadd' := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hadd
            exact hadd'.congr fun ν => by
              change ‖(1 / 2 : ℂ) * (_ + _)‖ ^ _ = ‖(_ + _) / 2‖ ^ _
              ring_nf }
      im := WithLp.toLp 2 fun I =>
        { coeff := fun ν =>
            ((cExtBasis m k).repr (c.1 ν) I - conj ((cExtBasis m k).repr (c.1 (-ν)) I)) /
              (2 * Complex.I * (sobolevWeight s ν : ℂ))
          herm := fun ν => by
            rw [sobolevWeight_neg_freq, neg_neg, map_div₀, map_sub, map_mul, map_mul,
              Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_conj]
            have hne : (sobolevWeight s ν : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s ν).ne'
            field_simp [hne, Complex.I_ne_zero]; ring
          memℓp := by
            have hne : ∀ ν : Freq (2 * m), (sobolevWeight s ν : ℂ) ≠ 0 := fun ν =>
              Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s ν).ne'
            change Memℓp (fun ν : Freq (2 * m) => (sobolevWeight s ν : ℂ) *
              (((cExtBasis m k).repr (c.1 ν) I - conj ((cExtBasis m k).repr (c.1 (-ν)) I)) /
                (2 * Complex.I * (sobolevWeight s ν : ℂ)))) 2
            have hsimp : (fun ν : Freq (2 * m) => (sobolevWeight s ν : ℂ) *
                (((cExtBasis m k).repr (c.1 ν) I - conj ((cExtBasis m k).repr (c.1 (-ν)) I)) /
                  (2 * Complex.I * (sobolevWeight s ν : ℂ)))) =
                fun ν : Freq (2 * m) => ((cExtBasis m k).repr (c.1 ν) I -
                  conj ((cExtBasis m k).repr (c.1 (-ν)) I)) / (2 * Complex.I) := by
              funext ν; field_simp [hne ν, Complex.I_ne_zero]
            rw [hsimp]
            have hc1 : Memℓp (fun ν : Freq (2 * m) => (cExtBasis m k).repr (c.1 ν) I) 2 := by
              refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
              have hc := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp c)
              refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => ?_) hc
              rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.rpow_two]
              have hle : ‖(cExtBasis m k).repr (c.1 ν) I‖ ^ 2 ≤ ‖c.1 ν‖ ^ 2 := by
                rw [← (cExtBasis m k).repr.norm_map, EuclideanSpace.norm_sq_eq]
                exact Finset.single_le_sum (f := fun J => ‖(cExtBasis m k).repr (c.1 ν) J‖ ^ 2)
                  (fun J _ => sq_nonneg _) (Finset.mem_univ I)
              exact hle
            have hc2 : Memℓp (fun ν : Freq (2 * m) => conj ((cExtBasis m k).repr (c.1 (-ν)) I)) 2 :=
              by
                have hc1_s := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hc1
                refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
                have hneg := (Equiv.neg (Freq (2 * m))).summable_iff.mpr hc1_s
                exact hneg.congr fun ν => by simp
            have hsub := (hc1.sub hc2).const_smul ((2 * Complex.I)⁻¹ : ℂ)
            refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
            have hsub' := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hsub
            exact hsub'.congr fun ν => by
              change ‖(2 * Complex.I)⁻¹ * (_ - _)‖ ^ _ = ‖(_ - _) / (2 * Complex.I)‖ ^ _
              ring_nf } }
  left_inv ω := by
    have hne : ∀ ν : Freq (2 * m), (sobolevWeight s ν : ℂ) ≠ 0 := fun ν =>
      Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s ν).ne'
    dsimp only
    apply Complexify.ext
    · apply WithLp.ofLp_injective 2; funext I; apply SobolevScalar.ext; funext ν
      simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        complexSobolevCoeff_repr, sobolevWeight_neg_freq, map_mul, map_add,
        Complex.conj_ofReal, Complex.conj_I, (ω.re.ofLp I).herm ν, (ω.im.ofLp I).herm ν,
        Complex.conj_conj]
      field_simp [hne ν]; ring
    · apply WithLp.ofLp_injective 2; funext I; apply SobolevScalar.ext; funext ν
      simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        complexSobolevCoeff_repr, sobolevWeight_neg_freq, map_mul, map_add,
        Complex.conj_ofReal, Complex.conj_I, (ω.re.ofLp I).herm ν, (ω.im.ofLp I).herm ν,
        Complex.conj_conj]
      field_simp [hne ν, Complex.I_ne_zero]; ring
  right_inv c := by
    have hne : ∀ ν : Freq (2 * m), (sobolevWeight s ν : ℂ) ≠ 0 := fun ν =>
      Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s ν).ne'
    dsimp only
    apply lp.ext; funext ν; apply (cExtBasis m k).repr.injective; ext I
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, complexSobolevCoeff_repr]
    field_simp [hne ν, Complex.I_ne_zero]; ring
  map_add' ω η := by
    apply lp.ext; funext ν
    simp only [lp.coeFn_add, Pi.add_apply, complexSobolevCoeff_add, smul_add]
  map_smul' z ω := by
    apply lp.ext; funext ν
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, complexSobolevCoeff_smul,
      smul_comm z (sobolevWeight s ν : ℂ)]
  norm_map' ω := by
    have hsq : ‖(⟨fun ν => (sobolevWeight s ν : ℂ) • complexSobolevCoeff ω ν,
        complexSobolev_weighted_memℓp ω⟩ : lp (fun _ : Freq (2 * m) => CExtForm m k) 2)‖ ^ 2 =
        ‖ω‖ ^ 2 := by
      have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (⟨fun ν => (sobolevWeight s ν : ℂ) • complexSobolevCoeff ω ν,
          complexSobolev_weighted_memℓp ω⟩ : lp (fun _ : Freq (2 * m) => CExtForm m k) 2)
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at hlp
      rw [hlp]
      simp_rw [Real.rpow_two, complexSobolevCoeff_weighted_norm_sq]
      rw [Complexify.norm_sq_def, sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum,
        ← Finset.sum_add_distrib]
      have hsI : ∀ I : FormIdx (2 * m) k,
          Summable (fun ν : Freq (2 * m) =>
            sobolevWeight s ν ^ 2 *
              ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2) := fun I => by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => ?_)
          (((SobolevScalar.summable_weighted_norm_sq (ω.re.ofLp I)).add
            (SobolevScalar.summable_weighted_norm_sq (ω.im.ofLp I))).mul_left 2)
        have h1 : ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ≤
            ‖(ω.re.ofLp I).coeff ν‖ + ‖(ω.im.ofLp I).coeff ν‖ := by
          calc _ ≤ ‖(ω.re.ofLp I).coeff ν‖ + ‖Complex.I * (ω.im.ofLp I).coeff ν‖ := norm_add_le _ _
            _ = _ := by rw [norm_mul, Complex.norm_I, one_mul]
        have htri : ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2 ≤
            2 * (‖(ω.re.ofLp I).coeff ν‖ ^ 2 + ‖(ω.im.ofLp I).coeff ν‖ ^ 2) := by
          nlinarith [sq_nonneg (‖(ω.re.ofLp I).coeff ν‖ - ‖(ω.im.ofLp I).coeff ν‖),
            norm_nonneg ((ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν),
            norm_nonneg ((ω.re.ofLp I).coeff ν), norm_nonneg ((ω.im.ofLp I).coeff ν)]
        calc sobolevWeight s ν ^ 2 *
              ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2
            ≤ sobolevWeight s ν ^ 2 *
                (2 * (‖(ω.re.ofLp I).coeff ν‖ ^ 2 + ‖(ω.im.ofLp I).coeff ν‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left htri (sq_nonneg _)
          _ = 2 * (sobolevWeight s ν ^ 2 * ‖(ω.re.ofLp I).coeff ν‖ ^ 2 +
                sobolevWeight s ν ^ 2 * ‖(ω.im.ofLp I).coeff ν‖ ^ 2) := by ring
      rw [Summable.tsum_finsetSum (fun I _ => hsI I)]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hre_sq : ‖ω.re.ofLp I‖ ^ 2 =
          ∑' ν, sobolevWeight s ν ^ 2 * ‖(ω.re.ofLp I).coeff ν‖ ^ 2 := by
        have h := SobolevScalar.norm_sq_eq_tsum (ω.re.ofLp I)
        exact h
      have him_sq : ‖ω.im.ofLp I‖ ^ 2 =
          ∑' ν, sobolevWeight s ν ^ 2 * ‖(ω.im.ofLp I).coeff ν‖ ^ 2 := by
        have h := SobolevScalar.norm_sq_eq_tsum (ω.im.ofLp I)
        exact h
      rw [hre_sq, him_sq]
      have hneg_tsum : ∑' ν : Freq (2 * m), sobolevWeight s ν ^ 2 *
          ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2 =
          ∑' ν : Freq (2 * m), sobolevWeight s ν ^ 2 *
          ‖conj ((ω.re.ofLp I).coeff ν) + Complex.I * conj ((ω.im.ofLp I).coeff ν)‖ ^ 2 := by
        refine (Equiv.neg (Freq (2 * m))).tsum_eq _ |>.symm.trans ?_
        refine tsum_congr fun ν => ?_
        simp only [Equiv.neg_apply, sobolevWeight_neg_freq, (ω.re.ofLp I).herm ν,
          (ω.im.ofLp I).herm ν]
      have hsum_pair :
          2 * ∑' ν, sobolevWeight s ν ^ 2 *
            ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2 =
          2 * (∑' ν, sobolevWeight s ν ^ 2 * ‖(ω.re.ofLp I).coeff ν‖ ^ 2 +
            ∑' ν, sobolevWeight s ν ^ 2 * ‖(ω.im.ofLp I).coeff ν‖ ^ 2) := by
        have hneg_summ : Summable (fun ν : Freq (2 * m) => sobolevWeight s ν ^ 2 *
            ‖conj ((ω.re.ofLp I).coeff ν) + Complex.I * conj ((ω.im.ofLp I).coeff ν)‖ ^ 2) := by
          have := (hsI I).comp_injective (Equiv.neg (Freq (2 * m))).injective
          exact this.congr fun ν => by
            simp only [Function.comp_apply, Equiv.neg_apply, sobolevWeight_neg_freq,
              (ω.re.ofLp I).herm ν, (ω.im.ofLp I).herm ν]
        calc 2 * ∑' ν, sobolevWeight s ν ^ 2 *
              ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2
            = (∑' ν, sobolevWeight s ν ^ 2 *
                ‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2) +
              (∑' ν, sobolevWeight s ν ^ 2 *
                ‖conj ((ω.re.ofLp I).coeff ν) +
                  Complex.I * conj ((ω.im.ofLp I).coeff ν)‖ ^ 2) := by
                rw [← hneg_tsum]; ring
          _ = ∑' ν, (sobolevWeight s ν ^ 2 *
                (‖(ω.re.ofLp I).coeff ν + Complex.I * (ω.im.ofLp I).coeff ν‖ ^ 2 +
                  ‖conj ((ω.re.ofLp I).coeff ν) +
                    Complex.I * conj ((ω.im.ofLp I).coeff ν)‖ ^ 2)) := by
                rw [← (hsI I).tsum_add hneg_summ]
                exact tsum_congr fun ν => by ring
          _ = ∑' ν, 2 * (sobolevWeight s ν ^ 2 * ‖(ω.re.ofLp I).coeff ν‖ ^ 2 +
                sobolevWeight s ν ^ 2 * ‖(ω.im.ofLp I).coeff ν‖ ^ 2) := by
                exact tsum_congr fun ν => by rw [herm_pair_norm_sq]; ring
          _ = _ := by
                rw [tsum_mul_left,
                  (SobolevScalar.summable_weighted_norm_sq (ω.re.ofLp I)).tsum_add
                    (SobolevScalar.summable_weighted_norm_sq (ω.im.ofLp I))]
      linarith
    have hnn1 : 0 ≤ ‖(⟨fun ν => (sobolevWeight s ν : ℂ) • complexSobolevCoeff ω ν,
        complexSobolev_weighted_memℓp ω⟩ : lp (fun _ : Freq (2 * m) => CExtForm m k) 2)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ ‖ω‖ := norm_nonneg ω
    change ‖(⟨fun ν => (sobolevWeight s ν : ℂ) • complexSobolevCoeff ω ν,
        complexSobolev_weighted_memℓp ω⟩ : lp (fun _ : Freq (2 * m) => CExtForm m k) 2)‖ = ‖ω‖
    nlinarith

theorem complexSobolevEquiv_apply {m k : ℕ} {s : ℝ} (ω : ComplexSobolevForm m k s)
    (ν : Freq (2 * m)) :
    (complexSobolevEquiv m k s ω).1 ν =
      (sobolevWeight s ν : ℂ) • complexSobolevCoeff ω ν := rfl

/-- Specialization `ComplexL2Form m k ≃ₗᵢ[ℂ] ℓ²(ℤ^{2m}, CExtForm m k)`. -/
abbrev complexL2Equiv (m k : ℕ) :
    ComplexL2Form m k ≃ₗᵢ[ℂ] lp (fun _ : Freq (2 * m) => CExtForm m k) 2 :=
  complexSobolevEquiv m k 0

theorem complexL2Equiv_apply {m k : ℕ} (ω : ComplexL2Form m k) (ν : Freq (2 * m)) :
    (complexL2Equiv m k ω).1 ν = complexSobolevCoeff ω ν := by
  change (sobolevWeight 0 ν : ℂ) • complexSobolevCoeff ω ν = _
  rw [sobolevWeight_zero, Complex.ofReal_one, one_smul]

theorem complexL2_inner_eq_tsum {m k : ℕ} (ω η : ComplexL2Form m k) :
    ⟪ω, η⟫_ℂ = ∑' ν : Freq (2 * m), ⟪complexSobolevCoeff ω ν, complexSobolevCoeff η ν⟫_ℂ := by
  rw [← (complexL2Equiv m k).inner_map_map, lp.inner_eq_tsum]
  refine tsum_congr fun ν => by rw [complexL2Equiv_apply, complexL2Equiv_apply]

theorem complexL2_norm_sq_eq_tsum {m k : ℕ} (ω : ComplexL2Form m k) :
    ‖ω‖ ^ 2 = ∑' ν : Freq (2 * m), ‖complexSobolevCoeff ω ν‖ ^ 2 := by
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (complexL2Equiv m k ω)
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at hlp
  rw [← (complexL2Equiv m k).norm_map, hlp]
  exact tsum_congr fun ν => by rw [Real.rpow_two, complexL2Equiv_apply]

/-- Single Fourier mode `c · e^{2πi ν · x}` in `ComplexL2Form m k`. -/
def cModeForm (m k : ℕ) (ν : Freq (2 * m)) (α : CExtForm m k) : ComplexL2Form m k :=
  (complexL2Equiv m k).symm (lp.single 2 ν α)

theorem cModeForm_coeff {m k : ℕ} (ν μ : Freq (2 * m)) (α : CExtForm m k) :
    complexSobolevCoeff (cModeForm m k ν α) μ = if μ = ν then α else 0 := by
  have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m k) 2 => f.1 μ)
    ((complexL2Equiv m k).apply_symm_apply (lp.single 2 ν α))
  rw [complexL2Equiv_apply] at h
  change complexSobolevCoeff ((complexL2Equiv m k).symm (lp.single 2 ν α)) μ = _
  rw [h, lp.single_apply, Pi.single_apply]

theorem cModeForm_inner_right {m k : ℕ} (ω : ComplexL2Form m k) (ν : Freq (2 * m))
    (α : CExtForm m k) :
    ⟪ω, cModeForm m k ν α⟫_ℂ = ⟪complexSobolevCoeff ω ν, α⟫_ℂ := by
  rw [complexL2_inner_eq_tsum, tsum_eq_single ν]
  · rw [cModeForm_coeff, ite_eq_left rfl]
  · intro μ hμ; rw [cModeForm_coeff, ite_eq_right hμ, inner_zero_right]

/-! ### Part B: Functorial lift of pointwise operators and `(p, q)`-spaces -/

/-- Lift any pointwise `T : CExtForm m k₁ →L[ℂ] CExtForm m k₂` diagonally in Fourier space to
`ComplexL2Form m k₁ →L[ℂ] ComplexL2Form m k₂`. -/
def liftCExtL2 {m k₁ k₂ : ℕ} (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂) :
    ComplexL2Form m k₁ →L[ℂ] ComplexL2Form m k₂ :=
  let diag : lp (fun _ : Freq (2 * m) => CExtForm m k₁) 2 →L[ℂ]
      lp (fun _ : Freq (2 * m) => CExtForm m k₂) 2 :=
    LinearMap.mkContinuous
      { toFun := fun f => ⟨fun ν => T (f.1 ν), by
          refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
          have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => ?_)
            (hf.mul_left (‖T‖ ^ 2))
          rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.rpow_two]
          have hb := T.le_opNorm (f.1 ν)
          nlinarith [norm_nonneg (T (f.1 ν)), norm_nonneg T, norm_nonneg (f.1 ν)]⟩
        map_add' := fun f g => by apply lp.ext; funext ν; exact map_add T _ _
        map_smul' := fun z f => by apply lp.ext; funext ν; exact map_smul T _ _ }
      ‖T‖ (fun f => by
        let g : lp (fun _ : Freq (2 * m) => CExtForm m k₂) 2 := ⟨fun ν => T (f.1 ν), by
          refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
          have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => ?_)
            (hf.mul_left (‖T‖ ^ 2))
          rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.rpow_two]
          have hb := T.le_opNorm (f.1 ν)
          nlinarith [norm_nonneg (T (f.1 ν)), norm_nonneg T, norm_nonneg (f.1 ν)]⟩
        have hsq : ‖g‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
          have hg_ts := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) g
          have hf_ts := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
          simp_rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at hg_ts hf_ts
          rw [hg_ts, mul_pow, hf_ts, ← tsum_mul_left]
          have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
          have hT : Summable (fun ν : Freq (2 * m) => ‖T (f.1 ν)‖ ^ 2) := by
            refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ν => ?_)
              ((hf.congr fun ν => by
                rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]).mul_left (‖T‖ ^ 2))
            have hb := T.le_opNorm (f.1 ν)
            have hsq_pt : ‖T (f.1 ν)‖ ^ 2 ≤ (‖T‖ * ‖f.1 ν‖) ^ 2 :=
              (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hb
            rw [mul_pow] at hsq_pt; exact hsq_pt
          refine hT.tsum_le_tsum (fun ν => ?_)
            ((hf.congr fun ν => by
              rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]).mul_left (‖T‖ ^ 2))
          have hb := T.le_opNorm (f.1 ν)
          have hsq_pt : ‖T (f.1 ν)‖ ^ 2 ≤ (‖T‖ * ‖f.1 ν‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hb
          rw [mul_pow] at hsq_pt; exact hsq_pt
        have hsq_le : ‖g‖ ≤ ‖T‖ * ‖f‖ := by
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
        exact hsq_le)
  (complexL2Equiv m k₂).symm.toLinearIsometry.toContinuousLinearMap.comp
    (diag.comp (complexL2Equiv m k₁).toLinearIsometry.toContinuousLinearMap)

theorem liftCExtL2_coeff {m k₁ k₂ : ℕ} (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂)
    (ω : ComplexL2Form m k₁) (ν : Freq (2 * m)) :
    complexSobolevCoeff (liftCExtL2 T ω) ν = T (complexSobolevCoeff ω ν) := by
  let g : lp (fun _ : Freq (2 * m) => CExtForm m k₂) 2 :=
    ⟨fun μ => T ((complexL2Equiv m k₁ ω).1 μ), by
      refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
      have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
        (lp.memℓp (complexL2Equiv m k₁ ω))
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun μ => ?_)
        (hf.mul_left (‖T‖ ^ 2))
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.rpow_two]
      have hb := T.le_opNorm ((complexL2Equiv m k₁ ω).1 μ)
      nlinarith [norm_nonneg (T ((complexL2Equiv m k₁ ω).1 μ)), norm_nonneg T,
        norm_nonneg ((complexL2Equiv m k₁ ω).1 μ)]⟩
  have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m k₂) 2 => f.1 ν)
    ((complexL2Equiv m k₂).apply_symm_apply g)
  rw [complexL2Equiv_apply] at h
  exact h.trans (congrArg T (complexL2Equiv_apply ω ν))

theorem liftCExtL2_adjoint {m k₁ k₂ : ℕ} (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂) :
    (liftCExtL2 T).adjoint = liftCExtL2 T.adjoint := by
  refine ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ω => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, complexL2_inner_eq_tsum, complexL2_inner_eq_tsum]
  refine tsum_congr fun ν => by
    rw [liftCExtL2_coeff, liftCExtL2_coeff, ContinuousLinearMap.adjoint_inner_right]

theorem liftCExtL2_comp {m k₁ k₂ k₃ : ℕ}
    (S : CExtForm m k₂ →L[ℂ] CExtForm m k₃) (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂) :
    liftCExtL2 (S.comp T) = (liftCExtL2 S).comp (liftCExtL2 T) := by
  refine ContinuousLinearMap.ext fun ω => (complexL2Equiv m k₃).injective ?_
  apply lp.ext; funext ν
  simp only [complexL2Equiv_apply, ContinuousLinearMap.comp_apply, liftCExtL2_coeff]

/-- Degree cast on `ComplexL2Form`. -/
def cL2Cast {m k₁ k₂ : ℕ} (h : k₁ = k₂) : ComplexL2Form m k₁ ≃ₗᵢ[ℂ] ComplexL2Form m k₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (ComplexL2Form m k₁)

theorem cL2Cast_coeff {m k₁ k₂ : ℕ} (h : k₁ = k₂) (ω : ComplexL2Form m k₁) (ν : Freq (2 * m)) :
    complexSobolevCoeff (cL2Cast h ω) ν = cExtFormCast h (complexSobolevCoeff ω ν) := by
  subst h; rfl

/-- Complex `L²` `(p, q)`-forms: Fourier coefficients lie in `FormPQ m p q` on every mode `ν`. -/
def L2FormPQ (m p q : ℕ) : Submodule ℂ (ComplexL2Form m (p + q)) where
  carrier := {ω | ∀ ν : Freq (2 * m), complexSobolevCoeff ω ν ∈ FormPQ m p q}
  zero_mem' ν := by
    have : complexSobolevCoeff (0 : ComplexL2Form m (p + q)) ν = 0 := by
      apply (cExtBasis m (p + q)).repr.injective; ext I; simp
    rw [this]; exact Submodule.zero_mem _
  add_mem' hω hη ν := by rw [complexSobolevCoeff_add]; exact Submodule.add_mem _ (hω ν) (hη ν)
  smul_mem' z _ hω ν := by rw [complexSobolevCoeff_smul]; exact Submodule.smul_mem _ z (hω ν)

theorem l2FormPQ_isClosed (m p q : ℕ) : IsClosed (L2FormPQ m p q : Set (ComplexL2Form m (p + q))) :=
  by
    have hset : (L2FormPQ m p q : Set (ComplexL2Form m (p + q))) =
        {ω | liftCExtL2 (projPQ m p q) ω = ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hω
        apply (complexL2Equiv m (p + q)).injective; apply lp.ext; funext ν
        rw [complexL2Equiv_apply, complexL2Equiv_apply, liftCExtL2_coeff]
        exact projPQ_eq_self_of_mem (hω ν)
      · intro heq ν
        have h := congrArg (fun x => complexSobolevCoeff x ν) heq
        rw [liftCExtL2_coeff] at h
        rw [← h]; exact projPQ_mem m p q _
    rw [hset]
    exact isClosed_eq (liftCExtL2 (projPQ m p q)).continuous continuous_id

instance l2FormPQCompleteSpace (m p q : ℕ) : CompleteSpace (L2FormPQ m p q) :=
  (l2FormPQ_isClosed m p q).completeSpace_coe

/-- Orthogonal projection `L2Form m (p+q) →L[ℂ] L2FormPQ m p q`. -/
def projL2PQ (m p q : ℕ) : ComplexL2Form m (p + q) →L[ℂ] L2FormPQ m p q :=
  (liftCExtL2 (projPQ m p q)).codRestrict (L2FormPQ m p q) fun ω ν => by
    rw [liftCExtL2_coeff]; exact projPQ_mem m p q _

/-- Complex `L²` Lefschetz operator `L = ω₀ ∧ ·`. -/
def flatLefschetzL2 (m k : ℕ) : ComplexL2Form m k →L[ℂ] ComplexL2Form m (k + 2) :=
  liftCExtL2 (lefschetzOp m k)

/-- Complex `L²` dual Lefschetz operator `Λ = L*`. -/
def flatDualLefschetzL2 (m k : ℕ) : ComplexL2Form m (k + 2) →L[ℂ] ComplexL2Form m k :=
  liftCExtL2 (dualLefschetzOp m k)

/-! ### Part C: Unbounded Fourier-defined `d`, `∂`, `∂̄` and Dolbeault Hilbert complex -/

/-- Unbounded Dolbeault operator `∂̄ : L²(𝕋^{2m}; Λ^{p,q}) →ₗ.[ℂ] L²(𝕋^{2m}; Λ^{p,q+1})`. -/
def delBarOp (m p q : ℕ) : L2FormPQ m p q →ₗ.[ℂ] L2FormPQ m p (q + 1) where
  domain :=
    { carrier := {ω | Memℓp (fun ν : Freq (2 * m) =>
        (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff ω.1 ν)) 2}
      zero_mem' := by
        change Memℓp (fun ν : Freq (2 * m) =>
          (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff (0 : ComplexL2Form m (p + q)) ν)) 2
        have h : (fun ν : Freq (2 * m) =>
            (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
              (complexSobolevCoeff (0 : ComplexL2Form m (p + q)) ν)) = 0 := by
          funext ν
          have hz : complexSobolevCoeff (0 : ComplexL2Form m (p + q)) ν = 0 := by
            apply (cExtBasis m (p + q)).repr.injective; ext I; simp
          rw [hz, map_zero, smul_zero]; rfl
        rw [h]; exact zero_memℓp
      add_mem' := fun {ω η} hω hη => by
        change Memℓp (fun ν : Freq (2 * m) =>
          (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff (ω + η).1 ν)) 2
        have heq :
            (fun ν : Freq (2 * m) =>
              (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
                (complexSobolevCoeff (ω + η).1 ν)) =
            (fun ν : Freq (2 * m) =>
              (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
                (complexSobolevCoeff ω.1 ν)) +
            (fun ν : Freq (2 * m) =>
              (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
                (complexSobolevCoeff η.1 ν)) := by
          funext ν
          rw [Pi.add_apply, show (ω + η).1 = ω.1 + η.1 from rfl,
            complexSobolevCoeff_add, map_add, smul_add]
        rw [heq]; exact hω.add hη
      smul_mem' := fun z {ω} hω => by
        change Memℓp (fun ν : Freq (2 * m) =>
          (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff (z • ω).1 ν)) 2
        have heq : (fun ν : Freq (2 * m) =>
            (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
              (complexSobolevCoeff (z • ω).1 ν)) =
            z • (fun ν : Freq (2 * m) =>
              (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
                (complexSobolevCoeff ω.1 ν)) := by
          funext ν
          rw [Pi.smul_apply, show (z • ω).1 = z • ω.1 from rfl,
            complexSobolevCoeff_smul, map_smul, smul_comm]
        rw [heq]; exact hω.const_smul z }
  toFun :=
    { toFun := fun ω =>
        ⟨(complexL2Equiv m (p + (q + 1))).symm ⟨fun ν =>
            (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
              (complexSobolevCoeff ω.1.1 ν), ω.2⟩,
         fun ν => by
          let g : lp (fun _ : Freq (2 * m) => CExtForm m (p + (q + 1))) 2 :=
            ⟨fun μ => (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (μ j : ℝ))
              (complexSobolevCoeff ω.1.1 μ), ω.2⟩
          have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m (p + (q + 1))) 2 =>
              f.1 ν) ((complexL2Equiv m (p + (q + 1))).apply_symm_apply g)
          rw [complexL2Equiv_apply] at h
          rw [h]
          exact Submodule.smul_mem _ _ (delBarSymbol_mem_formPQ _ (ω.1.2 ν))⟩
      map_add' := fun ω η => by
        apply Subtype.ext; apply (complexL2Equiv m (p + (q + 1))).injective
        apply lp.ext; funext ν
        simp only [Submodule.coe_add, map_add, lp.coeFn_add, Pi.add_apply,
          LinearIsometryEquiv.apply_symm_apply]
        change (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff ((ω + η).1.1) ν) = _
        rw [show (ω + η).1.1 = ω.1.1 + η.1.1 from rfl, complexSobolevCoeff_add, map_add, smul_add]
      map_smul' := fun z ω => by
        change _ = z • _
        apply Subtype.ext; apply (complexL2Equiv m (p + (q + 1))).injective
        apply lp.ext; funext ν
        simp only [Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
          LinearIsometryEquiv.apply_symm_apply]
        change (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff ((z • ω).1.1) ν) = _
        rw [show (z • ω).1.1 = z • ω.1.1 from rfl, complexSobolevCoeff_smul, map_smul, smul_comm] }

theorem delBarOp_coeff {m p q : ℕ} (ω : (delBarOp m p q).domain) (ν : Freq (2 * m)) :
    complexSobolevCoeff (delBarOp m p q ω).1 ν =
      (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
        (complexSobolevCoeff ω.1.1 ν) := by
  let g : lp (fun _ : Freq (2 * m) => CExtForm m (p + (q + 1))) 2 :=
    ⟨fun μ => (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (μ j : ℝ))
      (complexSobolevCoeff ω.1.1 μ), ω.2⟩
  have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m (p + (q + 1))) 2 => f.1 ν)
    ((complexL2Equiv m (p + (q + 1))).apply_symm_apply g)
  rw [complexL2Equiv_apply] at h
  change complexSobolevCoeff ((complexL2Equiv m (p + (q + 1))).symm g) ν = _
  exact h

/-- Single Fourier mode in `L2FormPQ m p q`. -/
def cModeFormPQ (m p q : ℕ) (ν : Freq (2 * m)) (α : FormPQ m p q) : L2FormPQ m p q :=
  ⟨cModeForm m (p + q) ν α.1, fun μ => by
    rw [cModeForm_coeff]
    by_cases hμ : μ = ν
    · rw [ite_eq_left hμ]; exact α.2
    · rw [ite_eq_right hμ]; exact Submodule.zero_mem _⟩

theorem cModeFormPQ_coeff {m p q : ℕ} (ν μ : Freq (2 * m)) (α : FormPQ m p q) :
    complexSobolevCoeff (cModeFormPQ m p q ν α).1 μ = if μ = ν then α.1 else 0 :=
  cModeForm_coeff ν μ α.1

theorem cModeFormPQ_inner_right {m p q : ℕ} (ω : L2FormPQ m p q) (ν : Freq (2 * m))
    (α : FormPQ m p q) :
    ⟪ω, cModeFormPQ m p q ν α⟫_ℂ = ⟪complexSobolevCoeff ω.1 ν, α.1⟫_ℂ :=
  cModeForm_inner_right ω.1 ν α.1

theorem cModeFormPQ_mem_delBarOp_domain {m p q : ℕ} (ν : Freq (2 * m)) (α : FormPQ m p q) :
    cModeFormPQ m p q ν α ∈ (delBarOp m p q).domain := by
  change Memℓp _ 2
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
  refine summable_of_ne_finset_zero (s := {ν}) fun μ hμ => ?_
  have hne : μ ≠ ν := fun h => hμ (Finset.mem_singleton.mpr h)
  rw [cModeFormPQ_coeff, ite_eq_right hne, map_zero, smul_zero, norm_zero,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  norm_num

theorem delBarOp_dense (m p q : ℕ) : Dense ((delBarOp m p q).domain : Set (L2FormPQ m p q)) := by
  intro ω
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsumm : Summable (fun ν : Freq (2 * m) => ‖complexSobolevCoeff ω.1 ν‖ ^ 2) := by
    have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
      (lp.memℓp (complexL2Equiv m (p + q) ω.1))
    exact hmem.congr fun ν => by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, complexL2Equiv_apply]
  have htend : Tendsto (fun s : Finset (Freq (2 * m)) =>
      ∑ ν ∈ s, ‖complexSobolevCoeff ω.1 ν‖ ^ 2) atTop
      (𝓝 (∑' ν : Freq (2 * m), ‖complexSobolevCoeff ω.1 ν‖ ^ 2)) := hsumm.hasSum
  have hball : Metric.ball (∑' ν : Freq (2 * m), ‖complexSobolevCoeff ω.1 ν‖ ^ 2) (ε ^ 2) ∈
      𝓝 (∑' ν : Freq (2 * m), ‖complexSobolevCoeff ω.1 ν‖ ^ 2) :=
    Metric.ball_mem_nhds _ (sq_pos_of_pos hε)
  obtain ⟨s, hs⟩ := (htend.eventually hball).exists
  let η : L2FormPQ m p q := ∑ ν ∈ s, cModeFormPQ m p q ν ⟨complexSobolevCoeff ω.1 ν, ω.2 ν⟩
  refine ⟨η, Submodule.sum_mem _ fun ν _ => cModeFormPQ_mem_delBarOp_domain ν _, ?_⟩
  have hcoeff_η : ∀ μ : Freq (2 * m),
      complexSobolevCoeff η.1 μ = if μ ∈ s then complexSobolevCoeff ω.1 μ else 0 := by
    intro μ
    have hsum_val : η.1 = ∑ ν ∈ s, cModeForm m (p + q) ν (complexSobolevCoeff ω.1 ν) := by
      change (∑ ν ∈ s, cModeFormPQ m p q ν ⟨complexSobolevCoeff ω.1 ν, ω.2 ν⟩).1 = _
      exact map_sum (L2FormPQ m p q).subtype _ s
    rw [hsum_val]
    have hlin : ∀ t : Finset (Freq (2 * m)),
        complexSobolevCoeff (∑ ν ∈ t, cModeForm m (p + q) ν (complexSobolevCoeff ω.1 ν)) μ =
        ∑ ν ∈ t, complexSobolevCoeff (cModeForm m (p + q) ν (complexSobolevCoeff ω.1 ν)) μ := by
      intro t
      induction t using Finset.cons_induction with
      | empty =>
        apply (cExtBasis m (p + q)).repr.injective; ext I; simp
      | cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, complexSobolevCoeff_add, ih]
    rw [hlin s]
    by_cases hμ : μ ∈ s
    · rw [ite_eq_left hμ, Finset.sum_eq_single μ]
      · rw [cModeForm_coeff, ite_eq_left rfl]
      · intro ν _ hν; rw [cModeForm_coeff, ite_eq_right hν.symm]
      · intro h; exact absurd hμ h
    · rw [ite_eq_right hμ, Finset.sum_eq_zero]
      intro ν hν; rw [cModeForm_coeff, ite_eq_right (fun (h : μ = ν) => hμ (h ▸ hν))]
  have hdist_sq : dist ω η ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm]
    change ‖ω.1 - η.1‖ ^ 2 < ε ^ 2
    rw [complexL2_norm_sq_eq_tsum]
    have hterm : ∀ μ : Freq (2 * m),
        ‖complexSobolevCoeff (ω.1 - η.1) μ‖ ^ 2 =
        if μ ∈ s then 0 else ‖complexSobolevCoeff ω.1 μ‖ ^ 2 := fun μ => by
      have hsub : complexSobolevCoeff (ω.1 - η.1) μ =
          complexSobolevCoeff ω.1 μ - complexSobolevCoeff η.1 μ := by
        rw [sub_eq_add_neg, complexSobolevCoeff_add,
          show -η.1 = (-1 : ℂ) • η.1 by simp, complexSobolevCoeff_smul]; simp [sub_eq_add_neg]
      rw [hsub, hcoeff_η μ]
      by_cases hμ : μ ∈ s <;> simp [hμ]
    simp_rw [hterm]
    have hsplit : ∑' μ : Freq (2 * m), (if μ ∈ s then 0 else ‖complexSobolevCoeff ω.1 μ‖ ^ 2) +
        ∑ ν ∈ s, ‖complexSobolevCoeff ω.1 ν‖ ^ 2 =
        ∑' μ : Freq (2 * m), ‖complexSobolevCoeff ω.1 μ‖ ^ 2 := by
      have h1 : ∑ ν ∈ s, ‖complexSobolevCoeff ω.1 ν‖ ^ 2 =
          ∑' μ : Freq (2 * m), (if μ ∈ s then ‖complexSobolevCoeff ω.1 μ‖ ^ 2 else 0) := by
        rw [tsum_eq_sum (s := s)]
        · exact Finset.sum_congr rfl fun μ hμ => by simp [hμ]
        · intro μ hμ; simp [hμ]
      rw [h1, ← Summable.tsum_add]
      · exact tsum_congr fun μ => by by_cases hμ : μ ∈ s <;> simp [hμ]
      · exact Summable.of_nonneg_of_le (fun μ => by split_ifs <;> positivity)
          (fun μ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsumm
      · exact summable_of_ne_finset_zero (s := s) fun μ hμ => by simp [hμ]
    have hdist_real := Metric.mem_ball.mp hs
    rw [Real.dist_eq, abs_lt] at hdist_real
    linarith
  nlinarith [dist_nonneg (x := ω) (y := η)]

theorem delBarOp_isClosed (m p q : ℕ) :
    IsClosed ((delBarOp m p q).graph : Set (L2FormPQ m p q × L2FormPQ m p (q + 1))) := by
  refine IsSeqClosed.isClosed fun seq ⟨ω, η⟩ hmem hlim => ?_
  have hlim1 : Tendsto (fun n => (seq n).1.1) atTop (𝓝 ω.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hlim)
  have hlim2 : Tendsto (fun n => (seq n).2.1) atTop (𝓝 η.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hlim)
  have hcoeff_tend : ∀ {k : ℕ} {f : ℕ → ComplexL2Form m k} {g : ComplexL2Form m k}
      (ν : Freq (2 * m)), Tendsto f atTop (𝓝 g) →
      Tendsto (fun n => complexSobolevCoeff (f n) ν) atTop (𝓝 (complexSobolevCoeff g ν)) := by
    intro k f g ν hf
    have hev : Continuous (fun x : ComplexL2Form m k => complexSobolevCoeff x ν) := by
      let ev : lp (fun _ : Freq (2 * m) => CExtForm m k) 2 →L[ℂ] CExtForm m k :=
        LinearMap.mkContinuous
          { toFun := fun c => c.1 ν
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1 (fun c => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) c ν)
      have h1 : (fun x : ComplexL2Form m k => complexSobolevCoeff x ν) =
          ev ∘ (complexL2Equiv m k) := by
        funext x; exact (complexL2Equiv_apply x ν).symm
      rw [h1]
      exact ev.continuous.comp (complexL2Equiv m k).continuous
    exact hev.continuousAt.tendsto.comp hf
  have hpt : ∀ ν : Freq (2 * m),
      complexSobolevCoeff η.1 ν =
        (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff ω.1 ν) := fun ν => by
    have h1 := hcoeff_tend ν hlim2
    have h2 : Tendsto (fun n =>
        (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff (seq n).1.1 ν)) atTop
        (𝓝 ((2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff ω.1 ν))) :=
      ((delBarSymbol m (p + q) (fun j => (ν j : ℝ))).continuous.const_smul
        (2 * Real.pi : ℂ)).continuousAt.tendsto.comp (hcoeff_tend ν hlim1)
    have heq : (fun n => complexSobolevCoeff (seq n).2.1 ν) =
        (fun n => (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff (seq n).1.1 ν)) := by
      funext n
      have hm : seq n ∈ (delBarOp m p q).graph := hmem n
      rw [LinearPMap.mem_graph_iff] at hm
      rcases hm with ⟨y, h1, h2⟩
      have hy1 : y.1.1 = (seq n).1.1 := congrArg Subtype.val h1
      have hval' := congrArg (fun z : L2FormPQ m p (q + 1) => complexSobolevCoeff z.1 ν) h2
      exact hval'.symm.trans
        ((delBarOp_coeff y ν).trans
          (congrArg (fun c => (2 * Real.pi : ℂ) •
            delBarSymbol m (p + q) (fun j => (ν j : ℝ)) (complexSobolevCoeff c ν)) hy1))
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hdom : ω ∈ (delBarOp m p q).domain := by
    have hfun : (fun ν : Freq (2 * m) =>
        (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff ω.1 ν)) =
        (complexL2Equiv m (p + (q + 1)) η.1).1 := by
      funext ν; rw [complexL2Equiv_apply, hpt ν]
    change Memℓp (fun ν : Freq (2 * m) =>
      (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
        (complexSobolevCoeff ω.1 ν)) 2
    rw [hfun]
    exact lp.memℓp _
  change (ω, η) ∈ (delBarOp m p q).graph
  rw [LinearPMap.mem_graph_iff]
  refine ⟨⟨ω, hdom⟩, rfl, ?_⟩
  apply Subtype.ext; apply (complexL2Equiv m (p + (q + 1))).injective
  apply lp.ext; funext ν
  exact (complexL2Equiv_apply _ ν).trans
    ((delBarOp_coeff ⟨ω, hdom⟩ ν).trans ((hpt ν).symm.trans (complexL2Equiv_apply _ ν).symm))

theorem delBarOp_comp_zero (m p q : ℕ) (x : (delBarOp m p q).domain) :
    ∃ hx : delBarOp m p q x ∈ (delBarOp m p (q + 1)).domain,
      delBarOp m p (q + 1) ⟨delBarOp m p q x, hx⟩ = 0 := by
  have hz : ∀ ν : Freq (2 * m),
      (2 * Real.pi : ℂ) • delBarSymbol m (p + (q + 1)) (fun j => (ν j : ℝ))
        (complexSobolevCoeff (delBarOp m p q x).1 ν) = 0 := fun ν => by
    rw [delBarOp_coeff x ν, map_smul,
      show delBarSymbol m (p + (q + 1)) (fun j => (ν j : ℝ))
          (delBarSymbol m (p + q) (fun j => (ν j : ℝ)) (complexSobolevCoeff x.1.1 ν)) = 0 from
        delBarSymbol_sq m (p + q) (fun j => (ν j : ℝ)) (complexSobolevCoeff x.1.1 ν),
      smul_zero, smul_zero]
  have hdom : delBarOp m p q x ∈ (delBarOp m p (q + 1)).domain := by
    have h0 : (fun ν : Freq (2 * m) =>
        (2 * Real.pi : ℂ) • delBarSymbol m (p + (q + 1)) (fun j => (ν j : ℝ))
          (complexSobolevCoeff (delBarOp m p q x).1 ν)) = 0 := funext hz
    change Memℓp (fun ν : Freq (2 * m) =>
      (2 * Real.pi : ℂ) • delBarSymbol m (p + (q + 1)) (fun j => (ν j : ℝ))
        (complexSobolevCoeff (delBarOp m p q x).1 ν)) 2
    rw [h0]; exact zero_memℓp
  refine ⟨hdom, ?_⟩
  apply Subtype.ext; apply (complexL2Equiv m (p + (q + 1 + 1))).injective
  apply lp.ext; funext ν
  rw [complexL2Equiv_apply, delBarOp_coeff ⟨delBarOp m p q x, hdom⟩ ν, hz ν,
    Submodule.coe_zero, map_zero]; rfl

theorem delBarOp_adjoint_iff (m p q : ℕ) (η : L2FormPQ m p (q + 1)) :
    η ∈ (delBarOp m p q)†.domain ↔
      Memℓp (fun ν : Freq (2 * m) =>
        (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff η.1 ν)) 2 := by
  constructor
  · intro hη
    let ζ : L2FormPQ m p q := (delBarOp m p q)† ⟨η, hη⟩
    have hpt : ∀ ν : Freq (2 * m),
        complexSobolevCoeff ζ.1 ν =
          (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff η.1 ν) := fun ν => by
      have hmem_l : complexSobolevCoeff ζ.1 ν ∈ FormPQ m p q := ζ.2 ν
      have hmem_r : (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff η.1 ν) ∈ FormPQ m p q :=
        Submodule.smul_mem _ _ (delBarStarSymbol_mem_formPQ _ (η.2 ν))
      apply sub_eq_zero.mp; apply ext_inner_left ℂ; intro β
      have hdiff_mem : complexSobolevCoeff ζ.1 ν -
          (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff η.1 ν) ∈ FormPQ m p q := Submodule.sub_mem _ hmem_l hmem_r
      have h0 : ⟪projPQ m p q β, complexSobolevCoeff ζ.1 ν -
          (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff η.1 ν)⟫_ℂ = 0 := by
        let α : FormPQ m p q := ⟨projPQ m p q β, projPQ_mem m p q β⟩
        have hdom_a : cModeFormPQ m p q ν α ∈ (delBarOp m p q).domain :=
          cModeFormPQ_mem_delBarOp_domain ν α
        have hadj := LinearPMap.adjoint_isFormalAdjoint (delBarOp_dense m p q)
          ⟨η, hη⟩ ⟨cModeFormPQ m p q ν α, hdom_a⟩
        have hl : ⟪cModeFormPQ m p q ν α, ζ⟫_ℂ = ⟪α.1, complexSobolevCoeff ζ.1 ν⟫_ℂ := by
          rw [← inner_conj_symm, cModeFormPQ_inner_right, inner_conj_symm]
        have hr : ⟪delBarOp m p q ⟨cModeFormPQ m p q ν α, hdom_a⟩, η⟫_ℂ =
            ⟪α.1, (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
              (complexSobolevCoeff η.1 ν)⟫_ℂ := by
          change ⟪(delBarOp m p q ⟨cModeFormPQ m p q ν α, hdom_a⟩).1, η.1⟫_ℂ = _
          rw [complexL2_inner_eq_tsum, tsum_eq_single ν]
          · rw [delBarOp_coeff, cModeFormPQ_coeff, ite_eq_left rfl, inner_smul_left,
              ← delBarSymbol_adjoint, ← ContinuousLinearMap.adjoint_inner_right,
              inner_smul_right]
            simp only [map_mul, map_ofNat, Complex.conj_ofReal]
          · intro μ hμ
            rw [delBarOp_coeff, cModeFormPQ_coeff, ite_eq_right hμ, map_zero, smul_zero,
              inner_zero_left]
        rw [inner_sub_right, sub_eq_zero, ← hl, ← hr]
        calc ⟪cModeFormPQ m p q ν α, ζ⟫_ℂ
            = starRingEnd ℂ ⟪ζ, cModeFormPQ m p q ν α⟫_ℂ := (inner_conj_symm _ _).symm
          _ = starRingEnd ℂ ⟪η, delBarOp m p q ⟨cModeFormPQ m p q ν α, hdom_a⟩⟫_ℂ := by
              congr 1
          _ = ⟪delBarOp m p q ⟨cModeFormPQ m p q ν α, hdom_a⟩, η⟫_ℂ := inner_conj_symm _ _
      have heq_p : ⟪β, complexSobolevCoeff ζ.1 ν -
          (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff η.1 ν)⟫_ℂ =
          ⟪projPQ m p q β, complexSobolevCoeff ζ.1 ν -
          (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff η.1 ν)⟫_ℂ := by
        calc ⟪β, complexSobolevCoeff ζ.1 ν -
                (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
                  (complexSobolevCoeff η.1 ν)⟫_ℂ
            = ⟪β, projPQ m p q (complexSobolevCoeff ζ.1 ν -
                (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
                  (complexSobolevCoeff η.1 ν))⟫_ℂ := by
              rw [projPQ_eq_self_of_mem hdiff_mem]
          _ = ⟪β, ContinuousLinearMap.adjoint (projPQ m p q) (complexSobolevCoeff ζ.1 ν -
                (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
                  (complexSobolevCoeff η.1 ν))⟫_ℂ := by
              rw [projPQ_adjoint]
          _ = ⟪projPQ m p q β, complexSobolevCoeff ζ.1 ν -
                (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
                  (complexSobolevCoeff η.1 ν)⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right _ _ _
      rw [heq_p, h0, inner_zero_right]
    have hfun : (fun ν : Freq (2 * m) =>
        (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
          (complexSobolevCoeff η.1 ν)) = (complexL2Equiv m (p + q) ζ.1).1 := by
      funext ν; rw [complexL2Equiv_apply, hpt ν]
    rw [hfun]; exact lp.memℓp _
  · intro hmem
    let g : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 :=
      ⟨fun ν => (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
        (complexSobolevCoeff η.1 ν), hmem⟩
    let ζ : L2FormPQ m p q :=
      ⟨(complexL2Equiv m (p + q)).symm g, fun ν => by
        have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 => f.1 ν)
          ((complexL2Equiv m (p + q)).apply_symm_apply g)
        rw [complexL2Equiv_apply] at h
        rw [h]
        exact Submodule.smul_mem _ _ (delBarStarSymbol_mem_formPQ _ (η.2 ν))⟩
    have hζ_coeff : ∀ ν : Freq (2 * m),
        complexSobolevCoeff ζ.1 ν =
          (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
            (complexSobolevCoeff η.1 ν) := fun ν => by
      have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 => f.1 ν)
        ((complexL2Equiv m (p + q)).apply_symm_apply g)
      rw [complexL2Equiv_apply] at h; exact h
    exact LinearPMap.mem_adjoint_domain_of_exists η ⟨ζ, fun x => by
      change ⟪ζ.1, x.1.1⟫_ℂ = ⟪η.1, (delBarOp m p q x).1⟫_ℂ
      rw [complexL2_inner_eq_tsum, complexL2_inner_eq_tsum]
      refine tsum_congr fun ν => ?_
      rw [delBarOp_coeff, hζ_coeff ν, inner_smul_left, inner_smul_right,
        ← delBarSymbol_adjoint, ContinuousLinearMap.adjoint_inner_left]
      simp only [map_mul, map_ofNat, Complex.conj_ofReal]⟩

theorem delBarOp_adjoint_coeff {m p q : ℕ} (η : (delBarOp m p q)†.domain) (ν : Freq (2 * m)) :
    complexSobolevCoeff ((delBarOp m p q)† η).1 ν =
      (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (ν j : ℝ))
        (complexSobolevCoeff η.1.1 ν) := by
  have hmem := (delBarOp_adjoint_iff m p q η.1).mp η.2
  let g : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 :=
    ⟨fun μ => (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (μ j : ℝ))
      (complexSobolevCoeff η.1.1 μ), hmem⟩
  let ζ : L2FormPQ m p q :=
    ⟨(complexL2Equiv m (p + q)).symm g, fun μ => by
      have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 => f.1 μ)
        ((complexL2Equiv m (p + q)).apply_symm_apply g)
      rw [complexL2Equiv_apply] at h; rw [h]
      exact Submodule.smul_mem _ _ (delBarStarSymbol_mem_formPQ _ (η.1.2 μ))⟩
  have hζ_coeff : ∀ μ : Freq (2 * m),
      complexSobolevCoeff ζ.1 μ =
        (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q) (fun j => (μ j : ℝ))
          (complexSobolevCoeff η.1.1 μ) := fun μ => by
    have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 => f.1 μ)
      ((complexL2Equiv m (p + q)).apply_symm_apply g)
    rw [complexL2Equiv_apply] at h; exact h
  have heq : (delBarOp m p q)† η = ζ := by
    apply sub_eq_zero.mp
    have horth : ∀ x : (delBarOp m p q).domain, ⟪x.1, (delBarOp m p q)† η - ζ⟫_ℂ = 0 := fun x => by
      rw [inner_sub_right, sub_eq_zero]
      calc ⟪x.1, (delBarOp m p q)† η⟫_ℂ
          = starRingEnd ℂ ⟪(delBarOp m p q)† η, x.1⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪ζ, x.1⟫_ℂ := by
            congr 1
            rw [LinearPMap.adjoint_isFormalAdjoint (delBarOp_dense m p q) η x]
            change ⟪η.1.1, (delBarOp m p q x).1⟫_ℂ = ⟪ζ.1, x.1.1⟫_ℂ
            rw [complexL2_inner_eq_tsum, complexL2_inner_eq_tsum]
            refine tsum_congr fun μ => ?_
            rw [delBarOp_coeff, hζ_coeff μ, inner_smul_left, inner_smul_right,
              ← delBarSymbol_adjoint, ContinuousLinearMap.adjoint_inner_left]
            simp only [map_mul, map_ofNat, Complex.conj_ofReal]
        _ = ⟪x.1, ζ⟫_ℂ := inner_conj_symm _ _
    have hcl : IsClosed {y : L2FormPQ m p q | ⟪y, (delBarOp m p q)† η - ζ⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hzero : ⟪(delBarOp m p q)† η - ζ, (delBarOp m p q)† η - ζ⟫_ℂ = 0 := by
      have hsub : ((delBarOp m p q).domain : Set (L2FormPQ m p q)) ⊆
          {y | ⟪y, (delBarOp m p q)† η - ζ⟫_ℂ = 0} := fun y hy => horth ⟨y, hy⟩
      exact (closure_minimal hsub hcl) (delBarOp_dense m p q _)
    exact inner_self_eq_zero.mp hzero
  rw [heq, hζ_coeff ν]

/-- Predecessor `L²` space in the Dolbeault complex (`0` at `q = 0`). -/
def DolbeaultPrev (m p : ℕ) : ℕ → Type
  | 0 => EuclideanSpace ℂ (Fin 0)
  | q' + 1 => L2FormPQ m p q'

instance instNormedAddCommGroupDolbeaultPrev (m p : ℕ) :
    (q : ℕ) → NormedAddCommGroup (DolbeaultPrev m p q)
  | 0 => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 0)))
  | q' + 1 => inferInstanceAs (NormedAddCommGroup (L2FormPQ m p q'))

instance instInnerProductSpaceDolbeaultPrev (m p : ℕ) :
    (q : ℕ) → InnerProductSpace ℂ (DolbeaultPrev m p q)
  | 0 => inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 0)))
  | q' + 1 => inferInstanceAs (InnerProductSpace ℂ (L2FormPQ m p q'))

instance instCompleteSpaceDolbeaultPrev (m p : ℕ) :
    (q : ℕ) → CompleteSpace (DolbeaultPrev m p q)
  | 0 => inferInstanceAs (CompleteSpace (EuclideanSpace ℂ (Fin 0)))
  | q' + 1 => inferInstanceAs (CompleteSpace (L2FormPQ m p q'))

/-- Incoming Dolbeault operator (`0` at `q = 0`, `delBarOp m p q'` at `q' + 1`). -/
def dolbeaultD0 (m p : ℕ) : (q : ℕ) → DolbeaultPrev m p q →ₗ.[ℂ] L2FormPQ m p q
  | 0 => (0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] L2FormPQ m p 0).toPMap ⊤
  | q' + 1 => delBarOp m p q'

/-- Two-step Dolbeault Hilbert complex segment at bidegree `(p, q)`. -/
def dolbeaultSegment (m p q : ℕ) :
    ComplexHilbertComplexAt (DolbeaultPrev m p q) (L2FormPQ m p q) (L2FormPQ m p (q + 1)) where
  d₀ := dolbeaultD0 m p q
  d₁ := delBarOp m p q
  d₀_dense := by
    cases q with
    | zero => exact dense_univ
    | succ q' => exact delBarOp_dense m p q'
  d₀_closed := by
    cases q with
    | zero =>
      change IsClosed ((0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] L2FormPQ m p 0).toPMap ⊤).graph.carrier
      have hset : ((0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] L2FormPQ m p 0).toPMap ⊤).graph.carrier =
          {x : EuclideanSpace ℂ (Fin 0) × L2FormPQ m p 0 | x.2 = 0} := by
        ext x
        simp only [Submodule.mem_carrier, Set.mem_ofPred_eq]
        change x ∈ ((0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] L2FormPQ m p 0).toPMap ⊤).graph ↔ x.2 = 0
        rw [LinearPMap.mem_graph_iff]
        constructor
        · rintro ⟨_, _, hx⟩; exact hx.symm
        · intro hx; exact ⟨⟨x.1, Submodule.mem_top⟩, rfl, hx.symm⟩
      rw [hset]
      exact isClosed_eq continuous_snd continuous_const
    | succ q' => exact delBarOp_isClosed m p q'
  d₁_dense := delBarOp_dense m p q
  d₁_closed := delBarOp_isClosed m p q
  comp_zero x := by
    cases q with
    | zero =>
      refine ⟨(delBarOp m p 0).domain.zero_mem, ?_⟩
      exact (delBarOp m p 0).toFun.map_zero
    | succ q' => exact delBarOp_comp_zero m p q' x

private theorem norm_sq_two_pi_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : ‖(2 * Real.pi : ℂ) • x‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖x‖ ^ 2 := by
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_pow]

private theorem complexL2_coeff_sq_summable {m k : ℕ} (ω : ComplexL2Form m k) :
    Summable (fun ν : Freq (2 * m) => ‖complexSobolevCoeff ω ν‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (lp.memℓp (complexL2Equiv m k ω))
  exact h.congr fun ν => by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, complexL2Equiv_apply]

private theorem dolbeaultDomBoth_pt_zero {m p : ℕ} (u : (dolbeaultSegment m p 0).DomBoth)
    (ν : Freq (2 * m)) :
    ‖(sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν‖ ^ 2 ≤
      2 * (‖complexSobolevCoeff u.val.1 ν‖ ^ 2 + ‖complexSobolevCoeff u.d₁App.1 ν‖ ^ 2) := by
  have hw : sobolevWeight 1 ν ^ 2 = 1 + (2 * Real.pi) ^ 2 * freqNormSq ν := by
    rw [sobolevWeight_sq]; simp [freqBracketSq]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos 1 ν).le, mul_pow, hw]
  have hcoeff : complexSobolevCoeff u.d₁App.1 ν =
      (2 * Real.pi : ℂ) • delBarSymbol m (p + 0) (fun j => (ν j : ℝ))
        (complexSobolevCoeff u.val.1 ν) :=
    delBarOp_coeff (m := m) (p := p) (q := 0) ⟨u.val, u.mem₁⟩ ν
  have hd1 : ‖complexSobolevCoeff u.d₁App.1 ν‖ ^ 2 =
      (2 * Real.pi) ^ 2 *
        ‖delBarSymbol m (p + 0) (fun j => (ν j : ℝ)) (complexSobolevCoeff u.val.1 ν)‖ ^ 2 := by
    rw [hcoeff, norm_sq_two_pi_smul]
  have hk := kahler_symbol_delBar_norm_sq_q0 (fun j => (ν j : ℝ)) (u.val.2 ν)
  have hfn : ∑ j : Fin (2 * m), (ν j : ℝ) ^ 2 = freqNormSq ν := rfl
  rw [hfn] at hk
  rw [hd1, hk]
  nlinarith [sq_nonneg ‖complexSobolevCoeff u.val.1 ν‖,
    freqNormSq_nonneg ν, sq_nonneg (2 * Real.pi)]

private theorem dolbeaultDomBoth_d1_norm_sq {m p q : ℕ} (u : (dolbeaultSegment m p q).DomBoth)
    (ν : Freq (2 * m)) :
    ‖complexSobolevCoeff u.d₁App.1 ν‖ ^ 2 =
      (2 * Real.pi) ^ 2 *
        ‖delBarSymbol m (p + q) (fun j => (ν j : ℝ)) (complexSobolevCoeff u.val.1 ν)‖ ^ 2 := by
  have h : complexSobolevCoeff u.d₁App.1 ν =
      (2 * Real.pi : ℂ) • delBarSymbol m (p + q) (fun j => (ν j : ℝ))
        (complexSobolevCoeff u.val.1 ν) :=
    delBarOp_coeff (m := m) (p := p) (q := q) ⟨u.val, u.mem₁⟩ ν
  rw [h, norm_sq_two_pi_smul]

private theorem dolbeaultDomBoth_d0Star_norm_sq {m p q' : ℕ}
    (u : (dolbeaultSegment m p (q' + 1)).DomBoth) (ν : Freq (2 * m)) :
    ‖complexSobolevCoeff u.d₀StarApp.1 ν‖ ^ 2 =
      (2 * Real.pi) ^ 2 *
        ‖delBarStarSymbol m (p + q') (fun j => (ν j : ℝ))
          (complexSobolevCoeff u.val.1 ν)‖ ^ 2 := by
  have h : complexSobolevCoeff u.d₀StarApp.1 ν =
      (2 * Real.pi : ℂ) • delBarStarSymbol m (p + q') (fun j => (ν j : ℝ))
        (complexSobolevCoeff u.val.1 ν) :=
    delBarOp_adjoint_coeff (m := m) (p := p) (q := q') ⟨u.val, u.mem₀Star⟩ ν
  rw [h, norm_sq_two_pi_smul]

private theorem kahler_symbol_delBar_norm_sq_add_succ {m p q' : ℕ} (ξ : Fin (2 * m) → ℝ)
    (α : CExtForm m (p + (q' + 1))) :
    ‖delBarSymbol m (p + (q' + 1)) ξ α‖ ^ 2 + ‖delBarStarSymbol m (p + q') ξ α‖ ^ 2 =
      (1 / 2 : ℝ) * (∑ j : Fin (2 * m), ξ j ^ 2) * ‖α‖ ^ 2 := by
  have h1 : ∀ (k : ℕ) (hk : k = p + q' + 1) (β : CExtForm m k),
      ‖delBarSymbol m k ξ β‖ ^ 2 + ‖delBarStarSymbol m (p + q') ξ (hk ▸ β)‖ ^ 2 =
        (1 / 2 : ℝ) * (∑ j : Fin (2 * m), ξ j ^ 2) * ‖β‖ ^ 2 := by
    rintro _ rfl β
    exact kahler_symbol_delBar_norm_sq m (p + q' + 1) ξ β
  exact h1 (p + (q' + 1)) rfl α

private theorem dolbeaultDomBoth_pt_succ_arith {w a b c f : ℝ}
    (hw : w = 1 + f) (hsum : a + b = (1 / 2 : ℝ) * f * c) (hc : 0 ≤ c) :
    w * c ≤ 2 * (c + a + b) := by
  rw [hw]; linarith

private theorem dolbeaultDomBoth_pt_succ {m p q' : ℕ}
    (u : (dolbeaultSegment m p (q' + 1)).DomBoth) (ν : Freq (2 * m)) :
    ‖(sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν‖ ^ 2 ≤
      2 * (‖complexSobolevCoeff u.val.1 ν‖ ^ 2 + ‖complexSobolevCoeff u.d₁App.1 ν‖ ^ 2 +
        ‖complexSobolevCoeff u.d₀StarApp.1 ν‖ ^ 2) := by
  have hw : sobolevWeight 1 ν ^ 2 = 1 + (2 * Real.pi) ^ 2 * freqNormSq ν := by
    rw [sobolevWeight_sq]; simp [freqBracketSq]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos 1 ν).le, mul_pow]
  have hd1 := dolbeaultDomBoth_d1_norm_sq u ν
  have hd0 := dolbeaultDomBoth_d0Star_norm_sq u ν
  have hsum : ‖complexSobolevCoeff u.d₁App.1 ν‖ ^ 2 + ‖complexSobolevCoeff u.d₀StarApp.1 ν‖ ^ 2 =
      (1 / 2 : ℝ) * ((2 * Real.pi) ^ 2 * freqNormSq ν) *
        ‖complexSobolevCoeff u.val.1 ν‖ ^ 2 := by
    rw [hd1, hd0, ← mul_add, kahler_symbol_delBar_norm_sq_add_succ]
    change (2 * Real.pi) ^ 2 * ((1 / 2 : ℝ) * freqNormSq ν *
      ‖complexSobolevCoeff u.val.1 ν‖ ^ 2) = _
    ring
  exact dolbeaultDomBoth_pt_succ_arith hw hsum (sq_nonneg _)

theorem dolbeaultDomBoth_memℓp {m p q : ℕ} (u : (dolbeaultSegment m p q).DomBoth) :
    Memℓp (fun ν : Freq (2 * m) =>
      (sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν) 2 := by
  have hs_u := complexL2_coeff_sq_summable u.val.1
  have hs_d1 := complexL2_coeff_sq_summable u.d₁App.1
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
  cases q with
  | zero =>
    refine (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (dolbeaultDomBoth_pt_zero u) ((hs_u.add hs_d1).mul_left 2)).congr fun ν => by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  | succ q' =>
    have hs_d0 := complexL2_coeff_sq_summable u.d₀StarApp.1
    refine (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (dolbeaultDomBoth_pt_succ u) (((hs_u.add hs_d1).add hs_d0).mul_left 2)).congr fun ν => by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]

private theorem dolbeaultDomBoth_tsum_le_zero {m p : ℕ} (u : (dolbeaultSegment m p 0).DomBoth) :
    ∑' ν : Freq (2 * m), ‖(sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν‖ ^ 2 ≤
      2 * (‖u.val‖ ^ 2 + ‖u.d₁App‖ ^ 2 + ‖u.d₀StarApp‖ ^ 2) := by
  have hs_u := complexL2_coeff_sq_summable u.val.1
  have hs_d1 := complexL2_coeff_sq_summable u.d₁App.1
  have h1 := ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (dolbeaultDomBoth_memℓp u)).congr fun ν => by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  have hle := h1.tsum_le_tsum (dolbeaultDomBoth_pt_zero u) ((hs_u.add hs_d1).mul_left 2)
  rw [tsum_mul_left, hs_u.tsum_add hs_d1, ← complexL2_norm_sq_eq_tsum,
    ← complexL2_norm_sq_eq_tsum] at hle
  change _ ≤ 2 * (‖u.val.1‖ ^ 2 + ‖u.d₁App.1‖ ^ 2 + ‖u.d₀StarApp‖ ^ 2)
  nlinarith [sq_nonneg ‖u.d₀StarApp‖]

private theorem dolbeaultDomBoth_tsum_le_succ {m p q' : ℕ}
    (u : (dolbeaultSegment m p (q' + 1)).DomBoth) :
    ∑' ν : Freq (2 * m), ‖(sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν‖ ^ 2 ≤
      2 * (‖u.val‖ ^ 2 + ‖u.d₁App‖ ^ 2 + ‖u.d₀StarApp‖ ^ 2) := by
  have hs_u := complexL2_coeff_sq_summable u.val.1
  have hs_d1 := complexL2_coeff_sq_summable u.d₁App.1
  have hs_d0 := complexL2_coeff_sq_summable u.d₀StarApp.1
  have h1 := ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (dolbeaultDomBoth_memℓp u)).congr fun ν => by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  have hle := h1.tsum_le_tsum (dolbeaultDomBoth_pt_succ u)
    (((hs_u.add hs_d1).add hs_d0).mul_left 2)
  rw [tsum_mul_left, (hs_u.add hs_d1).tsum_add hs_d0, hs_u.tsum_add hs_d1,
    ← complexL2_norm_sq_eq_tsum u.val.1, ← complexL2_norm_sq_eq_tsum u.d₁App.1,
    ← complexL2_norm_sq_eq_tsum u.d₀StarApp.1] at hle
  exact hle

theorem dolbeaultDomBoth_norm_le {m p q : ℕ} (u : (dolbeaultSegment m p q).DomBoth) :
    ‖(complexSobolevEquiv m (p + q) 1).symm
      ⟨fun ν => (sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν,
        dolbeaultDomBoth_memℓp u⟩‖ ≤ 2 * ‖u‖ := by
  let g : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 :=
    ⟨fun ν => (sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν, dolbeaultDomBoth_memℓp u⟩
  have hsq : ‖(complexSobolevEquiv m (p + q) 1).symm g‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) g
    simp_rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at hlp
    rw [(complexSobolevEquiv m (p + q) 1).symm.norm_map, hlp]
    have hdom_sq := ComplexHilbertComplexAt.DomBoth.norm_sq_def u
    have hbound : ∑' ν : Freq (2 * m),
        ‖(sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν‖ ^ 2 ≤
        2 * (‖u.val‖ ^ 2 + ‖u.d₁App‖ ^ 2 + ‖u.d₀StarApp‖ ^ 2) := by
      cases q with
      | zero => exact dolbeaultDomBoth_tsum_le_zero u
      | succ q' => exact dolbeaultDomBoth_tsum_le_succ u
    rw [← hdom_sq] at hbound
    have hge : ∑' ν : Freq (2 * m), ‖g.1 ν‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := hbound
    nlinarith [sq_nonneg ‖u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Continuous embedding `(dolbeaultSegment m p q).DomBoth →L[ℂ] ComplexSobolevForm m (p + q) 1`. -/
def dolbeaultDomBothToH1 (m p q : ℕ) :
    (dolbeaultSegment m p q).DomBoth →L[ℂ] ComplexSobolevForm m (p + q) 1 :=
  LinearMap.mkContinuous
    { toFun := fun u => (complexSobolevEquiv m (p + q) 1).symm
        ⟨fun ν => (sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν,
          dolbeaultDomBoth_memℓp u⟩
      map_add' := fun u v => by
        apply (complexSobolevEquiv m (p + q) 1).injective
        rw [LinearIsometryEquiv.apply_symm_apply, map_add,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        apply lp.ext; funext ν
        change (sobolevWeight 1 ν : ℂ) • complexSobolevCoeff (u.val.1 + v.val.1) ν = _
        rw [complexSobolevCoeff_add, smul_add]; rfl
      map_smul' := fun z u => by
        apply (complexSobolevEquiv m (p + q) 1).injective
        rw [LinearIsometryEquiv.apply_symm_apply, map_smul, RingHom.id_apply,
          LinearIsometryEquiv.apply_symm_apply]
        apply lp.ext; funext ν
        change (sobolevWeight 1 ν : ℂ) • complexSobolevCoeff (z • u.val.1) ν = _
        rw [complexSobolevCoeff_smul, smul_comm]; rfl }
    2 dolbeaultDomBoth_norm_le

theorem dolbeaultDomBothToH1_coeff {m p q : ℕ} (u : (dolbeaultSegment m p q).DomBoth)
    (ν : Freq (2 * m)) :
    complexSobolevCoeff (dolbeaultDomBothToH1 m p q u) ν = complexSobolevCoeff u.val.1 ν := by
  let g : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 :=
    ⟨fun μ => (sobolevWeight 1 μ : ℂ) • complexSobolevCoeff u.val.1 μ, dolbeaultDomBoth_memℓp u⟩
  have h := congrArg (fun f : lp (fun _ : Freq (2 * m) => CExtForm m (p + q)) 2 => f.1 ν)
    ((complexSobolevEquiv m (p + q) 1).apply_symm_apply g)
  rw [complexSobolevEquiv_apply] at h
  change (sobolevWeight 1 ν : ℂ) • complexSobolevCoeff (dolbeaultDomBothToH1 m p q u) ν =
    (sobolevWeight 1 ν : ℂ) • complexSobolevCoeff u.val.1 ν at h
  have hne : (sobolevWeight 1 ν : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sobolevWeight_pos 1 ν).ne'
  exact smul_right_injective _ hne h

/-- Rellich compactness of `DomBoth.incl` for the flat Dolbeault complex segment. -/
theorem dolbeaultSegment_compact (m p q : ℕ) :
    IsCompactOperator (ComplexHilbertComplexAt.DomBoth.incl (dolbeaultSegment m p q)) := by
  let emb : ComplexSobolevForm m (p + q) 1 →L[ℂ] ComplexL2Form m (p + q) :=
    Complexify.mapCLM (flatFormEmbed (2 * m) (p + q) (by norm_num : (0 : ℝ) ≤ 1))
  have hcomp_emb : IsCompactOperator emb :=
    Complexify.mapCLM_isCompact (flatFormEmbed_isCompact (by norm_num : (0 : ℝ) < 1))
  have hfac : ComplexHilbertComplexAt.DomBoth.incl (dolbeaultSegment m p q) =
      (projL2PQ m p q).comp (emb.comp (dolbeaultDomBothToH1 m p q)) := by
    refine ContinuousLinearMap.ext fun u => Subtype.ext ?_
    apply (complexL2Equiv m (p + q)).injective; apply lp.ext; funext ν
    rw [complexL2Equiv_apply, complexL2Equiv_apply]
    change complexSobolevCoeff u.val.1 ν =
      complexSobolevCoeff (liftCExtL2 (projPQ m p q) (emb (dolbeaultDomBothToH1 m p q u))) ν
    rw [liftCExtL2_coeff]
    have hemb : complexSobolevCoeff (emb (dolbeaultDomBothToH1 m p q u)) ν =
        complexSobolevCoeff (dolbeaultDomBothToH1 m p q u) ν := by
      apply (cExtBasis m (p + q)).repr.injective; ext I
      rw [complexSobolevCoeff_repr, complexSobolevCoeff_repr]
      change ((flatFormEmbed (2 * m) (p + q) (by norm_num : (0 : ℝ) ≤ 1)
          (dolbeaultDomBothToH1 m p q u).re).ofLp I).coeff ν +
        Complex.I * ((flatFormEmbed (2 * m) (p + q) (by norm_num : (0 : ℝ) ≤ 1)
          (dolbeaultDomBothToH1 m p q u).im).ofLp I).coeff ν = _
      rw [flatFormEmbed_apply, flatFormEmbed_apply, sobolevEmbed_coeff, sobolevEmbed_coeff]
    rw [hemb, dolbeaultDomBothToH1_coeff, projPQ_eq_self_of_mem (u.val.2 ν)]
  rw [hfac]
  exact (hcomp_emb.comp_clm (dolbeaultDomBothToH1 m p q)).clm_comp (projL2PQ m p q)

end BotgeAnalysis2Lean.Kahler
