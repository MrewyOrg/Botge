/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.TwistedComplex
public import BotgeAnalysis2Lean.Kahler.CurvedKahler

/-!
# Holonomy Bochner Vanishing Dichotomy & Chern Curvature Exactness (Part V, Frontier 5.3b)

* `holonomy_spectral_gap`: uniform lower bound `c ≤ |2π ξ + α|²` when `α ∉ (2πℤ)ⁿ`.
* `twisted_cohomology_subsingleton_of_nonintegral`: explicit twisted Green inverse kills
  `TwistedDeRham (constOneForm α) k` for every `k : Fin (n + 1)`.
* `twistedDeRhamIntegralEquiv`: periodic character `e^{2πi ⟨m, x⟩}` yields
  `TwistedDeRham (constOneForm (2πm)) k ≃ₗ[ℂ] Complexify (SmoothDeRham n k)`.
* `twisted_hodge_vanishing_dichotomy`:
  `(¬ IsIntegralHolonomy (holonomyVec A)) ↔ ∀ k, Module.finrank ℂ (TwistedDeRham A k) = 0`.
* `chern_curvature_ddbar_exact`: `d`-exact smooth `(1,1)`-forms satisfy `F = ∂ ∂̄ β`.
* `thm_witten_twisted_hodge`: **Theorem 5.3** capstone.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open BotgeAnalysis2Lean.Kahler

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 3: Holonomy Bochner vanishing dichotomy -/

/-- Uniform spectral gap for non-integral holonomy `α ∉ (2πℤ)ⁿ`:
`∃ c > 0, ∀ ξ : ℤⁿ, c ≤ ∑_j (2π ξ_j + α_j)²`. -/
theorem holonomy_spectral_gap {n : ℕ} {α : Fin n → ℝ} (hα : ¬ IsIntegralHolonomy α) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : Freq n, c ≤ ∑ j : Fin n, (2 * Real.pi * (ξ j : ℝ) + α j) ^ 2 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hex : ∃ j : Fin n, ∀ m : ℤ, α j ≠ 2 * Real.pi * (m : ℝ) := by
    by_contra hall; push Not at hall
    exact hα ⟨fun j => Classical.choose (hall j), fun j => Classical.choose_spec (hall j)⟩
  obtain ⟨j₀, hj₀⟩ := hex
  let t : ℝ := α j₀ / (2 * Real.pi)
  let d : ℝ := min (t - (⌊t⌋ : ℝ)) ((⌊t⌋ + 1 : ℝ) - t)
  have hd_pos : 0 < d := lt_min
    (sub_pos.mpr (lt_of_le_of_ne (Int.floor_le t) fun heq =>
      hj₀ ⌊t⌋ (by
        have h := (div_eq_iff hpi.ne').mp heq.symm
        linarith)))
    (sub_pos.mpr (Int.lt_floor_add_one t))
  refine ⟨(2 * Real.pi * d) ^ 2, by positivity, fun ξ => ?_⟩
  have hdist : d ≤ |(ξ j₀ : ℝ) + t| := by
    have hlo : d ≤ t - (⌊t⌋ : ℝ) := min_le_left _ _
    have hhi : d ≤ (⌊t⌋ + 1 : ℝ) - t := min_le_right _ _
    by_cases hm : ξ j₀ ≤ -⌊t⌋ - 1
    · have : (ξ j₀ : ℝ) ≤ -(⌊t⌋ : ℝ) - 1 := by exact_mod_cast hm
      rw [abs_of_neg (by linarith [Int.lt_floor_add_one t])]; linarith
    · have : -⌊t⌋ ≤ ξ j₀ := by omega
      have hcast : -(⌊t⌋ : ℝ) ≤ (ξ j₀ : ℝ) := by exact_mod_cast this
      rw [abs_of_nonneg (by linarith [Int.floor_le t])]; linarith
  have hbound : 2 * Real.pi * d ≤ |2 * Real.pi * (ξ j₀ : ℝ) + α j₀| := by
    rw [show 2 * Real.pi * (ξ j₀ : ℝ) + α j₀ = 2 * Real.pi * ((ξ j₀ : ℝ) + t) by
      dsimp only [t]; field_simp [hpi.ne'], abs_mul, abs_of_pos hpi]
    exact mul_le_mul_of_nonneg_left hdist hpi.le
  calc (2 * Real.pi * d) ^ 2
      ≤ |2 * Real.pi * (ξ j₀ : ℝ) + α j₀| ^ 2 := pow_le_pow_left₀ (by positivity) hbound 2
    _ = (2 * Real.pi * (ξ j₀ : ℝ) + α j₀) ^ 2 := sq_abs _
    _ ≤ ∑ j : Fin n, (2 * Real.pi * (ξ j : ℝ) + α j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n => (2 * Real.pi * (ξ j : ℝ) + α j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)

/-- Shifted Fourier symbol squared `|2π ξ + α|²`. -/
private def twistedSymSq {n : ℕ} (α : Fin n → ℝ) (ξ : Freq n) : ℝ :=
  ∑ j : Fin n, (2 * Real.pi * (ξ j : ℝ) + α j) ^ 2

/-- **Non-integral holonomy vanishing**: if `α ∉ (2πℤ)ⁿ`, then every `d_α`-closed smooth form
is `d_α`-exact, so `H^k_{d_A}(𝕋ⁿ; ℂ) = 0` for all `k : Fin (n + 1)`. -/
theorem twisted_cohomology_subsingleton_of_nonintegral {n : ℕ} {α : Fin n → ℝ}
    (hα : ¬ IsIntegralHolonomy α) (k : Fin (n + 1)) :
    Subsingleton (TwistedDeRham (constOneForm α) k) := by
  obtain ⟨c, hc, hgap⟩ := holonomy_spectral_gap hα
  -- Mode-wise inverse Laplacian factor `|2π ξ + α|⁻²`
  let invSym : Freq n → ℝ := fun ξ => (twistedSymSq α ξ)⁻¹
  have hinv_bd : ∀ ξ : Freq n, 0 ≤ invSym ξ ∧ invSym ξ ≤ c⁻¹ := fun ξ =>
    ⟨inv_nonneg.mpr (lt_of_lt_of_le hc (hgap ξ)).le, inv_anti₀ hc (hgap ξ)⟩
  -- Shifted Fourier exterior derivative on `CSPForm n j` lifted to `AllSobolevForm`
  have hcoeff_twistD : ∀ (j : ℕ) (ω : CSPForm n j) (J : FormIdx n (j + 1)) (ξ : Freq n),
      (((spFormEquivAllSobolev n (j + 1) (twistedD (constOneForm α) j ω).re J).atLevel 0).coeff ξ) +
      Complex.I * ((spFormEquivAllSobolev n (j + 1) (twistedD (constOneForm α) j ω).im J).atLevel 0
        |>.coeff ξ) =
      ∑ l : Fin n, if hl : l ∈ J.val then
        (wedgeSign l (J.val.erase l) : ℂ) * Complex.I * ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ) *
          (((spFormEquivAllSobolev n j ω.re (eraseIdx J l hl)).atLevel 0).coeff ξ +
            Complex.I * ((spFormEquivAllSobolev n j ω.im (eraseIdx J l hl)).atLevel 0).coeff ξ)
      else 0 := fun j ω J ξ => by
    rw [twistedD_apply]
    have hre := congrArg (fun η => ((η J).atLevel 0).coeff ξ)
      (spFormEquivAllSobolev_d n j ω.re)
    have him := congrArg (fun η => ((η J).atLevel 0).coeff ξ)
      (spFormEquivAllSobolev_d n j ω.im)
    dsimp only
    change ((spFormEquivAllSobolev n (j + 1) (spD n j ω.re -
          spWedgeOneForm (constOneForm α) j ω.im) J).atLevel 0).coeff ξ +
        Complex.I * ((spFormEquivAllSobolev n (j + 1) (spD n j ω.im +
          spWedgeOneForm (constOneForm α) j ω.re) J).atLevel 0).coeff ξ = _
    rw [map_sub, map_add]
    change ((spFormEquivAllSobolev n (j + 1) (spD n j ω.re) J).atLevel 0).coeff ξ -
        ((spFormEquivAllSobolev n (j + 1) (spWedgeOneForm (constOneForm α) j ω.im) J).atLevel 0
          |>.coeff ξ) +
        Complex.I * (((spFormEquivAllSobolev n (j + 1) (spD n j ω.im) J).atLevel 0).coeff ξ +
          ((spFormEquivAllSobolev n (j + 1) (spWedgeOneForm (constOneForm α) j ω.re) J).atLevel 0
            |>.coeff ξ)) = _
    rw [hre, him,
      show ((smoothD n j (spFormEquivAllSobolev n j ω.re) J).atLevel 0).coeff ξ =
        ∑ l : Fin n, (if hl : l ∈ J.val then
          wedgeSign l (J.val.erase l) • partialDeriv n l 0 (0 + 1) (by linarith)
            ((spFormEquivAllSobolev n j ω.re (eraseIdx J l hl)).atLevel (0 + 1)) else 0).coeff ξ
        from scalarSumCoeff Finset.univ _ ξ,
      show ((smoothD n j (spFormEquivAllSobolev n j ω.im) J).atLevel 0).coeff ξ =
        ∑ l : Fin n, (if hl : l ∈ J.val then
          wedgeSign l (J.val.erase l) • partialDeriv n l 0 (0 + 1) (by linarith)
            ((spFormEquivAllSobolev n j ω.im (eraseIdx J l hl)).atLevel (0 + 1)) else 0).coeff ξ
        from scalarSumCoeff Finset.univ _ ξ]
    have hw_fc : ∀ (η : SPForm n j),
        periodicFourierCoeff n (spWedgeOneForm (constOneForm α) j η J).toFun ξ =
        ∑ l : Fin n, if hl : l ∈ J.val then
          (wedgeSign l (J.val.erase l) : ℂ) * (α l : ℂ) *
            periodicFourierCoeff n (η (eraseIdx J l hl)).toFun ξ else 0 := fun η => by
      have hlin : ∀ (s : Finset (Fin n)) (g : Fin n → SmoothPeriodic n),
          periodicFourierCoeff n (∑ l ∈ s, g l).toFun ξ =
          ∑ l ∈ s, periodicFourierCoeff n (g l).toFun ξ := fun s g => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [periodicFourierCoeff]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          have hint : ∀ h : SmoothPeriodic n,
              MeasureTheory.IntegrableOn (fun x => (h x : ℂ) * torusChar n (-ξ) x)
                (unitCube n) MeasureTheory.volume := fun h => by
            have hc : Continuous (fun x => (h x : ℂ) * torusChar n (-ξ) x) :=
              (Complex.continuous_ofReal.comp h.continuous).mul (by unfold torusChar; fun_prop)
            exact (hc.continuousOn.integrableOn_compact
              (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
              fun _ hx i hi => Set.Ioc_subset_Icc_self (hx i hi)
          have hpt : (fun x => (((g a + ∑ i ∈ s, g i) x : ℝ) : ℂ) * torusChar n (-ξ) x) =
              fun x => ((g a x : ℝ) : ℂ) * torusChar n (-ξ) x +
                (((∑ i ∈ s, g i) x : ℝ) : ℂ) * torusChar n (-ξ) x :=
            funext fun x => by rw [sp_add_apply, Complex.ofReal_add, add_mul]
          change ∫ x in unitCube n, (((g a + ∑ i ∈ s, g i) x : ℝ) : ℂ) * torusChar n (-ξ) x = _
          rw [hpt]; exact MeasureTheory.integral_add (hint (g a)) (hint (∑ i ∈ s, g i))
      rw [show (spWedgeOneForm (constOneForm α) j η J).toFun =
          (∑ l : Fin n, constOneForm α l * spCoordWedge l η J).toFun from rfl, hlin]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ J.val
      · rw [dite_eq_left hl]
        simp only [periodicFourierCoeff, sp_mul_apply, spCoordWedge, dite_eq_left hl,
          sp_smul_apply, constOneForm, spConst, Complex.ofReal_mul, mul_assoc]
        trans ∫ x in unitCube n, ((wedgeSign l (J.val.erase l) : ℂ) * (α l : ℂ)) *
            (((η (eraseIdx J l hl)).toFun x : ℝ) : ℂ) * torusChar n (-ξ) x
        · congr 1; funext x; ring
        · simpa only [mul_assoc] using MeasureTheory.integral_const_mul
            ((wedgeSign l (J.val.erase l) : ℂ) * (α l : ℂ))
            (fun x => (((η (eraseIdx J l hl)).toFun x : ℝ) : ℂ) * torusChar n (-ξ) x)
      · rw [dite_eq_right hl]; simp [periodicFourierCoeff, spCoordWedge, hl]
    change _ - periodicFourierCoeff n _ ξ + Complex.I * (_ + periodicFourierCoeff n _ ξ) = _
    rw [hw_fc ω.im, hw_fc ω.re, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ J.val
    · rw [dite_eq_left hl, dite_eq_left hl, dite_eq_left hl, dite_eq_left hl, dite_eq_left hl,
        SobolevScalar.smul_coeff, SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff]
      have hre_c := allSobolevForm_coeff_eq (spFormEquivAllSobolev n j ω.re)
        (eraseIdx J l hl) (0 + 1) 0 ξ
      have him_c := allSobolevForm_coeff_eq (spFormEquivAllSobolev n j ω.im)
        (eraseIdx J l hl) (0 + 1) 0 ξ
      rw [hre_c, him_c]
      change _ - _ + _ = _
      push_cast
      have hre0 : ((spFormEquivAllSobolev n j ω.re (eraseIdx J l hl)).atLevel 0).coeff ξ =
          periodicFourierCoeff n (ω.re (eraseIdx J l hl)).toFun ξ := rfl
      have him0 : ((spFormEquivAllSobolev n j ω.im (eraseIdx J l hl)).atLevel 0).coeff ξ =
          periodicFourierCoeff n (ω.im (eraseIdx J l hl)).toFun ξ := rfl
      rw [hre0, him0]
      linear_combination (-(wedgeSign l (J.val.erase l) : ℂ) * (α l : ℂ) *
        periodicFourierCoeff n (ω.im (eraseIdx J l hl)).toFun ξ) * Complex.I_sq
    · simp [hl]
  -- Define explicit smooth inverse `d*_α G_α ω` via real/imag Fourier coefficients!
  refine Subsingleton.intro fun a b => ?_
  rw [← sub_eq_zero]
  suffices hzero : ∀ q : TwistedDeRham (constOneForm α) k, q = 0 from hzero (a - b)
  intro q
  refine Quotient.inductionOn' q fun x => ?_
  rcases x with ⟨ω, hω⟩
  change Submodule.Quotient.mk (⟨ω, hω⟩ : LinearMap.ker (twistedD (constOneForm α) k.1)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    -- At k = 0, ker(d_α) = 0 directly because |2π ξ + α|² ≥ c > 0!
    change ω ∈ LinearMap.range (twistedDIn (constOneForm α) ⟨0, hk⟩)
    rw [twistedDIn, LinearMap.range_zero, Submodule.mem_bot]
    have hcoeff0 : ∀ (I : FormIdx n 0) (ξ : Freq n),
        ((spFormEquivAllSobolev n 0 ω.re I).atLevel 0).coeff ξ +
          Complex.I * ((spFormEquivAllSobolev n 0 ω.im I).atLevel 0).coeff ξ = 0 := fun I ξ => by
      have hv_pos : 0 < twistedSymSq α ξ := lt_of_lt_of_le hc (hgap ξ)
      have hne_j : ∃ l : Fin n, 2 * Real.pi * (ξ l : ℝ) + α l ≠ 0 := by
        by_contra hall; push Not at hall
        have : twistedSymSq α ξ = 0 := Finset.sum_eq_zero fun l _ => by rw [hall l]; ring
        linarith
      obtain ⟨l, hl⟩ := hne_j
      let J : FormIdx n 1 := ⟨{l}, Finset.card_singleton l⟩
      have hfc := hcoeff_twistD 0 ω J ξ
      have h0 : twistedD (constOneForm α) 0 ω = 0 := hω
      rw [h0] at hfc
      have hL0 : ((spFormEquivAllSobolev n 1 (0 : CSPForm n 1).re J).atLevel 0).coeff ξ +
          Complex.I * ((spFormEquivAllSobolev n 1 (0 : CSPForm n 1).im J).atLevel 0).coeff ξ = 0 :=
        by
          change ((spFormEquivAllSobolev n 1 0 J).atLevel 0).coeff ξ +
            Complex.I * ((spFormEquivAllSobolev n 1 0 J).atLevel 0).coeff ξ = 0
          rw [map_zero]; change (0 : ℂ) + Complex.I * 0 = 0; simp
      rw [hL0] at hfc
      have hlm : l ∈ J.val := Finset.mem_singleton_self l
      rw [Finset.sum_eq_single l (fun j _ hjl => by
            have : j ∉ J.val := by simp [J, hjl]
            rw [dite_eq_right this]) (fun h => absurd (Finset.mem_univ _) h),
          dite_eq_left hlm] at hfc
      have her : eraseIdx J l hlm = I := Subtype.ext (by
        rw [Finset.card_eq_zero.mp I.2]; simp [eraseIdx, J])
      have hws : wedgeSign l (J.val.erase l) = 1 := by
        have : J.val.erase l = ∅ := by simp [J]
        rw [this]; simp [wedgeSign]
      rw [her, hws] at hfc
      have hmul_ne : ((1 : ℂ) * Complex.I * ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero one_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hl)
      exact (mul_eq_zero.mp hfc.symm).resolve_left hmul_ne
    have hre0 : ∀ I ξ, ((spFormEquivAllSobolev n 0 ω.re I).atLevel 0).coeff ξ = 0 := fun I ξ => by
      have h1 := hcoeff0 I ξ
      have hneg := hcoeff0 I (-ξ)
      have hre_c := periodicFourierCoeff_herm n (ω.re I).toFun ξ
      have him_c := periodicFourierCoeff_herm n (ω.im I).toFun ξ
      change periodicFourierCoeff n (ω.re I).toFun ξ +
        Complex.I * periodicFourierCoeff n (ω.im I).toFun ξ = 0 at h1
      change periodicFourierCoeff n (ω.re I).toFun (-ξ) +
        Complex.I * periodicFourierCoeff n (ω.im I).toFun (-ξ) = 0 at hneg
      rw [hre_c, him_c] at hneg
      have hneg' := congrArg (starRingEnd ℂ) hneg
      simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_I, map_zero] at hneg'
      change periodicFourierCoeff n (ω.re I).toFun ξ = 0
      linear_combination (1 / 2 : ℂ) * (h1 + hneg')
    have him0 : ∀ I ξ, ((spFormEquivAllSobolev n 0 ω.im I).atLevel 0).coeff ξ = 0 := fun I ξ => by
      have h1 := hcoeff0 I ξ
      rw [hre0 I ξ, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    apply Complexify.ext
    · apply (spFormEquivAllSobolev n 0).injective; funext I; ext s ξ
      rw [allSobolevForm_coeff_eq _ I s 0 ξ, hre0 I ξ,
        show (0 : CSPForm n 0).re = 0 from rfl, map_zero]; rfl
    · apply (spFormEquivAllSobolev n 0).injective; funext I; ext s ξ
      rw [allSobolevForm_coeff_eq _ I s 0 ξ, him0 I ξ,
        show (0 : CSPForm n 0).im = 0 from rfl, map_zero]; rfl
  | succ r =>
    -- At k = r + 1, build explicit smooth primitive η = d*_α G_α ω in Fourier space!
    change ω ∈ LinearMap.range (twistedDIn (constOneForm α) ⟨r + 1, hk⟩)
    let fc : ∀ {j : ℕ}, CSPForm n j → FormIdx n j → Freq n → ℂ := fun {j} η I ξ =>
      ((spFormEquivAllSobolev n j η.re I).atLevel 0).coeff ξ +
        Complex.I * ((spFormEquivAllSobolev n j η.im I).atLevel 0).coeff ξ
    have hfc_conj : ∀ {j : ℕ} (η : CSPForm n j) (I : FormIdx n j) (ξ : Freq n),
        fc η I (-ξ) = starRingEnd ℂ (periodicFourierCoeff n (η.re I).toFun ξ) +
          Complex.I * starRingEnd ℂ (periodicFourierCoeff n (η.im I).toFun ξ) := fun η I ξ =>
      congrArg₂ (· + Complex.I * ·)
        (periodicFourierCoeff_herm n (η.re I).toFun ξ)
        (periodicFourierCoeff_herm n (η.im I).toFun ξ)
    -- Real & imaginary Fourier coeffs of `η_I(ξ) = -i ∑_{l ∉ I} wsign · v_l / |v|² · ω_{I∪{l}}`
    let ηHat : FormIdx n r → Freq n → ℂ := fun I ξ =>
      ((invSym ξ : ℝ) : ℂ) * ∑ l : Fin n, if hl : l ∉ I.val then
        (-(wedgeSign l I.val : ℂ)) * Complex.I *
          ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ) * fc ω (insertIdx I l hl) ξ
      else 0
    have hη_re_im : ∀ (I : FormIdx n r) (ξ : Freq n),
        let reH := (ηHat I ξ + starRingEnd ℂ (ηHat I (-ξ))) / 2
        let imH := (ηHat I ξ - starRingEnd ℂ (ηHat I (-ξ))) / (2 * Complex.I)
        reH + Complex.I * imH = ηHat I ξ ∧
        starRingEnd ℂ reH = (ηHat I (-ξ) + starRingEnd ℂ (ηHat I ξ)) / 2 ∧
        starRingEnd ℂ imH = (ηHat I (-ξ) - starRingEnd ℂ (ηHat I ξ)) / (2 * Complex.I) := by
      intro I ξ
      refine ⟨by field_simp [Complex.I_ne_zero]; ring, ?_, ?_⟩
      · simp [map_div₀, map_add, map_ofNat]
        ring
      · simp [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
        ring
    -- Build `AllSobolevForm n r` for re and im parts by checking weighted ℓ² summability!
    have hsum_η : ∀ (I : FormIdx n r) (s : ℝ),
        Summable (fun ξ : Freq n =>
          (freqBracketSq ξ) ^ s * ‖ηHat I ξ‖ ^ 2) := fun I s => by
      have hterm : ∀ (l : Fin n),
          Summable (fun ξ : Freq n =>
            (freqBracketSq ξ) ^ s *
              ‖((invSym ξ : ℝ) : ℂ) * (if hl : l ∉ I.val then
                (-(wedgeSign l I.val : ℂ)) * Complex.I *
                  ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ) * fc ω (insertIdx I l hl) ξ
                else 0)‖ ^ 2) := fun l => by
        by_cases hl : l ∉ I.val
        · have hmem_to_sum : ∀ (u : SobolevScalar n s),
              Summable (fun ξ : Freq n => (freqBracketSq ξ) ^ s * ‖u.coeff ξ‖ ^ 2) := fun u =>
            ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp u.memℓp).congr
              fun ξ => by
                rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (sobolevWeight_pos s ξ).le, mul_pow, sobolevWeight_sq]
          have hre_s := hmem_to_sum
            ((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s)
          have him_s := hmem_to_sum
            ((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s)
          have hdom : Summable (fun ξ : Freq n =>
              (2 * c⁻¹) * (freqBracketSq ξ) ^ s * ‖fc ω (insertIdx I l hl) ξ‖ ^ 2) := by
            have hfc_le : ∀ ξ, ‖fc ω (insertIdx I l hl) ξ‖ ^ 2 ≤
                2 * (‖((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s
                      |>.coeff ξ)‖ ^ 2 +
                     ‖((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s
                      |>.coeff ξ)‖ ^ 2) :=
              fun ξ => by
                have h1 := allSobolevForm_coeff_eq
                  (spFormEquivAllSobolev n (r + 1) ω.re) (insertIdx I l hl) 0 s ξ
                have h2 := allSobolevForm_coeff_eq
                  (spFormEquivAllSobolev n (r + 1) ω.im) (insertIdx I l hl) 0 s ξ
                change ‖((spFormEquivAllSobolev n (r + 1) ω.re _).atLevel 0).coeff ξ +
                  Complex.I * ((spFormEquivAllSobolev n (r + 1) ω.im _).atLevel 0).coeff ξ‖ ^ 2 ≤ _
                rw [h1, h2]
                calc ‖((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s
                        |>.coeff ξ) +
                      Complex.I *
                        ((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s
                        |>.coeff ξ)‖ ^ 2
                    ≤ (‖((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s
                          |>.coeff ξ)‖ +
                       ‖Complex.I *
                        ((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s
                          |>.coeff ξ)‖) ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
                  _ = (‖((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s
                          |>.coeff ξ)‖ +
                       ‖((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s
                          |>.coeff ξ)‖) ^ 2 := by rw [norm_mul, Complex.norm_I, one_mul]
                  _ ≤ 2 * (‖((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s
                            |>.coeff ξ)‖ ^ 2 +
                           ‖((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s
                            |>.coeff ξ)‖ ^ 2) := by
                      nlinarith [sq_nonneg
                        (‖((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s
                            |>.coeff ξ)‖ -
                         ‖((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s
                            |>.coeff ξ)‖)]
            refine Summable.of_nonneg_of_le (fun ξ =>
              mul_nonneg (mul_nonneg (by positivity)
                (Real.rpow_nonneg (freqBracketSq_pos ξ).le s)) (sq_nonneg _)) (fun ξ => by
              have hbr : 0 ≤ (freqBracketSq ξ) ^ s := Real.rpow_nonneg (freqBracketSq_pos ξ).le s
              calc (2 * c⁻¹) * (freqBracketSq ξ) ^ s * ‖fc ω (insertIdx I l hl) ξ‖ ^ 2
                  ≤ (2 * c⁻¹) * (freqBracketSq ξ) ^ s *
                      (2 * (‖((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s
                              |>.coeff ξ)‖ ^ 2 +
                            ‖((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s
                              |>.coeff ξ)‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left (hfc_le ξ) (mul_nonneg (by positivity) hbr)
                _ = (4 * c⁻¹) *
                      ((freqBracketSq ξ) ^ s *
                        ‖((spFormEquivAllSobolev n (r + 1) ω.re (insertIdx I l hl)).atLevel s
                          |>.coeff ξ)‖ ^ 2 +
                       (freqBracketSq ξ) ^ s *
                        ‖((spFormEquivAllSobolev n (r + 1) ω.im (insertIdx I l hl)).atLevel s
                          |>.coeff ξ)‖ ^ 2) := by ring)
              ((hre_s.add him_s).mul_left (4 * c⁻¹))
          refine Summable.of_nonneg_of_le (fun ξ =>
            mul_nonneg (Real.rpow_nonneg (freqBracketSq_pos ξ).le s) (sq_nonneg _))
            (fun ξ => ?_) hdom
          rw [dite_eq_left hl]
          have hsq_le : (2 * Real.pi * (ξ l : ℝ) + α l) ^ 2 ≤ twistedSymSq α ξ :=
            Finset.single_le_sum (f := fun j => (2 * Real.pi * (ξ j : ℝ) + α j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
          have hfactor : (invSym ξ) ^ 2 * (2 * Real.pi * (ξ l : ℝ) + α l) ^ 2 ≤ c⁻¹ := by
            have hpos : 0 < twistedSymSq α ξ := lt_of_lt_of_le hc (hgap ξ)
            calc (invSym ξ) ^ 2 * (2 * Real.pi * (ξ l : ℝ) + α l) ^ 2
                ≤ (invSym ξ) ^ 2 * twistedSymSq α ξ :=
                  mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
              _ = invSym ξ := by dsimp only [invSym]; field_simp [hpos.ne']
              _ ≤ c⁻¹ := (hinv_bd ξ).2
          have hnorm : ‖((invSym ξ : ℝ) : ℂ) * ((-(wedgeSign l I.val : ℂ)) * Complex.I *
              ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ) * fc ω (insertIdx I l hl) ξ)‖ ^ 2 =
              ((invSym ξ) ^ 2 * (2 * Real.pi * (ξ l : ℝ) + α l) ^ 2) *
                ‖fc ω (insertIdx I l hl) ξ‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (hinv_bd ξ).1]
            have hw2 : |wedgeSign l I.val| ^ 2 = 1 := by
              rw [sq_abs, sq, wedgeSign_sq]
            simp only [mul_pow, one_pow, one_mul, Real.norm_eq_abs, sq_abs, hw2]; ring
          rw [hnorm]
          calc (freqBracketSq ξ) ^ s *
                  (((invSym ξ) ^ 2 * (2 * Real.pi * (ξ l : ℝ) + α l) ^ 2) *
                    ‖fc ω (insertIdx I l hl) ξ‖ ^ 2)
              ≤ (freqBracketSq ξ) ^ s * (c⁻¹ * ‖fc ω (insertIdx I l hl) ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _))
                  (Real.rpow_nonneg (freqBracketSq_pos ξ).le s)
            _ ≤ (2 * c⁻¹) * (freqBracketSq ξ) ^ s * ‖fc ω (insertIdx I l hl) ξ‖ ^ 2 := by
                have hbr : 0 ≤ (freqBracketSq ξ) ^ s :=
                  Real.rpow_nonneg (freqBracketSq_pos ξ).le s
                nlinarith [mul_nonneg hbr (sq_nonneg ‖fc ω (insertIdx I l hl) ξ‖),
                  inv_pos.mpr hc]
        · have h0 : (fun ξ : Freq n =>
              (freqBracketSq ξ) ^ s *
                ‖((invSym ξ : ℝ) : ℂ) * (if hl : l ∉ I.val then
                  (-(wedgeSign l I.val : ℂ)) * Complex.I *
                    ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ) * fc ω (insertIdx I l hl) ξ
                  else 0)‖ ^ 2) = 0 := funext fun ξ => by simp [hl]
          rw [h0]; exact summable_zero
      have hcard_bd : ∀ ξ, ‖ηHat I ξ‖ ^ 2 ≤ (n : ℝ) * ∑ l : Fin n,
          ‖((invSym ξ : ℝ) : ℂ) * (if hl : l ∉ I.val then
            (-(wedgeSign l I.val : ℂ)) * Complex.I *
              ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ) * fc ω (insertIdx I l hl) ξ
            else 0)‖ ^ 2 := fun ξ => by
        dsimp only [ηHat]; rw [Finset.mul_sum]
        calc ‖∑ l : Fin n, _‖ ^ 2
            ≤ (∑ l : Fin n, 1 * ‖_‖) ^ 2 := by
                simp only [one_mul]
                exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (∑ _l : Fin n, (1 : ℝ) ^ 2) * ∑ l : Fin n, ‖_‖ ^ 2 :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = (n : ℝ) * ∑ l : Fin n, ‖_‖ ^ 2 := by simp
      refine Summable.of_nonneg_of_le (fun ξ =>
        mul_nonneg (Real.rpow_nonneg (freqBracketSq_pos ξ).le s) (sq_nonneg _))
        (fun ξ => by
          have hbr : 0 ≤ (freqBracketSq ξ) ^ s := Real.rpow_nonneg (freqBracketSq_pos ξ).le s
          calc (freqBracketSq ξ) ^ s * ‖ηHat I ξ‖ ^ 2
              ≤ (freqBracketSq ξ) ^ s * ((n : ℝ) * ∑ l : Fin n,
                  ‖((invSym ξ : ℝ) : ℂ) * (if hl : l ∉ I.val then
                    (-(wedgeSign l I.val : ℂ)) * Complex.I *
                      ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ) * fc ω (insertIdx I l hl) ξ
                    else 0)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hcard_bd ξ) hbr
            _ = (n : ℝ) * ∑ l : Fin n, (freqBracketSq ξ) ^ s *
                  ‖((invSym ξ : ℝ) : ℂ) * (if hl : l ∉ I.val then
                    (-(wedgeSign l I.val : ℂ)) * Complex.I *
                      ((2 * Real.pi * (ξ l : ℝ) + α l : ℝ) : ℂ) * fc ω (insertIdx I l hl) ξ
                    else 0)‖ ^ 2 := by
                rw [mul_left_comm, Finset.mul_sum])
        ((summable_sum fun l _ => hterm l).mul_left (n : ℝ))
    -- Construct the smooth real/imaginary `AllSobolevForm n r` and verify `d_α η = ω`
    have hsum_neg : ∀ (I : FormIdx n r) (s : ℝ),
        Summable (fun ξ : Freq n => (freqBracketSq ξ) ^ s * ‖ηHat I (-ξ)‖ ^ 2) := fun I s =>
      (((Equiv.neg (Freq n)).summable_iff).mpr (hsum_η I s)).congr fun ξ => by
        change (freqBracketSq (-ξ)) ^ s * ‖ηHat I (-ξ)‖ ^ 2 =
          (freqBracketSq ξ) ^ s * ‖ηHat I (-ξ)‖ ^ 2
        simp [freqBracketSq, freqNormSq]
    let reS : AllSobolevForm n r := fun I =>
      { atLevel := fun s =>
          { coeff := fun ξ => (ηHat I ξ + starRingEnd ℂ (ηHat I (-ξ))) / 2
            herm := fun ξ => by
              simp [map_div₀, map_add, map_ofNat, add_comm]
            memℓp := by
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
              have hsum : Summable (fun ξ : Freq n =>
                  (freqBracketSq ξ) ^ s *
                    ‖(ηHat I ξ + starRingEnd ℂ (ηHat I (-ξ))) / 2‖ ^ 2) :=
                Summable.of_nonneg_of_le (fun ξ =>
                  mul_nonneg (Real.rpow_nonneg (freqBracketSq_pos ξ).le s) (sq_nonneg _))
                  (fun ξ => by
                    have hbr : 0 ≤ (freqBracketSq ξ) ^ s :=
                      Real.rpow_nonneg (freqBracketSq_pos ξ).le s
                    have hsq : ‖(ηHat I ξ + starRingEnd ℂ (ηHat I (-ξ))) / 2‖ ^ 2 ≤
                        (‖ηHat I ξ‖ ^ 2 + ‖ηHat I (-ξ)‖ ^ 2) / 2 := by
                      rw [norm_div, Complex.norm_ofNat, div_pow]
                      have h1 : ‖ηHat I ξ + starRingEnd ℂ (ηHat I (-ξ))‖ ≤
                          ‖ηHat I ξ‖ + ‖ηHat I (-ξ)‖ := by
                        simpa [Complex.norm_conj] using
                          norm_add_le (ηHat I ξ) (starRingEnd ℂ (ηHat I (-ξ)))
                      have h2 : (‖ηHat I ξ‖ + ‖ηHat I (-ξ)‖) ^ 2 ≤
                          2 * (‖ηHat I ξ‖ ^ 2 + ‖ηHat I (-ξ)‖ ^ 2) := by
                        nlinarith [sq_nonneg (‖ηHat I ξ‖ - ‖ηHat I (-ξ)‖)]
                      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
                    calc (freqBracketSq ξ) ^ s * ‖_‖ ^ 2
                        ≤ (freqBracketSq ξ) ^ s * ((‖ηHat I ξ‖ ^ 2 + ‖ηHat I (-ξ)‖ ^ 2) / 2) :=
                          mul_le_mul_of_nonneg_left hsq hbr
                      _ = (1 / 2 : ℝ) * ((freqBracketSq ξ) ^ s * ‖ηHat I ξ‖ ^ 2 +
                            (freqBracketSq ξ) ^ s * ‖ηHat I (-ξ)‖ ^ 2) := by ring)
                  (((hsum_η I s).add (hsum_neg I s)).mul_left (1 / 2))
              exact hsum.congr fun ξ => by
                rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (sobolevWeight_pos s ξ).le, mul_pow, sobolevWeight_sq] }
        compat := fun _ => by ext ξ; rw [sobolevEmbed_coeff] }
    let imS : AllSobolevForm n r := fun I =>
      { atLevel := fun s =>
          { coeff := fun ξ => (ηHat I ξ - starRingEnd ℂ (ηHat I (-ξ))) / (2 * Complex.I)
            herm := fun ξ => by
              simp [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]; ring
            memℓp := by
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
              have hsum : Summable (fun ξ : Freq n =>
                  (freqBracketSq ξ) ^ s *
                    ‖(ηHat I ξ - starRingEnd ℂ (ηHat I (-ξ))) / (2 * Complex.I)‖ ^ 2) :=
                Summable.of_nonneg_of_le (fun ξ =>
                  mul_nonneg (Real.rpow_nonneg (freqBracketSq_pos ξ).le s) (sq_nonneg _))
                  (fun ξ => by
                    have hbr : 0 ≤ (freqBracketSq ξ) ^ s :=
                      Real.rpow_nonneg (freqBracketSq_pos ξ).le s
                    have hsq : ‖(ηHat I ξ - starRingEnd ℂ (ηHat I (-ξ))) / (2 * Complex.I)‖ ^ 2 ≤
                        (‖ηHat I ξ‖ ^ 2 + ‖ηHat I (-ξ)‖ ^ 2) / 2 := by
                      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, div_pow]
                      have h1 : ‖ηHat I ξ - starRingEnd ℂ (ηHat I (-ξ))‖ ≤
                          ‖ηHat I ξ‖ + ‖ηHat I (-ξ)‖ := by
                        simpa [Complex.norm_conj] using
                          norm_sub_le (ηHat I ξ) (starRingEnd ℂ (ηHat I (-ξ)))
                      have h2 : (‖ηHat I ξ‖ + ‖ηHat I (-ξ)‖) ^ 2 ≤
                          2 * (‖ηHat I ξ‖ ^ 2 + ‖ηHat I (-ξ)‖ ^ 2) := by
                        nlinarith [sq_nonneg (‖ηHat I ξ‖ - ‖ηHat I (-ξ)‖)]
                      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
                    calc (freqBracketSq ξ) ^ s * ‖_‖ ^ 2
                        ≤ (freqBracketSq ξ) ^ s * ((‖ηHat I ξ‖ ^ 2 + ‖ηHat I (-ξ)‖ ^ 2) / 2) :=
                          mul_le_mul_of_nonneg_left hsq hbr
                      _ = (1 / 2 : ℝ) * ((freqBracketSq ξ) ^ s * ‖ηHat I ξ‖ ^ 2 +
                            (freqBracketSq ξ) ^ s * ‖ηHat I (-ξ)‖ ^ 2) := by ring)
                  (((hsum_η I s).add (hsum_neg I s)).mul_left (1 / 2))
              exact hsum.congr fun ξ => by
                rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (sobolevWeight_pos s ξ).le, mul_pow, sobolevWeight_sq] }
        compat := fun _ => by ext ξ; rw [sobolevEmbed_coeff] }
    let η : CSPForm n r :=
      ⟨(spFormEquivAllSobolev n r).symm reS, (spFormEquivAllSobolev n r).symm imS⟩
    refine ⟨η, ?_⟩
    -- Verify `twistedD (constOneForm α) r η = ω` by comparing complex Fourier coefficients!
    have hη_fc : ∀ (I : FormIdx n r) (ξ : Freq n), fc η I ξ = ηHat I ξ := fun I ξ => by
      change ((spFormEquivAllSobolev n r
            ((spFormEquivAllSobolev n r).symm reS) I).atLevel 0).coeff ξ +
        Complex.I *
          ((spFormEquivAllSobolev n r
            ((spFormEquivAllSobolev n r).symm imS) I).atLevel 0).coeff ξ = _
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact (hη_re_im I ξ).1
    have hEq_fc : ∀ (J : FormIdx n (r + 1)) (ξ : Freq n),
        fc (twistedD (constOneForm α) r η) J ξ = fc ω J ξ := fun J ξ => by
      rw [show fc (twistedD (constOneForm α) r η) J ξ =
          ∑ j : Fin n, if hj : j ∈ J.val then
            (wedgeSign j (J.val.erase j) : ℂ) * Complex.I *
              ((2 * Real.pi * (ξ j : ℝ) + α j : ℝ) : ℂ) * fc η (eraseIdx J j hj) ξ
          else 0 from hcoeff_twistD r η J ξ]
      simp_rw [hη_fc]
      -- Use `d_α ω = 0` at mode `ξ` to substitute `d*_α d_α G_α ω = 0`!
      have hpos : 0 < twistedSymSq α ξ := lt_of_lt_of_le hc (hgap ξ)
      let v : Fin n → ℂ := fun j => ((2 * Real.pi * (ξ j : ℝ) + α j : ℝ) : ℂ)
      -- Pointwise Clifford identity on `FormIdx n (r + 1)` at fixed mode `ξ`:
      -- `∑_{j ∈ J} ∑_{l ∉ J\{j}} (-w_j w_l i²) v_j v_l ω_{(J\{j})∪{l}} = |v|² ω_J - d*_α(d_α ω)_J`
      have hd0 : ∀ K : FormIdx n (r + 2),
          (∑ m : Fin n, if hm : m ∈ K.val then
            (wedgeSign m (K.val.erase m) : ℂ) * Complex.I * v m * fc ω (eraseIdx K m hm) ξ
          else 0) = 0 := fun K => by
        have hfc := hcoeff_twistD (r + 1) ω K ξ
        have h0 : twistedD (constOneForm α) (r + 1) ω = 0 := hω
        rw [h0] at hfc
        have hL0 : fc (0 : CSPForm n (r + 2)) K ξ = 0 := by
          change ((spFormEquivAllSobolev n (r + 2) 0 K).atLevel 0).coeff ξ +
            Complex.I * ((spFormEquivAllSobolev n (r + 2) 0 K).atLevel 0).coeff ξ = 0
          rw [map_zero]; change (0 : ℂ) + Complex.I * 0 = 0; simp
        exact hfc.symm.trans hL0
      have hdstar_d0 :
          (∑ l : Fin n, if hl : l ∉ J.val then
            (-(wedgeSign l J.val : ℂ)) * Complex.I * v l *
              (∑ m : Fin n, if hm : m ∈ (insertIdx J l hl).val then
                (wedgeSign m ((insertIdx J l hl).val.erase m) : ℂ) * Complex.I * v m *
                  fc ω (eraseIdx (insertIdx J l hl) m hm) ξ
              else 0)
          else 0) = 0 :=
        Finset.sum_eq_zero fun l _ => by
          by_cases hl : l ∉ J.val
          · rw [dite_eq_left hl, hd0 (insertIdx J l hl), mul_zero]
          · rw [dite_eq_right hl]
      have hcliff :
          (∑ j : Fin n, if hj : j ∈ J.val then
            (wedgeSign j (J.val.erase j) : ℂ) * Complex.I * v j *
              (∑ l : Fin n, if hl : l ∉ (eraseIdx J j hj).val then
                (-(wedgeSign l (eraseIdx J j hj).val : ℂ)) * Complex.I * v l *
                  fc ω (insertIdx (eraseIdx J j hj) l hl) ξ
              else 0)
          else 0) +
          (∑ l : Fin n, if hl : l ∉ J.val then
            (-(wedgeSign l J.val : ℂ)) * Complex.I * v l *
              (∑ j : Fin n, if hj : j ∈ (insertIdx J l hl).val then
                (wedgeSign j ((insertIdx J l hl).val.erase j) : ℂ) * Complex.I * v j *
                  fc ω (eraseIdx (insertIdx J l hl) j hj) ξ
              else 0)
          else 0) =
          ((twistedSymSq α ξ : ℝ) : ℂ) * fc ω J ξ := by
        -- Expand diagonal (`j = l`) and off-diagonal (`j ≠ l`) terms!
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hdiag_j : ∀ j : Fin n, j ∈ J.val →
            ((wedgeSign j (J.val.erase j) : ℂ) * Complex.I * v j) *
              ((-(wedgeSign j (J.val.erase j) : ℂ)) * Complex.I * v j) = (v j) ^ 2 := fun j _ => by
          have hw2 : (wedgeSign j (J.val.erase j) : ℂ) ^ 2 = 1 := by
            exact_mod_cast (show wedgeSign j (J.val.erase j) ^ 2 = 1 by
              rw [sq]; exact wedgeSign_sq j (J.val.erase j))
          linear_combination
            (-(wedgeSign j (J.val.erase j) : ℂ) ^ 2 * v j ^ 2) * hI2 + v j ^ 2 * hw2
        have hdiag_l : ∀ l : Fin n, l ∉ J.val →
            ((-(wedgeSign l J.val : ℂ)) * Complex.I * v l) *
              ((wedgeSign l J.val : ℂ) * Complex.I * v l) = (v l) ^ 2 := fun l _ => by
          have hw2 : (wedgeSign l J.val : ℂ) ^ 2 = 1 := by
            exact_mod_cast (show wedgeSign l J.val ^ 2 = 1 by
              rw [sq]; exact wedgeSign_sq l J.val)
          linear_combination (-(wedgeSign l J.val : ℂ) ^ 2 * v l ^ 2) * hI2 + v l ^ 2 * hw2
        rw [show ((twistedSymSq α ξ : ℝ) : ℂ) * fc ω J ξ =
            ∑ j : Fin n, (v j) ^ 2 * fc ω J ξ by
          rw [← Finset.sum_mul]; congr 1; simp only [twistedSymSq, v]; push_cast; rfl]
        -- Swap second double sum so both have outer `j`, inner `l`
        have hA_exp : ∀ j : Fin n,
            (if hj : j ∈ J.val then
              (wedgeSign j (J.val.erase j) : ℂ) * Complex.I * v j *
                (∑ l : Fin n, if hl : l ∉ (eraseIdx J j hj).val then
                  (-(wedgeSign l (eraseIdx J j hj).val : ℂ)) * Complex.I * v l *
                    fc ω (insertIdx (eraseIdx J j hj) l hl) ξ
                else 0)
            else 0) =
            (if j ∈ J.val then (v j) ^ 2 * fc ω J ξ else 0) +
            (∑ l : Fin n, if h : j ∈ J.val ∧ l ∉ J.val then
              (wedgeSign j (J.val.erase j) * wedgeSign l (J.val.erase j) : ℝ) * (v j * v l) *
                fc ω (insertIdx (eraseIdx J j h.1) l
                  (fun hm => h.2 (Finset.mem_of_mem_erase hm))) ξ
            else 0) := fun j => by
          by_cases hj : j ∈ J.val
          · rw [dite_eq_left hj, ite_eq_left hj, Finset.mul_sum]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase (s := Finset.univ)
                (f := fun l => if h : j ∈ J.val ∧ l ∉ J.val then _ else 0) (a := j)
                (Finset.mem_univ j)]
            have hnot : j ∉ (eraseIdx J j hj).val := Finset.notMem_erase j J.val
            rw [dite_eq_left hnot,
              dite_eq_right (fun h : j ∈ J.val ∧ j ∉ J.val => h.2 hj), zero_add]
            congr 1
            · rw [show insertIdx (eraseIdx J j hj) j hnot = J from
                  Subtype.ext (Finset.insert_erase hj),
                show (eraseIdx J j hj).val = J.val.erase j from rfl,
                ← mul_assoc, hdiag_j j hj]
            · refine Finset.sum_congr rfl fun l hl_er => ?_
              have hne : l ≠ j := Finset.ne_of_mem_erase hl_er
              by_cases hl : l ∉ J.val
              · have hl' : l ∉ (eraseIdx J j hj).val := fun hm => hl (Finset.mem_of_mem_erase hm)
                rw [dite_eq_left hl', dite_eq_left (⟨hj, hl⟩ : j ∈ J.val ∧ l ∉ J.val)]
                have hcoeff : ((wedgeSign j (J.val.erase j) : ℂ) * Complex.I * v j) *
                    ((-(wedgeSign l (eraseIdx J j hj).val : ℂ)) * Complex.I * v l) =
                    ((wedgeSign j (J.val.erase j) * wedgeSign l (J.val.erase j) : ℝ) : ℂ) *
                      (v j * v l) := by
                  have hws : wedgeSign l (eraseIdx J j hj).val = wedgeSign l (J.val.erase j) := rfl
                  rw [hws]; push_cast
                  linear_combination (-(wedgeSign j (J.val.erase j) : ℂ) *
                    (wedgeSign l (J.val.erase j) : ℂ) * (v j * v l)) * hI2
                rw [← mul_assoc, hcoeff]
              · have hlm : l ∈ J.val := not_not.mp hl
                have hl' : ¬ l ∉ (eraseIdx J j hj).val :=
                  not_not.mpr (Finset.mem_erase.mpr ⟨hne, hlm⟩)
                rw [dite_eq_right hl', dite_eq_right (fun h => h.2 hlm), mul_zero]
          · rw [dite_eq_right hj, ite_eq_right hj, zero_add]
            symm; exact Finset.sum_eq_zero fun l _ => dite_eq_right fun h => hj h.1
        have hB_exp : ∀ l : Fin n,
            (if hl : l ∉ J.val then
              (-(wedgeSign l J.val : ℂ)) * Complex.I * v l *
                (∑ j : Fin n, if hj : j ∈ (insertIdx J l hl).val then
                  (wedgeSign j ((insertIdx J l hl).val.erase j) : ℂ) * Complex.I * v j *
                    fc ω (eraseIdx (insertIdx J l hl) j hj) ξ
                else 0)
            else 0) =
            (if l ∉ J.val then (v l) ^ 2 * fc ω J ξ else 0) +
            (∑ j : Fin n, if h : j ∈ J.val ∧ l ∉ J.val then
              -((wedgeSign j (J.val.erase j) * wedgeSign l (J.val.erase j) : ℝ) : ℂ) * (v j * v l) *
                fc ω (insertIdx (eraseIdx J j h.1) l
                  (fun hm => h.2 (Finset.mem_of_mem_erase hm))) ξ
            else 0) := fun l => by
          by_cases hl : l ∉ J.val
          · rw [dite_eq_left hl, ite_eq_left hl, Finset.mul_sum]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
              ← Finset.add_sum_erase (s := Finset.univ)
                (f := fun j => if h : j ∈ J.val ∧ l ∉ J.val then _ else 0) (a := l)
                (Finset.mem_univ l)]
            have hm : l ∈ (insertIdx J l hl).val := Finset.mem_insert_self l J.val
            rw [dite_eq_left hm,
              dite_eq_right (fun h : l ∈ J.val ∧ l ∉ J.val => hl h.1), zero_add]
            congr 1
            · rw [show eraseIdx (insertIdx J l hl) l hm = J from
                  Subtype.ext (Finset.erase_insert hl),
                show (insertIdx J l hl).val.erase l = J.val from Finset.erase_insert hl,
                ← mul_assoc, hdiag_l l hl]
            · refine Finset.sum_congr rfl fun j hj_er => ?_
              have hne : j ≠ l := Finset.ne_of_mem_erase hj_er
              by_cases hj : j ∈ J.val
              · have hm : j ∈ (insertIdx J l hl).val := Finset.mem_insert_of_mem hj
                rw [dite_eq_left hm, dite_eq_left (⟨hj, hl⟩ : j ∈ J.val ∧ l ∉ J.val)]
                have hidx : eraseIdx (insertIdx J l hl) j hm =
                    insertIdx (eraseIdx J j hj) l
                      (fun hm => hl (Finset.mem_of_mem_erase hm)) :=
                  Subtype.ext (Finset.erase_insert_of_ne hne.symm)
                rw [hidx]
                have hsign : wedgeSign l J.val * wedgeSign j ((insert l J.val).erase j) =
                    -(wedgeSign j (J.val.erase j) * wedgeSign l (J.val.erase j)) := by
                  have hs1 : J.val = insert j (J.val.erase j) := (Finset.insert_erase hj).symm
                  have hs2 : (insert l J.val).erase j = insert l (J.val.erase j) :=
                    Finset.erase_insert_of_ne hne.symm
                  have hj_not : j ∉ J.val.erase j := Finset.notMem_erase j J.val
                  have hl_not : l ∉ J.val.erase j := fun hm => hl (Finset.mem_of_mem_erase hm)
                  rw [hs2]; conv_lhs => arg 1; arg 2; rw [hs1]
                  by_cases hlt : l < j
                  · have hnot : ¬ j < l := not_lt.mpr hlt.le
                    rw [wedgeSign_insert_of_lt hlt hl_not, wedgeSign_insert_of_not_lt hnot]; ring
                  · have hlt' : j < l := lt_of_le_of_ne (not_lt.mp hlt) hne
                    rw [wedgeSign_insert_of_not_lt hlt, wedgeSign_insert_of_lt hlt' hj_not]; ring
                have hcoeff : ((-(wedgeSign l J.val : ℂ)) * Complex.I * v l) *
                    ((wedgeSign j ((insertIdx J l hl).val.erase j) : ℂ) * Complex.I * v j) =
                    -((wedgeSign j (J.val.erase j) * wedgeSign l (J.val.erase j) : ℝ) : ℂ) *
                      (v j * v l) := by
                  have hws : wedgeSign j ((insertIdx J l hl).val.erase j) =
                      wedgeSign j ((insert l J.val).erase j) := rfl
                  have hsign_c : (wedgeSign l J.val : ℂ) *
                      (wedgeSign j ((insert l J.val).erase j) : ℂ) =
                      -((wedgeSign j (J.val.erase j) * wedgeSign l (J.val.erase j) : ℝ) : ℂ) := by
                    exact_mod_cast hsign
                  rw [hws]
                  linear_combination (-(wedgeSign l J.val : ℂ) *
                    (wedgeSign j ((insert l J.val).erase j) : ℂ) * (v j * v l)) * hI2 +
                    (v j * v l) * hsign_c
                rw [← mul_assoc, hcoeff]
              · have hm : j ∉ (insertIdx J l hl).val := by
                  simp only [insertIdx, Finset.mem_insert]; push Not; exact ⟨hne, hj⟩
                rw [dite_eq_right hm, dite_eq_right (fun h => hj h.1), mul_zero]
          · rw [dite_eq_right hl, ite_eq_right hl, zero_add]
            symm; exact Finset.sum_eq_zero fun j _ => dite_eq_right fun h => hl h.2
        simp_rw [hA_exp, hB_exp, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ)
          (f := fun l j => if h : j ∈ J.val ∧ l ∉ J.val then _ else 0)]
        have hoff_cancel :
            (∑ j : Fin n, ∑ l : Fin n, if h : j ∈ J.val ∧ l ∉ J.val then
              ((wedgeSign j (J.val.erase j) * wedgeSign l (J.val.erase j) : ℝ) : ℂ) * (v j * v l) *
                fc ω (insertIdx (eraseIdx J j h.1) l
                  (fun hm => h.2 (Finset.mem_of_mem_erase hm))) ξ
            else 0) +
            (∑ j : Fin n, ∑ l : Fin n, if h : j ∈ J.val ∧ l ∉ J.val then
              -((wedgeSign j (J.val.erase j) * wedgeSign l (J.val.erase j) : ℝ) : ℂ) * (v j * v l) *
                fc ω (insertIdx (eraseIdx J j h.1) l
                  (fun hm => h.2 (Finset.mem_of_mem_erase hm))) ξ
            else 0) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases h : j ∈ J.val ∧ l ∉ J.val
          · rw [dite_eq_left h, dite_eq_left h]; ring
          · rw [dite_eq_right h, dite_eq_right h, add_zero]
        have hdiag_sum :
            (∑ j : Fin n, if j ∈ J.val then (v j) ^ 2 * fc ω J ξ else 0) +
            (∑ l : Fin n, if l ∉ J.val then (v l) ^ 2 * fc ω J ξ else 0) =
            ∑ j : Fin n, (v j) ^ 2 * fc ω J ξ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ J.val <;> simp [hj]
        linear_combination hoff_cancel + hdiag_sum
      rw [hdstar_d0, add_zero] at hcliff
      have hfactor : (∑ j : Fin n, if hj : j ∈ J.val then
            (wedgeSign j (J.val.erase j) : ℂ) * Complex.I * v j * ηHat (eraseIdx J j hj) ξ
          else 0) =
          ((invSym ξ : ℝ) : ℂ) *
            (∑ j : Fin n, if hj : j ∈ J.val then
              (wedgeSign j (J.val.erase j) : ℂ) * Complex.I * v j *
                (∑ l : Fin n, if hl : l ∉ (eraseIdx J j hj).val then
                  (-(wedgeSign l (eraseIdx J j hj).val : ℂ)) * Complex.I * v l *
                    fc ω (insertIdx (eraseIdx J j hj) l hl) ξ
                else 0)
            else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J.val
        · rw [dite_eq_left hj, dite_eq_left hj]; dsimp only [ηHat]; ring
        · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]
      rw [hfactor, hcliff, ← mul_assoc]
      have hcancel : ((invSym ξ : ℝ) : ℂ) * ((twistedSymSq α ξ : ℝ) : ℂ) = 1 := by
        dsimp only [invSym]; exact_mod_cast inv_mul_cancel₀ hpos.ne'
      rw [hcancel, one_mul]
    -- Deduce `re` and `im` equality via conjugate symmetry at `±ξ`
    have hre_im : ∀ (J : FormIdx n (r + 1)) (ξ : Freq n),
        ((spFormEquivAllSobolev n (r + 1) (twistedD (constOneForm α) r η).re J).atLevel 0).coeff ξ =
          ((spFormEquivAllSobolev n (r + 1) ω.re J).atLevel 0).coeff ξ ∧
        ((spFormEquivAllSobolev n (r + 1) (twistedD (constOneForm α) r η).im J).atLevel 0).coeff ξ =
          ((spFormEquivAllSobolev n (r + 1) ω.im J).atLevel 0).coeff ξ := fun J ξ => by
      have h1 := hEq_fc J ξ
      have h2 := congrArg (starRingEnd ℂ) (hEq_fc J (-ξ))
      change periodicFourierCoeff n _ ξ + Complex.I * periodicFourierCoeff n _ ξ =
        periodicFourierCoeff n _ ξ + Complex.I * periodicFourierCoeff n _ ξ at h1
      change starRingEnd ℂ
          (periodicFourierCoeff n _ (-ξ) + Complex.I * periodicFourierCoeff n _ (-ξ)) =
        starRingEnd ℂ
          (periodicFourierCoeff n _ (-ξ) + Complex.I * periodicFourierCoeff n _ (-ξ)) at h2
      simp only [periodicFourierCoeff_herm, map_add, map_mul, Complex.conj_conj,
        Complex.conj_I] at h2
      constructor
      · change periodicFourierCoeff n _ ξ = periodicFourierCoeff n _ ξ
        linear_combination (1 / 2 : ℂ) * (h1 + h2)
      · change periodicFourierCoeff n _ ξ = periodicFourierCoeff n _ ξ
        have hsub : 2 * Complex.I *
            (periodicFourierCoeff n ((twistedD (constOneForm α) r η).im J).toFun ξ -
              periodicFourierCoeff n (ω.im J).toFun ξ) = 0 := by linear_combination h1 - h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by simp [Complex.I_ne_zero]))
    apply Complexify.ext
    · apply (spFormEquivAllSobolev n (r + 1)).injective; funext J; ext s ξ
      rw [allSobolevForm_coeff_eq _ J s 0 ξ, allSobolevForm_coeff_eq _ J s 0 ξ]
      exact (hre_im J ξ).1
    · apply (spFormEquivAllSobolev n (r + 1)).injective; funext J; ext s ξ
      rw [allSobolevForm_coeff_eq _ J s 0 ξ, allSobolevForm_coeff_eq _ J s 0 ξ]
      exact (hre_im J ξ).2

/-- **Integral holonomy isomorphism**: if `α_j = 2π m_j` for `m ∈ ℤⁿ`, then
`TwistedDeRham (constOneForm α) k ≃ₗ[ℂ] Complexify (SmoothDeRham n k)`, so
`dim_ℂ H^k_{d_α}(𝕋ⁿ; ℂ) = n.choose k`. -/
def twistedDeRhamIntegralEquiv {n : ℕ} (m : Freq n) (k : Fin (n + 1)) :
    TwistedDeRham (constOneForm (fun j => 2 * Real.pi * (m j : ℝ))) k ≃ₗ[ℂ]
      Complexify (SmoothDeRham n k) := by
  -- Smooth `ℤⁿ`-periodic phase function `θ(x) = 2π ∑_j m_j x_j` gives periodic `cos θ, sin θ`
  let phase : (Fin n → ℝ) → ℝ := fun x => 2 * Real.pi * ∑ j : Fin n, (m j : ℝ) * x j
  have hphase_per : ∀ (x : Fin n → ℝ) (z : Freq n),
      phase (x + fun j => (z j : ℝ)) =
        phase x + ((∑ j : Fin n, m j * z j : ℤ) : ℝ) * (2 * Real.pi) :=
    fun x z => by
      dsimp only [phase]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Int.cast_sum,
        Int.cast_mul]; ring
  have hphase_smooth : ContDiff ℝ (⊤ : ℕ∞) phase :=
    contDiff_const.mul (ContDiff.sum fun j _ =>
      contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff)
  let cθ : SmoothPeriodic n :=
    { toFun := fun x => Real.cos (phase x)
      smooth := Real.contDiff_cos.comp hphase_smooth
      periodic := fun x z => by
        dsimp only; rw [hphase_per]; exact Real.cos_add_int_mul_two_pi _ _ }
  let sθ : SmoothPeriodic n :=
    { toFun := fun x => Real.sin (phase x)
      smooth := Real.contDiff_sin.comp hphase_smooth
      periodic := fun x z => by
        dsimp only; rw [hphase_per]; exact Real.sin_add_int_mul_two_pi _ _ }
  have hpd_c : ∀ j : Fin n, SmoothPeriodic.partialDeriv n j cθ =
      -((2 * Real.pi * (m j : ℝ)) • sθ) := fun j => by
    apply sp_ext; intro x
    have hdp : HasFDerivAt phase ((2 * Real.pi) • ∑ l : Fin n, (m l : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) x := by
      have hs : HasFDerivAt (fun y : Fin n → ℝ => ∑ l : Fin n, (m l : ℝ) * y l)
          (∑ l : Fin n, (m l : ℝ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) x := by
        simpa using HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).hasFDerivAt
            (x := x)).const_mul (m l : ℝ)
      simpa [phase] using hs.const_mul (2 * Real.pi)
    have hc := (Real.hasDerivAt_cos (phase x)).comp_hasFDerivAt x hdp
    rw [sp_pd_apply, show cθ.toFun = Real.cos ∘ phase from rfl, hc.fderiv]
    simp [sθ, Pi.single_apply]; ring
  have hpd_s : ∀ j : Fin n, SmoothPeriodic.partialDeriv n j sθ =
      (2 * Real.pi * (m j : ℝ)) • cθ := fun j => by
    apply sp_ext; intro x
    have hdp : HasFDerivAt phase ((2 * Real.pi) • ∑ l : Fin n, (m l : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) x := by
      have hs : HasFDerivAt (fun y : Fin n → ℝ => ∑ l : Fin n, (m l : ℝ) * y l)
          (∑ l : Fin n, (m l : ℝ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) x := by
        simpa using HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).hasFDerivAt
            (x := x)).const_mul (m l : ℝ)
      simpa [phase] using hs.const_mul (2 * Real.pi)
    have hc := (Real.hasDerivAt_sin (phase x)).comp_hasFDerivAt x hdp
    rw [sp_pd_apply, show sθ.toFun = Real.sin ∘ phase from rfl, hc.fderiv]
    simp [cθ, Pi.single_apply]; ring
  -- Periodic unitary gauge transformation `ω ↦ e^{i θ} ω` intertwining `d_{2πm}` with `d`
  let eG : ∀ j : ℕ, CSPForm n j ≃ₗ[ℂ] CSPForm n j := fun j =>
    { toFun := fun ω =>
        ⟨spMulForm cθ ω.re - spMulForm sθ ω.im, spMulForm cθ ω.im + spMulForm sθ ω.re⟩
      invFun := fun ω =>
        ⟨spMulForm cθ ω.re + spMulForm sθ ω.im, spMulForm cθ ω.im - spMulForm sθ ω.re⟩
      map_add' := fun ω η => by
        apply Complexify.ext <;> funext I <;> apply sp_ext <;> intro x <;>
          simp [spMulForm] <;> ring
      map_smul' := fun z ω => by
        apply Complexify.ext <;> funext I <;> apply sp_ext <;> intro x <;>
          simp only [spMulForm, RingHom.id_apply, Complexify.complex_smul_re,
            Complexify.complex_smul_im, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            sp_add_apply, sp_sub_apply, sp_mul_apply, sp_smul_apply] <;> ring
      left_inv := fun ω => by
        apply Complexify.ext <;> funext I <;> apply sp_ext <;> intro x <;>
          simp only [spMulForm, Pi.add_apply, Pi.sub_apply, sp_add_apply, sp_sub_apply,
            sp_mul_apply]
        · change Real.cos (phase x) *
              (Real.cos (phase x) * ω.re I x - Real.sin (phase x) * ω.im I x) +
            Real.sin (phase x) *
              (Real.cos (phase x) * ω.im I x + Real.sin (phase x) * ω.re I x) = ω.re I x
          linear_combination ω.re I x * Real.cos_sq_add_sin_sq (phase x)
        · change Real.cos (phase x) *
              (Real.cos (phase x) * ω.im I x + Real.sin (phase x) * ω.re I x) -
            Real.sin (phase x) *
              (Real.cos (phase x) * ω.re I x - Real.sin (phase x) * ω.im I x) = ω.im I x
          linear_combination ω.im I x * Real.cos_sq_add_sin_sq (phase x)
      right_inv := fun ω => by
        apply Complexify.ext <;> funext I <;> apply sp_ext <;> intro x <;>
          simp only [spMulForm, Pi.add_apply, Pi.sub_apply, sp_add_apply, sp_sub_apply,
            sp_mul_apply]
        · change Real.cos (phase x) *
              (Real.cos (phase x) * ω.re I x + Real.sin (phase x) * ω.im I x) -
            Real.sin (phase x) *
              (Real.cos (phase x) * ω.im I x - Real.sin (phase x) * ω.re I x) = ω.re I x
          linear_combination ω.re I x * Real.cos_sq_add_sin_sq (phase x)
        · change Real.cos (phase x) *
              (Real.cos (phase x) * ω.im I x - Real.sin (phase x) * ω.re I x) +
            Real.sin (phase x) *
              (Real.cos (phase x) * ω.re I x + Real.sin (phase x) * ω.im I x) = ω.im I x
          linear_combination ω.im I x * Real.cos_sq_add_sin_sq (phase x) }
  have hint : ∀ (j : ℕ) (ω : CSPForm n j),
      eG (j + 1) (twistedD (constOneForm (fun l => 2 * Real.pi * (m l : ℝ))) j ω) =
        Complexify.mapLM (spD n j) (eG j ω) := fun j ω => by
    let αm := constOneForm (fun l => 2 * Real.pi * (m l : ℝ))
    have hc_w : ∀ η : SPForm n j, spWedgeGrad cθ η = -(spMulForm sθ (spWedgeOneForm αm j η)) :=
      fun η => by
        funext J; apply sp_ext; intro x
        simp only [spWedgeGrad, spWedgeOneForm, spMulForm, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, sp_neg_apply, sp_mul_apply, sp_sum_apply, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by
          rw [hpd_c l, sp_neg_apply, sp_smul_apply]; simp [αm, constOneForm, spConst]; ring
    have hs_w : ∀ η : SPForm n j, spWedgeGrad sθ η = spMulForm cθ (spWedgeOneForm αm j η) :=
      fun η => by
        funext J; apply sp_ext; intro x
        simp only [spWedgeGrad, spWedgeOneForm, spMulForm, LinearMap.coe_mk, AddHom.coe_mk,
          sp_mul_apply, sp_sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [hpd_s l, sp_smul_apply]; simp [αm, constOneForm, spConst]; ring
    rw [twistedD_apply]
    apply Complexify.ext
    · change spMulForm cθ (spD n j ω.re - spWedgeOneForm αm j ω.im) -
          spMulForm sθ (spD n j ω.im + spWedgeOneForm αm j ω.re) =
        spD n j (spMulForm cθ ω.re - spMulForm sθ ω.im)
      rw [map_sub, spD_mul, spD_mul, hc_w, hs_w]
      funext J; apply sp_ext; intro x
      simp only [spMulForm, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sp_add_apply, sp_sub_apply,
        sp_neg_apply, sp_mul_apply]; ring
    · change spMulForm cθ (spD n j ω.im + spWedgeOneForm αm j ω.re) +
          spMulForm sθ (spD n j ω.re - spWedgeOneForm αm j ω.im) =
        spD n j (spMulForm cθ ω.im + spMulForm sθ ω.re)
      rw [map_add, spD_mul, spD_mul, hc_w, hs_w]
      funext J; apply sp_ext; intro x
      simp only [spMulForm, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sp_add_apply, sp_sub_apply,
        sp_neg_apply, sp_mul_apply]; ring
  -- Chain `TwistedDeRham αm k ≃ₗ[ℂ] TwistedDeRham 0 k ≃ₗ[ℂ] Complexify (SmoothDeRham n k)`
  let eOut : CSPForm n k.1 ≃ₗ[ℂ] Complexify (AllSobolevForm n k.1) :=
    (eG k.1).trans
      { toFun := fun ω => ⟨spFormEquivAllSobolev n k.1 ω.re, spFormEquivAllSobolev n k.1 ω.im⟩
        invFun := fun η => ⟨(spFormEquivAllSobolev n k.1).symm η.re,
          (spFormEquivAllSobolev n k.1).symm η.im⟩
        map_add' := fun a b => Complexify.ext (map_add _ a.re b.re) (map_add _ a.im b.im)
        map_smul' := fun z a => by
          apply Complexify.ext
          · change spFormEquivAllSobolev n k.1 (z.re • a.re - z.im • a.im) =
              z.re • spFormEquivAllSobolev n k.1 a.re - z.im • spFormEquivAllSobolev n k.1 a.im
            simp [map_sub, map_smul]
          · change spFormEquivAllSobolev n k.1 (z.im • a.re + z.re • a.im) =
              z.im • spFormEquivAllSobolev n k.1 a.re + z.re • spFormEquivAllSobolev n k.1 a.im
            simp [map_add, map_smul]
        left_inv := fun a => Complexify.ext
          ((spFormEquivAllSobolev n k.1).symm_apply_apply a.re)
          ((spFormEquivAllSobolev n k.1).symm_apply_apply a.im)
        right_inv := fun a => Complexify.ext
          ((spFormEquivAllSobolev n k.1).apply_symm_apply a.re)
          ((spFormEquivAllSobolev n k.1).apply_symm_apply a.im) }
  let dC := Complexify.mapLM (smoothD n k.1)
  have hker : ∀ ω : CSPForm n k.1,
      twistedD (constOneForm (fun l => 2 * Real.pi * (m l : ℝ))) k.1 ω = 0 ↔
        dC (eOut ω) = 0 := fun ω => by
    have h1 := hint k.1 ω
    have hd_eq : ∀ u : CSPForm n k.1,
        (⟨spFormEquivAllSobolev n (k.1 + 1) (spD n k.1 u.re),
          spFormEquivAllSobolev n (k.1 + 1) (spD n k.1 u.im)⟩ :
          Complexify (AllSobolevForm n (k.1 + 1))) =
        dC ⟨spFormEquivAllSobolev n k.1 u.re, spFormEquivAllSobolev n k.1 u.im⟩ := fun u =>
      Complexify.ext (spFormEquivAllSobolev_d n k.1 u.re) (spFormEquivAllSobolev_d n k.1 u.im)
    have heOut_eq : eOut ω =
        ⟨spFormEquivAllSobolev n k.1 (eG k.1 ω).re, spFormEquivAllSobolev n k.1 (eG k.1 ω).im⟩ :=
      rfl
    constructor
    · intro h
      have : Complexify.mapLM (spD n k.1) (eG k.1 ω) = 0 := by rw [← h1, h, map_zero]
      rw [heOut_eq, ← hd_eq (eG k.1 ω)]
      exact Complexify.ext
        ((congrArg (spFormEquivAllSobolev n (k.1 + 1)) (congrArg Complexify.re this)).trans
          (map_zero _))
        ((congrArg (spFormEquivAllSobolev n (k.1 + 1)) (congrArg Complexify.im this)).trans
          (map_zero _))
    · intro h
      rw [heOut_eq, ← hd_eq (eG k.1 ω)] at h
      have hre := (spFormEquivAllSobolev n (k.1 + 1)).injective
        ((congrArg Complexify.re h).trans (map_zero _).symm)
      have him := (spFormEquivAllSobolev n (k.1 + 1)).injective
        ((congrArg Complexify.im h).trans (map_zero _).symm)
      have h0 : Complexify.mapLM (spD n k.1) (eG k.1 ω) = 0 := Complexify.ext hre him
      exact (eG (k.1 + 1)).injective ((h1.trans h0).trans (map_zero _).symm)
  -- Map `Complexify (SmoothDeRham n k)` from `ker dC / im dC_in` directly!
  let eKer : LinearMap.ker (twistedD (constOneForm (fun l => 2 * Real.pi * (m l : ℝ))) k.1) ≃ₗ[ℂ]
      Complexify (LinearMap.ker (smoothD n k.1)) :=
    { toFun := fun ⟨ω, hω⟩ =>
        ⟨⟨(eOut ω).re, congrArg Complexify.re ((hker ω).mp hω)⟩,
         ⟨(eOut ω).im, congrArg Complexify.im ((hker ω).mp hω)⟩⟩
      invFun := fun ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ =>
        ⟨eOut.symm ⟨r, i⟩, (hker (eOut.symm ⟨r, i⟩)).mpr (by
          rw [LinearEquiv.apply_symm_apply]; exact Complexify.ext hr hi)⟩
      map_add' := fun a b => Complexify.ext
        (Subtype.ext (congrArg Complexify.re (eOut.map_add a.1 b.1)))
        (Subtype.ext (congrArg Complexify.im (eOut.map_add a.1 b.1)))
      map_smul' := fun z a => Complexify.ext
        (Subtype.ext (congrArg Complexify.re (eOut.map_smul z a.1)))
        (Subtype.ext (congrArg Complexify.im (eOut.map_smul z a.1)))
      left_inv := fun a => Subtype.ext (eOut.symm_apply_apply a.1)
      right_inv := fun ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ => Complexify.ext
        (Subtype.ext (congrArg Complexify.re (eOut.apply_symm_apply ⟨r, i⟩)))
        (Subtype.ext (congrArg Complexify.im (eOut.apply_symm_apply ⟨r, i⟩))) }
  let qSub : Submodule ℂ (Complexify (LinearMap.ker (smoothD n k.1))) :=
    { carrier :=
        {x | x.re ∈ (LinearMap.range (smoothDIn n k)).comap
                (LinearMap.ker (smoothD n k.1)).subtype ∧
             x.im ∈ (LinearMap.range (smoothDIn n k)).comap
                (LinearMap.ker (smoothD n k.1)).subtype}
      add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      smul_mem' := fun z x hx =>
        ⟨Submodule.sub_mem _ (Submodule.smul_mem _ z.re hx.1) (Submodule.smul_mem _ z.im hx.2),
         Submodule.add_mem _ (Submodule.smul_mem _ z.im hx.1) (Submodule.smul_mem _ z.re hx.2)⟩ }
  have hmap_sub : Submodule.map eKer.toLinearMap
      ((LinearMap.range (twistedDIn (constOneForm (fun l => 2 * Real.pi * (m l : ℝ))) k)).comap
        (LinearMap.ker _).subtype) = qSub := by
    ext ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, qSub,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [twistedDIn, smoothDIn, LinearMap.range_zero, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨ω, hω⟩, h0, heq⟩
        have h0' : (⟨ω, hω⟩ : LinearMap.ker _) = 0 := Subtype.ext h0
        rw [h0', map_zero] at heq
        exact ⟨(congrArg (fun x => x.re.1) heq).symm, (congrArg (fun x => x.im.1) heq).symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, rfl, map_zero _⟩
    | succ deg =>
      constructor
      · rintro ⟨⟨ω, _⟩, ⟨η, hη⟩, heq⟩
        have h1 := hint deg η
        change twistedD (constOneForm (fun l => 2 * Real.pi * (m l : ℝ))) deg η = ω at hη
        rw [hη] at h1
        have hre_eq : (eOut ω).re = smoothD n deg (spFormEquivAllSobolev n deg (eG deg η).re) := by
          have := congrArg Complexify.re h1
          exact (congrArg (spFormEquivAllSobolev n (deg + 1)) this).trans
            (spFormEquivAllSobolev_d n deg _)
        have him_eq : (eOut ω).im = smoothD n deg (spFormEquivAllSobolev n deg (eG deg η).im) := by
          have := congrArg Complexify.im h1
          exact (congrArg (spFormEquivAllSobolev n (deg + 1)) this).trans
            (spFormEquivAllSobolev_d n deg _)
        exact ⟨⟨_, hre_eq.symm.trans (congrArg (fun x => x.re.1) heq)⟩,
               ⟨_, him_eq.symm.trans (congrArg (fun x => x.im.1) heq)⟩⟩
      · rintro ⟨⟨ur, hur⟩, ⟨ui, hui⟩⟩
        let η : CSPForm n deg :=
          (eG deg).symm ⟨(spFormEquivAllSobolev n deg).symm ur,
            (spFormEquivAllSobolev n deg).symm ui⟩
        refine ⟨eKer.symm ⟨⟨r, hr⟩, ⟨i, hi⟩⟩, ⟨η, ?_⟩, eKer.apply_symm_apply _⟩
        apply eOut.injective
        have h1 := hint deg η
        let αm := constOneForm (fun l => 2 * Real.pi * (m l : ℝ))
        have hre_e : (eOut (twistedD αm deg η)).re = r := by
          change spFormEquivAllSobolev n (deg + 1) (eG (deg + 1) (twistedD αm deg η)).re = r
          rw [h1]
          change spFormEquivAllSobolev n (deg + 1) (spD n deg (eG deg η).re) = r
          rw [spFormEquivAllSobolev_d]
          simp only [η, LinearEquiv.apply_symm_apply]
          exact hur
        have him_e : (eOut (twistedD αm deg η)).im = i := by
          change spFormEquivAllSobolev n (deg + 1) (eG (deg + 1) (twistedD αm deg η)).im = i
          rw [h1]
          change spFormEquivAllSobolev n (deg + 1) (spD n deg (eG deg η).im) = i
          rw [spFormEquivAllSobolev_d]
          simp only [η, LinearEquiv.apply_symm_apply]
          exact hui
        change eOut (twistedD αm deg η) = eOut (eOut.symm ⟨r, i⟩)
        rw [LinearEquiv.apply_symm_apply]
        exact Complexify.ext hre_e him_e
  let eQ : (Complexify (LinearMap.ker (smoothD n k.1)) ⧸ qSub) ≃ₗ[ℂ]
      Complexify (SmoothDeRham n k) :=
    { toFun := Quotient.lift (fun x =>
          ⟨Submodule.Quotient.mk x.re, Submodule.Quotient.mk x.im⟩)
        (fun a b hab => by
          have ⟨h1, h2⟩ := (Submodule.quotientRel_def qSub).mp hab
          ext
          · exact (Submodule.Quotient.eq _).mpr h1
          · exact (Submodule.Quotient.eq _).mpr h2)
      invFun := fun y =>
        Submodule.Quotient.mk ⟨Quotient.out y.re, Quotient.out y.im⟩
      map_add' := fun a b => Quotient.inductionOn₂' a b fun x y => by ext <;> rfl
      map_smul' := fun z a => Quotient.inductionOn' a fun x => by
        apply Complexify.ext
        · change Submodule.Quotient.mk (z.re • x.re - z.im • x.im) =
            z.re • Submodule.Quotient.mk x.re - z.im • Submodule.Quotient.mk x.im
          simp [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
        · change Submodule.Quotient.mk (z.im • x.re + z.re • x.im) =
            z.im • Submodule.Quotient.mk x.re + z.re • Submodule.Quotient.mk x.im
          simp [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
      left_inv := fun a => Quotient.inductionOn' a fun x => by
        change Submodule.Quotient.mk ⟨Quotient.out (Submodule.Quotient.mk x.re),
            Quotient.out (Submodule.Quotient.mk x.im)⟩ = Submodule.Quotient.mk x
        apply (Submodule.Quotient.eq qSub).mpr
        refine ⟨(Submodule.Quotient.eq _).mp (Quotient.out_eq _),
                (Submodule.Quotient.eq _).mp (Quotient.out_eq _)⟩
      right_inv := fun y => by
        apply Complexify.ext <;> exact Quotient.out_eq _ }
  exact (Submodule.Quotient.equiv _ _ eKer hmap_sub).trans eQ

/-- **Exact Holonomy Bochner Vanishing Dichotomy**: for every closed smooth real 1-form `A` on
`𝕋ⁿ`, `holonomyVec A ∉ (2πℤ)ⁿ ↔ ∀ k : Fin (n + 1), Module.finrank ℂ (TwistedDeRham A k) = 0`. -/
theorem twisted_hodge_vanishing_dichotomy {n : ℕ} (A : Fin n → SmoothPeriodic n)
    (hA : ∀ i j : Fin n, SmoothPeriodic.partialDeriv n i (A j) =
      SmoothPeriodic.partialDeriv n j (A i)) :
    ¬ IsIntegralHolonomy (holonomyVec A) ↔
      ∀ k : Fin (n + 1), Module.finrank ℂ (TwistedDeRham A k) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_gauge_potential A hA
  constructor
  · intro hni k
    have hsub : Subsingleton (TwistedDeRham (constOneForm (holonomyVec A)) k) :=
      twisted_cohomology_subsingleton_of_nonintegral hni k
    have hsubA : Subsingleton (TwistedDeRham A k) :=
      (twistedDeRhamGaugeEquiv A (constOneForm (holonomyVec A)) φ hφ k).toEquiv.subsingleton
    exact Module.finrank_zero_of_subsingleton
  · intro hall ⟨m, hm⟩
    have h0 := hall ⟨0, Nat.zero_lt_succ n⟩
    have hα : holonomyVec A = fun j => 2 * Real.pi * (m j : ℝ) := funext hm
    have he1 := twistedDeRhamGaugeEquiv A (constOneForm (holonomyVec A)) φ hφ
      ⟨0, Nat.zero_lt_succ n⟩
    rw [hα] at he1
    have he := he1.trans (twistedDeRhamIntegralEquiv m ⟨0, Nat.zero_lt_succ n⟩)
    let eFlat := smoothDeRhamEquivFlatHarmonic n ⟨0, Nat.zero_lt_succ n⟩
    have : FiniteDimensional ℝ (SmoothDeRham n ⟨0, Nat.zero_lt_succ n⟩) :=
      (smoothDeRhamEquivExtForm n ⟨0, Nat.zero_lt_succ n⟩).symm.finiteDimensional
    rw [he.finrank_eq, Complexify.finrank_complexify, eFlat.finrank_eq,
      finrank_flatHarmonic, Nat.choose_zero_right] at h0
    exact Nat.one_ne_zero h0

/-! ### Part 4: Chern curvature `∂∂̄`-exactness & Theorem 5.3 Capstone -/

private theorem chern_ddbar_aux {m : ℕ}
    (F : ComplexSmoothForm m 2) (hF_pq : F ∈ SmoothFormPQ m 1 1)
    (η : ComplexSmoothForm m 1) (hF_exact : cSmoothD m 1 η = F) :
    smoothDel m (0 + 2) F = 0 ∧ smoothDelBar m (0 + 2) F = 0 := by
  have hd : cSmoothD m (1 + 1) F = 0 := by
    rw [← hF_exact, ← smoothDel_add_smoothDelBar, ← smoothDel_add_smoothDelBar,
      map_add, map_add, smoothDel_sq, smoothDelBar_sq, zero_add, add_zero,
      smoothDel_smoothDelBar_anti]
  have hpair := (smoothDel_and_smoothDelBar_eq_zero_iff_cSmoothD_of_formPQ hF_pq).mpr hd
  exact ⟨complexSmoothCoeff_ext fun ν => by
      have h := congrArg (fun ω => complexSmoothCoeff ω ν) hpair.1
      rw [smoothDel_coeff, complexSmoothCoeff_zero] at h ⊢
      exact h,
    complexSmoothCoeff_ext fun ν => by
      have h := congrArg (fun ω => complexSmoothCoeff ω ν) hpair.2
      rw [smoothDelBar_coeff, complexSmoothCoeff_zero] at h ⊢
      exact h⟩

private theorem chern_exact_aux {m : ℕ}
    (F : ComplexSmoothForm m 2) (η : ComplexSmoothForm m 1) (hF_exact : cSmoothD m 1 η = F) :
    cSmoothD m (0 + 1) η = F :=
  complexSmoothCoeff_ext fun ν => by
    have h := congrArg (fun ω => complexSmoothCoeff ω ν) hF_exact
    rw [cSmoothD_coeff] at h ⊢
    exact h

private theorem chern_finish_aux {m : ℕ}
    (F : ComplexSmoothForm m 2) (β : ComplexSmoothForm m 0)
    (h : F = smoothDel m (0 + 1) (smoothDelBar m 0 β)) :
    F = smoothDel m 1 (smoothDelBar m 0 β) :=
  complexSmoothCoeff_ext fun ν => by
    have hν := congrArg (fun ω => complexSmoothCoeff ω ν) h
    rw [smoothDel_coeff] at hν ⊢
    exact hν

/-- **Chern curvature `∂∂̄`-exactness on `(𝕋^{2m}, J₀, g)`**: for any smooth Hermitian Kähler
metric `g` and any `d`-exact smooth complex `(1,1)`-form `F` (such as the curvature difference
`i(F_A - F_{A'}) = d(i(A - A'))` of two cohomologous Hermitian connections), there exists a smooth
potential `β : ComplexSmoothForm m 0` with `F = ∂ ∂̄ β`. -/
theorem chern_curvature_ddbar_exact {m : ℕ} (g : SmoothKahlerMetric m)
    (F : ComplexSmoothForm m 2) (hF_pq : F ∈ SmoothFormPQ m 1 1)
    (η : ComplexSmoothForm m 1) (hF_exact : cSmoothD m 1 η = F) :
    ∃ β : ComplexSmoothForm m 0, F = smoothDel m 1 (smoothDelBar m 0 β) := by
  obtain ⟨hdel, hdelBar⟩ := chern_ddbar_aux F hF_pq η hF_exact
  have hres := curved_ddbar_lemma (m := m) (k := 0) g F hdel hdelBar
    (Or.inr (Or.inr ⟨η, chern_exact_aux F η hF_exact⟩))
  exact ⟨_, chern_finish_aux F _ hres⟩

/-- **Theorem 5.3 (Witten Deformation, Twisted `U(1)` Hodge Dichotomy & Chern `∂∂̄`-Exactness)**:
bundles:
1. Witten Betti invariance `dim_ℝ H^k(d_{sf}) = n.choose k`;
2. Exact integrated flat Witten–Bochner identity for all degrees `k`;
3. True `O(s^{-2})` critical-point localization on `{|∇f| ≥ δ}`;
4. Flat `U(1)` holonomy Bochner vanishing dichotomy
   `holonomyVec A ∉ (2πℤ)ⁿ ↔ ∀ k, dim_ℂ H^k_{d_A}(𝕋ⁿ; ℂ) = 0`;
5. Chern curvature `∂∂̄`-exactness on `(𝕋^{2m}, J₀, g)` via `curved_ddbar_lemma_of_formPQ`. -/
theorem thm_witten_twisted_hodge {n m : ℕ} (f : SmoothPeriodic n) (s : ℝ)
    (A : Fin n → SmoothPeriodic n)
    (hA : ∀ i j : Fin n, SmoothPeriodic.partialDeriv n i (A j) =
      SmoothPeriodic.partialDeriv n j (A i))
    (g : SmoothKahlerMetric m) :
    (∀ k : Fin (n + 1), Module.finrank ℝ (WittenDeRham f s k) = n.choose k.1) ∧
    (∀ {k : ℕ} (ω : SPForm n k),
      spFormNormSq (wittenD f s k ω) +
        (match k with | 0 => 0 | _ + 1 => spFormNormSq (wittenCodiff f s _ ω)) =
      spFormNormSq (spD n k ω) +
        (match k with | 0 => 0 | _ + 1 => spFormNormSq (spCodiff n _ ω)) +
      s ^ 2 * spIntegral (gradNormSqPt f * spFormPtNormSq ω) +
      s * spFormInner ω (wittenHessOp f ω)) ∧
    (∀ {k : ℕ} (χ : SmoothPeriodic n) {δ M : ℝ} (_hδ : 0 < δ) (_hs : 0 < s)
        (_hs_large : 2 * M ≤ s * δ ^ 2)
        (_hsupp : ∀ x, χ x ≠ 0 → δ ^ 2 ≤ gradNormSqPt f x)
        (ω : SPForm n k) (_hd : wittenD f s k ω = 0)
        (_hdstar : match k with | 0 => True | _ + 1 => wittenCodiff f s _ ω = 0)
        (_hhess : -M * spFormNormSq (spMulForm χ ω) ≤
          spFormInner (spMulForm χ ω) (wittenHessOp f (spMulForm χ ω))),
      spFormNormSq (spMulForm χ ω) ≤
        (2 / (δ ^ 2 * s ^ 2)) * spIntegral (gradNormSqPt χ * spFormPtNormSq ω)) ∧
    (¬ IsIntegralHolonomy (holonomyVec A) ↔
      ∀ k : Fin (n + 1), Module.finrank ℂ (TwistedDeRham A k) = 0) ∧
    (∀ (F : ComplexSmoothForm m 2) (_hF_pq : F ∈ SmoothFormPQ m 1 1)
        (η : ComplexSmoothForm m 1) (_hF_exact : cSmoothD m 1 η = F),
      ∃ β : ComplexSmoothForm m 0, F = smoothDel m 1 (smoothDelBar m 0 β)) :=
  ⟨fun k => finrank_wittenDeRham f s k,
   fun ω => witten_bochner_identity f s ω,
   fun {k} χ {δ M} hδ hs hsl hsupp ω hd hds hhess =>
     witten_critical_localization f χ hδ hs hsl hsupp ω hd
       (by cases k <;> exact hds) hhess,
   twisted_hodge_vanishing_dichotomy A hA,
   fun F hF η hη => chern_curvature_ddbar_exact g F hF η hη⟩

end BotgeAnalysis2Lean.Frontiers
