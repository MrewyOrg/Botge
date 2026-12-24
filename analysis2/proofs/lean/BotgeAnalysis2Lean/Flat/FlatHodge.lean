/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.FlatDirac
public import BotgeAnalysis2Lean.Core.HodgeDiracSpectral

/-!
# Flat torus Hodge–Dirac theory, spectral calculus, and de Rham cohomology (Theorem 2.3)

Instantiates the abstract Part 0 Hilbert-complex and Hodge–Dirac backbone on `L²(𝕋ⁿ; Λ^\bullet)`
using `FlatDirac`:

* `extFormToSobolev`, `flatHarmonicEquivExtForm`, `finrank_flatHarmonic`, `euler_flatComplex`,
  and `flatHarmonicStar`: harmonic forms, Betti numbers `dim H^k(𝕋ⁿ) = n.choose k`, vanishing Euler
  characteristic for `n ≥ 1`, and Poincaré duality.
* `allSobolevFormOfNatLift`, `allSobolevFormToL2`, `allSobolevForm_coeff_eq`,
  `allSobolevFormToL2_embed_nat`, and `allSobolevFormToL2_injective`: metric-independent
  projective-limit helpers on `AllSobolevForm`.
* `smoothD`, `smoothCodiff`, `smoothDIn`, `SmoothDeRham`, `smoothGreen`, `smoothHarmProj`,
  `smoothHodge_decomp`, and `smoothDeRhamEquivFlatHarmonic`: smooth Hodge decomposition and
  canonical de Rham cohomology chain.
* `flatDirac_spectral_functional_calculus`: explicit instantiation of Core Theorem 0.3b on `𝕋ⁿ`.
* `thm_flat_hodge_dirac_cohomology`: capstone bundle for Theorem 2.3.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Flat

open BotgeAnalysis2Lean.Core

/-! ### Harmonic forms, Betti numbers, Euler characteristic, and Poincaré duality -/

/-- Constant `k`-form in `H^s(𝕋ⁿ; Λ^k)` associated to `α : ExtForm n k`. -/
def extFormToSobolev (n k : ℕ) (s : ℝ) (α : ExtForm n k) : SobolevForm n k s :=
  WithLp.toLp 2 fun I => SobolevScalar.constCLM n s ((extBasis n k).repr α I)

private theorem flatHarmonic_coeff_zero_of_ne_zero {n : ℕ} {k : Fin (n + 1)}
    (ω : (flatSegment n k).harmonic) {m : Freq n} (hm0 : m ≠ 0) (I : FormIdx n k.1) :
    (ω.1.ofLp I).coeff m = 0 := by
  rcases mem_kerSub_iff.mp ω.2.1 with ⟨hdom1, hd1⟩
  rcases mem_kerSub_iff.mp ω.2.2 with ⟨hdom0, hd0⟩
  have hcl := flatSymbol_clifford_norm_sq n k.1 m (fun I' => (ω.1.ofLp I').coeff m)
  have hl1 : ∑ J : FormIdx n (k.1 + 1),
      ‖flatDSymbol n k.1 m (fun I' => (ω.1.ofLp I').coeff m) J‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun J _ => by
      have hJ : ((flatDOp n k.1 ⟨ω.1, hdom1⟩).ofLp J).coeff m = 0 :=
        congrArg (fun x : L2Form n (k.1 + 1) => (x.ofLp J).coeff m) hd1
      rw [flatDOp_apply_coeff] at hJ; simp [hJ]
  have hsum0 : ∑ I' : FormIdx n k.1, ‖(ω.1.ofLp I').coeff m‖ ^ 2 = 0 := by
    have hpos : 0 < (2 * Real.pi) ^ 2 * freqNormSq m := by
      have hfpos : 0 < freqNormSq m := by
        have hex : ∃ j : Fin n, m j ≠ 0 := by
          by_contra hall; push Not at hall; exact hm0 (funext hall)
        rcases hex with ⟨j, hj⟩
        exact lt_of_lt_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj))
          (Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      positivity
    rcases k with ⟨km, hkm⟩
    cases km with
    | zero =>
      rw [hl1, zero_add] at hcl
      exact (mul_eq_zero.mp hcl.symm).resolve_left hpos.ne'
    | succ k' =>
      have hl2 : ∑ I' : FormIdx n k',
          ‖flatCodiffSymbol n k' m (fun J => (ω.1.ofLp J).coeff m) I'‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun I' _ => by
          have hI : (((flatDOp n k')† ⟨ω.1, hdom0⟩).ofLp I').coeff m = 0 :=
            congrArg (fun x : L2Form n k' => (x.ofLp I').coeff m) hd0
          rw [flatDOp_adjoint_apply_coeff] at hI; simp [hI]
      dsimp only at hcl
      rw [hl1, hl2, add_zero] at hcl
      exact (mul_eq_zero.mp hcl.symm).resolve_left hpos.ne'
  have hsq0 : ‖(ω.1.ofLp I).coeff m‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 I (Finset.mem_univ I)
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)

/-- Harmonic `L²` `k`-forms on `𝕋ⁿ` are isometrically isomorphic to constant exterior forms
`ExtForm n k`. -/
def flatHarmonicEquivExtForm (n : ℕ) (k : Fin (n + 1)) :
    (flatSegment n k).harmonic ≃ₗᵢ[ℝ] ExtForm n k.1 where
  toFun ω := (extBasis n k.1).repr.symm (WithLp.toLp 2 fun I => ((ω.1.ofLp I).coeff 0).re)
  invFun α :=
    ⟨extFormToSobolev n k.1 0 α, by
      have hzero_d : ∀ J : FormIdx n (k.1 + 1),
          (fun m => flatDSymbol n k.1 m
            (fun I => ((extFormToSobolev n k.1 0 α).ofLp I).coeff m) J) = 0 := fun J => by
        funext m; rw [flatDSymbol]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∈ J.val
        · rw [dite_eq_left hj]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have : ((extFormToSobolev n k.1 0 α).ofLp (eraseIdx J j hj)).coeff m = 0 := by
              simp [extFormToSobolev, hm0]
            rw [this, mul_zero]
        · simp [hj]
      have h1 : extFormToSobolev n k.1 0 α ∈ (flatSegment n k).ker₁ := by
        refine mem_kerSub_iff.mpr ⟨fun J => by
          rw [hzero_d J]; exact (0 : lp (fun _ : Freq n => ℂ) 2).2, ?_⟩
        apply WithLp.ofLp_injective 2; funext J; ext m
        change ((flatDOp n k.1 ⟨extFormToSobolev n k.1 0 α, _⟩).ofLp J).coeff m = 0
        rw [flatDOp_apply_coeff]; exact congrFun (hzero_d J) m
      have h2 : extFormToSobolev n k.1 0 α ∈ (flatSegment n k).ker₀Star := by
        rcases k with ⟨km, hkm⟩
        cases km with
        | zero =>
          have hdom : extFormToSobolev n 0 0 α ∈ (flatSegment n ⟨0, hkm⟩).d₀†.domain :=
            LinearPMap.mem_adjoint_domain_of_exists (extFormToSobolev n 0 0 α) ⟨0, fun x => by
              rw [inner_zero_left]
              change 0 = ⟪extFormToSobolev n 0 0 α, (0 : L2Form n 0)⟫
              rw [inner_zero_right]⟩
          exact mem_kerSub_iff.mpr ⟨hdom, Subsingleton.elim (α := FlatZeroSpace) _ _⟩
        | succ k' =>
          have hz : ∀ I : FormIdx n k',
              (fun m => flatCodiffSymbol n k' m
                (fun J => ((extFormToSobolev n (k' + 1) 0 α).ofLp J).coeff m) I) = 0 := fun I => by
            funext m; rw [flatCodiffSymbol]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j ∉ I.val
            · rw [dite_eq_left hj]
              by_cases hm0 : m = 0
              · subst hm0; simp
              · have : ((extFormToSobolev n (k' + 1) 0 α).ofLp (insertIdx I j hj)).coeff m = 0 :=
                  by simp [extFormToSobolev, hm0]
                rw [this, mul_zero]
            · simp [hj]
          obtain ⟨hdom, heq⟩ := flatDOp_adjoint_mem_of_symbol (extFormToSobolev n (k' + 1) 0 α)
            fun I => by rw [hz I]; exact (0 : lp (fun _ : Freq n => ℂ) 2).2
          refine mem_kerSub_iff.mpr ⟨hdom, ?_⟩
          apply WithLp.ofLp_injective 2; funext I; ext m
          change (((flatDOp n k')† ⟨extFormToSobolev n (k' + 1) 0 α, hdom⟩).ofLp I).coeff m = 0
          rw [heq hdom I m]; exact congrFun (hz I) m
      exact ⟨h1, h2⟩⟩
  left_inv ω := by
    apply Subtype.ext; apply WithLp.ofLp_injective 2; funext I; ext m
    by_cases hm0 : m = 0
    · subst hm0
      simp only [extFormToSobolev, constCLM_coeff, ↓reduceIte,
        LinearIsometryEquiv.apply_symm_apply]
      have him : ((ω.1.ofLp I).coeff 0).im = 0 := by
        have hh : starRingEnd ℂ ((ω.1.ofLp I).coeff 0) = (ω.1.ofLp I).coeff 0 := by
          simpa using ((ω.1.ofLp I).herm 0).symm
        have := congrArg Complex.im hh
        simp only [Complex.conj_im] at this; linarith
      exact Complex.ext rfl him.symm
    · simp only [extFormToSobolev, constCLM_coeff, hm0, ↓reduceIte,
        flatHarmonic_coeff_zero_of_ne_zero ω hm0 I]
  right_inv α := by
    apply (extBasis n k.1).repr.injective; ext I
    simp [extFormToSobolev]
  map_add' ω η := by
    apply (extBasis n k.1).repr.injective; ext I; simp [Complex.add_re]
  map_smul' r ω := by
    apply (extBasis n k.1).repr.injective; ext I; simp
  norm_map' ω := by
    have hsq : ‖(extBasis n k.1).repr.symm
        (WithLp.toLp 2 fun I => ((ω.1.ofLp I).coeff 0).re)‖ ^ 2 = ‖ω.1‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, sobolevForm_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [l2Scalar_norm_sq_eq_tsum, tsum_eq_single (0 : Freq n) fun m hm => by
        simp [flatHarmonic_coeff_zero_of_ne_zero ω hm I]]
      have him : ((ω.1.ofLp I).coeff 0).im = 0 := by
        have hh : starRingEnd ℂ ((ω.1.ofLp I).coeff 0) = (ω.1.ofLp I).coeff 0 := by
          simpa using ((ω.1.ofLp I).herm 0).symm
        have := congrArg Complex.im hh
        simp only [Complex.conj_im] at this; linarith
      rw [Complex.sq_norm, Complex.normSq_apply, him, Real.norm_eq_abs, sq_abs]
      ring
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))

theorem finrank_flatHarmonic (n : ℕ) (k : Fin (n + 1)) :
    Module.finrank ℝ (flatSegment n k).harmonic = n.choose k.1 := by
  rw [(flatHarmonicEquivExtForm n k).toLinearEquiv.finrank_eq, finrank_extForm]

theorem euler_flatComplex {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (flatSegment n k).harmonic : ℤ) = 0 := by
  have h1 : ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (flatSegment n k).harmonic : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k * (n.choose k : ℤ)) (n + 1)]
    exact Finset.sum_congr rfl fun k _ => by rw [finrank_flatHarmonic]
  rw [h1]; exact Int.alternating_sum_range_choose_of_ne (by omega : n ≠ 0)

/-- Poincaré duality on harmonic forms: `⋆ : H^k(𝕋ⁿ) ≃ₗᵢ[ℝ] H^{n-k}(𝕋ⁿ)`. -/
def flatHarmonicStar (n : ℕ) (k : Fin (n + 1)) :
    (flatSegment n k).harmonic ≃ₗᵢ[ℝ] (flatSegment n ⟨n - k.1, by omega⟩).harmonic :=
  let e1 := flatHarmonicEquivExtForm n k
  let e2 := hodgeStar (by omega : k.1 ≤ n)
  let e3 := (flatHarmonicEquivExtForm n ⟨n - k.1, by omega⟩).symm
  e1.trans (e2.trans e3)

/-! ### Projective-limit lifts on `AllSobolevForm` -/

/-- Lift a compatible sequence `f : ∀ m : ℕ, SobolevForm n k (m : ℝ)` into `AllSobolevForm n k`. -/
def allSobolevFormOfNatLift {n k : ℕ} (f : ∀ m : ℕ, SobolevForm n k (m : ℝ))
    (hcompat : ∀ m : ℕ, flatFormEmbed n k (Nat.cast_nonneg m) (f m) =
      flatFormEmbed n k (Nat.cast_nonneg 0) (f 0)) :
    AllSobolevForm n k :=
  fun I =>
    { atLevel := fun s =>
        let m : ℕ := Nat.ceil (max s 0)
        sobolevEmbed ((le_max_left s 0).trans (Nat.le_ceil _)) ((f m).ofLp I)
      compat := fun {s t} hst => by
        ext ξ
        let ms : ℕ := Nat.ceil (max s 0)
        let mt : ℕ := Nat.ceil (max t 0)
        have h1 := congrArg (fun u => (u.ofLp I).coeff ξ) (hcompat ms)
        have h2 := congrArg (fun u => (u.ofLp I).coeff ξ) (hcompat mt)
        rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatFormEmbed_apply, sobolevEmbed_coeff] at h1
        rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatFormEmbed_apply, sobolevEmbed_coeff] at h2
        simp only [sobolevEmbed_coeff]
        exact h2.trans h1.symm }

theorem allSobolevFormOfNatLift_coeff {n k : ℕ} (f : ∀ m : ℕ, SobolevForm n k (m : ℝ))
    (hcompat : ∀ m : ℕ, flatFormEmbed n k (Nat.cast_nonneg m) (f m) =
      flatFormEmbed n k (Nat.cast_nonneg 0) (f 0))
    (I : FormIdx n k) (s : ℝ) (ξ : Freq n) :
    ((allSobolevFormOfNatLift f hcompat I).atLevel s).coeff ξ = ((f 0).ofLp I).coeff ξ := by
  let m : ℕ := Nat.ceil (max s 0)
  have h1 := congrArg (fun u => (u.ofLp I).coeff ξ) (hcompat m)
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatFormEmbed_apply, sobolevEmbed_coeff] at h1
  change (sobolevEmbed _ ((f m).ofLp I)).coeff ξ = _
  rw [sobolevEmbed_coeff]; exact h1

theorem allSobolevFormOfNatLift_L2 {n k : ℕ} (f : ∀ m : ℕ, SobolevForm n k (m : ℝ))
    (hcompat : ∀ m : ℕ, flatFormEmbed n k (Nat.cast_nonneg m) (f m) =
      flatFormEmbed n k (Nat.cast_nonneg 0) (f 0)) :
    (WithLp.toLp 2 fun I => (allSobolevFormOfNatLift f hcompat I).atLevel 0 : L2Form n k) =
      flatFormEmbed n k (Nat.cast_nonneg 0) (f 0) := by
  apply WithLp.ofLp_injective 2; funext I; ext ξ
  rw [flatFormEmbed_apply, sobolevEmbed_coeff]
  exact allSobolevFormOfNatLift_coeff f hcompat I 0 ξ

/-- Extract the `L²` form `(ω_I).atLevel 0` from a smooth form `ω : AllSobolevForm n k`. -/
def allSobolevFormToL2 {n k : ℕ} : AllSobolevForm n k →ₗ[ℝ] L2Form n k where
  toFun ω := WithLp.toLp 2 fun I => (ω I).atLevel 0
  map_add' _ _ := by apply WithLp.ofLp_injective 2; funext I; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; funext I; rfl

theorem allSobolevFormToL2_coeff {n k : ℕ} (ω : AllSobolevForm n k) (I : FormIdx n k) (ξ : Freq n) :
    ((allSobolevFormToL2 ω).ofLp I).coeff ξ = ((ω I).atLevel 0).coeff ξ := rfl

theorem allSobolevForm_coeff_eq {n k : ℕ} (ω : AllSobolevForm n k) (I : FormIdx n k)
    (s t : ℝ) (ξ : Freq n) :
    ((ω I).atLevel s).coeff ξ = ((ω I).atLevel t).coeff ξ := by
  by_cases h : s ≤ t
  · have hc := congrArg (fun u => u.coeff ξ) ((ω I).compat h)
    rw [sobolevEmbed_coeff] at hc; exact hc.symm
  · have hc := congrArg (fun u => u.coeff ξ) ((ω I).compat (le_of_not_ge h))
    rwa [sobolevEmbed_coeff] at hc

theorem allSobolevFormToL2_embed_nat {n k : ℕ} (ω : AllSobolevForm n k) (m : ℕ) :
    flatFormEmbed n k (Nat.cast_nonneg m) (WithLp.toLp 2 fun I => (ω I).atLevel (m : ℝ)) =
      allSobolevFormToL2 ω := by
  apply WithLp.ofLp_injective 2; funext I; ext ξ
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, allSobolevFormToL2_coeff]
  exact allSobolevForm_coeff_eq ω I (m : ℝ) 0 ξ

theorem allSobolevFormToL2_injective {n k : ℕ} :
    Function.Injective (allSobolevFormToL2 (n := n) (k := k)) := fun ω η h => by
  funext I; ext s ξ
  have h0 := congrArg (fun u : L2Form n k => (u.ofLp I).coeff ξ) h
  rw [allSobolevFormToL2_coeff, allSobolevFormToL2_coeff] at h0
  rw [allSobolevForm_coeff_eq ω I s 0 ξ, allSobolevForm_coeff_eq η I s 0 ξ, h0]

/-! ### Smooth Hodge decomposition and canonical de Rham cohomology chain -/

/-- Exterior derivative on smooth forms `AllSobolevForm n k →ₗ[ℝ] AllSobolevForm n (k + 1)`. -/
def smoothD (n k : ℕ) : AllSobolevForm n k →ₗ[ℝ] AllSobolevForm n (k + 1) where
  toFun ω J :=
    { atLevel := fun s =>
        ∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) ((ω (eraseIdx J j hj)).atLevel (s + 1))
        else 0
      compat := fun {s t} hst => by
        ext m
        rw [sobolevEmbed_coeff, scalarSumCoeff, scalarSumCoeff]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J.val
        · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff,
            SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff]
          have hc := congrArg (fun u => u.coeff m)
            ((ω (eraseIdx J j hj)).compat (by linarith : s + 1 ≤ t + 1))
          rw [sobolevEmbed_coeff] at hc
          rw [hc]
        · simp [hj] }
  map_add' ω η := by
    funext J; ext s m
    have hL : ((∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) (((ω + η) (eraseIdx J j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) (((ω + η) (eraseIdx J j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    have hR1 : ((∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) ((ω (eraseIdx J j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) ((ω (eraseIdx J j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    have hR2 : ((∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) ((η (eraseIdx J j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) ((η (eraseIdx J j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    change ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m =
      ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m +
      ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m
    rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
      change (wedgeSign j (J.val.erase j) • partialDeriv n j s (s + 1) (by linarith)
        ((ω (eraseIdx J j hj)).atLevel (s + 1) + (η (eraseIdx J j hj)).atLevel (s + 1))).coeff m = _
      rw [map_add, smul_add, SobolevScalar.add_coeff]
    · simp [hj]
  map_smul' r ω := by
    funext J; ext s m
    have hL : ((∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) (((r • ω) (eraseIdx J j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) (((r • ω) (eraseIdx J j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    have hR : ((∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) ((ω (eraseIdx J j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j s (s + 1) (by linarith) ((ω (eraseIdx J j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    change ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m =
      (r : ℂ) * ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj]
      change (wedgeSign j (J.val.erase j) • partialDeriv n j s (s + 1) (by linarith)
        (r • (ω (eraseIdx J j hj)).atLevel (s + 1))).coeff m = _
      rw [map_smul, smul_comm, SobolevScalar.smul_coeff]
    · simp [hj]

/-- Smooth codifferential `d* : AllSobolevForm n (k + 1) →ₗ[ℝ] AllSobolevForm n k`. -/
def smoothCodiff (n k : ℕ) : AllSobolevForm n (k + 1) →ₗ[ℝ] AllSobolevForm n k where
  toFun η I :=
    { atLevel := fun s =>
        ∑ j : Fin n, if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) ((η (insertIdx I j hj)).atLevel (s + 1))
        else 0
      compat := fun {s t} hst => by
        ext m
        rw [sobolevEmbed_coeff, scalarSumCoeff, scalarSumCoeff]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ I.val
        · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff,
            SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff]
          have hc := congrArg (fun u => u.coeff m)
            ((η (insertIdx I j hj)).compat (by linarith : s + 1 ≤ t + 1))
          rw [sobolevEmbed_coeff] at hc
          rw [hc]
        · simp [hj] }
  map_add' η ζ := by
    funext I; ext s m
    have hL : ((∑ j : Fin n, if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) (((η + ζ) (insertIdx I j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) (((η + ζ) (insertIdx I j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    have hR1 : ((∑ j : Fin n, if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) ((η (insertIdx I j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) ((η (insertIdx I j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    have hR2 : ((∑ j : Fin n, if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) ((ζ (insertIdx I j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) ((ζ (insertIdx I j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    change ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m =
      ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m +
      ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m
    rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
      change ((-wedgeSign j I.val) • partialDeriv n j s (s + 1) (by linarith)
        ((η (insertIdx I j hj)).atLevel (s + 1) +
          (ζ (insertIdx I j hj)).atLevel (s + 1))).coeff m = _
      rw [map_add, smul_add, SobolevScalar.add_coeff]
    · simp [hj]
  map_smul' r η := by
    funext I; ext s m
    have hL : ((∑ j : Fin n, if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) (((r • η) (insertIdx I j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) (((r • η) (insertIdx I j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    have hR : ((∑ j : Fin n, if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) ((η (insertIdx I j hj)).atLevel (s + 1))
        else 0 : SobolevScalar n s)).coeff m =
        ∑ j : Fin n, (if hj : j ∉ I.val then
          (-wedgeSign j I.val) •
            partialDeriv n j s (s + 1) (by linarith) ((η (insertIdx I j hj)).atLevel (s + 1))
        else 0).coeff m := scalarSumCoeff Finset.univ _ m
    change ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m =
      (r : ℂ) * ((∑ j : Fin n, _ : SobolevScalar n s)).coeff m
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · rw [dite_eq_left hj, dite_eq_left hj]
      change ((-wedgeSign j I.val) • partialDeriv n j s (s + 1) (by linarith)
        (r • (η (insertIdx I j hj)).atLevel (s + 1))).coeff m = _
      rw [map_smul, smul_comm, SobolevScalar.smul_coeff]
    · simp [hj]

/-- Predecessor smooth-form space (`FlatZeroSpace` at `k = 0`). -/
abbrev smoothDegPred (n : ℕ) (k : Fin (n + 1)) : Type :=
  match k with
  | ⟨0, _⟩ => FlatZeroSpace
  | ⟨i + 1, _⟩ => AllSobolevForm n i

instance instAddCommGroupSmoothDegPred (n : ℕ) (k : Fin (n + 1)) :
    AddCommGroup (smoothDegPred n k) :=
  match k with
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup FlatZeroSpace)
  | ⟨i + 1, _⟩ => inferInstanceAs (AddCommGroup (AllSobolevForm n i))

instance instModuleSmoothDegPred (n : ℕ) (k : Fin (n + 1)) :
    Module ℝ (smoothDegPred n k) :=
  match k with
  | ⟨0, _⟩ => inferInstanceAs (Module ℝ FlatZeroSpace)
  | ⟨i + 1, _⟩ => inferInstanceAs (Module ℝ (AllSobolevForm n i))

/-- Incoming smooth differential (`0` at `k = 0`). -/
def smoothDIn (n : ℕ) (k : Fin (n + 1)) :
    smoothDegPred n k →ₗ[ℝ] AllSobolevForm n k.1 :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨i + 1, _⟩ => smoothD n i

/-- Smooth de Rham cohomology `ker d_k / im d_{k-1}` on `𝕋ⁿ`. -/
abbrev SmoothDeRham (n : ℕ) (k : Fin (n + 1)) : Type :=
  LinearMap.ker (smoothD n k.1) ⧸
    (LinearMap.range (smoothDIn n k)).comap (LinearMap.ker (smoothD n k.1)).subtype

/-- Smooth Green's operator on `AllSobolevForm n k`. -/
def smoothGreen (n k : ℕ) (ω : AllSobolevForm n k) : AllSobolevForm n k :=
  fun I =>
    { atLevel := fun s =>
        sobolevEmbed (by linarith : s ≤ s + 2) (scalarGreenFlat n s ((ω I).atLevel s))
      compat := fun {s t} hst => by
        ext m
        have hc := congrArg (fun u => u.coeff m) ((ω I).compat hst)
        rw [sobolevEmbed_coeff] at hc
        rw [sobolevEmbed_coeff, sobolevEmbed_coeff, sobolevEmbed_coeff,
          scalarGreenFlat_coeff, scalarGreenFlat_coeff, hc] }

theorem smoothGreen_coeff {n k : ℕ} (ω : AllSobolevForm n k) (I : FormIdx n k)
    (s : ℝ) (m : Freq n) :
    ((smoothGreen n k ω I).atLevel s).coeff m =
      (if m = 0 then (0 : ℂ) else (((1 / ((2 * Real.pi) ^ 2 * freqNormSq m) : ℝ) : ℂ))) *
        ((ω I).atLevel s).coeff m := by
  change (sobolevEmbed (by linarith : s ≤ s + 2)
    (scalarGreenFlat n s ((ω I).atLevel s))).coeff m = _
  rw [sobolevEmbed_coeff, scalarGreenFlat_coeff]
  by_cases hm0 : m = 0 <;> simp [hm0]

/-- Smooth harmonic projection onto constant `k`-forms. -/
def smoothHarmProj (n k : ℕ) (ω : AllSobolevForm n k) : AllSobolevForm n k :=
  fun I =>
    { atLevel := fun s => SobolevScalar.constCLM n s (SobolevScalar.meanCLM n s ((ω I).atLevel s))
      compat := fun {s t} hst => by
        ext m
        have hc0 := congrArg (fun u => u.coeff 0) ((ω I).compat hst)
        rw [sobolevEmbed_coeff] at hc0
        by_cases hm0 : m = 0
        · subst hm0
          simp [sobolevEmbed_coeff, SobolevScalar.meanCLM, hc0]
        · simp [sobolevEmbed_coeff, hm0] }

/-- Helper for the `d d* G ω` term in the smooth Hodge decomposition (`0` at degree `0`). -/
def smoothDDstarGreen (n : ℕ) : ∀ (k : ℕ), AllSobolevForm n k → AllSobolevForm n k
  | 0, _ => 0
  | k' + 1, ω => smoothD n k' (smoothCodiff n k' (smoothGreen n (k' + 1) ω))

theorem smoothHodge_decomp (n k : ℕ) (ω : AllSobolevForm n k) :
    ∃ (h : AllSobolevForm n k) (α : AllSobolevForm n k) (β : AllSobolevForm n (k + 1)),
      ω = h + smoothDDstarGreen n k ω +
        smoothCodiff n k (smoothD n k (smoothGreen n k ω)) ∧
      h = smoothHarmProj n k ω ∧
      α = smoothGreen n k ω ∧
      β = smoothD n k (smoothGreen n k ω) := by
  refine ⟨smoothHarmProj n k ω, smoothGreen n k ω, smoothD n k (smoothGreen n k ω), ?_,
    rfl, rfl, rfl⟩
  have hcomp_eq : ∀ (I : FormIdx n k) (s : ℝ) (m : Freq n),
      ((flatLaplacian n k s (flatGreenForm n k s
        (WithLp.toLp 2 fun I' => (ω I').atLevel s))).ofLp I).coeff m =
      ((ω I).atLevel s).coeff m - ((smoothHarmProj n k ω I).atLevel s).coeff m := fun I s m => by
    rw [flatLaplacian_comp_green]; rfl
  have hG_at : ∀ (I' : FormIdx n k) (s t : ℝ) (m : Freq n),
      ((smoothGreen n k ω I').atLevel t).coeff m =
      (scalarGreenFlat n s ((ω I').atLevel s)).coeff m := fun I' s t m => by
    rw [smoothGreen_coeff, scalarGreenFlat_coeff]
    have h0 : ((ω I').atLevel t).coeff m = ((ω I').atLevel s).coeff m := by
      by_cases hst : s ≤ t
      · have hc := congrArg (fun u => u.coeff m) ((ω I').compat hst)
        rw [sobolevEmbed_coeff] at hc; exact hc
      · have hc := congrArg (fun u => u.coeff m) ((ω I').compat (le_of_not_ge hst))
        rw [sobolevEmbed_coeff] at hc; exact hc.symm
    rw [h0]; by_cases hm0 : m = 0 <;> simp [hm0]
  have hsd_at : ∀ {j : ℕ} (η : AllSobolevForm n j) (J : FormIdx n (j + 1)) (s : ℝ) (m : Freq n),
      ((smoothD n j η J).atLevel s).coeff m =
      ((flatD n j s (s + 1) (by linarith)
        (WithLp.toLp 2 fun I' => (η I').atLevel (s + 1))).ofLp J).coeff m := fun η J s m => by
    rw [flatD_apply]; rfl
  have hsc_at : ∀ {j : ℕ} (η : AllSobolevForm n (j + 1)) (I : FormIdx n j) (s : ℝ) (m : Freq n),
      ((smoothCodiff n j η I).atLevel s).coeff m =
      ((flatCodiff n j s (s + 1) (by linarith)
        (WithLp.toLp 2 fun J' => (η J').atLevel (s + 1))).ofLp I).coeff m := fun η I s m => by
    rw [flatCodiff_apply]; rfl
  cases k with
  | zero =>
    funext I; ext s m
    have hL : ((flatLaplacian n 0 s (flatGreenForm n 0 s
        (WithLp.toLp 2 fun I' => (ω I').atLevel s))).ofLp I).coeff m =
        ((smoothCodiff n 0 (smoothD n 0 (smoothGreen n 0 ω)) I).atLevel s).coeff m := by
      rw [hsc_at]
      change ((flatCodiff n 0 s (s + 1) (by linarith)
        (flatD n 0 (s + 1) (s + 2) (by linarith)
          (flatGreenForm n 0 s (WithLp.toLp 2 fun I' => (ω I').atLevel s)))).ofLp I).coeff m = _
      rw [flatCodiff_apply, flatCodiff_apply, scalarSumCoeff, scalarSumCoeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ I.val
      · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff,
          SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff,
          hsd_at, flatD_apply, flatD_apply, scalarSumCoeff, scalarSumCoeff]
        congr 2; refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hr
        · rw [SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
            partialDeriv_coeff, partialDeriv_coeff]
          congr 2
          rw [flatGreenForm, sobolevFormMap_apply]
          exact (hG_at _ s (s + 1 + 1) m).symm
        · rfl
      · simp [hj]
    have h1 := hcomp_eq I s m
    rw [hL] at h1
    change ((ω I).atLevel s).coeff m =
      ((smoothHarmProj n 0 ω I).atLevel s).coeff m + 0 +
      ((smoothCodiff n 0 (smoothD n 0 (smoothGreen n 0 ω)) I).atLevel s).coeff m
    linear_combination -h1
  | succ k' =>
    funext I; ext s m
    have hL : ((flatLaplacian n (k' + 1) s (flatGreenForm n (k' + 1) s
        (WithLp.toLp 2 fun I' => (ω I').atLevel s))).ofLp I).coeff m =
        ((smoothD n k' (smoothCodiff n k' (smoothGreen n (k' + 1) ω)) I).atLevel s).coeff m +
        ((smoothCodiff n (k' + 1) (smoothD n (k' + 1)
          (smoothGreen n (k' + 1) ω)) I).atLevel s).coeff m := by
      change ((flatD n k' s (s + 1) (by linarith)
          (flatCodiff n k' (s + 1) (s + 2) (by linarith)
            (flatGreenForm n (k' + 1) s (WithLp.toLp 2 fun I' => (ω I').atLevel s)))).ofLp
            I).coeff m +
        ((flatCodiff n (k' + 1) s (s + 1) (by linarith)
          (flatD n (k' + 1) (s + 1) (s + 2) (by linarith)
            (flatGreenForm n (k' + 1) s (WithLp.toLp 2 fun I' => (ω I').atLevel s)))).ofLp
            I).coeff m = _
      congr 1
      · rw [hsd_at, flatD_apply, flatD_apply, scalarSumCoeff, scalarSumCoeff]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ I.val
        · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff,
            SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff,
            hsc_at, flatCodiff_apply, flatCodiff_apply, scalarSumCoeff, scalarSumCoeff]
          congr 2; refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs with hr
          · rfl
          · rw [SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
              partialDeriv_coeff, partialDeriv_coeff]
            congr 2
            rw [flatGreenForm, sobolevFormMap_apply]
            exact (hG_at _ s (s + 1 + 1) m).symm
        · simp [hj]
      · rw [hsc_at, flatCodiff_apply, flatCodiff_apply, scalarSumCoeff, scalarSumCoeff]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ I.val
        · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff,
            SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff,
            hsd_at, flatD_apply, flatD_apply, scalarSumCoeff, scalarSumCoeff]
          congr 2; refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs with hr
          · rw [SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
              partialDeriv_coeff, partialDeriv_coeff]
            congr 2
            rw [flatGreenForm, sobolevFormMap_apply]
            exact (hG_at _ s (s + 1 + 1) m).symm
          · rfl
        · simp [hj]
    have h1 := hcomp_eq I s m
    rw [hL] at h1
    change ((ω I).atLevel s).coeff m =
      ((smoothHarmProj n (k' + 1) ω I).atLevel s).coeff m +
      ((smoothD n k' (smoothCodiff n k' (smoothGreen n (k' + 1) ω)) I).atLevel s).coeff m +
      ((smoothCodiff n (k' + 1) (smoothD n (k' + 1)
        (smoothGreen n (k' + 1) ω)) I).atLevel s).coeff m
    linear_combination -h1

/-- Canonical linear isomorphism `SmoothDeRham n k ≃ₗ[ℝ] (flatSegment n k).harmonic`. -/
def smoothDeRhamEquivFlatHarmonic (n : ℕ) (k : Fin (n + 1)) :
    SmoothDeRham n k ≃ₗ[ℝ] (flatSegment n k).harmonic :=
  let toHarm : LinearMap.ker (smoothD n k.1) →ₗ[ℝ] (flatSegment n k).harmonic :=
    { toFun := fun ω =>
        (flatHarmonicEquivExtForm n k).symm
          ((extBasis n k.1).repr.symm (WithLp.toLp 2 fun I => (((ω.1 I).atLevel 0).coeff 0).re))
      map_add' := fun ω η => by
        rw [← map_add]; congr 1
        apply (extBasis n k.1).repr.injective; ext I
        simp only [map_add, LinearIsometryEquiv.apply_symm_apply,
          WithLp.ofLp_add, Pi.add_apply]
        change (((ω.1 I).atLevel 0).coeff 0 + ((η.1 I).atLevel 0).coeff 0).re =
          (((ω.1 I).atLevel 0).coeff 0).re + (((η.1 I).atLevel 0).coeff 0).re
        exact Complex.add_re _ _
      map_smul' := fun r ω => by
        rw [← map_smul]; congr 1
        apply (extBasis n k.1).repr.injective; ext I
        simp only [map_smul, RingHom.id_apply, LinearIsometryEquiv.apply_symm_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        change ((r : ℂ) * ((ω.1 I).atLevel 0).coeff 0).re = r * (((ω.1 I).atLevel 0).coeff 0).re
        simp }
  have hker : LinearMap.ker toHarm =
      (LinearMap.range (smoothDIn n k)).comap (LinearMap.ker (smoothD n k.1)).subtype := by
    ext ω
    constructor
    · intro hω
      have hmean0 : ∀ I : FormIdx n k.1, ((ω.1 I).atLevel 0).coeff 0 = 0 := fun I => by
        have h1 : toHarm ω = 0 := LinearMap.mem_ker.mp hω
        have h2 := congrArg
          (fun h : (flatSegment n k).harmonic => (extBasis n k.1).repr
            (flatHarmonicEquivExtForm n k h) I) h1
        have hre : (((ω.1 I).atLevel 0).coeff 0).re = 0 := by
          have hl : flatHarmonicEquivExtForm n k (toHarm ω) =
              (extBasis n k.1).repr.symm
                (WithLp.toLp 2 fun I' => (((ω.1 I').atLevel 0).coeff 0).re) :=
            (flatHarmonicEquivExtForm n k).apply_symm_apply _
          have hr : flatHarmonicEquivExtForm n k 0 = 0 :=
            (flatHarmonicEquivExtForm n k).map_zero
          rw [hl, hr, LinearIsometryEquiv.apply_symm_apply, map_zero] at h2
          exact h2
        have him : (((ω.1 I).atLevel 0).coeff 0).im = 0 := by
          have hh : starRingEnd ℂ (((ω.1 I).atLevel 0).coeff 0) = ((ω.1 I).atLevel 0).coeff 0 := by
            simpa using (((ω.1 I).atLevel 0).herm 0).symm
          have := congrArg Complex.im hh
          simp only [Complex.conj_im] at this; linarith
        exact Complex.ext hre him
      have hP0 : smoothHarmProj n k.1 ω.1 = 0 := by
        funext I; ext s m
        by_cases hm0 : m = 0
        · subst hm0
          have h0 : ((ω.1 I).atLevel s).coeff 0 = ((ω.1 I).atLevel 0).coeff 0 := by
            by_cases hs : 0 ≤ s
            · have hc := congrArg (fun u => u.coeff 0) ((ω.1 I).compat hs)
              rw [sobolevEmbed_coeff] at hc; exact hc
            · have hc := congrArg (fun u => u.coeff 0) ((ω.1 I).compat (le_of_not_ge hs))
              rw [sobolevEmbed_coeff] at hc; exact hc.symm
          simp [smoothHarmProj, SobolevScalar.meanCLM, h0, hmean0 I]; rfl
        · simp [smoothHarmProj, hm0]; rfl
      obtain ⟨_, _, _, hdec, hPeq, _, _⟩ := smoothHodge_decomp n k.1 ω.1
      have hd_zero : smoothD n k.1 (smoothGreen n k.1 ω.1) = 0 := by
        funext J; ext s m
        have h0 : ((smoothD n k.1 ω.1 J).atLevel s).coeff m = 0 :=
          congrArg (fun f => ((f J).atLevel s).coeff m) (LinearMap.mem_ker.mp ω.2)
        have hsc : ∀ I' : FormIdx n k.1,
            ((smoothGreen n k.1 ω.1 I').atLevel (s + 1)).coeff m =
              (if m = 0 then (0 : ℂ) else (((1 / ((2 * Real.pi) ^ 2 * freqNormSq m) : ℝ) : ℂ))) *
                ((ω.1 I').atLevel (s + 1)).coeff m := fun I' =>
          smoothGreen_coeff ω.1 I' (s + 1) m
        have hmul : ((smoothD n k.1 (smoothGreen n k.1 ω.1) J).atLevel s).coeff m =
            (if m = 0 then (0 : ℂ) else (((1 / ((2 * Real.pi) ^ 2 * freqNormSq m) : ℝ) : ℂ))) *
              ((smoothD n k.1 ω.1 J).atLevel s).coeff m := by
          simp only [smoothD, LinearMap.coe_mk, AddHom.coe_mk]
          rw [scalarSumCoeff, scalarSumCoeff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ J.val
          · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff,
              SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff, hsc]; ring
          · simp [hj]
        rw [hmul, h0, mul_zero]; rfl
      rw [hPeq, hP0, hd_zero, map_zero, zero_add, add_zero] at hdec
      rcases k with ⟨km, hkm⟩
      cases km with
      | zero => exact ⟨0, by change (0 : AllSobolevForm n 0) = ω.1; exact hdec.symm⟩
      | succ k' => exact ⟨smoothCodiff n k' (smoothGreen n (k' + 1) ω.1), hdec.symm⟩
    · rintro ⟨β, hβ⟩
      refine LinearMap.mem_ker.mpr ?_
      change toHarm ω = 0
      apply (flatHarmonicEquivExtForm n k).injective
      apply (extBasis n k.1).repr.injective; ext I
      have hl : flatHarmonicEquivExtForm n k (toHarm ω) =
          (extBasis n k.1).repr.symm
            (WithLp.toLp 2 fun I' => (((ω.1 I').atLevel 0).coeff 0).re) :=
        (flatHarmonicEquivExtForm n k).apply_symm_apply _
      have hr : flatHarmonicEquivExtForm n k 0 = 0 :=
        (flatHarmonicEquivExtForm n k).map_zero
      rw [hl, hr, LinearIsometryEquiv.apply_symm_apply, map_zero]
      have hω_eq : ω.1 = smoothDIn n k β := hβ.symm
      rw [hω_eq]
      rcases k with ⟨km, hkm⟩
      cases km with
      | zero => simp [smoothDIn]; rfl
      | succ k' =>
        simp only [smoothDIn, smoothD, LinearMap.coe_mk, AddHom.coe_mk]
        have hz : (∑ j : Fin n, if hj : j ∈ I.val then
            wedgeSign j (I.val.erase j) • partialDeriv n j 0 (0 + 1) (by linarith)
              ((β (eraseIdx I j hj)).atLevel (0 + 1)) else 0).coeff 0 = 0 := by
          rw [scalarSumCoeff]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ I.val
          · rw [dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff]; simp
          · simp [hj]
        exact (congrArg Complex.re hz).trans Complex.zero_re
  have hsurj : Function.Surjective toHarm := fun h => by
    let α := flatHarmonicEquivExtForm n k h
    let ω : AllSobolevForm n k.1 := fun I =>
      { atLevel := fun s => SobolevScalar.constCLM n s ((extBasis n k.1).repr α I)
        compat := fun _ => by ext m; by_cases hm0 : m = 0 <;> simp [sobolevEmbed_coeff, hm0] }
    have hω_cl : ω ∈ LinearMap.ker (smoothD n k.1) := by
      refine LinearMap.mem_ker.mpr ?_
      funext J; ext s m
      simp only [smoothD, LinearMap.coe_mk, AddHom.coe_mk, scalarSumCoeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ J.val
      · rw [dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · simp [ω, hm0]
      · simp [hj]
    refine ⟨⟨ω, hω_cl⟩, ?_⟩
    apply (flatHarmonicEquivExtForm n k).injective
    apply (extBasis n k.1).repr.injective; ext I
    simp [toHarm, ω, α]
  (Submodule.quotEquivOfEq _ _ hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective toHarm hsurj)

/-- Explicit instantiation of Core Theorem 0.3b (compact-resolvent eigenbasis, explicit functional
calculus, domain identity, and quadratic estimate) for the flat torus Hodge–Dirac operator. -/
theorem flatDirac_spectral_functional_calculus (n : ℕ) :
    ∃ (ι : Type) (_ : Countable ι)
      (b : HilbertBasis ι ℝ (flatGradedComplex n).TotalSpace) (μ : ι → ℝ),
      (∀ j, ∃ hj : b j ∈ (diracOp (flatGradedComplex n).extDeriv).domain,
        diracOp (flatGradedComplex n).extDeriv ⟨b j, hj⟩ = μ j • b j) ∧
      (∀ M : ℝ, Set.Finite {j : ι | |μ j| ≤ M}) ∧
      (∀ (t : ℝ), funcCalc b μ (fun x => (1 + t ^ 2 * x ^ 2)⁻¹) 1 zero_le_one
        (fun x => by
          rw [abs_of_pos (by positivity : (0 : ℝ) < (1 + t ^ 2 * x ^ 2)⁻¹)]
          exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg (sq_nonneg t) (sq_nonneg x)])) =
        resolventSq (flatGradedComplex n).extDeriv (flatGradedComplex_extDeriv_dense n)
          (flatGradedComplex n).extDeriv_closed (flatGradedComplex n).extDeriv_nilpotent t) ∧
      (∀ (t : ℝ), funcCalc b μ (fun x => (t * x) / (1 + t ^ 2 * x ^ 2)) (1 / 2)
        (by norm_num)
        (fun x => by
          have hpos : 0 < 1 + t ^ 2 * x ^ 2 := by positivity
          rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
          nlinarith [sq_nonneg (|t * x| - 1), sq_abs (t * x)]) =
        diracResDeriv (flatGradedComplex n).extDeriv (flatGradedComplex_extDeriv_dense n)
          (flatGradedComplex n).extDeriv_closed (flatGradedComplex n).extDeriv_nilpotent t) ∧
      (∀ u : (flatGradedComplex n).TotalSpace,
        u ∈ (diracOp (flatGradedComplex n).extDeriv).domain ↔
          Summable (fun j => (μ j * b.repr u j) ^ 2)) ∧
      (∀ (u : (diracOp (flatGradedComplex n).extDeriv).domain),
        ‖diracOp (flatGradedComplex n).extDeriv u‖ ^ 2 = ∑' j, (μ j * b.repr u.1 j) ^ 2) ∧
      (∀ u : (flatGradedComplex n).TotalSpace,
        u ∈ (kerSub (diracOp (flatGradedComplex n).extDeriv))ᗮ →
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal
              (‖diracResDeriv (flatGradedComplex n).extDeriv (flatGradedComplex_extDeriv_dense n)
                (flatGradedComplex n).extDeriv_closed (flatGradedComplex n).extDeriv_nilpotent
                t u‖ ^ 2 / t) =
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖u‖ ^ 2)) :=
  thm_hodge_dirac_spectral_functional_calculus
    (flatGradedComplex_extDeriv_dense n)
    (flatGradedComplex n).extDeriv_closed
    (flatGradedComplex n).extDeriv_nilpotent
    (flatDirac_compact n)

/-- **Theorem 2.3 (Flat Torus Hodge–Dirac Theory, Spectral Calculus, and de Rham Cohomology)**:
instantiates Part 0 Theorems 0.1b, 0.2, 0.3a, and 0.3b on `𝕋ⁿ`, proves harmonic equivalence
`harmonic ≃ₗᵢ[ℝ] ExtForm n k`, Betti numbers `dim H^k = n.choose k`, vanishing Euler
characteristic for `n ≥ 1`, canonical cohomology chain
`SmoothDeRham n k ≃ₗ[ℝ] Cohomology ≃ₗ[ℝ] harmonic ≃ₗᵢ[ℝ] ExtForm n k`, and Poincaré duality. -/
theorem thm_flat_hodge_dirac_cohomology (n : ℕ) :
    (∀ k : Fin (n + 1),
      Nonempty ((flatSegment n k).DomBoth ≃ₗᵢ[ℝ] SobolevForm n k.1 1) ∧
      IsCompactOperator (HilbertComplexAt.DomBoth.incl (flatSegment n k)) ∧
      FiniteDimensional ℝ (flatSegment n k).harmonic ∧
      IsClosed ((flatSegment n k).im₀ : Set (L2Form n k.1)) ∧
      IsClosed (rangeSub (flatSegment n k).d₁ : Set (L2Form n (k.1 + 1))) ∧
      (∃ C_stab : ℝ, 0 < C_stab ∧ ∀ f : L2Form n k.1,
        ∃! sol : GraphSpace (flatSegment n k).d₀ ×
            GraphSpace (flatSegment n k).d₁ × (flatSegment n k).harmonic,
          (flatSegment n k).IsMixedHodgeSolution f sol.1 sol.2.1 sol.2.2 ∧
          ‖sol.1‖ + ‖sol.2.1‖ + ‖sol.2.2.1‖ ≤ C_stab * ‖f‖) ∧
      Nonempty (SmoothDeRham n k ≃ₗ[ℝ] (flatSegment n k).Cohomology) ∧
      Nonempty ((flatSegment n k).Cohomology ≃ₗ[ℝ] (flatSegment n k).harmonic) ∧
      Nonempty ((flatSegment n k).harmonic ≃ₗᵢ[ℝ] ExtForm n k.1) ∧
      Module.finrank ℝ (flatSegment n k).harmonic = n.choose k.1 ∧
      Nonempty ((flatSegment n k).harmonic ≃ₗᵢ[ℝ]
        (flatSegment n ⟨n - k.1, by omega⟩).harmonic)) ∧
    (1 ≤ n → ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (flatSegment n k).harmonic : ℤ) = 0) ∧
    (IsSelfAdjoint (diracOp (flatGradedComplex n).extDeriv) ∧
      IsCompactOperator (GraphSpace.incl (diracOp (flatGradedComplex n).extDeriv))) := by
  refine ⟨fun k => ?_, fun hn => euler_flatComplex hn, ?_⟩
  · have hcomp := flatSegment_compact n k
    have h01b := (flatSegment n k).thm_compactness_fredholm_resolvent hcomp
    have h01a := (flatSegment n k).thm_closed_range_hodge h01b.2.1 h01b.2.2.1
    have h02 := (flatSegment n k).thm_mixed_hodge_well_posed h01b.2.1 h01b.2.2.1
    obtain ⟨ec⟩ := h01a.2.2.2.1
    exact ⟨⟨flatDomBothEquivH1 n k⟩, hcomp, h01b.1, h01b.2.1, h01b.2.2.1, h02,
      ⟨(smoothDeRhamEquivFlatHarmonic n k).trans ec⟩,
      ⟨ec.symm⟩,
      ⟨flatHarmonicEquivExtForm n k⟩,
      finrank_flatHarmonic n k,
      ⟨flatHarmonicStar n k⟩⟩
  · exact ⟨diracOp_isSelfAdjoint (flatGradedComplex_extDeriv_dense n)
      (flatGradedComplex n).extDeriv_closed (flatGradedComplex n).extDeriv_nilpotent,
      flatDirac_compact n⟩

end BotgeAnalysis2Lean.Flat
