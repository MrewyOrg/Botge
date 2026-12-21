/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.FlatCalculus
public import BotgeAnalysis2Lean.Core.HodgeDirac
public import BotgeAnalysis2Lean.Core.MixedHodge

/-!
# Flat torus Hodge–Dirac operator and graded Hilbert complex

Constructs the unbounded Fourier exterior derivative `flatDOp` and the graded Hilbert complex
`flatGradedComplex` on `L²(𝕋ⁿ; Λ^\bullet)` backing Theorem 2.3:

* `scalarSumCoeff` and `constCLM_coeff`: helper coefficient lemmas for `SobolevScalar`.
* `flatDSymbol`, `flatCodiffSymbol`, `flatSymbol_adjoint_pair`, and `flatSymbol_clifford_norm_sq`.
* `l2Scalar_inner_eq_tsum`, `modeScalar`, and `modeForm`: Parseval and single-mode test forms.
* `flatDOp`, `flatDOp_dense`, `flatDOp_isClosed`, `flatDOp_comp_zero`, and `flatDOp_adjoint_iff`.
* `flatSegment`, `flatDomBothEquivH1`, `flatSegment_compact`, `flatGradedComplex`, and
  `flatDirac_compact`: boundary-safe segments and compactness of both `DomBoth.incl` and
  `GraphSpace.incl D`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators ENNReal
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Flat

open BotgeAnalysis2Lean.Core

/-! ### Helper coefficient lemmas for `SobolevScalar` -/

/-- Fourier coefficient of a finite sum of `SobolevScalar` elements. -/
theorem scalarSumCoeff {ι : Type*} {n : ℕ} {s : ℝ} (F : Finset ι)
    (f : ι → SobolevScalar n s) (m : Freq n) :
    (∑ i ∈ F, f i).coeff m = ∑ i ∈ F, (f i).coeff m := by
  classical
  induction F using Finset.induction with
  | empty => simp [SobolevScalar.zero_coeff]
  | @insert a F' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SobolevScalar.add_coeff, ih]

/-- Fourier coefficient of a constant scalar embedded via `SobolevScalar.constCLM`. -/
@[simp]
theorem constCLM_coeff {n : ℕ} {s : ℝ} (r : ℝ) (m : Freq n) :
    (SobolevScalar.constCLM n s r).coeff m = if m = 0 then (r : ℂ) else 0 := by
  simp [SobolevScalar.constCLM]

/-! ### Fourier symbols of `d` and `d*` -/

/-- Complex Fourier symbol of the exterior derivative `d` at frequency `m : Freq n`. -/
def flatDSymbol (n k : ℕ) (m : Freq n) (c : FormIdx n k → ℂ) (J : FormIdx n (k + 1)) : ℂ :=
  ∑ j : Fin n, if hj : j ∈ J.val then
    ((wedgeSign j (J.val.erase j) * (2 * Real.pi * (m j : ℝ)) : ℝ) : ℂ) * Complex.I *
      c (eraseIdx J j hj)
  else 0

/-- Complex Fourier symbol of the codifferential `d*` at frequency `m : Freq n`. -/
def flatCodiffSymbol (n k : ℕ) (m : Freq n) (c : FormIdx n (k + 1) → ℂ) (I : FormIdx n k) : ℂ :=
  ∑ j : Fin n, if hj : j ∉ I.val then
    ((-wedgeSign j I.val * (2 * Real.pi * (m j : ℝ)) : ℝ) : ℂ) * Complex.I *
      c (insertIdx I j hj)
  else 0

theorem flatDSymbol_add (n k : ℕ) (m : Freq n) (c₁ c₂ : FormIdx n k → ℂ)
    (J : FormIdx n (k + 1)) :
    flatDSymbol n k m (fun I => c₁ I + c₂ I) J =
      flatDSymbol n k m c₁ J + flatDSymbol n k m c₂ J := by
  simp only [flatDSymbol, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val <;> simp [hj, mul_add]

theorem flatDSymbol_smul (n k : ℕ) (m : Freq n) (r : ℝ) (c : FormIdx n k → ℂ)
    (J : FormIdx n (k + 1)) :
    flatDSymbol n k m (fun I => (r : ℂ) * c I) J = (r : ℂ) * flatDSymbol n k m c J := by
  simp only [flatDSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val <;> simp [hj]; ring

theorem flatDSymbol_conj (n k : ℕ) (m : Freq n) (c : Freq n → FormIdx n k → ℂ)
    (hc : ∀ r I, c (-r) I = starRingEnd ℂ (c r I)) (J : FormIdx n (k + 1)) :
    flatDSymbol n k (-m) (c (-m)) J = starRingEnd ℂ (flatDSymbol n k m (c m) J) := by
  simp only [flatDSymbol, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val
  · simp only [dite_eq_left hj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Pi.neg_apply, Int.cast_neg, hc m (eraseIdx J j hj)]
    push_cast; ring
  · simp [hj]

theorem flatCodiffSymbol_conj (n k : ℕ) (m : Freq n) (c : Freq n → FormIdx n (k + 1) → ℂ)
    (hc : ∀ r J, c (-r) J = starRingEnd ℂ (c r J)) (I : FormIdx n k) :
    flatCodiffSymbol n k (-m) (c (-m)) I = starRingEnd ℂ (flatCodiffSymbol n k m (c m) I) := by
  simp only [flatCodiffSymbol, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∉ I.val
  · simp only [dite_eq_left hj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Pi.neg_apply, Int.cast_neg, hc m (insertIdx I j hj)]
    push_cast; ring
  · simp [hj]

theorem flatDSymbol_comp_zero (n k : ℕ) (m : Freq n) (c : FormIdx n k → ℂ)
    (K : FormIdx n (k + 2)) :
    flatDSymbol n (k + 1) m (flatDSymbol n k m c) K = 0 := by
  have hrew : ∀ i : Fin n,
      (if hi : i ∈ K.val then
        ((wedgeSign i (K.val.erase i) * (2 * Real.pi * (m i : ℝ)) : ℝ) : ℂ) * Complex.I *
          flatDSymbol n k m c (eraseIdx K i hi)
      else 0) =
      ∑ j : Fin n,
        if h : i ∈ K.val ∧ j ∈ K.val ∧ i ≠ j then
          ((wedgeSign i (K.val.erase i) * wedgeSign j ((K.val.erase i).erase j) : ℝ) : ℂ) *
            (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
            c ⟨(K.val.erase i).erase j, by
              change ((K.val.erase i).erase j).card = k
              have hc : K.val.card = k + 2 := K.prop
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
                Finset.card_erase_of_mem h.1, hc]; omega⟩
        else 0 := fun i => by
    by_cases hi : i ∈ K.val
    · simp only [dite_eq_left hi, flatDSymbol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : j ∈ K.val ∧ i ≠ j
      · have hj : j ∈ (eraseIdx K i hi).val := Finset.mem_erase.mpr ⟨hij.2.symm, hij.1⟩
        rw [dite_eq_left hj, dite_eq_left ⟨hi, hij.1, hij.2⟩, eraseIdx_val]
        have hidx : eraseIdx (eraseIdx K i hi) j hj =
            ⟨(K.val.erase i).erase j, by
              change ((K.val.erase i).erase j).card = k
              have hc : K.val.card = k + 2 := K.prop
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.2.symm, hij.1⟩),
                Finset.card_erase_of_mem hi, hc]; omega⟩ := Subtype.ext (by simp [eraseIdx_val])
        rw [hidx]; push_cast; ring
      · have hj : j ∉ (eraseIdx K i hi).val := fun hm =>
          hij ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1.symm⟩
        rw [dite_eq_right hj, dite_eq_right (fun hc => hij ⟨hc.2.1, hc.2.2⟩), mul_zero]
    · rw [dite_eq_right hi]
      symm; exact Finset.sum_eq_zero fun j _ => dite_eq_right fun hc => hi hc.1
  rw [flatDSymbol]; simp_rw [hrew]
  let f : Fin n → Fin n → ℂ := fun i j =>
    if h : i ∈ K.val ∧ j ∈ K.val ∧ i ≠ j then
      ((wedgeSign i (K.val.erase i) * wedgeSign j ((K.val.erase i).erase j) : ℝ) : ℂ) *
        (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
        c ⟨(K.val.erase i).erase j, by
          change ((K.val.erase i).erase j).card = k
          have hc : K.val.card = k + 2 := K.prop
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
            Finset.card_erase_of_mem h.1, hc]; omega⟩
    else 0
  have hanti : ∀ i j : Fin n, f i j + f j i = 0 := fun i j => by
    by_cases h : i ∈ K.val ∧ j ∈ K.val ∧ i ≠ j
    · have h' : j ∈ K.val ∧ i ∈ K.val ∧ j ≠ i := ⟨h.2.1, h.1, h.2.2.symm⟩
      dsimp only [f]; rw [dite_eq_left h, dite_eq_left h']
      set S : Finset (Fin n) := (K.val.erase i).erase j
      have hcomm : (K.val.erase j).erase i = S := Finset.erase_right_comm
      have hiS : i ∉ S := by simp [S]
      have hjS : j ∉ S := by simp [S]
      have hKi : K.val.erase i = insert j S :=
        (Finset.insert_erase (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)).symm
      have hKj : K.val.erase j = insert i S := by
        rw [← hcomm]; exact (Finset.insert_erase (Finset.mem_erase.mpr ⟨h.2.2, h.1⟩)).symm
      have hsign : wedgeSign i (K.val.erase i) * wedgeSign j S +
          wedgeSign j (K.val.erase j) * wedgeSign i S = 0 := by
        rw [hKi, hKj, add_comm]
        linarith [wedgeSign_anticomm h.2.2 hiS hjS]
      have hidx : (⟨(K.val.erase j).erase i, by
            change ((K.val.erase j).erase i).card = k
            have hc : K.val.card = k + 2 := K.prop
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h'.2.2.symm, h'.2.1⟩),
              Finset.card_erase_of_mem h'.1, hc]; omega⟩ : FormIdx n k) =
          ⟨S, by
            change S.card = k
            have hc : K.val.card = k + 2 := K.prop
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
              Finset.card_erase_of_mem h.1, hc]; omega⟩ := Subtype.ext hcomm
      simp_rw [hidx, hcomm]
      have hfac : ((wedgeSign i (K.val.erase i) * wedgeSign j S +
            wedgeSign j (K.val.erase j) * wedgeSign i S : ℝ) : ℂ) = 0 := by
        rw [hsign, Complex.ofReal_zero]
      calc _ = ((wedgeSign i (K.val.erase i) * wedgeSign j S +
              wedgeSign j (K.val.erase j) * wedgeSign i S : ℝ) : ℂ) *
            (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) * c ⟨S, _⟩ := by push_cast; ring
        _ = 0 := by rw [hfac]; ring
    · have h' : ¬(j ∈ K.val ∧ i ∈ K.val ∧ j ≠ i) := fun hc => h ⟨hc.2.1, hc.1, hc.2.2.symm⟩
      dsimp only [f]; rw [dite_eq_right h, dite_eq_right h', add_zero]
  have h2 : (2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, f i j = 0 := by
    calc (2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, f i j
        = ∑ i : Fin n, ∑ j : Fin n, f i j + ∑ i : Fin n, ∑ j : Fin n, f j i := by
          rw [Finset.sum_comm (f := fun i j => f j i)]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) := by simp_rw [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hanti i j
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Pointwise Hermitian inner-product duality of `flatDSymbol` and `flatCodiffSymbol`. -/
theorem flatSymbol_adjoint_pair (n k : ℕ) (m : Freq n)
    (c : FormIdx n k → ℂ) (d : FormIdx n (k + 1) → ℂ) :
    ∑ J : FormIdx n (k + 1), (flatDSymbol n k m c J * starRingEnd ℂ (d J)).re =
    ∑ I : FormIdx n k, (c I * starRingEnd ℂ (flatCodiffSymbol n k m d I)).re := by
  simp only [flatDSymbol, flatCodiffSymbol, Finset.sum_mul, map_sum, Finset.mul_sum,
    Complex.re_sum]
  rw [Finset.sum_comm (f := fun (J : FormIdx n (k + 1)) (j : Fin n) => _),
    Finset.sum_comm (f := fun (I : FormIdx n k) (j : Fin n) => _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  let fJ : FormIdx n (k + 1) → ℝ := fun J =>
    if hj : j ∈ J.val then
      (((wedgeSign j (J.val.erase j) * (2 * Real.pi * (m j : ℝ)) : ℝ) : ℂ) * Complex.I *
        c (eraseIdx J j hj) * starRingEnd ℂ (d J)).re
    else 0
  let fI : FormIdx n k → ℝ := fun I =>
    if hj : j ∉ I.val then
      (c I * starRingEnd ℂ (((-wedgeSign j I.val * (2 * Real.pi * (m j : ℝ)) : ℝ) : ℂ) *
        Complex.I * d (insertIdx I j hj))).re
    else 0
  have hL : ∑ J : FormIdx n (k + 1),
      ((if hj : j ∈ J.val then
        ((wedgeSign j (J.val.erase j) * (2 * Real.pi * (m j : ℝ)) : ℝ) : ℂ) * Complex.I *
          c (eraseIdx J j hj)
      else 0) * starRingEnd ℂ (d J)).re = ∑ J : FormIdx n (k + 1), fJ J :=
    Finset.sum_congr rfl fun J _ => by by_cases hj : j ∈ J.val <;> simp [fJ, hj]
  have hR : ∑ I : FormIdx n k,
      (c I * starRingEnd ℂ (if hj : j ∉ I.val then
        ((-wedgeSign j I.val * (2 * Real.pi * (m j : ℝ)) : ℝ) : ℂ) * Complex.I *
          d (insertIdx I j hj)
      else 0)).re = ∑ I : FormIdx n k, fI I :=
    Finset.sum_congr rfl fun I _ => by by_cases hj : j ∉ I.val <;> simp [fI, hj]
  rw [hL, hR]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : FormIdx n (k + 1) => j ∈ J.val)
        fJ,
    Finset.sum_eq_zero (s := Finset.univ.filter fun J : FormIdx n (k + 1) => j ∉ J.val)
      (fun J hJ => dite_eq_right (Finset.mem_filter.mp hJ).2), add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : FormIdx n k => j ∉ I.val) fI,
    Finset.sum_eq_zero (s := Finset.univ.filter fun I : FormIdx n k => ¬ j ∉ I.val)
      (fun I hI => dite_eq_right (Finset.mem_filter.mp hI).2), add_zero]
  refine Finset.sum_bij (fun J hJ => eraseIdx J j (Finset.mem_filter.mp hJ).2) ?_ ?_ ?_ ?_
  · intro J _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j J.val⟩
  · intro J₁ hJ₁ J₂ hJ₂ heq
    have hv : J₁.val.erase j = J₂.val.erase j := congrArg Subtype.val heq
    apply Subtype.ext
    rw [← Finset.insert_erase (Finset.mem_filter.mp hJ₁).2,
      ← Finset.insert_erase (Finset.mem_filter.mp hJ₂).2, hv]
  · intro I hI
    have hjI : j ∉ I.val := (Finset.mem_filter.mp hI).2
    exact ⟨insertIdx I j hjI,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j I.val⟩,
      eraseIdx_insertIdx I j hjI⟩
  · intro J hJ
    have hjJ : j ∈ J.val := (Finset.mem_filter.mp hJ).2
    have hnot : j ∉ (eraseIdx J j hjJ).val := Finset.notMem_erase j J.val
    dsimp only [fJ, fI]
    rw [dite_eq_left hjJ, dite_eq_left hnot, insertIdx_eraseIdx J j hjJ, eraseIdx_val]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

/-- Mode-by-mode Clifford energy identity for `flatDSymbol` and `flatCodiffSymbol`. -/
theorem flatSymbol_clifford_norm_sq (n k : ℕ) (m : Freq n) (c : FormIdx n k → ℂ) :
    (∑ J : FormIdx n (k + 1), ‖flatDSymbol n k m c J‖ ^ 2) +
      (match k with
      | 0 => 0
      | k' + 1 => ∑ I : FormIdx n k', ‖flatCodiffSymbol n k' m c I‖ ^ 2) =
    (2 * Real.pi) ^ 2 * freqNormSq m * ∑ I : FormIdx n k, ‖c I‖ ^ 2 := by
  let ξ : Fin n → ℝ := fun j => 2 * Real.pi * (m j : ℝ)
  have hcl := clifford_freq_norm_sq n k ξ c
  have hW : ∑ J : FormIdx n (k + 1), ‖flatDSymbol n k m c J‖ ^ 2 =
      ∑ J : FormIdx n (k + 1), ‖∑ j : Fin n, if hj : j ∈ J.val then
        ((wedgeSign j (J.val.erase j) * ξ j : ℝ) : ℂ) * c (eraseIdx J j hj) else 0‖ ^ 2 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    have heq : flatDSymbol n k m c J = Complex.I * ∑ j : Fin n, if hj : j ∈ J.val then
        ((wedgeSign j (J.val.erase j) * ξ j : ℝ) : ℂ) * c (eraseIdx J j hj) else 0 := by
      rw [flatDSymbol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J.val <;> simp [hj, ξ]; ring
    rw [heq, norm_mul, Complex.norm_I, one_mul]
  have hR : (∑ j : Fin n, ξ j ^ 2) = (2 * Real.pi) ^ 2 * freqNormSq m := by
    simp only [ξ, freqNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hW, ← hR]
  cases k with
  | zero => exact hcl
  | succ k' =>
    have hI : ∑ I : FormIdx n k', ‖flatCodiffSymbol n k' m c I‖ ^ 2 =
        ∑ I : FormIdx n k', ‖∑ j : Fin n, if hj : j ∉ I.val then
          ((wedgeSign j I.val * ξ j : ℝ) : ℂ) * c (insertIdx I j hj) else 0‖ ^ 2 := by
      refine Finset.sum_congr rfl fun I _ => ?_
      have heq : flatCodiffSymbol n k' m c I = (-Complex.I) * ∑ j : Fin n, if hj : j ∉ I.val then
          ((wedgeSign j I.val * ξ j : ℝ) : ℂ) * c (insertIdx I j hj) else 0 := by
        rw [flatCodiffSymbol, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ I.val <;> simp [hj, ξ]; ring
      rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul]
    dsimp only at hcl ⊢
    rw [hI]; exact hcl

/-! ### `L²` Fourier Parseval and single-mode test forms -/

theorem l2Scalar_inner_eq_tsum {n : ℕ} (u v : SobolevScalar n 0) :
    ⟪u, v⟫ = ∑' m : Freq n, (u.coeff m * starRingEnd ℂ (v.coeff m)).re := by
  have h := SobolevScalar.inner_eq_tsum u v
  simpa [sobolevWeight_zero, one_pow, one_mul] using h

theorem l2Scalar_norm_sq_eq_tsum {n : ℕ} (u : SobolevScalar n 0) :
    ‖u‖ ^ 2 = ∑' m : Freq n, ‖u.coeff m‖ ^ 2 := by
  have h := SobolevScalar.norm_sq_eq_tsum u
  simpa [sobolevWeight_zero, one_pow, one_mul] using h

/-- Real Hermitian single-mode scalar supported at frequency `±m`. -/
def modeScalar (n : ℕ) (s : ℝ) (m : Freq n) (z : ℂ) : SobolevScalar n s where
  coeff r :=
    (if r = m then z else 0) + (if r = -m then starRingEnd ℂ z else 0)
  herm r := by
    simp only [map_add, apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj]
    have h1 : (-r = m) ↔ (r = -m) := ⟨fun h => by rw [← h, neg_neg], fun h => by rw [h, neg_neg]⟩
    have h2 : (-r = -m) ↔ (r = m) := ⟨fun h => neg_injective h, fun h => congrArg Neg.neg h⟩
    simp only [h1, h2, add_comm]
  memℓp := by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
    refine summable_of_ne_finset_zero (s := ({m, -m} : Finset (Freq n))) fun r hr => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [hr.1, hr.2]

theorem modeScalar_inner {n : ℕ} (u : SobolevScalar n 0) (m : Freq n) (z : ℂ) :
    ⟪u, modeScalar n 0 m z⟫ = 2 * (u.coeff m * starRingEnd ℂ z).re := by
  rw [l2Scalar_inner_eq_tsum]
  have hsum : ∑' r : Freq n, (u.coeff r * starRingEnd ℂ ((modeScalar n 0 m z).coeff r)).re =
      ∑ r ∈ ({m, -m} : Finset (Freq n)),
        (u.coeff r * starRingEnd ℂ ((modeScalar n 0 m z).coeff r)).re := by
    refine tsum_eq_sum fun r hr => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [modeScalar, hr.1, hr.2]
  rw [hsum]
  by_cases hm0 : m = -m
  · have hpair : ({m, -m} : Finset (Freq n)) = {m} := by rw [← hm0, Finset.pair_eq_singleton]
    rw [hpair, Finset.sum_singleton]
    have hc : (modeScalar n 0 m z).coeff m = z + starRingEnd ℂ z := by
      simp [modeScalar, ← hm0]
    rw [hc, map_add, Complex.conj_conj, mul_add, Complex.add_re]
    have hconj : (u.coeff m * z).re = (u.coeff m * starRingEnd ℂ z).re := by
      have hh : starRingEnd ℂ (u.coeff m) = u.coeff m := by
        have := u.herm m; rw [← hm0] at this; exact this.symm
      have hre := Complex.conj_re (u.coeff m * z)
      rw [map_mul, hh] at hre
      exact hre.symm
    linarith
  · rw [Finset.sum_pair hm0]
    have hne : -m ≠ m := Ne.symm hm0
    have hc1 : (modeScalar n 0 m z).coeff m = z := by simp [modeScalar, hm0]
    have hc2 : (modeScalar n 0 m z).coeff (-m) = starRingEnd ℂ z := by simp [modeScalar, hne]
    rw [hc1, hc2, Complex.conj_conj]
    have hconj : (u.coeff (-m) * z).re = (u.coeff m * starRingEnd ℂ z).re := by
      have hre := Complex.conj_re (u.coeff m * starRingEnd ℂ z)
      rw [map_mul, (u.herm m).symm, Complex.conj_conj] at hre
      exact hre
    linarith

/-- Single-component real Hermitian test `k`-form supported on frequency `±m`. -/
def modeForm (n k : ℕ) (s : ℝ) (m : Freq n) (I : FormIdx n k) (z : ℂ) : SobolevForm n k s :=
  sobolevFormSingle n k s I (modeScalar n s m z)

theorem modeForm_inner {n k : ℕ} (ω : SobolevForm n k 0) (m : Freq n) (I : FormIdx n k) (z : ℂ) :
    ⟪ω, modeForm n k 0 m I z⟫ = 2 * ((ω.ofLp I).coeff m * starRingEnd ℂ z).re := by
  rw [sobolevForm_inner_eq_sum, Finset.sum_eq_single I]
  · have hsingle : (modeForm n k 0 m I z).ofLp I = modeScalar n 0 m z := by
      simp [modeForm, sobolevFormSingle]
    rw [hsingle]; exact modeScalar_inner (ω.ofLp I) m z
  · intro J _ hJ
    have : (modeForm n k 0 m I z).ofLp J = 0 := by
      simp [modeForm, sobolevFormSingle, hJ]
    rw [this, inner_zero_right]
  · intro h; exact absurd (Finset.mem_univ I) h

/-! ### Maximal Fourier exterior derivative `flatDOp` -/

/-- Maximal Fourier exterior derivative `d : L²(𝕋ⁿ; Λ^k) →ₗ.[ℝ] L²(𝕋ⁿ; Λ^{k+1})`. -/
def flatDOp (n k : ℕ) : L2Form n k →ₗ.[ℝ] L2Form n (k + 1) where
  domain :=
    { carrier := {ω | ∀ J : FormIdx n (k + 1),
        Memℓp (fun m => flatDSymbol n k m (fun I => (ω.ofLp I).coeff m) J) 2}
      zero_mem' := fun J => by
        have hz : (fun m : Freq n =>
            flatDSymbol n k m (fun I => ((0 : L2Form n k).ofLp I).coeff m) J) = 0 := by
          ext m; simp [flatDSymbol, SobolevScalar.zero_coeff]
        rw [hz]; exact (0 : lp (fun _ : Freq n => ℂ) 2).2
      add_mem' := fun {ω η} hω hη J => by
        have heq : (fun m => flatDSymbol n k m (fun I => ((ω + η).ofLp I).coeff m) J) =
            (fun m => flatDSymbol n k m (fun I => (ω.ofLp I).coeff m) J) +
            (fun m => flatDSymbol n k m (fun I => (η.ofLp I).coeff m) J) := by
          ext m; exact flatDSymbol_add n k m _ _ J
        rw [heq]; exact (hω J).add (hη J)
      smul_mem' := fun r {ω} hω J => by
        have heq : (fun m => flatDSymbol n k m (fun I => ((r • ω).ofLp I).coeff m) J) =
            (r : ℂ) • (fun m => flatDSymbol n k m (fun I => (ω.ofLp I).coeff m) J) := by
          ext m; exact flatDSymbol_smul n k m r _ J
        rw [heq]; exact (hω J).const_smul (r : ℂ) }
  toFun :=
    { toFun := fun ω => WithLp.toLp 2 fun J =>
        { coeff := fun m => flatDSymbol n k m (fun I => (ω.1.ofLp I).coeff m) J
          herm := fun m => flatDSymbol_conj n k m (fun r I => (ω.1.ofLp I).coeff r)
            (fun r I => (ω.1.ofLp I).herm r) J
          memℓp := by
            have h := ω.2 J
            simpa [sobolevWeight_zero] using h }
      map_add' := fun ω η => by
        apply WithLp.ofLp_injective 2; funext J; ext m
        change flatDSymbol n k m (fun I => (ω.1.ofLp I).coeff m + (η.1.ofLp I).coeff m) J =
          flatDSymbol n k m (fun I => (ω.1.ofLp I).coeff m) J +
          flatDSymbol n k m (fun I => (η.1.ofLp I).coeff m) J
        exact flatDSymbol_add n k m _ _ J
      map_smul' := fun r ω => by
        apply WithLp.ofLp_injective 2; funext J; ext m
        change flatDSymbol n k m (fun I => (r : ℂ) * (ω.1.ofLp I).coeff m) J =
          (r : ℂ) * flatDSymbol n k m (fun I => (ω.1.ofLp I).coeff m) J
        exact flatDSymbol_smul n k m r _ J }

@[simp]
theorem flatDOp_apply_coeff {n k : ℕ} (ω : (flatDOp n k).domain) (J : FormIdx n (k + 1))
    (m : Freq n) :
    ((flatDOp n k ω).ofLp J).coeff m =
      flatDSymbol n k m (fun I => (ω.1.ofLp I).coeff m) J := by
  rfl

theorem flatFormEmbed_mem_flatDOp {n k : ℕ} (ω : SobolevForm n k 1) :
    flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω ∈ (flatDOp n k).domain := fun J => by
  have heq : (fun m => flatDSymbol n k m
      (fun I => ((flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω).ofLp I).coeff m) J) =
      fun m => ((flatD n k 0 1 (by norm_num) ω).ofLp J).coeff m := by
    ext m
    rw [flatD_apply, scalarSumCoeff, flatDSymbol]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
        flatFormEmbed_apply, sobolevEmbed_coeff]
      push_cast; ring
    · rw [dite_eq_right hj, dite_eq_right hj, SobolevScalar.zero_coeff]
  rw [heq]
  have h := ((flatD n k 0 1 (by norm_num) ω).ofLp J).memℓp
  simpa [sobolevWeight_zero] using h

theorem flatDOp_apply_embed {n k : ℕ} (ω : SobolevForm n k 1) :
    flatDOp n k ⟨flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω,
      flatFormEmbed_mem_flatDOp ω⟩ = flatD n k 0 1 (by norm_num) ω := by
  apply WithLp.ofLp_injective 2; funext J; ext m
  rw [flatDOp_apply_coeff, flatD_apply, scalarSumCoeff, flatDSymbol]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
      flatFormEmbed_apply, sobolevEmbed_coeff]
    push_cast; ring
  · rw [dite_eq_right hj, dite_eq_right hj, SobolevScalar.zero_coeff]

/-- `flatDOp n k` is densely defined (contains `H¹(𝕋ⁿ; Λ^k)`). -/
theorem flatDOp_dense (n k : ℕ) : Dense ((flatDOp n k).domain : Set (L2Form n k)) :=
  (flatFormEmbed_denseRange (n := n) (k := k) (by norm_num : (0 : ℝ) ≤ 1)).mono fun _ h => by
    rcases h with ⟨ω, rfl⟩
    exact flatFormEmbed_mem_flatDOp ω

theorem flatForm_coeff_continuous {n k : ℕ} (I : FormIdx n k) (m : Freq n) :
    Continuous (fun ω : L2Form n k => (ω.ofLp I).coeff m) := by
  have hlip : ∀ ω η : L2Form n k,
      ‖(ω.ofLp I).coeff m - (η.ofLp I).coeff m‖ ≤ ‖ω - η‖ := fun ω η => by
    have h1 : ‖((ω - η).ofLp I).coeff m‖ ^ 2 ≤ ‖(ω - η).ofLp I‖ ^ 2 := by
      rw [l2Scalar_norm_sq_eq_tsum]
      have hs : Summable (fun r : Freq n => ‖((ω - η).ofLp I).coeff r‖ ^ 2) :=
        (SobolevScalar.summable_weighted_norm_sq ((ω - η).ofLp I)).congr
          fun _ => by simp [sobolevWeight_zero]
      exact hs.le_tsum m fun _ _ => sq_nonneg _
    have h2 : ‖(ω - η).ofLp I‖ ≤ ‖ω - η‖ := sobolevForm_coord_norm_le (ω - η) I
    have hsub : ((ω - η).ofLp I).coeff m = (ω.ofLp I).coeff m - (η.ofLp I).coeff m := rfl
    rw [hsub] at h1
    nlinarith [norm_nonneg ((ω.ofLp I).coeff m - (η.ofLp I).coeff m),
      norm_nonneg ((ω - η).ofLp I), norm_nonneg (ω - η)]
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun ω η => ?_).continuous
  simpa [dist_eq_norm, NNReal.coe_one, one_mul] using hlip ω η

private theorem tendsto_finset_sum' {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `flatDOp n k` is a closed operator. -/
theorem flatDOp_isClosed (n k : ℕ) : (flatDOp n k).IsClosed := by
  refine IsSeqClosed.isClosed ?_
  intro seq p hseq hp
  have h1 := continuous_fst.continuousAt.tendsto.comp hp
  have h2 := continuous_snd.continuousAt.tendsto.comp hp
  have hcoeff_eq : ∀ (J : FormIdx n (k + 1)) (m : Freq n),
      flatDSymbol n k m (fun I => (p.1.ofLp I).coeff m) J = (p.2.ofLp J).coeff m := fun J m => by
    have hlhs : Tendsto (fun r => flatDSymbol n k m (fun I => ((seq r).1.ofLp I).coeff m) J)
        atTop (𝓝 (flatDSymbol n k m (fun I => (p.1.ofLp I).coeff m) J)) := by
      simp_rw [flatDSymbol]
      refine tendsto_finset_sum' _ fun j _ => ?_
      by_cases hj : j ∈ J.val
      · simp only [dite_eq_left hj]
        exact ((flatForm_coeff_continuous (eraseIdx J j hj) m).continuousAt.tendsto.comp h1)
          |>.const_mul _
      · simp [hj]
    have hrhs : Tendsto (fun r => ((seq r).2.ofLp J).coeff m)
        atTop (𝓝 ((p.2.ofLp J).coeff m)) :=
      (flatForm_coeff_continuous J m).continuousAt.tendsto.comp h2
    refine tendsto_nhds_unique hlhs (hrhs.congr fun r => ?_)
    rcases mem_graph_iff_dom.mp (hseq r) with ⟨hdom, hval⟩
    rw [← hval, flatDOp_apply_coeff]
  have hdom : p.1 ∈ (flatDOp n k).domain := fun J => by
    have heq : (fun m => flatDSymbol n k m (fun I => (p.1.ofLp I).coeff m) J) =
        fun m => (p.2.ofLp J).coeff m := funext (hcoeff_eq J)
    rw [heq]
    have h := (p.2.ofLp J).memℓp
    simpa [sobolevWeight_zero] using h
  refine mem_graph_iff_dom.mpr ⟨hdom, ?_⟩
  apply WithLp.ofLp_injective 2; funext J; ext m
  exact hcoeff_eq J m

/-- Complex property `flatDOp (k+1) ∘ flatDOp k = 0`. -/
theorem flatDOp_comp_zero (n k : ℕ) (ω : (flatDOp n k).domain) :
    ∃ hω : flatDOp n k ω ∈ (flatDOp n (k + 1)).domain,
      flatDOp n (k + 1) ⟨flatDOp n k ω, hω⟩ = 0 := by
  have hzero : ∀ K : FormIdx n (k + 2),
      (fun m => flatDSymbol n (k + 1) m (fun J => ((flatDOp n k ω).ofLp J).coeff m) K) = 0 :=
    fun K => funext fun m => by
      change flatDSymbol n (k + 1) m
        (flatDSymbol n k m (fun I => (ω.1.ofLp I).coeff m)) K = 0
      exact flatDSymbol_comp_zero n k m _ K
  have hdom : flatDOp n k ω ∈ (flatDOp n (k + 1)).domain := fun K => by
    rw [hzero K]; exact (0 : lp (fun _ : Freq n => ℂ) 2).2
  refine ⟨hdom, ?_⟩
  apply WithLp.ofLp_injective 2; funext K; ext m
  change flatDSymbol n (k + 1) m (flatDSymbol n k m (fun I => (ω.1.ofLp I).coeff m)) K = 0
  exact flatDSymbol_comp_zero n k m _ K

theorem flatDOp_adjoint_mem_of_symbol {n k : ℕ} (η : L2Form n (k + 1))
    (hη : ∀ I : FormIdx n k,
      Memℓp (fun m => flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I) 2) :
    η ∈ (flatDOp n k)†.domain ∧
    ∀ (hdom : η ∈ (flatDOp n k)†.domain) (I : FormIdx n k) (m : Freq n),
      (((flatDOp n k)† ⟨η, hdom⟩).ofLp I).coeff m =
        flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I := by
  let ζ : L2Form n k := WithLp.toLp 2 fun I =>
    { coeff := fun m => flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I
      herm := fun m => flatCodiffSymbol_conj n k m (fun r J => (η.ofLp J).coeff r)
        (fun r J => (η.ofLp J).herm r) I
      memℓp := by simpa [sobolevWeight_zero] using hη I }
  have hfa : ∀ ω : (flatDOp n k).domain, ⟪ζ, ω.1⟫ = ⟪η, flatDOp n k ω⟫ := fun ω => by
    rw [real_inner_comm ω.1 ζ, real_inner_comm (flatDOp n k ω) η,
      sobolevForm_inner_eq_sum, sobolevForm_inner_eq_sum]
    simp_rw [l2Scalar_inner_eq_tsum]
    have hs1 : ∀ I : FormIdx n k,
        Summable (fun m => ((ω.1.ofLp I).coeff m * starRingEnd ℂ ((ζ.ofLp I).coeff m)).re) :=
      fun I => by
        refine Summable.of_norm_bounded (g := fun m =>
            (1 / 2 : ℝ) * (‖(ω.1.ofLp I).coeff m‖ ^ 2 + ‖(ζ.ofLp I).coeff m‖ ^ 2)) ?_ fun m => ?_
        · exact ((SobolevScalar.summable_weighted_norm_sq (ω.1.ofLp I)).congr
            (fun _ => by simp [sobolevWeight_zero])).add
            ((SobolevScalar.summable_weighted_norm_sq (ζ.ofLp I)).congr
              (fun _ => by simp [sobolevWeight_zero])) |>.mul_left (1 / 2)
        · calc ‖((ω.1.ofLp I).coeff m * starRingEnd ℂ ((ζ.ofLp I).coeff m)).re‖
              ≤ ‖(ω.1.ofLp I).coeff m * starRingEnd ℂ ((ζ.ofLp I).coeff m)‖ :=
                Complex.abs_re_le_norm _
            _ = ‖(ω.1.ofLp I).coeff m‖ * ‖(ζ.ofLp I).coeff m‖ := by
                rw [norm_mul, Complex.norm_conj]
            _ ≤ (1 / 2 : ℝ) * (‖(ω.1.ofLp I).coeff m‖ ^ 2 + ‖(ζ.ofLp I).coeff m‖ ^ 2) := by
                nlinarith [sq_nonneg (‖(ω.1.ofLp I).coeff m‖ - ‖(ζ.ofLp I).coeff m‖)]
    have hs2 : ∀ J : FormIdx n (k + 1),
        Summable (fun m =>
          (((flatDOp n k ω).ofLp J).coeff m * starRingEnd ℂ ((η.ofLp J).coeff m)).re) :=
      fun J => by
        refine Summable.of_norm_bounded (g := fun m =>
            (1 / 2 : ℝ) * (‖((flatDOp n k ω).ofLp J).coeff m‖ ^ 2 +
              ‖(η.ofLp J).coeff m‖ ^ 2)) ?_ fun m => ?_
        · exact ((SobolevScalar.summable_weighted_norm_sq ((flatDOp n k ω).ofLp J)).congr
            (fun _ => by simp [sobolevWeight_zero])).add
            ((SobolevScalar.summable_weighted_norm_sq (η.ofLp J)).congr
              (fun _ => by simp [sobolevWeight_zero])) |>.mul_left (1 / 2)
        · calc ‖(((flatDOp n k ω).ofLp J).coeff m * starRingEnd ℂ ((η.ofLp J).coeff m)).re‖
              ≤ ‖((flatDOp n k ω).ofLp J).coeff m * starRingEnd ℂ ((η.ofLp J).coeff m)‖ :=
                Complex.abs_re_le_norm _
            _ = ‖((flatDOp n k ω).ofLp J).coeff m‖ * ‖(η.ofLp J).coeff m‖ := by
                rw [norm_mul, Complex.norm_conj]
            _ ≤ (1 / 2 : ℝ) * (‖((flatDOp n k ω).ofLp J).coeff m‖ ^ 2 +
                  ‖(η.ofLp J).coeff m‖ ^ 2) := by
                nlinarith [sq_nonneg (‖((flatDOp n k ω).ofLp J).coeff m‖ - ‖(η.ofLp J).coeff m‖)]
    rw [← Summable.tsum_finsetSum (fun I _ => hs1 I),
      ← Summable.tsum_finsetSum (fun J _ => hs2 J)]
    congr 1; funext m
    exact (flatSymbol_adjoint_pair n k m _ _).symm
  have hmem : η ∈ (flatDOp n k)†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists η ⟨ζ, hfa⟩
  refine ⟨hmem, fun hdom I m => ?_⟩
  have heq : (flatDOp n k)† ⟨η, hdom⟩ = ζ :=
    LinearPMap.adjoint_apply_eq (flatDOp_dense n k) ⟨η, hdom⟩ hfa
  rw [heq]

/-- Exact characterization of `(flatDOp n k)†` on Fourier coefficients. -/
theorem flatDOp_adjoint_iff {n k : ℕ} (η : L2Form n (k + 1)) :
    η ∈ (flatDOp n k)†.domain ↔
      ∀ I : FormIdx n k,
        Memℓp (fun m => flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I) 2 := by
  constructor
  · intro hdom
    have hcoeff : ∀ (I : FormIdx n k) (m : Freq n),
        (((flatDOp n k)† ⟨η, hdom⟩).ofLp I).coeff m =
          flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I := fun I m => by
      have hpair : ∀ z : ℂ,
          ((((flatDOp n k)† ⟨η, hdom⟩).ofLp I).coeff m * starRingEnd ℂ z).re =
            (flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I * starRingEnd ℂ z).re :=
        fun z => by
          let e : L2Form n k := modeForm n k 0 m I z
          have he_mem : e ∈ (flatDOp n k).domain := fun J => by
            refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
            refine summable_of_ne_finset_zero (s := ({m, -m} : Finset (Freq n))) fun r hr => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            have hz : flatDSymbol n k r (fun I' => (e.ofLp I').coeff r) J = 0 := by
              rw [flatDSymbol]; refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hj : j ∈ J.val
              · simp only [dite_eq_left hj, e, modeForm, sobolevFormSingle,
                  LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
                by_cases hI : eraseIdx J j hj = I
                · rw [hI, Pi.single_eq_same]; simp [modeScalar, hr.1, hr.2]
                · rw [Pi.single_eq_of_ne hI, SobolevScalar.zero_coeff, mul_zero]
              · simp [hj]
            simp [hz]
          have hfa := LinearPMap.adjoint_isFormalAdjoint (flatDOp_dense n k) ⟨η, hdom⟩ ⟨e, he_mem⟩
          have hl : ⟪(flatDOp n k)† ⟨η, hdom⟩, e⟫ =
              2 * ((((flatDOp n k)† ⟨η, hdom⟩).ofLp I).coeff m * starRingEnd ℂ z).re :=
            modeForm_inner ((flatDOp n k)† ⟨η, hdom⟩) m I z
          have hr : ⟪η, flatDOp n k ⟨e, he_mem⟩⟫ =
              2 * (flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I * starRingEnd ℂ z).re :=
            by
              rw [real_inner_comm, sobolevForm_inner_eq_sum]
              simp_rw [l2Scalar_inner_eq_tsum]
              have hsum_eq : ∀ J : FormIdx n (k + 1),
                  ∑' r : Freq n, (((flatDOp n k ⟨e, he_mem⟩).ofLp J).coeff r *
                    starRingEnd ℂ ((η.ofLp J).coeff r)).re =
                  ∑ r ∈ ({m, -m} : Finset (Freq n)),
                    (((flatDOp n k ⟨e, he_mem⟩).ofLp J).coeff r *
                      starRingEnd ℂ ((η.ofLp J).coeff r)).re := fun J => by
                refine tsum_eq_sum fun r hr => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                have hz : ((flatDOp n k ⟨e, he_mem⟩).ofLp J).coeff r = 0 := by
                  rw [flatDOp_apply_coeff, flatDSymbol]; refine Finset.sum_eq_zero fun j _ => ?_
                  by_cases hj : j ∈ J.val
                  · simp only [dite_eq_left hj, e, modeForm, sobolevFormSingle,
                      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
                      WithLp.ofLp_toLp]
                    by_cases hI : eraseIdx J j hj = I
                    · rw [hI, Pi.single_eq_same]; simp [modeScalar, hr.1, hr.2]
                    · rw [Pi.single_eq_of_ne hI, SobolevScalar.zero_coeff, mul_zero]
                  · simp [hj]
                simp [hz]
              simp_rw [hsum_eq]; rw [Finset.sum_comm]
              have hterm : ∀ r : Freq n,
                  ∑ J : FormIdx n (k + 1),
                    (((flatDOp n k ⟨e, he_mem⟩).ofLp J).coeff r *
                      starRingEnd ℂ ((η.ofLp J).coeff r)).re =
                  ∑ I' : FormIdx n k,
                    ((e.ofLp I').coeff r *
                      starRingEnd ℂ (flatCodiffSymbol n k r (fun J => (η.ofLp J).coeff r) I')).re :=
                fun r => flatSymbol_adjoint_pair n k r (fun I' => (e.ofLp I').coeff r)
                  (fun J => (η.ofLp J).coeff r)
              simp_rw [hterm]
              have hI_eq : ∀ r : Freq n,
                  ∑ I' : FormIdx n k, ((e.ofLp I').coeff r *
                    starRingEnd ℂ (flatCodiffSymbol n k r (fun J => (η.ofLp J).coeff r) I')).re =
                  ((modeScalar n 0 m z).coeff r *
                    starRingEnd ℂ (flatCodiffSymbol n k r (fun J => (η.ofLp J).coeff r) I)).re :=
                fun r => by
                  rw [Finset.sum_eq_single I]
                  · simp [e, modeForm, sobolevFormSingle]
                  · intro I' _ hI'
                    have : e.ofLp I' = 0 := by simp [e, modeForm, sobolevFormSingle, hI']
                    simp [this]
                  · intro h; exact absurd (Finset.mem_univ I) h
              simp_rw [hI_eq]
              set c0 : ℂ := flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I
              have hc_neg : flatCodiffSymbol n k (-m) (fun J => (η.ofLp J).coeff (-m)) I =
                  starRingEnd ℂ c0 :=
                flatCodiffSymbol_conj n k m (fun r J => (η.ofLp J).coeff r)
                  (fun r J => (η.ofLp J).herm r) I
              by_cases hm0 : m = -m
              · have hpair : ({m, -m} : Finset (Freq n)) = {m} := by
                  rw [← hm0, Finset.pair_eq_singleton]
                rw [hpair, Finset.sum_singleton]
                have hsc : (modeScalar n 0 m z).coeff m = z + starRingEnd ℂ z := by
                  simp [modeScalar, ← hm0]
                have hc_self : starRingEnd ℂ c0 = c0 := by rw [← hc_neg, ← hm0]
                rw [hsc, hc_self, add_mul, Complex.add_re]
                have h1 : (z * c0).re = (c0 * starRingEnd ℂ z).re := by
                  have hre := Complex.conj_re (z * c0)
                  rw [map_mul, hc_self, mul_comm] at hre
                  exact hre.symm
                have h2 : (starRingEnd ℂ z * c0).re = (c0 * starRingEnd ℂ z).re := by
                  rw [mul_comm]
                linarith
              · rw [Finset.sum_pair hm0]
                have hne : -m ≠ m := Ne.symm hm0
                have hsc1 : (modeScalar n 0 m z).coeff m = z := by simp [modeScalar, hm0]
                have hsc2 : (modeScalar n 0 m z).coeff (-m) = starRingEnd ℂ z := by
                  simp [modeScalar, hne]
                rw [hsc1, hsc2, hc_neg, Complex.conj_conj]
                have h1 : (z * starRingEnd ℂ c0).re = (c0 * starRingEnd ℂ z).re := by
                  have hre := Complex.conj_re (z * starRingEnd ℂ c0)
                  rw [map_mul, Complex.conj_conj, mul_comm] at hre
                  exact hre.symm
                have h2 : (starRingEnd ℂ z * c0).re = (c0 * starRingEnd ℂ z).re := by
                  rw [mul_comm]
                linarith
          linarith
      apply Complex.ext
      · simpa using hpair 1
      · have hi := hpair Complex.I
        simp only [Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, mul_neg] at hi
        linarith
    intro I
    have heq : (fun m => flatCodiffSymbol n k m (fun J => (η.ofLp J).coeff m) I) =
        fun m => (((flatDOp n k)† ⟨η, hdom⟩).ofLp I).coeff m := funext fun m => (hcoeff I m).symm
    rw [heq]
    have h := (((flatDOp n k)† ⟨η, hdom⟩).ofLp I).memℓp
    simpa [sobolevWeight_zero] using h
  · intro hη; exact (flatDOp_adjoint_mem_of_symbol η hη).1

theorem flatDOp_adjoint_apply_coeff {n k : ℕ} (η : (flatDOp n k)†.domain)
    (I : FormIdx n k) (m : Freq n) :
    (((flatDOp n k)† η).ofLp I).coeff m =
      flatCodiffSymbol n k m (fun J => (η.1.ofLp J).coeff m) I :=
  (flatDOp_adjoint_mem_of_symbol η.1 ((flatDOp_adjoint_iff η.1).mp η.2)).2 η.2 I m

/-! ### Boundary-safe segments `flatSegment` and graded complex `flatGradedComplex` -/

/-- Zero Hilbert space used at degree `k = 0` and `k = n` boundaries. -/
abbrev FlatZeroSpace : Type := EuclideanSpace ℝ (Fin 0)

/-- Optional degree-indexed `L²` form space: `none ↦ FlatZeroSpace`, `some k ↦ L2Form n k.1`. -/
def flatOptSpace (n : ℕ) : Option (Fin (n + 1)) → Type
  | none => FlatZeroSpace
  | some k => L2Form n k.1

instance instNormFlatOptSpace (n : ℕ) (o : Option (Fin (n + 1))) :
    NormedAddCommGroup (flatOptSpace n o) :=
  match o with
  | none => inferInstanceAs (NormedAddCommGroup FlatZeroSpace)
  | some k => inferInstanceAs (NormedAddCommGroup (L2Form n k.1))

instance instInnerFlatOptSpace (n : ℕ) (o : Option (Fin (n + 1))) :
    InnerProductSpace ℝ (flatOptSpace n o) :=
  match o with
  | none => inferInstanceAs (InnerProductSpace ℝ FlatZeroSpace)
  | some k => inferInstanceAs (InnerProductSpace ℝ (L2Form n k.1))

instance instCompleteFlatOptSpace (n : ℕ) (o : Option (Fin (n + 1))) :
    CompleteSpace (flatOptSpace n o) :=
  match o with
  | none => inferInstanceAs (CompleteSpace FlatZeroSpace)
  | some k => inferInstanceAs (CompleteSpace (L2Form n k.1))

/-- Optional predecessor degree index. -/
def flatPredIdx {n : ℕ} (k : Fin (n + 1)) : Option (Fin (n + 1)) :=
  match k with
  | ⟨0, _⟩ => none
  | ⟨i + 1, h⟩ => some ⟨i, by omega⟩

/-- Predecessor `L²` form space (`FlatZeroSpace` at `k = 0`). -/
abbrev flatDegPred (n : ℕ) (k : Fin (n + 1)) : Type := flatOptSpace n (flatPredIdx k)

/-- Incoming differential `d_{k-1} : flatDegPred n k →ₗ.[ℝ] L2Form n k.1` (`0` at `k = 0`). -/
def flatDIn (n : ℕ) (k : Fin (n + 1)) : flatDegPred n k →ₗ.[ℝ] L2Form n k.1 :=
  match k with
  | ⟨0, _⟩ => (0 : FlatZeroSpace →ₗ[ℝ] L2Form n 0).toPMap ⊤
  | ⟨i + 1, _⟩ => flatDOp n i

/-- Outgoing differential `d_k : L2Form n k.1 →ₗ.[ℝ] L2Form n (k.1 + 1)` (at `k = n`, the
codomain `L2Form n (n + 1)` is automatically zero). -/
def flatDOut (n : ℕ) (k : Fin (n + 1)) : L2Form n k.1 →ₗ.[ℝ] L2Form n (k.1 + 1) :=
  flatDOp n k.1

theorem flatDIn_dense (n : ℕ) (k : Fin (n + 1)) :
    Dense ((flatDIn n k).domain : Set (flatDegPred n k)) :=
  match k with
  | ⟨0, _⟩ => by
    change Dense ((⊤ : Submodule ℝ FlatZeroSpace) : Set FlatZeroSpace)
    simp
  | ⟨i + 1, _⟩ => flatDOp_dense n i

theorem flatDIn_closed (n : ℕ) (k : Fin (n + 1)) : (flatDIn n k).IsClosed :=
  match k with
  | ⟨0, _⟩ => by
    change IsClosed (((0 : FlatZeroSpace →ₗ[ℝ] L2Form n 0).toPMap ⊤).graph :
      Set (FlatZeroSpace × L2Form n 0))
    have heq : ((0 : FlatZeroSpace →ₗ[ℝ] L2Form n 0).toPMap ⊤).graph =
        {p : FlatZeroSpace × L2Form n 0 | p.2 = 0} := by
      ext p; simp [LinearPMap.mem_graph_iff, eq_comm]
    rw [heq]; exact isClosed_eq continuous_snd continuous_const
  | ⟨i + 1, _⟩ => flatDOp_isClosed n i

/-- Two-step `Core.HilbertComplexAt` segment centered at degree `k` on `𝕋ⁿ`. -/
def flatSegment (n : ℕ) (k : Fin (n + 1)) :
    HilbertComplexAt (flatDegPred n k) (L2Form n k.1) (L2Form n (k.1 + 1)) where
  d₀ := flatDIn n k
  d₁ := flatDOut n k
  d₀_dense := flatDIn_dense n k
  d₀_closed := flatDIn_closed n k
  d₁_dense := flatDOp_dense n k.1
  d₁_closed := flatDOp_isClosed n k.1
  comp_zero x :=
    match k with
    | ⟨0, _⟩ => ⟨(flatDOp n 0).domain.zero_mem, by
        change flatDOp n 0 ⟨0, _⟩ = 0; exact (flatDOp n 0).toFun.map_zero⟩
    | ⟨i + 1, _⟩ => flatDOp_comp_zero n i x

/-- Equivalence `DomBoth (flatSegment n k) ≃ₗᵢ[ℝ] H¹(𝕋ⁿ; Λ^k)` via `clifford_freq_norm_sq`. -/
def flatDomBothEquivH1 (n : ℕ) (k : Fin (n + 1)) :
    (flatSegment n k).DomBoth ≃ₗᵢ[ℝ] SobolevForm n k.1 1 :=
  have hmem_H1 : ∀ (u : (flatSegment n k).DomBoth) (I : FormIdx n k.1),
      Memℓp (fun m => (sobolevWeight 1 m : ℂ) * (u.val.ofLp I).coeff m) 2 := by
    rcases k with ⟨km, hkm⟩
    intro u I
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
    have hsum_all : Summable (fun m : Freq n =>
        (1 + (2 * Real.pi) ^ 2 * freqNormSq m) * ∑ I' : FormIdx n km,
          ‖(u.val.ofLp I').coeff m‖ ^ 2) := by
      have h0 : Summable (fun m : Freq n => ∑ I' : FormIdx n km,
          ‖(u.val.ofLp I').coeff m‖ ^ 2) :=
        summable_sum fun I' _ => (SobolevScalar.summable_weighted_norm_sq (u.val.ofLp I')).congr
          fun _ => by simp [sobolevWeight_zero]
      have h1 : Summable (fun m : Freq n =>
          ∑ J : FormIdx n (km + 1), ‖(u.d₁App.ofLp J).coeff m‖ ^ 2) :=
        summable_sum fun J _ => (SobolevScalar.summable_weighted_norm_sq (u.d₁App.ofLp J)).congr
          fun _ => by simp [sobolevWeight_zero]
      cases km with
      | zero =>
        refine (h0.add h1).congr fun m => ?_
        have hcl := flatSymbol_clifford_norm_sq n 0 m (fun I' => (u.val.ofLp I').coeff m)
        have hd1 : ∑ J : FormIdx n 1, ‖(u.d₁App.ofLp J).coeff m‖ ^ 2 =
            ∑ J : FormIdx n 1, ‖flatDSymbol n 0 m
              (fun I' => (u.val.ofLp I').coeff m) J‖ ^ 2 := rfl
        rw [hd1]; dsimp only at hcl; linarith [hcl]
      | succ k' =>
        have h2 : Summable (fun m : Freq n => ∑ I' : FormIdx n k',
            ‖flatCodiffSymbol n k' m (fun J => (u.val.ofLp J).coeff m) I'‖ ^ 2) := by
          refine summable_sum fun I' _ => ?_
          have hmem := (flatDOp_adjoint_iff u.val).mp u.mem₀Star I'
          have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hmem
          simpa [Real.rpow_two] using h
        refine (h0.add (h1.add h2)).congr fun m => ?_
        have hcl := flatSymbol_clifford_norm_sq n (k' + 1) m (fun I' => (u.val.ofLp I').coeff m)
        have hd1 : ∑ J : FormIdx n (k' + 2), ‖(u.d₁App.ofLp J).coeff m‖ ^ 2 =
            ∑ J : FormIdx n (k' + 2), ‖flatDSymbol n (k' + 1) m
              (fun I' => (u.val.ofLp I').coeff m) J‖ ^ 2 := rfl
        rw [hd1]; dsimp only at hcl; linarith [hcl]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hsum_all
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos 1 m).le, mul_pow, sobolevWeight_one_sq,
      freqBracketSq]
    have hnn : 0 ≤ 1 + 2 ^ 2 * Real.pi ^ 2 * freqNormSq m := by
      unfold freqNormSq; positivity
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun I' => ‖(u.val.ofLp I').coeff m‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ I))
      hnn
  have hmem_dom : ∀ (ω : SobolevForm n k.1 1),
      flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ω ∈ (flatSegment n k).d₁.domain ∧
      flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ω ∈ (flatSegment n k).d₀†.domain :=
    fun ω => by
      refine ⟨flatFormEmbed_mem_flatDOp ω, ?_⟩
      rcases k with ⟨km, _⟩
      cases km with
      | zero =>
        exact LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun x => by
          rw [inner_zero_left]
          change 0 = ⟪flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω, (0 : L2Form n 0)⟫
          rw [inner_zero_right]⟩
      | succ k' =>
        have hiff := (flatDOp_adjoint_iff
          (flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω)).mpr fun I => by
          have heq : (fun m => flatCodiffSymbol n k' m
              (fun J => ((flatFormEmbed n (k' + 1)
                (by norm_num : (0 : ℝ) ≤ 1) ω).ofLp J).coeff m) I) =
              fun m => ((flatCodiff n k' 0 1 (by norm_num) ω).ofLp I).coeff m := by
            ext m; rw [flatCodiff_apply, scalarSumCoeff, flatCodiffSymbol]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∉ I.val
            · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
                flatFormEmbed_apply, sobolevEmbed_coeff]
              push_cast; ring
            · rw [dite_eq_right hj, dite_eq_right hj, SobolevScalar.zero_coeff]
          rw [heq]; simpa [sobolevWeight_zero] using
            ((flatCodiff n k' 0 1 (by norm_num) ω).ofLp I).memℓp
        exact hiff
  { toFun := fun u => WithLp.toLp 2 fun I =>
      ⟨(u.val.ofLp I).coeff, (u.val.ofLp I).herm, hmem_H1 u I⟩
    invFun := fun ω =>
      ⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ω, (hmem_dom ω).1, (hmem_dom ω).2⟩
    left_inv := fun u => by
      apply HilbertComplexAt.DomBoth.ext; apply WithLp.ofLp_injective 2; funext I; ext m
      exact sobolevEmbed_coeff (by norm_num : (0 : ℝ) ≤ 1) _ m
    right_inv := fun ω => by
      apply WithLp.ofLp_injective 2; funext I; ext m
      exact sobolevEmbed_coeff (by norm_num : (0 : ℝ) ≤ 1) _ m
    map_add' := fun u v => by apply WithLp.ofLp_injective 2; funext I; ext m; rfl
    map_smul' := fun r u => by apply WithLp.ofLp_injective 2; funext I; ext m; rfl
    norm_map' := fun u => by
      have hsq : ‖(WithLp.toLp 2 fun I : FormIdx n k.1 =>
          (⟨(u.val.ofLp I).coeff, (u.val.ofLp I).herm, hmem_H1 u I⟩ : SobolevScalar n 1))‖ ^ 2 =
          ‖u‖ ^ 2 := by
        rw [sobolevForm_norm_sq_eq_sum, HilbertComplexAt.DomBoth.norm_sq_def]
        simp_rw [SobolevScalar.norm_sq_eq_tsum, sobolevWeight_one_sq, freqBracketSq]
        have h0s : ∀ I : FormIdx n k.1,
            Summable (fun m : Freq n => ‖(u.val.ofLp I).coeff m‖ ^ 2) := fun I =>
          (SobolevScalar.summable_weighted_norm_sq (u.val.ofLp I)).congr
            fun _ => by simp [sobolevWeight_zero]
        have h1s : Summable (fun m : Freq n =>
            ∑ J : FormIdx n (k.1 + 1), ‖(u.d₁App.ofLp J).coeff m‖ ^ 2) :=
          summable_sum fun J _ => (SobolevScalar.summable_weighted_norm_sq (u.d₁App.ofLp J)).congr
            fun _ => by simp [sobolevWeight_zero]
        have hws : ∀ I : FormIdx n k.1,
            Summable (fun m : Freq n => (1 + (2 * Real.pi) ^ 2 * freqNormSq m) *
              ‖(u.val.ofLp I).coeff m‖ ^ 2) := fun I =>
          (SobolevScalar.summable_weighted_norm_sq
            (⟨(u.val.ofLp I).coeff, (u.val.ofLp I).herm, hmem_H1 u I⟩ : SobolevScalar n 1)).congr
            fun _ => by simp [sobolevWeight_one_sq, freqBracketSq]
        rw [← Summable.tsum_finsetSum (fun I _ => hws I),
          sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
        simp_rw [l2Scalar_norm_sq_eq_tsum]
        rw [← Summable.tsum_finsetSum (fun I _ => h0s I),
          ← Summable.tsum_finsetSum (fun J _ =>
            (SobolevScalar.summable_weighted_norm_sq (u.d₁App.ofLp J)).congr
              fun _ => by simp [sobolevWeight_zero])]
        rcases k with ⟨km, _⟩
        cases km with
        | zero =>
          have hd0 : ‖u.d₀StarApp‖ ^ 2 = 0 := by
            have hz : u.d₀StarApp = 0 := Subsingleton.elim (α := FlatZeroSpace) _ _
            rw [hz, norm_zero, zero_pow two_ne_zero]
          rw [hd0, add_zero, ← Summable.tsum_add (summable_sum fun I _ => h0s I) h1s]
          congr 1; funext m
          have hcl := flatSymbol_clifford_norm_sq n 0 m (fun I => (u.val.ofLp I).coeff m)
          have hd1 : ∑ J : FormIdx n 1, ‖(u.d₁App.ofLp J).coeff m‖ ^ 2 =
              ∑ J : FormIdx n 1, ‖flatDSymbol n 0 m (fun I => (u.val.ofLp I).coeff m) J‖ ^ 2 := rfl
          rw [hd1, ← Finset.mul_sum]; dsimp only at hcl; linarith [hcl]
        | succ k' =>
          let d0 : L2Form n k' := u.d₀StarApp
          have h2s : Summable (fun m : Freq n =>
              ∑ I : FormIdx n k', ‖(d0.ofLp I).coeff m‖ ^ 2) :=
            summable_sum fun I _ => (SobolevScalar.summable_weighted_norm_sq (d0.ofLp I))
              |>.congr fun _ => by simp [sobolevWeight_zero]
          have hd0sq : ‖u.d₀StarApp‖ ^ 2 =
              ∑' m : Freq n, ∑ I : FormIdx n k', ‖(d0.ofLp I).coeff m‖ ^ 2 := by
            change ‖d0‖ ^ 2 = _
            rw [sobolevForm_norm_sq_eq_sum]
            simp_rw [l2Scalar_norm_sq_eq_tsum]
            exact (Summable.tsum_finsetSum (fun I _ =>
              (SobolevScalar.summable_weighted_norm_sq (d0.ofLp I)).congr
                fun _ => by simp [sobolevWeight_zero])).symm
          rw [hd0sq, ← Summable.tsum_add h1s h2s,
            ← Summable.tsum_add (summable_sum fun I _ => h0s I) (h1s.add h2s)]
          congr 1; funext m
          have hcl := flatSymbol_clifford_norm_sq n (k' + 1) m (fun I => (u.val.ofLp I).coeff m)
          have hd1 : ∑ J : FormIdx n (k' + 2), ‖(u.d₁App.ofLp J).coeff m‖ ^ 2 =
              ∑ J : FormIdx n (k' + 2),
                ‖flatDSymbol n (k' + 1) m (fun I => (u.val.ofLp I).coeff m) J‖ ^ 2 := rfl
          have hda : ∀ I : FormIdx n k',
              (d0.ofLp I).coeff m =
                flatCodiffSymbol n k' m (fun J => (u.val.ofLp J).coeff m) I := fun I =>
            flatDOp_adjoint_apply_coeff ⟨u.val, u.mem₀Star⟩ I m
          rw [hd1, ← Finset.mul_sum]; simp_rw [hda]; dsimp only at hcl; linarith [hcl]
      exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _)) }

/-- Compactness of `DomBoth.incl (flatSegment n k)` (via Rellich–Kondrachov on `k`-forms). -/
theorem flatSegment_compact (n : ℕ) (k : Fin (n + 1)) :
    IsCompactOperator (HilbertComplexAt.DomBoth.incl (flatSegment n k)) := by
  have heq : (HilbertComplexAt.DomBoth.incl (flatSegment n k) :
        (flatSegment n k).DomBoth → L2Form n k.1) =
      (flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1)) ∘ (flatDomBothEquivH1 n k) := by
    ext u : 1; apply WithLp.ofLp_injective 2; funext I; ext m
    simp [HilbertComplexAt.DomBoth.incl, flatFormEmbed_apply, sobolevEmbed_coeff,
      flatDomBothEquivH1]
  rw [heq]
  exact (flatFormEmbed_isCompact (n := n) (k := k.1) (by norm_num : (0 : ℝ) < 1)).comp_clm
    (flatDomBothEquivH1 n k).toLinearIsometry.toContinuousLinearMap

/-- Full graded Hilbert complex of `L²` differential forms on `𝕋ⁿ`. -/
abbrev flatGradedComplex (n : ℕ) : GradedHilbertComplex n where
  W k := L2Form n k.1
  d k := flatDOp n k.1
  d_dense k := flatDOp_dense n k.1
  d_closed k := flatDOp_isClosed n k.1
  comp_zero k _ x := flatDOp_comp_zero n k x

theorem flatGradedComplex_extDeriv_dense (n : ℕ) :
    Dense ((flatGradedComplex n).extDeriv.domain : Set (flatGradedComplex n).TotalSpace) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := ε / Real.sqrt ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr (by positivity))
  have happrox : ∀ k : Fin (n + 1), ∃ v : SobolevForm n k.1 1,
      dist (u.ofLp k) (flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) v) < δ := fun k =>
    Metric.mem_closure_range_iff.mp
      (flatFormEmbed_denseRange (n := n) (k := k.1) (by norm_num : (0 : ℝ) ≤ 1) (u.ofLp k)) δ hδ
  choose v hv using happrox
  let w : (flatGradedComplex n).TotalSpace :=
    WithLp.toLp 2 fun k => flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) (v k)
  refine ⟨w, fun k => flatFormEmbed_mem_flatDOp (v k.castSucc), ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖u - w‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ k : Fin (n + 1), ‖(u - w).ofLp k‖ ^ 2
        < ∑ _k : Fin (n + 1), δ ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
          have h1 := hv k
          rw [dist_eq_norm] at h1
          change ‖u.ofLp k - flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) (v k)‖ ^ 2 < δ ^ 2
          exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num : 2 ≠ 0)
      _ = ((n : ℝ) + 1) * δ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
      _ = ε ^ 2 := by
          dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  nlinarith [norm_nonneg (u - w)]

private theorem flatDirac_single_adjoint_pair (n k' : ℕ) (hk' : k' < n)
    (u ζ : (flatGradedComplex n).TotalSpace) (x : (flatDOp n k').domain)
    (hfa : ∀ (e : (flatGradedComplex n).extDeriv.domain),
      ⟪ζ, e.1⟫ = ⟪u, (flatGradedComplex n).extDeriv e⟫) :
    ⟪(ζ.ofLp ⟨k', by omega⟩ : L2Form n k'), x.1⟫ =
      ⟪(u.ofLp ⟨k' + 1, by omega⟩ : L2Form n (k' + 1)), flatDOp n k' x⟫ := by
  let k0 : Fin (n + 1) := ⟨k', by omega⟩
  let k1 : Fin (n + 1) := ⟨k' + 1, by omega⟩
  let i0 : Fin n := ⟨k', hk'⟩
  let e : (flatGradedComplex n).TotalSpace :=
    WithLp.toLp 2 (Pi.single (M := (flatGradedComplex n).W) k0 x.1)
  have he_dom : e ∈ (flatGradedComplex n).extDeriv.domain := fun i => by
    change (Pi.single (M := (flatGradedComplex n).W) k0 x.1 i.castSucc) ∈ (flatDOp n i.1).domain
    by_cases hi : i = i0
    · subst hi
      change (Pi.single (M := (flatGradedComplex n).W) k0 x.1 k0) ∈ (flatDOp n k').domain
      rw [Pi.single_eq_same]; exact x.2
    · have hne : i.castSucc ≠ k0 := fun hc => hi (Fin.ext (by
        simpa [k0, i0] using congrArg Fin.val hc))
      rw [Pi.single_eq_of_ne hne]; exact (flatDOp n i.1).domain.zero_mem
  have h1 := hfa ⟨e, he_dom⟩
  have hl : ⟪ζ, e⟫ = ⟪(ζ.ofLp k0 : L2Form n k'), x.1⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k0]
    · change ⟪ζ.ofLp k0, Pi.single (M := (flatGradedComplex n).W) k0 x.1 k0⟫ = ⟪ζ.ofLp k0, x.1⟫
      rw [Pi.single_eq_same]
    · intro j _ hj
      change ⟪ζ.ofLp j, Pi.single (M := (flatGradedComplex n).W) k0 x.1 j⟫ = 0
      rw [Pi.single_eq_of_ne hj, inner_zero_right]
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hr : ⟪u, (flatGradedComplex n).extDeriv ⟨e, he_dom⟩⟫ =
      ⟪(u.ofLp k1 : L2Form n (k' + 1)), flatDOp n k' x⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k1]
    · have hval : ((flatGradedComplex n).extDeriv ⟨e, he_dom⟩).ofLp k1 = flatDOp n k' x := by
        change Fin.cases (motive := (flatGradedComplex n).W) 0
          (fun i : Fin n => (flatGradedComplex n).d i ⟨e.ofLp i.castSucc, he_dom i⟩) i0.succ =
          flatDOp n k' x
        rw [Fin.cases_succ]
        exact congrArg (flatDOp n k') (Subtype.ext (Pi.single_eq_same
          (M := (flatGradedComplex n).W) k0 x.1))
      rw [hval]
    · intro j _ hj
      refine Fin.cases (fun _ => by
        change ⟪u.ofLp 0, (0 : (flatGradedComplex n).W 0)⟫ = 0; rw [inner_zero_right])
        (fun i hji => ?_) j hj
      have hne : i.castSucc ≠ k0 := fun hc => hji (Fin.ext (by
        have h : i.1 = k' := by simpa [k0] using congrArg Fin.val hc
        simp [k1, h]))
      have he0 : (⟨e.ofLp i.castSucc, he_dom i⟩ : (flatDOp n i.1).domain) = 0 :=
        Subtype.ext (Pi.single_eq_of_ne (M := (flatGradedComplex n).W) hne x.1)
      have hval : ((flatGradedComplex n).extDeriv ⟨e, he_dom⟩).ofLp i.succ = 0 := by
        change Fin.cases (motive := (flatGradedComplex n).W) 0
          (fun r : Fin n => (flatGradedComplex n).d r ⟨e.ofLp r.castSucc, he_dom r⟩) i.succ = 0
        rw [Fin.cases_succ, he0]
        exact (flatDOp n i.1).toFun.map_zero
      rw [hval, inner_zero_right]
    · intro h; exact absurd (Finset.mem_univ k1) h
  exact hl.symm.trans (h1.trans hr)

/-- Componentwise inclusion into `DomBoth (flatSegment n k)` from the total Hodge–Dirac graph. -/
theorem flatDirac_proj_mem_domBoth (n : ℕ) (k : Fin (n + 1))
    (u : (diracOp (flatGradedComplex n).extDeriv).domain) :
    (u.1.ofLp k : L2Form n k.1) ∈ (flatSegment n k).d₁.domain ∧
    (u.1.ofLp k : L2Form n k.1) ∈ (flatSegment n k).d₀†.domain := by
  refine ⟨?_, ?_⟩
  · rcases k with ⟨km, hkm⟩
    by_cases hlt : km < n
    · exact u.2.1 ⟨km, hlt⟩
    · intro J
      have : IsEmpty (FormIdx n (km + 1)) := ⟨fun J => by
        have hc : J.val.card = km + 1 := J.prop
        have hle : J.val.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ J.val
        omega⟩
      exact isEmptyElim J
  · rcases k with ⟨km, hkm⟩
    cases km with
    | zero =>
      exact LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun x => by
        rw [inner_zero_left]
        exact (inner_zero_right (u.1.ofLp ⟨0, hkm⟩ : L2Form n 0)).symm⟩
    | succ k' =>
      have hk' : k' < n := by omega
      let ζ := (flatGradedComplex n).extDeriv† ⟨u.1, u.2.2⟩
      exact LinearPMap.mem_adjoint_domain_of_exists (u.1.ofLp ⟨k' + 1, hkm⟩ : L2Form n (k' + 1))
        ⟨(ζ.ofLp ⟨k', by omega⟩ : L2Form n k'), fun x =>
          flatDirac_single_adjoint_pair n k' hk' u.1 ζ x fun e =>
            LinearPMap.adjoint_isFormalAdjoint (flatGradedComplex_extDeriv_dense n)
              ⟨u.1, u.2.2⟩ e⟩

private theorem flatDirac_d₀Star_eq (n k' : ℕ) (hkm : k' + 1 < n + 1)
    (u : (diracOp (flatGradedComplex n).extDeriv).domain)
    (hdom : (u.1.ofLp ⟨k' + 1, hkm⟩ : L2Form n (k' + 1)) ∈ (flatDOp n k')†.domain) :
    (flatDOp n k')† ⟨(u.1.ofLp ⟨k' + 1, hkm⟩ : L2Form n (k' + 1)), hdom⟩ =
      ((flatGradedComplex n).extDeriv† ⟨u.1, u.2.2⟩).ofLp ⟨k', by omega⟩ := by
  let ζ := (flatGradedComplex n).extDeriv† ⟨u.1, u.2.2⟩
  refine (flatDOp_dense n k').eq_of_inner_left ℝ fun y hy => ?_
  have h1 := LinearPMap.adjoint_isFormalAdjoint (flatDOp_dense n k')
    ⟨(u.1.ofLp ⟨k' + 1, hkm⟩ : L2Form n (k' + 1)), hdom⟩ ⟨y, hy⟩
  have h2 := flatDirac_single_adjoint_pair n k' (by omega) u.1 ζ ⟨y, hy⟩ fun e =>
    LinearPMap.adjoint_isFormalAdjoint (flatGradedComplex_extDeriv_dense n) ⟨u.1, u.2.2⟩ e
  exact h1.trans h2.symm

/-- Compactness of the Hodge–Dirac graph embedding on `𝕋ⁿ` (enabling Core Theorem 0.3b). -/
theorem flatDirac_compact (n : ℕ) :
    IsCompactOperator (GraphSpace.incl (diracOp (flatGradedComplex n).extDeriv)) := by
  let D := diracOp (flatGradedComplex n).extDeriv
  let proj : ∀ k : Fin (n + 1), GraphSpace D →L[ℝ] (flatSegment n k).DomBoth := fun k =>
    LinearMap.mkContinuous
      { toFun := fun u => ⟨(u.val.ofLp k : L2Form n k.1),
          (flatDirac_proj_mem_domBoth n k u.toDom).1,
          (flatDirac_proj_mem_domBoth n k u.toDom).2⟩
        map_add' := fun _ _ => HilbertComplexAt.DomBoth.ext rfl
        map_smul' := fun _ _ => HilbertComplexAt.DomBoth.ext rfl }
      1 (fun u => by
        rw [one_mul]
        have hsq : ‖(⟨(u.val.ofLp k : L2Form n k.1), (flatDirac_proj_mem_domBoth n k u.toDom).1,
            (flatDirac_proj_mem_domBoth n k u.toDom).2⟩ : (flatSegment n k).DomBoth)‖ ^ 2 ≤
            ‖u‖ ^ 2 := by
          rw [HilbertComplexAt.DomBoth.norm_sq_def, GraphSpace.norm_sq_def]
          change ‖(u.val.ofLp k : L2Form n k.1)‖ ^ 2 +
            (‖(flatSegment n k).d₁ ⟨(u.val.ofLp k : L2Form n k.1),
                (flatDirac_proj_mem_domBoth n k u.toDom).1⟩‖ ^ 2 +
              ‖(flatSegment n k).d₀† ⟨(u.val.ofLp k : L2Form n k.1),
                (flatDirac_proj_mem_domBoth n k u.toDom).2⟩‖ ^ 2) ≤
            ‖u.val‖ ^ 2 + ‖D u.toDom‖ ^ 2
          rw [diracOp_norm_sq (flatGradedComplex_extDeriv_dense n)
            (flatGradedComplex n).extDeriv_closed (flatGradedComplex n).extDeriv_nilpotent u.toDom]
          dsimp only [GraphSpace.toDom]
          have h0 : ‖(u.val.ofLp k : L2Form n k.1)‖ ^ 2 ≤ ‖u.val‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2 (β := (flatGradedComplex n).W)]
            exact Finset.single_le_sum (f := fun j => ‖u.val.ofLp j‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          have h1 : ‖(flatSegment n k).d₁ ⟨(u.val.ofLp k : L2Form n k.1),
              (flatDirac_proj_mem_domBoth n k u.toDom).1⟩‖ ^ 2 ≤
              ‖(flatGradedComplex n).extDeriv ⟨u.val, u.mem.1⟩‖ ^ 2 := by
            rcases k with ⟨km, hkm⟩
            by_cases hlt : km < n
            · let j1 : Fin (n + 1) := ⟨km + 1, by omega⟩
              have heq_d : (flatSegment n ⟨km, hkm⟩).d₁ ⟨(u.val.ofLp ⟨km, hkm⟩ : L2Form n km),
                  (flatDirac_proj_mem_domBoth n ⟨km, hkm⟩ u.toDom).1⟩ =
                  ((flatGradedComplex n).extDeriv ⟨u.val, u.mem.1⟩).ofLp j1 := by
                change flatDOp n km _ = Fin.cases (motive := (flatGradedComplex n).W) 0
                  (fun i : Fin n => (flatGradedComplex n).d i ⟨u.val.ofLp i.castSucc, u.mem.1 i⟩)
                  (⟨km, hlt⟩ : Fin n).succ
                rw [Fin.cases_succ]; rfl
              rw [heq_d, PiLp.norm_sq_eq_of_L2 (β := (flatGradedComplex n).W)]
              exact Finset.single_le_sum
                (f := fun j => ‖((flatGradedComplex n).extDeriv ⟨u.val, u.mem.1⟩).ofLp j‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ j1)
            · have : IsEmpty (FormIdx n (km + 1)) := ⟨fun J => by
                have hc : J.val.card = km + 1 := J.prop
                have hle : J.val.card ≤ n := by
                  simpa [Fintype.card_fin] using Finset.card_le_univ J.val
                omega⟩
              have hz : (flatSegment n ⟨km, hkm⟩).d₁ ⟨(u.val.ofLp ⟨km, hkm⟩ : L2Form n km),
                  (flatDirac_proj_mem_domBoth n ⟨km, hkm⟩ u.toDom).1⟩ = 0 := by
                apply WithLp.ofLp_injective 2; funext J; exact isEmptyElim J
              rw [hz, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
          have h2 : ‖(flatSegment n k).d₀† ⟨(u.val.ofLp k : L2Form n k.1),
              (flatDirac_proj_mem_domBoth n k u.toDom).2⟩‖ ^ 2 ≤
              ‖(flatGradedComplex n).extDeriv† ⟨u.val, u.mem.2⟩‖ ^ 2 := by
            rcases k with ⟨km, hkm⟩
            cases km with
            | zero =>
              have hz : (flatSegment n ⟨0, hkm⟩).d₀† ⟨(u.val.ofLp ⟨0, hkm⟩ : L2Form n 0),
                  (flatDirac_proj_mem_domBoth n ⟨0, hkm⟩ u.toDom).2⟩ = 0 :=
                Subsingleton.elim (α := FlatZeroSpace) _ _
              rw [hz, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
            | succ k' =>
              have heq_adj := flatDirac_d₀Star_eq n k' hkm u.toDom
                (flatDirac_proj_mem_domBoth n ⟨k' + 1, hkm⟩ u.toDom).2
              dsimp only [GraphSpace.toDom] at heq_adj
              change ‖(flatDOp n k')† ⟨(u.val.ofLp ⟨k' + 1, hkm⟩ : L2Form n (k' + 1)), _⟩‖ ^ 2 ≤ _
              rw [heq_adj, PiLp.norm_sq_eq_of_L2 (β := (flatGradedComplex n).W)]
              exact Finset.single_le_sum
                (f := fun j => ‖((flatGradedComplex n).extDeriv† ⟨u.val, u.mem.2⟩).ofLp j‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨k', by omega⟩ : Fin (n + 1)))
          linarith
        exact le_of_sq_le_sq hsq (norm_nonneg u))
  let incl : ∀ k : Fin (n + 1), L2Form n k.1 →L[ℝ] (flatGradedComplex n).TotalSpace := fun k =>
    LinearMap.mkContinuous
      { toFun := fun ω => WithLp.toLp 2 (Pi.single (M := fun j : Fin (n + 1) => L2Form n j.1) k ω)
        map_add' := fun a b => by
          apply WithLp.ofLp_injective 2; funext j
          exact congrFun (Pi.single_add (f := fun i : Fin (n + 1) => L2Form n i.1) k a b) j
        map_smul' := fun r a => by
          apply WithLp.ofLp_injective 2; funext j
          exact congrFun (Pi.single_smul (f := fun i : Fin (n + 1) => L2Form n i.1) k r a) j }
      1 (fun ω => by
        rw [one_mul]
        have hsq : ‖(WithLp.toLp 2 (Pi.single (M := fun j : Fin (n + 1) => L2Form n j.1) k ω) :
            (flatGradedComplex n).TotalSpace)‖ ^ 2 = ‖ω‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ k) h
        exact (le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg ω))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _))).le)
  have heq : GraphSpace.incl D = ∑ k : Fin (n + 1),
      (incl k).comp ((HilbertComplexAt.DomBoth.incl (flatSegment n k)).comp (proj k)) := by
    ext u : 1; apply WithLp.ofLp_injective 2; funext j
    rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [ContinuousLinearMap.comp_apply, incl, proj, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        GraphSpace.incl, HilbertComplexAt.DomBoth.incl]
      exact (Pi.single_eq_same (M := fun i : Fin (n + 1) => L2Form n i.1) j _).symm
    · intro k _ hk
      simp only [ContinuousLinearMap.comp_apply, incl, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      exact Pi.single_eq_of_ne (M := fun i : Fin (n + 1) => L2Form n i.1) (Ne.symm hk) _
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [heq]
  have hsum : ∀ F : Finset (Fin (n + 1)),
      IsCompactOperator ⇑(∑ k ∈ F,
        (incl k).comp ((HilbertComplexAt.DomBoth.incl (flatSegment n k)).comp (proj k))) :=
    fun F => by
      induction F using Finset.induction with
      | empty => simpa using isCompactOperator_zero
      | @insert a F' ha ih =>
        rw [Finset.sum_insert ha]
        exact (((flatSegment_compact n a).comp_clm (proj a)).clm_comp (incl a)).add ih
  exact hsum Finset.univ

end BotgeAnalysis2Lean.Flat
