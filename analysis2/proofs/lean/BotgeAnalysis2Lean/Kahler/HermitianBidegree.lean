/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.HermitianMatrix

/-!
# `(p, q)`-bidegree preservation under Hermitian compound matrices

Proves that every real `2m × 2m` matrix commuting with `J0 m` preserves each bidegree subspace
`FormPQ m p q` under `compoundCExtOp`, via an inductive characterization `InFormPQGen` of
bidegree-`(p, q)` forms built from `0`-forms using `dzOp` and `dzbarOp`:

* `compoundCExtOp_J0_of_mem_formPQ`: `Λ^k(J0)` acts as `(-i)^p i^q` on `FormPQ m p q`.
* `compoundCExtOp_mem_formPQ`: if `B * J0 m = J0 m * B`, then `Λ^k(B)` preserves `FormPQ m p q`.
* `metricWeightCExtOp_mem_formPQ`, `metricWeightInvCExtOp_mem_formPQ`, and
  `formPQ_orth_metricWeight`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

private inductive InFormPQGen (m : ℕ) : ∀ {k : ℕ}, ℕ → ℕ → CExtForm m k → Prop
  | zero {k p q : ℕ} : InFormPQGen m p q (0 : CExtForm m k)
  | base (α : CExtForm m 0) : InFormPQGen m 0 0 α
  | add {k p q : ℕ} {α β : CExtForm m k} :
      InFormPQGen m p q α → InFormPQGen m p q β → InFormPQGen m p q (α + β)
  | smul {k p q : ℕ} (c : ℂ) {α : CExtForm m k} :
      InFormPQGen m p q α → InFormPQGen m p q (c • α)
  | dz {k p q : ℕ} (a : Fin m) {α : CExtForm m k} :
      InFormPQGen m p q α → InFormPQGen m (p + 1) q (dzOp m k a α)
  | dzbar {k p q : ℕ} (a : Fin m) {α : CExtForm m k} :
      InFormPQGen m p q α → InFormPQGen m p (q + 1) (dzbarOp m k a α)

private theorem inFormPQGen_sum {m k p q : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → CExtForm m k)
    (hf : ∀ i ∈ s, InFormPQGen m p q (f i)) :
    InFormPQGen m p q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [InFormPQGen.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact InFormPQGen.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem cExtFormCast_dzOp {m k₁ k₂ : ℕ} (h : k₁ = k₂) (a : Fin m) (α : CExtForm m k₁) :
    cExtFormCast (show k₁ + 1 = k₂ + 1 by omega) (dzOp m k₁ a α) =
      dzOp m k₂ a (cExtFormCast h α) := by
  subst h; rfl

private theorem cExtFormCast_dzbarOp {m k₁ k₂ : ℕ} (h : k₁ = k₂) (a : Fin m) (α : CExtForm m k₁) :
    cExtFormCast (show k₁ + 1 = k₂ + 1 by omega) (dzbarOp m k₁ a α) =
      dzbarOp m k₂ a (cExtFormCast h α) := by
  subst h; rfl

private theorem dzOp_mem_formPQAt {m p q k : ℕ} (a : Fin m) {α : CExtForm m k}
    (hα : α ∈ FormPQAt m p q k) :
    dzOp m k a α ∈ FormPQAt m (p + 1) q (k + 1) := by
  by_cases hpq : p + q = k
  · rw [FormPQAt, dite_eq_left hpq] at hα
    rcases hα with ⟨α₀, hα₀, rfl⟩
    rw [FormPQAt, dite_eq_left (show (p + 1) + q = k + 1 by omega)]
    have hcast : dzOp m k a (cExtFormCast hpq α₀) =
        cExtFormCast (show (p + 1) + q = k + 1 by omega)
          (cExtFormCast (show (p + q) + 1 = (p + 1) + q by omega) (dzOp m (p + q) a α₀)) := by
      rw [← cExtFormCast_dzOp hpq a α₀, cExtFormCast_cExtFormCast]
    change dzOp m k a (cExtFormCast hpq α₀) ∈ _
    rw [hcast]
    refine ⟨cExtFormCast (show (p + q) + 1 = (p + 1) + q by omega) (dzOp m (p + q) a α₀), ?_, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hα₀
    · rintro _ ⟨⟨P, Q⟩, rfl⟩
      exact dzOp_holoBasisVec_mem_formPQ a P Q
    · simp
    · intro u v _ _ hu hv; rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hu
  · rw [FormPQAt, dite_eq_right hpq] at hα
    simp only [Submodule.mem_bot] at hα
    rw [hα, map_zero]; exact Submodule.zero_mem _

private theorem dzbarOp_mem_formPQAt {m p q k : ℕ} (a : Fin m) {α : CExtForm m k}
    (hα : α ∈ FormPQAt m p q k) :
    dzbarOp m k a α ∈ FormPQAt m p (q + 1) (k + 1) := by
  by_cases hpq : p + q = k
  · rw [FormPQAt, dite_eq_left hpq] at hα
    rcases hα with ⟨α₀, hα₀, rfl⟩
    rw [FormPQAt, dite_eq_left (show p + (q + 1) = k + 1 by omega)]
    have hcast : dzbarOp m k a (cExtFormCast hpq α₀) =
        cExtFormCast (show p + (q + 1) = k + 1 by omega) (dzbarOp m (p + q) a α₀) := by
      rw [← cExtFormCast_dzbarOp hpq a α₀]
    change dzbarOp m k a (cExtFormCast hpq α₀) ∈ _
    rw [hcast]
    refine ⟨dzbarOp m (p + q) a α₀, ?_, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hα₀
    · rintro _ ⟨⟨P, Q⟩, rfl⟩
      exact dzbarOp_holoBasisVec_mem_formPQ a P Q
    · simp
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ _ hu
  · rw [FormPQAt, dite_eq_right hpq] at hα
    simp only [Submodule.mem_bot] at hα
    rw [hα, map_zero]; exact Submodule.zero_mem _

private theorem inFormPQGen_mem_formPQAt {m k p q : ℕ} {α : CExtForm m k}
    (h : InFormPQGen m p q α) : α ∈ FormPQAt m p q k := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | base α =>
    rw [FormPQAt, dite_eq_left (rfl : 0 + 0 = 0)]
    refine ⟨α, ?_, cExtFormCast_refl α⟩
    let emptyM : FormIdx m 0 := ⟨∅, Finset.card_empty⟩
    let empty2M : FormIdx (2 * m) 0 := ⟨∅, Finset.card_empty⟩
    have heq : α = ((cExtBasis m 0).repr α empty2M) • holoBasisVec m 0 0 emptyM emptyM := by
      apply (cExtBasis m 0).repr.injective; ext K
      have hK : K = empty2M := Subtype.ext (Finset.card_eq_zero.mp K.prop)
      subst hK
      rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        holoBasisVec_repr m 0 0 emptyM emptyM empty2M]
      have hprod : (∏ a : Fin m, slotCoeff (decide (a ∈ emptyM.val)) (decide (a ∈ emptyM.val))
          (decide (xIdx a ∈ empty2M.val)) (decide (yIdx a ∈ empty2M.val))) = 1 :=
        Finset.prod_eq_one fun a _ => by simp [emptyM, empty2M, slotCoeff]
      rw [hprod, mul_one]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(emptyM, emptyM), rfl⟩)
  | add _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul c _ ih => exact Submodule.smul_mem _ c ih
  | dz a _ ih => exact dzOp_mem_formPQAt a ih
  | dzbar a _ ih => exact dzbarOp_mem_formPQAt a ih

private theorem inFormPQGen_compoundCExtOp {m k p q : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hB : B * J0 m = J0 m * B)
    {α : CExtForm m k} (h : InFormPQGen m p q α) :
    InFormPQGen m p q (compoundCExtOp m k B α) := by
  induction h with
  | zero => rw [map_zero]; exact InFormPQGen.zero
  | base α => exact InFormPQGen.base _
  | add _ _ ih1 ih2 => rw [map_add]; exact InFormPQGen.add ih1 ih2
  | smul c _ ih => rw [map_smul]; exact InFormPQGen.smul c ih
  | dz a _ ih =>
    rw [compoundCExtOp_dzOp m _ hB a]
    exact inFormPQGen_sum Finset.univ _ fun b _ => InFormPQGen.smul _ (InFormPQGen.dz b ih)
  | dzbar a _ ih =>
    rw [compoundCExtOp_dzbarOp m _ hB a]
    exact inFormPQGen_sum Finset.univ _ fun b _ => InFormPQGen.smul _ (InFormPQGen.dzbar b ih)

private theorem compoundMatrix_zero_eq_one (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    compoundMatrix 0 B = 1 := by
  ext I J
  have hIJ : I = J := Subtype.ext
    ((Finset.card_eq_zero.mp I.prop).trans (Finset.card_eq_zero.mp J.prop).symm)
  subst hIJ
  simp [compoundMatrix, Matrix.det_fin_zero]

private theorem inFormPQGen_J0 {m k p q : ℕ} {α : CExtForm m k}
    (h : InFormPQGen m p q α) :
    compoundCExtOp m k (J0 m) α = ((-Complex.I) ^ p * Complex.I ^ q) • α := by
  have hJ : J0 m * J0 m = J0 m * J0 m := rfl
  induction h with
  | zero => rw [map_zero, smul_zero]
  | base α =>
    rw [compoundCExtOp, compoundMatrix_zero_eq_one, cMatrixOp_one]
    simp
  | add _ _ ih1 ih2 => rw [map_add, ih1, ih2, smul_add]
  | smul c _ ih => rw [map_smul, ih, smul_comm]
  | dz a _ ih =>
    rename_i k' p' q' β _
    rw [compoundCExtOp_dzOp m k' hJ a β, Finset.sum_eq_single a]
    · have hxx : J0 m (xIdx a) (xIdx a) = 0 :=
        J0_apply_eq_zero (xIdx a) (xIdx a) (by simp) (by simp)
      rw [hxx, J0_yIdx_xIdx, Complex.ofReal_zero, Complex.ofReal_one, mul_one, zero_sub,
        ih, map_smul, smul_smul, pow_succ]
      congr 1; ring
    · intro b _ hb
      have h1 : J0 m (xIdx b) (xIdx a) = 0 :=
        J0_apply_eq_zero (xIdx b) (xIdx a) (by simp) (by simp; omega)
      have h2 : J0 m (yIdx b) (xIdx a) = 0 :=
        J0_apply_eq_zero (yIdx b) (xIdx a)
          (by simp [show b.1 ≠ a.1 from Fin.val_ne_of_ne hb]) (by simp)
      rw [h1, h2]; simp
    · intro hm; exact absurd (Finset.mem_univ a) hm
  | dzbar a _ ih =>
    rename_i k' p' q' β _
    rw [compoundCExtOp_dzbarOp m k' hJ a β, Finset.sum_eq_single a]
    · have hxx : J0 m (xIdx a) (xIdx a) = 0 :=
        J0_apply_eq_zero (xIdx a) (xIdx a) (by simp) (by simp)
      rw [hxx, J0_yIdx_xIdx, Complex.ofReal_zero, Complex.ofReal_one, mul_one, zero_add,
        ih, map_smul, smul_smul, pow_succ]
      congr 1; ring
    · intro b _ hb
      have h1 : J0 m (xIdx b) (xIdx a) = 0 :=
        J0_apply_eq_zero (xIdx b) (xIdx a) (by simp) (by simp; omega)
      have h2 : J0 m (yIdx b) (xIdx a) = 0 :=
        J0_apply_eq_zero (yIdx b) (xIdx a)
          (by simp [show b.1 ≠ a.1 from Fin.val_ne_of_ne hb]) (by simp)
      rw [h1, h2]; simp
    · intro hm; exact absurd (Finset.mem_univ a) hm

private def IsGenDecomp (m k : ℕ) (α : CExtForm m k) : Prop :=
  ∃ f : Fin (k + 1) → CExtForm m k,
    (∀ p : Fin (k + 1), InFormPQGen m p.1 (k - p.1) (f p)) ∧ α = ∑ p : Fin (k + 1), f p

private theorem isGenDecomp_single {m k : ℕ} (p : Fin (k + 1)) {α : CExtForm m k}
    (h : InFormPQGen m p.1 (k - p.1) α) : IsGenDecomp m k α := by
  refine ⟨fun r => if r = p then α else 0, fun r => ?_, ?_⟩
  · by_cases hr : r = p
    · subst hr; simpa using h
    · simp [hr, InFormPQGen.zero]
  · simp

private theorem isGenDecomp_zero (m k : ℕ) : IsGenDecomp m k 0 :=
  ⟨fun _ => 0, fun _ => InFormPQGen.zero, by simp⟩

private theorem isGenDecomp_add {m k : ℕ} {α β : CExtForm m k}
    (hα : IsGenDecomp m k α) (hβ : IsGenDecomp m k β) : IsGenDecomp m k (α + β) := by
  rcases hα with ⟨f, hf, rfl⟩
  rcases hβ with ⟨g, hg, rfl⟩
  exact ⟨fun p => f p + g p, fun p => InFormPQGen.add (hf p) (hg p),
    (Finset.sum_add_distrib).symm⟩

private theorem isGenDecomp_smul {m k : ℕ} (c : ℂ) {α : CExtForm m k}
    (hα : IsGenDecomp m k α) : IsGenDecomp m k (c • α) := by
  rcases hα with ⟨f, hf, rfl⟩
  exact ⟨fun p => c • f p, fun p => InFormPQGen.smul c (hf p), by rw [Finset.smul_sum]⟩

private theorem isGenDecomp_sum {m k : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → CExtForm m k) (hg : ∀ i ∈ s, IsGenDecomp m k (g i)) :
    IsGenDecomp m k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGenDecomp_zero m k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isGenDecomp_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem cWedgeUnit_single_decomp {m k : ℕ} (j : Fin (2 * m))
    (p : Fin (k + 1)) {β : CExtForm m k} (hβ : InFormPQGen m p.1 (k - p.1) β) :
    IsGenDecomp m (k + 1) (cWedgeUnit m k j β) := by
  have hp1 : p.1 + 1 < k + 2 := by omega
  have hsub1 : k + 1 - (p.1 + 1) = k - p.1 := by omega
  have hsub2 : k + 1 - p.1 = (k - p.1) + 1 := by omega
  have hd : ∀ a : Fin m, IsGenDecomp m (k + 1) (dzOp m k a β) := fun a =>
    isGenDecomp_single ⟨p.1 + 1, hp1⟩ (by rw [hsub1]; exact InFormPQGen.dz a hβ)
  have hdb : ∀ a : Fin m, IsGenDecomp m (k + 1) (dzbarOp m k a β) := fun a =>
    isGenDecomp_single ⟨p.1, by omega⟩ (by rw [hsub2]; exact InFormPQGen.dzbar a hβ)
  rcases fin2m_eq_xIdx_or_yIdx j with hx | hy
  · rw [hx]
    have heq : cWedgeUnit m k (xIdx (pairIdx j)) β =
        (2⁻¹ : ℂ) • dzOp m k (pairIdx j) β + (2⁻¹ : ℂ) • dzbarOp m k (pairIdx j) β := by
      simp only [dzOp, dzbarOp, add_apply, sub_apply, smul_apply]
      module
    rw [heq]
    exact isGenDecomp_add (isGenDecomp_smul _ (hd _)) (isGenDecomp_smul _ (hdb _))
  · rw [hy]
    have heq : cWedgeUnit m k (yIdx (pairIdx j)) β =
        (-(Complex.I / 2) : ℂ) • dzOp m k (pairIdx j) β +
          (Complex.I / 2 : ℂ) • dzbarOp m k (pairIdx j) β := by
      simp only [dzOp, dzbarOp, add_apply, sub_apply, smul_apply]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rw [smul_add, smul_sub, smul_smul, smul_smul]
      have hc : (-(Complex.I / 2) : ℂ) * Complex.I = 2⁻¹ := by
        calc (-(Complex.I / 2) : ℂ) * Complex.I = -(Complex.I * Complex.I) / 2 := by ring
          _ = 2⁻¹ := by rw [hI]; ring
      have hc' : (Complex.I / 2 : ℂ) * Complex.I = -2⁻¹ := by
        calc (Complex.I / 2 : ℂ) * Complex.I = (Complex.I * Complex.I) / 2 := by ring
          _ = -2⁻¹ := by rw [hI]; ring
      rw [hc, hc']
      module
    rw [heq]
    exact isGenDecomp_add (isGenDecomp_smul _ (hd _)) (isGenDecomp_smul _ (hdb _))

private theorem cWedgeUnit_basis_erase {m k : ℕ} (I : FormIdx (2 * m) (k + 1))
    {j : Fin (2 * m)} (hj : j ∈ I.val) :
    cExtBasis m (k + 1) I =
      ((wedgeSign j (I.val.erase j) : ℝ) : ℂ) •
        cWedgeUnit m k j (cExtBasis m k (eraseIdx I j hj)) := by
  apply (cExtBasis m (k + 1)).repr.injective; ext J
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cWedgeUnit_repr]
  have hlhs : (cExtBasis m (k + 1)).repr (cExtBasis m (k + 1) I) J = if I = J then 1 else 0 := by
    rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (cExtBasis m (k + 1)).orthonormal]
    simp only [eq_comm]
  rw [hlhs]
  by_cases hJ : j ∈ J.val
  · rw [dite_eq_left hJ]
    have hker : (cExtBasis m k).repr (cExtBasis m k (eraseIdx I j hj)) (eraseIdx J j hJ) =
        if eraseIdx I j hj = eraseIdx J j hJ then 1 else 0 := by
      rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (cExtBasis m k).orthonormal]
      simp only [eq_comm]
    rw [hker]
    by_cases hIJ : I = J
    · subst hIJ
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, ← Complex.ofReal_mul]
      have hsq : wedgeSign j (I.val.erase j) * wedgeSign j (I.val.erase j) = 1 := by
        rw [wedgeSign, ← mul_pow]; norm_num
      rw [hsq, Complex.ofReal_one]
    · have hne : eraseIdx I j hj ≠ eraseIdx J j hJ := fun he => hIJ <| Subtype.ext <| by
        have hval := congrArg Subtype.val he
        simp only [eraseIdx_val] at hval
        have := congrArg (insert j) hval
        rwa [Finset.insert_erase hj, Finset.insert_erase hJ] at this
      rw [ite_eq_right hIJ, ite_eq_right hne, mul_zero, mul_zero]
  · rw [dite_eq_right hJ, mul_zero]
    have hIJ : I ≠ J := fun he => hJ (he ▸ hj)
    rw [ite_eq_right hIJ]

private theorem isGenDecomp_all (m : ℕ) : ∀ (k : ℕ) (α : CExtForm m k), IsGenDecomp m k α
  | 0, α => isGenDecomp_single ⟨0, Nat.zero_lt_one⟩ (InFormPQGen.base α)
  | k + 1, α => by
    have hexp : α = ∑ I : FormIdx (2 * m) (k + 1),
        (cExtBasis m (k + 1)).repr α I • cExtBasis m (k + 1) I :=
      ((cExtBasis m (k + 1)).sum_repr α).symm
    rw [hexp]
    refine isGenDecomp_sum Finset.univ _ fun I _ => isGenDecomp_smul _ ?_
    have hne : I.val.Nonempty := Finset.card_pos.mp (by rw [I.prop]; omega)
    rcases hne with ⟨j, hj⟩
    rw [cWedgeUnit_basis_erase I hj]
    refine isGenDecomp_smul _ ?_
    rcases isGenDecomp_all m k (cExtBasis m k (eraseIdx I j hj)) with ⟨f, hf, hfeq⟩
    rw [hfeq, map_sum]
    exact isGenDecomp_sum Finset.univ _ fun p _ => cWedgeUnit_single_decomp j p (hf p)

private theorem inFormPQGen_of_mem_formPQAt {m p q k : ℕ} (hpq : p + q = k)
    {α : CExtForm m k} (hα : α ∈ FormPQAt m p q k) :
    InFormPQGen m p q α := by
  rcases isGenDecomp_all m k α with ⟨f, hf, hfeq⟩
  let p₀ : Fin (k + 1) := ⟨p, by omega⟩
  have hzero : ∀ r : Fin (k + 1), r ≠ p₀ → f r = 0 := fun r hr => by
    have hrp : (r.1, k - r.1) ≠ (p, q) := fun he => hr (Fin.ext (congrArg Prod.fst he))
    have hinner : ⟪f r, α⟫_ℂ = 0 :=
      formPQ_orthogonal hrp (inFormPQGen_mem_formPQAt (hf r)) hα
    have hsum : ⟪f r, α⟫_ℂ = ⟪f r, f r⟫_ℂ := by
      rw [hfeq, inner_sum, Finset.sum_eq_single r]
      · intro s _ hsr
        have hsr' : (r.1, k - r.1) ≠ (s.1, k - s.1) := fun he =>
          hsr (Fin.ext (congrArg Prod.fst he).symm)
        exact formPQ_orthogonal hsr' (inFormPQGen_mem_formPQAt (hf r))
          (inFormPQGen_mem_formPQAt (hf s))
      · intro hm; exact absurd (Finset.mem_univ r) hm
    exact inner_self_eq_zero.mp (hsum.symm.trans hinner)
  have heq : α = f p₀ := by
    rw [hfeq, Finset.sum_eq_single p₀]
    · intro r _ hr; exact hzero r hr
    · intro hm; exact absurd (Finset.mem_univ p₀) hm
  have hfp := hf p₀
  have hsub : k - p₀.1 = q := by dsimp [p₀]; omega
  rw [heq]
  simpa [p₀, hsub] using hfp

private theorem mem_formPQAt_self_iff {m p q : ℕ} {α : CExtForm m (p + q)} :
    α ∈ FormPQAt m p q (p + q) ↔ α ∈ FormPQ m p q := by
  rw [FormPQAt, dite_eq_left (rfl : p + q = p + q)]
  constructor
  · rintro ⟨β, hβ, rfl⟩; simpa [cExtFormCast_refl] using hβ
  · intro hα; exact ⟨α, hα, cExtFormCast_refl α⟩

/-- `Λ^{p+q}(J0)` acts as `(-i)^p i^q` on `FormPQ m p q`. -/
theorem compoundCExtOp_J0_of_mem_formPQ {m p q : ℕ} {α : CExtForm m (p + q)}
    (hα : α ∈ FormPQ m p q) :
    compoundCExtOp m (p + q) (J0 m) α = ((-Complex.I) ^ p * Complex.I ^ q) • α :=
  inFormPQGen_J0 (inFormPQGen_of_mem_formPQAt rfl (mem_formPQAt_self_iff.mpr hα))

/-- Every real `2m × 2m` matrix commuting with `J0 m` preserves `FormPQ m p q` under
`compoundCExtOp`. -/
theorem compoundCExtOp_mem_formPQ {m p q : ℕ} {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hB : B * J0 m = J0 m * B) {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    compoundCExtOp m (p + q) B α ∈ FormPQ m p q :=
  mem_formPQAt_self_iff.mp <| inFormPQGen_mem_formPQAt <|
    inFormPQGen_compoundCExtOp hB (inFormPQGen_of_mem_formPQAt rfl (mem_formPQAt_self_iff.mpr hα))

theorem metricWeightCExtOp_mem_formPQ {m p q : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    cMatrixOp (metricWeightMatrix (p + q) A) α ∈ FormPQ m p q := by
  have heq : cMatrixOp (metricWeightMatrix (p + q) A) α =
      (Real.sqrt A.det : ℂ) • compoundCExtOp m (p + q) A⁻¹ α := by
    apply (cExtBasis m (p + q)).repr.injective; ext I
    rw [cMatrixOp_repr, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      compoundCExtOp, cMatrixOp_repr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [metricWeightMatrix, Matrix.smul_apply, mul_assoc]
  rw [heq]
  exact Submodule.smul_mem _ _
    (compoundCExtOp_mem_formPQ ((isHermitianMatrix_iff_comm _).mp (isHermitianMatrix_inv h hH)) hα)

theorem metricWeightInvCExtOp_mem_formPQ {m p q : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (_h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    cMatrixOp (metricWeightInvMatrix (p + q) A) α ∈ FormPQ m p q := by
  have heq : cMatrixOp (metricWeightInvMatrix (p + q) A) α =
      ((Real.sqrt A.det)⁻¹ : ℂ) • compoundCExtOp m (p + q) A α := by
    apply (cExtBasis m (p + q)).repr.injective; ext I
    rw [cMatrixOp_repr, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      compoundCExtOp, cMatrixOp_repr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [metricWeightInvMatrix, Matrix.smul_apply, mul_assoc]
  rw [heq]
  exact Submodule.smul_mem _ _
    (compoundCExtOp_mem_formPQ ((isHermitianMatrix_iff_comm _).mp hH) hα)

theorem formPQ_orth_metricWeight {m p₁ q₁ p₂ q₂ k : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) (h1 : p₁ + q₁ = k) (h2 : p₂ + q₂ = k)
    {α β : CExtForm m k} (hα : α ∈ FormPQAt m p₁ q₁ k) (hβ : β ∈ FormPQAt m p₂ q₂ k) :
    ⟪cMatrixOp (metricWeightMatrix k A) α, β⟫_ℂ = 0 := by
  have hm : cMatrixOp (metricWeightMatrix k A) α ∈ FormPQAt m p₁ q₁ k := by
    rw [FormPQAt, dite_eq_left h1] at hα ⊢
    rcases hα with ⟨α₀, hα₀, rfl⟩
    refine ⟨cMatrixOp (metricWeightMatrix (p₁ + q₁) A) α₀,
      metricWeightCExtOp_mem_formPQ h hH hα₀, ?_⟩
    subst h1; rfl
  exact formPQ_orthogonal hne hm hβ

end BotgeAnalysis2Lean.Kahler
