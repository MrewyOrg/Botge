/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.WittenDeformation
public import BotgeAnalysis2Lean.Core.Complexification

/-!
# Complexified Periodic Forms & Flat `U(1)` Gauge Reduction (Part V, Frontier 5.3b helper)

Complex smooth `ℤⁿ`-periodic `k`-forms `CSPForm n k := Complexify (SPForm n k)`, flat `U(1)`
twisted exterior derivative `d_A ω = dω + i • (A ∧ ω)`, `d_A² = 0` for closed real `1`-forms `A`,
unitary gauge transformation `u1GaugeEquiv φ`, smooth gauge reduction `A_j = α_j + ∂_j φ` via
`smoothHodge_decomp`, and `twistedDeRhamGaugeEquiv : TwistedDeRham A k ≃ₗ[ℂ] TwistedDeRham α k`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-- Local `CommRing` instance on `SmoothPeriodic n` reusing existing operations. -/
local instance spCommRingTC (n : ℕ) : CommRing (SmoothPeriodic n) :=
  { (inferInstance : AddCommGroup (SmoothPeriodic n)),
    (inferInstance : Mul (SmoothPeriodic n)),
    (inferInstance : One (SmoothPeriodic n)) with
    mul_assoc := fun a b c => sp_ext fun x => mul_assoc (a x) (b x) (c x)
    one_mul := fun a => sp_ext fun x => one_mul (a x)
    mul_one := fun a => sp_ext fun x => mul_one (a x)
    left_distrib := fun a b c => sp_ext fun x => mul_add (a x) (b x) (c x)
    right_distrib := fun a b c => sp_ext fun x => add_mul (a x) (b x) (c x)
    zero_mul := fun a => sp_ext fun x => zero_mul (a x)
    mul_zero := fun a => sp_ext fun x => mul_zero (a x)
    mul_comm := fun a b => sp_ext fun x => mul_comm (a x) (b x) }

/-! ### Part 1: Complexified smooth periodic forms and flat `U(1)` twisted differential -/

/-- Smooth complex `ℤⁿ`-periodic `k`-form on `𝕋ⁿ`. -/
abbrev CSPForm (n k : ℕ) : Type := Complexify (SPForm n k)

/-- Constant real 1-form `α : Fin n → ℝ` viewed as `Fin n → SmoothPeriodic n`. -/
def constOneForm {n : ℕ} (α : Fin n → ℝ) : Fin n → SmoothPeriodic n :=
  fun j => spConst n (α j)

/-- Holonomy vector `α_j = ∫_{𝕋ⁿ} A_j` of a smooth real 1-form `A`. -/
def holonomyVec {n : ℕ} (A : Fin n → SmoothPeriodic n) : Fin n → ℝ :=
  fun j => spIntegral (A j)

/-- Integrality predicate `α ∈ (2πℤ)ⁿ` for flat `U(1)` holonomy. -/
def IsIntegralHolonomy {n : ℕ} (α : Fin n → ℝ) : Prop :=
  ∃ m : Freq n, ∀ j : Fin n, α j = 2 * Real.pi * (m j : ℝ)

/-- Real wedge product with a smooth 1-form `A : Fin n → SmoothPeriodic n`. -/
def spWedgeOneForm {n : ℕ} (A : Fin n → SmoothPeriodic n) (k : ℕ) :
    SPForm n k →ₗ[ℝ] SPForm n (k + 1) where
  toFun ω J := ∑ j : Fin n, A j * spCoordWedge j ω J
  map_add' ω η := by
    funext J; apply sp_ext; intro x
    simp only [Pi.add_apply, sp_add_apply, sp_sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · simp only [spCoordWedge, dite_eq_left hj, Pi.add_apply, sp_mul_apply, sp_smul_apply,
        sp_add_apply]; ring
    · simp [spCoordWedge, hj]
  map_smul' c ω := by
    funext J; apply sp_ext; intro x
    simp only [Pi.smul_apply, RingHom.id_apply, sp_smul_apply, sp_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · simp only [spCoordWedge, dite_eq_left hj, Pi.smul_apply, sp_mul_apply, sp_smul_apply]; ring
    · simp [spCoordWedge, hj]

/-- Flat `U(1)` twisted exterior derivative `d_A ω = dω + i • (A ∧ ω)` on `CSPForm n k`. -/
def twistedD {n : ℕ} (A : Fin n → SmoothPeriodic n) (k : ℕ) :
    CSPForm n k →ₗ[ℂ] CSPForm n (k + 1) :=
  Complexify.mapLM (spD n k) + Complex.I • Complexify.mapLM (spWedgeOneForm A k)

/-- Explicit real/imaginary action of `twistedD`. -/
theorem twistedD_apply {n : ℕ} (A : Fin n → SmoothPeriodic n) (k : ℕ) (ω : CSPForm n k) :
    twistedD A k ω =
      ⟨spD n k ω.re - spWedgeOneForm A k ω.im,
       spD n k ω.im + spWedgeOneForm A k ω.re⟩ := by
  apply Complexify.ext
  · funext J; apply sp_ext; intro x
    simp only [twistedD, LinearMap.add_apply, LinearMap.smul_apply, Complexify.add_re,
      Complexify.I_smul_re, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
      sp_add_apply, sp_neg_apply, sp_sub_apply]
    change (spD n k ω.re J).toFun x + -((spWedgeOneForm A k ω.im J).toFun x) = _
    ring
  · funext J; apply sp_ext; intro x
    simp only [twistedD, LinearMap.add_apply, LinearMap.smul_apply, Complexify.add_im,
      Complexify.I_smul_im, Pi.add_apply, sp_add_apply]
    rfl

/-- `A ∧ (A ∧ ω) = 0` for every smooth real 1-form `A`. -/
theorem spWedgeOneForm_comp_self {n : ℕ} (A : Fin n → SmoothPeriodic n) (k : ℕ)
    (ω : SPForm n k) :
    spWedgeOneForm A (k + 1) (spWedgeOneForm A k ω) = 0 := by
  funext K; apply sp_ext; intro x
  simp only [spWedgeOneForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sp_zero_apply,
    sp_sum_apply]
  have hmem2 : ∀ {a b : Fin n}, a ∈ K.val → b ∈ K.val → a ≠ b →
      (K.val.erase a).erase b ∈ Set.powersetCard (Fin n) k := fun {a b} ha hb hne => by
    have h1 : b ∈ K.val.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
    change ((K.val.erase a).erase b).card = k
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ha]
    have hc : K.val.card = k + 2 := K.2; omega
  have hexp : ∀ j : Fin n,
      (A j * spCoordWedge j (fun J => ∑ l : Fin n, A l * spCoordWedge l ω J) K) x =
      ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (A j x * A l x * ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ x)
      else 0 := fun j => by
    by_cases hj : j ∈ K.val
    · rw [sp_mul_apply, spCoordWedge, dite_eq_left hj, sp_smul_apply, sp_sum_apply, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hne : j = l
      · subst hne
        have hnot : j ∉ (eraseIdx K j hj).val := Finset.notMem_erase j K.val
        rw [sp_mul_apply, spCoordWedge, dite_eq_right hnot, dite_eq_right (fun h => h.2.2 rfl)]
        simp
      · by_cases hl : l ∈ K.val
        · have hl' : l ∈ (eraseIdx K j hj).val := Finset.mem_erase.mpr ⟨Ne.symm hne, hl⟩
          rw [sp_mul_apply, spCoordWedge, dite_eq_left hl',
            dite_eq_left (⟨hj, hl, hne⟩ : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l), sp_smul_apply]
          have hsub_er : eraseIdx (eraseIdx K j hj) l hl' =
              ⟨(K.val.erase j).erase l, hmem2 hj hl hne⟩ := Subtype.ext rfl
          rw [hsub_er, show (eraseIdx K j hj).val = K.val.erase j from rfl]; ring
        · have hl' : l ∉ (eraseIdx K j hj).val := fun h => hl (Finset.mem_of_mem_erase h)
          rw [sp_mul_apply, spCoordWedge, dite_eq_right hl',
            dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hl h.2.1)]
          simp
    · rw [sp_mul_apply, spCoordWedge, dite_eq_right hj, sp_zero_apply, mul_zero]
      symm; exact Finset.sum_eq_zero fun l _ => by
        rw [dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hj h.1)]
  simp_rw [hexp]
  have hneg : (∑ j : Fin n, ∑ l : Fin n,
      if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (A j x * A l x * ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ x)
      else 0) =
    -(∑ j : Fin n, ∑ l : Fin n,
      if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (A j x * A l x * ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ x)
      else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : l ∈ K.val ∧ j ∈ K.val ∧ l ≠ j
    · have h' : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l := ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [dite_eq_left h, dite_eq_left h']
      have her : (K.val.erase l).erase j = (K.val.erase j).erase l := Finset.erase_right_comm
      have hsub : (⟨(K.val.erase l).erase j, hmem2 h.1 h.2.1 h.2.2⟩ : FormIdx n k) =
          ⟨(K.val.erase j).erase l, hmem2 h.2.1 h.1 h.2.2.symm⟩ := Subtype.ext her
      rw [hsub]
      let S : Finset (Fin n) := (K.val.erase j).erase l
      have h1 : K.val.erase l = insert j S := by
        dsimp only [S]; rw [← her]
        exact (Finset.insert_erase (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)).symm
      have h2 : K.val.erase j = insert l S :=
        (Finset.insert_erase (Finset.mem_erase.mpr ⟨h.2.2, h.1⟩)).symm
      have hj_not : j ∉ S := fun hm => (Finset.notMem_erase j K.val) (Finset.mem_of_mem_erase hm)
      have hl_not : l ∉ S := Finset.notMem_erase l _
      have hgoal : wedgeSign l (insert j S) * wedgeSign j S =
          -(wedgeSign j (insert l S) * wedgeSign l S) := by
        by_cases hlt : l < j
        · have hnot : ¬ j < l := not_lt.mpr hlt.le
          rw [wedgeSign_insert_of_lt hlt hl_not, wedgeSign_insert_of_not_lt hnot]; ring
        · have hlt' : j < l := lt_of_le_of_ne (not_lt.mp hlt) h.2.2.symm
          rw [wedgeSign_insert_of_not_lt hlt, wedgeSign_insert_of_lt hlt' hj_not]; ring
      have hanti : wedgeSign l (K.val.erase l) * wedgeSign j ((K.val.erase l).erase j) =
          -(wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) := by
        rw [her]
        exact (congrArg₂ (· * ·) (congrArg (wedgeSign l) h1) rfl).trans
          (hgoal.trans (congrArg Neg.neg (congrArg₂ (· * ·) (congrArg (wedgeSign j) h2.symm) rfl)))
      rw [hanti]; ring
    · have h' : ¬ (j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l) := fun hh => h ⟨hh.2.1, hh.1, hh.2.2.symm⟩
      rw [dite_eq_right h', dite_eq_right h, neg_zero]
  linarith

/-- Leibniz anticommutator `d(A ∧ ω) + A ∧ dω = 0` when `A` is closed (`∂_i A_j = ∂_j A_i`). -/
theorem spD_wedgeOneForm_anti {n : ℕ} (A : Fin n → SmoothPeriodic n)
    (hA : ∀ i j : Fin n, SmoothPeriodic.partialDeriv n i (A j) =
      SmoothPeriodic.partialDeriv n j (A i))
    (k : ℕ) (ω : SPForm n k) :
    spD n (k + 1) (spWedgeOneForm A k ω) + spWedgeOneForm A (k + 1) (spD n k ω) = 0 := by
  funext K; apply sp_ext; intro x
  rw [Pi.add_apply, sp_add_apply, Pi.zero_apply, sp_zero_apply]
  have hmem2 : ∀ {a b : Fin n}, a ∈ K.val → b ∈ K.val → a ≠ b →
      (K.val.erase a).erase b ∈ Set.powersetCard (Fin n) k := fun {a b} ha hb hne => by
    have h1 : b ∈ K.val.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
    change ((K.val.erase a).erase b).card = k
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ha]
    have hc : K.val.card = k + 2 := K.2; omega
  have hsign_anti : ∀ {j l : Fin n}, j ∈ K.val → l ∈ K.val → j ≠ l →
      wedgeSign l (K.val.erase l) * wedgeSign j ((K.val.erase l).erase j) =
      -(wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) :=
    fun {j l} hj hl hne => by
      have her : (K.val.erase l).erase j = (K.val.erase j).erase l := Finset.erase_right_comm
      let S : Finset (Fin n) := (K.val.erase j).erase l
      have h1 : K.val.erase l = insert j S := by
        dsimp only [S]; rw [← her]
        exact (Finset.insert_erase (Finset.mem_erase.mpr ⟨hne, hj⟩)).symm
      have h2 : K.val.erase j = insert l S :=
        (Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hl⟩)).symm
      have hj_not : j ∉ S := fun hm => (Finset.notMem_erase j K.val) (Finset.mem_of_mem_erase hm)
      have hl_not : l ∉ S := Finset.notMem_erase l _
      have hgoal : wedgeSign l (insert j S) * wedgeSign j S =
          -(wedgeSign j (insert l S) * wedgeSign l S) := by
        by_cases hlt : l < j
        · have hnot : ¬ j < l := not_lt.mpr hlt.le
          rw [wedgeSign_insert_of_lt hlt hl_not, wedgeSign_insert_of_not_lt hnot]; ring
        · have hlt' : j < l := lt_of_le_of_ne (not_lt.mp hlt) hne
          rw [wedgeSign_insert_of_not_lt hlt, wedgeSign_insert_of_lt hlt' hj_not]; ring
      rw [her]
      exact (congrArg₂ (· * ·) (congrArg (wedgeSign l) h1) rfl).trans
        (hgoal.trans (congrArg Neg.neg (congrArg₂ (· * ·) (congrArg (wedgeSign j) h2.symm) rfl)))
  have h1 : (spD n (k + 1) (spWedgeOneForm A k ω) K) x =
      (∑ j : Fin n, ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (SmoothPeriodic.partialDeriv n j (A l) x *
            ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ x) else 0) +
      (∑ j : Fin n, ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (A l x * SmoothPeriodic.partialDeriv n j
            (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩) x) else 0) := by
    rw [spD_eq_sum_coord, sp_sum_apply, ← Finset.sum_add_distrib]
    have hsplit : ∀ j : Fin n,
        spCoordWedge j (fun J => SmoothPeriodic.partialDeriv n j (spWedgeOneForm A k ω J)) K x =
        (∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
          (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
            (SmoothPeriodic.partialDeriv n j (A l) x *
              ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ x) else 0) +
        (∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
          (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
            (A l x * SmoothPeriodic.partialDeriv n j
              (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩) x) else 0) := fun j => by
      by_cases hj : j ∈ K.val
      · rw [spCoordWedge, dite_eq_left hj, sp_smul_apply]
        change wedgeSign j (K.val.erase j) *
          SmoothPeriodic.partialDeriv n j (∑ l : Fin n, A l * spCoordWedge l ω (eraseIdx K j hj)) x
          = _
        rw [sp_pd_sum, sp_sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hne : j = l
        · subst hne
          have hnot : j ∉ (eraseIdx K j hj).val := Finset.notMem_erase j K.val
          rw [spCoordWedge, dite_eq_right hnot,
            dite_eq_right (fun h : j ∈ K.val ∧ j ∈ K.val ∧ j ≠ j => h.2.2 rfl),
            dite_eq_right (fun h : j ∈ K.val ∧ j ∈ K.val ∧ j ≠ j => h.2.2 rfl),
            mul_zero, show (0 : SmoothPeriodic n) = spConst n 0 from rfl, sp_pd_const,
            sp_zero_apply, mul_zero, add_zero]
        · by_cases hl : l ∈ K.val
          · have hl' : l ∈ (eraseIdx K j hj).val := Finset.mem_erase.mpr ⟨Ne.symm hne, hl⟩
            rw [spCoordWedge, dite_eq_left hl',
              dite_eq_left (⟨hj, hl, hne⟩ : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l),
              dite_eq_left (⟨hj, hl, hne⟩ : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l),
              sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply, sp_pd_smul, sp_smul_apply,
              sp_smul_apply]
            have hsub_er : eraseIdx (eraseIdx K j hj) l hl' =
                ⟨(K.val.erase j).erase l, hmem2 hj hl hne⟩ := Subtype.ext rfl
            rw [hsub_er, show (eraseIdx K j hj).val = K.val.erase j from rfl]; ring
          · have hl' : l ∉ (eraseIdx K j hj).val := fun h => hl (Finset.mem_of_mem_erase h)
            rw [spCoordWedge, dite_eq_right hl',
              dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hl h.2.1),
              dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hl h.2.1),
              mul_zero, show (0 : SmoothPeriodic n) = spConst n 0 from rfl, sp_pd_const,
              sp_zero_apply, mul_zero, add_zero]
      · rw [spCoordWedge, dite_eq_right hj, sp_zero_apply]
        rw [Finset.sum_eq_zero fun l _ =>
              dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hj h.1),
            Finset.sum_eq_zero fun l _ =>
              dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hj h.1),
            add_zero]
    simp_rw [hsplit]
  have h2 : (spWedgeOneForm A (k + 1) (spD n k ω) K) x =
      ∑ j : Fin n, ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (A j x * SmoothPeriodic.partialDeriv n l
            (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩) x) else 0 := by
    change (∑ j : Fin n, A j * spCoordWedge j (spD n k ω) K) x = _
    rw [sp_sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ K.val
    · rw [sp_mul_apply, spCoordWedge, dite_eq_left hj, sp_smul_apply, spD_eq_sum_coord,
        sp_sum_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hne : j = l
      · subst hne
        have hnot : j ∉ (eraseIdx K j hj).val := Finset.notMem_erase j K.val
        rw [spCoordWedge, dite_eq_right hnot, dite_eq_right (fun h => h.2.2 rfl)]; simp
      · by_cases hl : l ∈ K.val
        · have hl' : l ∈ (eraseIdx K j hj).val := Finset.mem_erase.mpr ⟨Ne.symm hne, hl⟩
          rw [spCoordWedge, dite_eq_left hl',
            dite_eq_left (⟨hj, hl, hne⟩ : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l), sp_smul_apply]
          have hsub_er : eraseIdx (eraseIdx K j hj) l hl' =
              ⟨(K.val.erase j).erase l, hmem2 hj hl hne⟩ := Subtype.ext rfl
          rw [hsub_er, show (eraseIdx K j hj).val = K.val.erase j from rfl]; ring
        · have hl' : l ∉ (eraseIdx K j hj).val := fun h => hl (Finset.mem_of_mem_erase h)
          rw [spCoordWedge, dite_eq_right hl',
            dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hl h.2.1)]; simp
    · rw [sp_mul_apply, spCoordWedge, dite_eq_right hj, sp_zero_apply, mul_zero]
      symm; exact Finset.sum_eq_zero fun l _ =>
        dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hj h.1)
  have hcur_zero : (∑ j : Fin n, ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
      (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
        (SmoothPeriodic.partialDeriv n j (A l) x *
          ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ x) else 0) = 0 := by
    have hneg : (∑ j : Fin n, ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (SmoothPeriodic.partialDeriv n j (A l) x *
            ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ x) else 0) =
      -(∑ j : Fin n, ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (SmoothPeriodic.partialDeriv n j (A l) x *
            ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ x) else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : l ∈ K.val ∧ j ∈ K.val ∧ l ≠ j
      · have h' : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l := ⟨h.2.1, h.1, h.2.2.symm⟩
        rw [dite_eq_left h, dite_eq_left h']
        have hsub : (⟨(K.val.erase l).erase j, hmem2 h.1 h.2.1 h.2.2⟩ : FormIdx n k) =
            ⟨(K.val.erase j).erase l, hmem2 h.2.1 h.1 h.2.2.symm⟩ :=
          Subtype.ext Finset.erase_right_comm
        rw [hsub, hA l j, hsign_anti h.2.1 h.1 h.2.2.symm]; ring
      · have h' : ¬ (j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l) := fun hh => h ⟨hh.2.1, hh.1, hh.2.2.symm⟩
        rw [dite_eq_right h', dite_eq_right h, neg_zero]
    linarith
  have hcancel : (∑ j : Fin n, ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
      (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
        (A l x * SmoothPeriodic.partialDeriv n j
          (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩) x) else 0) +
    (∑ j : Fin n, ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
      (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
        (A j x * SmoothPeriodic.partialDeriv n l
          (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩) x) else 0) = 0 := by
    rw [Finset.sum_comm (s := Finset.univ)
      (f := fun j l => if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          (A j x * SmoothPeriodic.partialDeriv n l
            (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩) x) else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l
    · have h' : l ∈ K.val ∧ j ∈ K.val ∧ l ≠ j := ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [dite_eq_left h, dite_eq_left h']
      have hsub : (⟨(K.val.erase l).erase j, hmem2 h.2.1 h.1 h.2.2.symm⟩ : FormIdx n k) =
          ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩ :=
        Subtype.ext Finset.erase_right_comm
      rw [hsub, hsign_anti h.1 h.2.1 h.2.2]; ring
    · have h' : ¬ (l ∈ K.val ∧ j ∈ K.val ∧ l ≠ j) := fun hh => h ⟨hh.2.1, hh.1, hh.2.2.symm⟩
      rw [dite_eq_right h, dite_eq_right h', add_zero]
  rw [h1, h2, hcur_zero, zero_add, hcancel]

/-- `d_A ∘ d_A = 0` for every closed smooth real 1-form `A`. -/
theorem twistedD_comp_twistedD {n : ℕ} (A : Fin n → SmoothPeriodic n)
    (hA : ∀ i j : Fin n, SmoothPeriodic.partialDeriv n i (A j) =
      SmoothPeriodic.partialDeriv n j (A i))
    (k : ℕ) (ω : CSPForm n k) :
    twistedD A (k + 1) (twistedD A k ω) = 0 := by
  rw [twistedD_apply, twistedD_apply]
  have hd2 := spD_comp_spD n k
  have hAA := spWedgeOneForm_comp_self A k
  have hanti := spD_wedgeOneForm_anti A hA k
  apply Complexify.ext
  · change spD n (k + 1) (spD n k ω.re - spWedgeOneForm A k ω.im) -
      spWedgeOneForm A (k + 1) (spD n k ω.im + spWedgeOneForm A k ω.re) = 0
    rw [map_sub, map_add, hd2, hAA, zero_sub, add_zero]
    have hi := hanti ω.im
    calc -(spD n (k + 1) (spWedgeOneForm A k ω.im)) - spWedgeOneForm A (k + 1) (spD n k ω.im)
        = -(spD n (k + 1) (spWedgeOneForm A k ω.im) +
            spWedgeOneForm A (k + 1) (spD n k ω.im)) := by abel
      _ = 0 := by rw [hi, neg_zero]
  · change spD n (k + 1) (spD n k ω.im + spWedgeOneForm A k ω.re) +
      spWedgeOneForm A (k + 1) (spD n k ω.re - spWedgeOneForm A k ω.im) = 0
    rw [map_add, map_sub, hd2, hAA, zero_add, sub_zero, hanti ω.re]

/-! ### Part 2: Smooth `U(1)` gauge reduction `A = α + dφ` and twisted cohomology -/

/-- Smooth `cos φ` and `sin φ` on `𝕋ⁿ`. -/
def spCos {n : ℕ} (φ : SmoothPeriodic n) : SmoothPeriodic n where
  toFun x := Real.cos (φ x)
  smooth := Real.contDiff_cos.comp φ.smooth
  periodic x m := by change Real.cos (φ (x + _)) = Real.cos (φ x); rw [φ.periodic x m]

/-- Smooth `sin φ` on `𝕋ⁿ`. -/
def spSin {n : ℕ} (φ : SmoothPeriodic n) : SmoothPeriodic n where
  toFun x := Real.sin (φ x)
  smooth := Real.contDiff_sin.comp φ.smooth
  periodic x m := by change Real.sin (φ (x + _)) = Real.sin (φ x); rw [φ.periodic x m]

theorem sp_pd_spCos {n : ℕ} (j : Fin n) (φ : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (spCos φ) =
      -(SmoothPeriodic.partialDeriv n j φ * spSin φ) := by
  apply sp_ext; intro x
  rw [sp_pd_apply, sp_neg_apply, sp_mul_apply, sp_pd_apply]
  have hd : DifferentiableAt ℝ φ.toFun x := (φ.smooth.differentiable (by simp)) x
  have hc : HasFDerivAt (Real.cos ∘ φ.toFun)
      ((-Real.sin (φ.toFun x)) • fderiv ℝ φ.toFun x) x :=
    (Real.hasDerivAt_cos (φ.toFun x)).comp_hasFDerivAt x hd.hasFDerivAt
  rw [show (spCos φ).toFun = Real.cos ∘ φ.toFun from rfl, hc.fderiv]
  simp only [smul_apply, smul_eq_mul]; change _ = -(_ * Real.sin (φ.toFun x)); ring

theorem sp_pd_spSin {n : ℕ} (j : Fin n) (φ : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (spSin φ) =
      SmoothPeriodic.partialDeriv n j φ * spCos φ := by
  apply sp_ext; intro x
  rw [sp_pd_apply, sp_mul_apply, sp_pd_apply]
  have hd : DifferentiableAt ℝ φ.toFun x := (φ.smooth.differentiable (by simp)) x
  have hc : HasFDerivAt (Real.sin ∘ φ.toFun)
      (Real.cos (φ.toFun x) • fderiv ℝ φ.toFun x) x :=
    (Real.hasDerivAt_sin (φ.toFun x)).comp_hasFDerivAt x hd.hasFDerivAt
  rw [show (spSin φ).toFun = Real.sin ∘ φ.toFun from rfl, hc.fderiv]
  simp only [smul_apply, smul_eq_mul]; change _ = _ * Real.cos (φ.toFun x); ring

/-- Smooth unitary `U(1)` gauge transformation `ω ↦ e^{i φ} ω` on `CSPForm n k`. -/
def u1GaugeEquiv {n : ℕ} (φ : SmoothPeriodic n) (k : ℕ) :
    CSPForm n k ≃ₗ[ℂ] CSPForm n k where
  toFun ω :=
    ⟨spMulForm (spCos φ) ω.re - spMulForm (spSin φ) ω.im,
     spMulForm (spCos φ) ω.im + spMulForm (spSin φ) ω.re⟩
  invFun ω :=
    ⟨spMulForm (spCos φ) ω.re + spMulForm (spSin φ) ω.im,
     spMulForm (spCos φ) ω.im - spMulForm (spSin φ) ω.re⟩
  map_add' ω η := by
    apply Complexify.ext <;> funext I <;> apply sp_ext <;> intro x <;>
      simp only [spMulForm, Complexify.add_re, Complexify.add_im, Pi.add_apply, Pi.sub_apply,
        sp_add_apply, sp_sub_apply, sp_mul_apply] <;> ring
  map_smul' z ω := by
    apply Complexify.ext <;> funext I <;> apply sp_ext <;> intro x <;>
      simp only [spMulForm, RingHom.id_apply, Complexify.complex_smul_re,
        Complexify.complex_smul_im, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        sp_add_apply, sp_sub_apply, sp_mul_apply, sp_smul_apply] <;> ring
  left_inv ω := by
    apply Complexify.ext <;> funext I <;> apply sp_ext <;> intro x
    · change Real.cos (φ x) * (Real.cos (φ x) * ω.re I x - Real.sin (φ x) * ω.im I x) +
        Real.sin (φ x) * (Real.cos (φ x) * ω.im I x + Real.sin (φ x) * ω.re I x) = ω.re I x
      linear_combination ω.re I x * Real.cos_sq_add_sin_sq (φ x)
    · change Real.cos (φ x) * (Real.cos (φ x) * ω.im I x + Real.sin (φ x) * ω.re I x) -
        Real.sin (φ x) * (Real.cos (φ x) * ω.re I x - Real.sin (φ x) * ω.im I x) = ω.im I x
      linear_combination ω.im I x * Real.cos_sq_add_sin_sq (φ x)
  right_inv ω := by
    apply Complexify.ext <;> funext I <;> apply sp_ext <;> intro x
    · change Real.cos (φ x) * (Real.cos (φ x) * ω.re I x + Real.sin (φ x) * ω.im I x) -
        Real.sin (φ x) * (Real.cos (φ x) * ω.im I x - Real.sin (φ x) * ω.re I x) = ω.re I x
      linear_combination ω.re I x * Real.cos_sq_add_sin_sq (φ x)
    · change Real.cos (φ x) * (Real.cos (φ x) * ω.im I x - Real.sin (φ x) * ω.re I x) +
        Real.sin (φ x) * (Real.cos (φ x) * ω.re I x + Real.sin (φ x) * ω.im I x) = ω.im I x
      linear_combination ω.im I x * Real.cos_sq_add_sin_sq (φ x)

/-- Unitary gauge intertwining: if `A_j = α_j + ∂_j φ`, then `e^{iφ} d_A (e^{-iφ} ω) = d_α ω`. -/
theorem u1GaugeEquiv_intertwines {n : ℕ} (A α : Fin n → SmoothPeriodic n) (φ : SmoothPeriodic n)
    (hA : ∀ j : Fin n, A j = α j + SmoothPeriodic.partialDeriv n j φ) (k : ℕ) (ω : CSPForm n k) :
    u1GaugeEquiv φ (k + 1) (twistedD A k ((u1GaugeEquiv φ k).symm ω)) = twistedD α k ω := by
  have hd_mul : ∀ (a : SmoothPeriodic n) (η : SPForm n k),
      spD n k (spMulForm a η) = spMulForm a (spD n k η) + spWedgeGrad a η := spD_mul
  have hw_d : ∀ (a : SmoothPeriodic n) (η : SPForm n k),
      spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j a) k η = spWedgeGrad a η :=
    fun _ _ => rfl
  have hcos_d : ∀ η : SPForm n k, spWedgeGrad (spCos φ) η = -(spMulForm (spSin φ)
      (spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k η)) := fun η => by
    funext J; apply sp_ext; intro x
    simp only [spWedgeGrad, spWedgeOneForm, spMulForm, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.neg_apply, sp_neg_apply, sp_mul_apply, sp_sum_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [sp_pd_spCos, sp_neg_apply, sp_mul_apply]; ring
  have hsin_d : ∀ η : SPForm n k, spWedgeGrad (spSin φ) η =
      spMulForm (spCos φ) (spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k η) :=
    fun η => by
      funext J; apply sp_ext; intro x
      simp only [spWedgeGrad, spWedgeOneForm, spMulForm, LinearMap.coe_mk, AddHom.coe_mk,
        sp_mul_apply, sp_sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [sp_pd_spSin, sp_mul_apply]; ring
  have hA_split : ∀ η : SPForm n k,
      spWedgeOneForm A k η = spWedgeOneForm α k η +
        spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k η := fun η => by
    funext J; apply sp_ext; intro x
    simp only [spWedgeOneForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, sp_add_apply,
      sp_sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hA j, sp_mul_apply, sp_add_apply, sp_mul_apply, sp_mul_apply]; ring
  have hre : spD n k ((u1GaugeEquiv φ k).symm ω).re -
      spWedgeOneForm A k ((u1GaugeEquiv φ k).symm ω).im =
      spMulForm (spCos φ) (spD n k ω.re - spWedgeOneForm α k ω.im) +
      spMulForm (spSin φ) (spD n k ω.im + spWedgeOneForm α k ω.re) := by
    change spD n k (spMulForm (spCos φ) ω.re + spMulForm (spSin φ) ω.im) -
      spWedgeOneForm A k (spMulForm (spCos φ) ω.im - spMulForm (spSin φ) ω.re) = _
    rw [map_add, hd_mul, hd_mul, hA_split, map_sub, map_sub,
      show spWedgeOneForm α k (spMulForm (spCos φ) ω.im) =
          spMulForm (spCos φ) (spWedgeOneForm α k ω.im) by
        funext J; apply sp_ext; intro x; simp only [spWedgeOneForm, spMulForm, LinearMap.coe_mk,
          AddHom.coe_mk, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases hj : j ∈ J.val <;> simp [spCoordWedge, hj]; ring,
      show spWedgeOneForm α k (spMulForm (spSin φ) ω.re) =
          spMulForm (spSin φ) (spWedgeOneForm α k ω.re) by
        funext J; apply sp_ext; intro x; simp only [spWedgeOneForm, spMulForm, LinearMap.coe_mk,
          AddHom.coe_mk, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases hj : j ∈ J.val <;> simp [spCoordWedge, hj]; ring,
      show spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k
          (spMulForm (spCos φ) ω.im) =
          spMulForm (spCos φ) (spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k ω.im)
        by
          funext J; apply sp_ext; intro x; simp only [spWedgeOneForm, spMulForm, LinearMap.coe_mk,
            AddHom.coe_mk, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ J.val <;> simp [spCoordWedge, hj]; ring,
      show spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k
          (spMulForm (spSin φ) ω.re) =
          spMulForm (spSin φ) (spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k ω.re)
        by
          funext J; apply sp_ext; intro x; simp only [spWedgeOneForm, spMulForm, LinearMap.coe_mk,
            AddHom.coe_mk, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ J.val <;> simp [spCoordWedge, hj]; ring,
      hcos_d ω.re, hsin_d ω.im]
    funext J; apply sp_ext; intro x
    simp only [spMulForm, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sp_add_apply, sp_sub_apply,
      sp_neg_apply, sp_mul_apply]; ring
  have him : spD n k ((u1GaugeEquiv φ k).symm ω).im +
      spWedgeOneForm A k ((u1GaugeEquiv φ k).symm ω).re =
      spMulForm (spCos φ) (spD n k ω.im + spWedgeOneForm α k ω.re) -
      spMulForm (spSin φ) (spD n k ω.re - spWedgeOneForm α k ω.im) := by
    change spD n k (spMulForm (spCos φ) ω.im - spMulForm (spSin φ) ω.re) +
      spWedgeOneForm A k (spMulForm (spCos φ) ω.re + spMulForm (spSin φ) ω.im) = _
    rw [map_sub, hd_mul, hd_mul, hA_split, map_add, map_add,
      show spWedgeOneForm α k (spMulForm (spCos φ) ω.re) =
          spMulForm (spCos φ) (spWedgeOneForm α k ω.re) by
        funext J; apply sp_ext; intro x; simp only [spWedgeOneForm, spMulForm, LinearMap.coe_mk,
          AddHom.coe_mk, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases hj : j ∈ J.val <;> simp [spCoordWedge, hj]; ring,
      show spWedgeOneForm α k (spMulForm (spSin φ) ω.im) =
          spMulForm (spSin φ) (spWedgeOneForm α k ω.im) by
        funext J; apply sp_ext; intro x; simp only [spWedgeOneForm, spMulForm, LinearMap.coe_mk,
          AddHom.coe_mk, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases hj : j ∈ J.val <;> simp [spCoordWedge, hj]; ring,
      show spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k
          (spMulForm (spCos φ) ω.re) =
          spMulForm (spCos φ) (spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k ω.re)
        by
          funext J; apply sp_ext; intro x; simp only [spWedgeOneForm, spMulForm, LinearMap.coe_mk,
            AddHom.coe_mk, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ J.val <;> simp [spCoordWedge, hj]; ring,
      show spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k
          (spMulForm (spSin φ) ω.im) =
          spMulForm (spSin φ) (spWedgeOneForm (fun j => SmoothPeriodic.partialDeriv n j φ) k ω.im)
        by
          funext J; apply sp_ext; intro x; simp only [spWedgeOneForm, spMulForm, LinearMap.coe_mk,
            AddHom.coe_mk, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ J.val <;> simp [spCoordWedge, hj]; ring,
      hcos_d ω.im, hsin_d ω.re]
    funext J; apply sp_ext; intro x
    simp only [spMulForm, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sp_add_apply, sp_sub_apply,
      sp_neg_apply, sp_mul_apply]; ring
  rw [twistedD_apply, twistedD_apply]
  change (⟨spMulForm (spCos φ) (spD n k _ - _) - spMulForm (spSin φ) (spD n k _ + _),
    spMulForm (spCos φ) (spD n k _ + _) + spMulForm (spSin φ) (spD n k _ - _)⟩ :
    CSPForm n (k + 1)) = _
  rw [hre, him]
  apply Complexify.ext <;> funext J <;> apply sp_ext <;> intro x
  · change Real.cos (φ x) * (Real.cos (φ x) * _ + Real.sin (φ x) * _) -
      Real.sin (φ x) * (Real.cos (φ x) * _ - Real.sin (φ x) * _) = _
    simp only [Pi.sub_apply, Pi.add_apply, sp_sub_apply, sp_add_apply]
    linear_combination ((spD n k ω.re J).toFun x - (spWedgeOneForm α k ω.im J).toFun x) *
      Real.cos_sq_add_sin_sq (φ x)
  · change Real.cos (φ x) * (Real.cos (φ x) * _ - Real.sin (φ x) * _) +
      Real.sin (φ x) * (Real.cos (φ x) * _ + Real.sin (φ x) * _) = _
    simp only [Pi.sub_apply, Pi.add_apply, sp_sub_apply, sp_add_apply]
    linear_combination ((spD n k ω.im J).toFun x + (spWedgeOneForm α k ω.re J).toFun x) *
      Real.cos_sq_add_sin_sq (φ x)

/-- Smooth gauge reduction: every closed real 1-form `A` satisfies `A_j = α_j + ∂_j φ` with
`α = holonomyVec A` and `φ : SmoothPeriodic n` (via `smoothHodge_decomp` on `𝕋ⁿ`). -/
theorem exists_gauge_potential {n : ℕ} (A : Fin n → SmoothPeriodic n)
    (hA : ∀ i j : Fin n, SmoothPeriodic.partialDeriv n i (A j) =
      SmoothPeriodic.partialDeriv n j (A i)) :
    ∃ φ : SmoothPeriodic n, ∀ j : Fin n,
      A j = spConst n (holonomyVec A j) + SmoothPeriodic.partialDeriv n j φ := by
  let e1 : FormIdx n 1 ≃ Fin n :=
    { toFun := fun I => Classical.choose (Finset.card_eq_one.mp I.2)
      invFun := fun j => ⟨{j}, Finset.card_singleton j⟩
      left_inv := fun I => Subtype.ext (Classical.choose_spec (Finset.card_eq_one.mp I.2)).symm
      right_inv := fun j => by
        have h := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton j))
        exact Finset.singleton_injective h.symm }
  let ω : SPForm n 1 := fun I => A (e1 I)
  have hdω : spD n 1 ω = 0 := by
    funext J; apply sp_ext; intro x
    obtain ⟨a, b, hab, hJ⟩ := Finset.card_eq_two.mp J.2
    have ha : a ∈ J.val := by rw [hJ]; simp
    have hb : b ∈ J.val := by rw [hJ]; simp
    change (∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) • SmoothPeriodic.partialDeriv n j (ω (eraseIdx J j hj)) else 0) x
      = 0
    rw [sp_sum_apply]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n))) (fun j _ hj => by
      have : j ∉ J.val := by rw [hJ]; exact hj
      simp [this]), Finset.sum_pair hab, dite_eq_left ha, dite_eq_left hb]
    have hera : (eraseIdx J a ha).val = {b} := by
      change J.val.erase a = {b}; rw [hJ]; exact Finset.erase_insert (by simp [hab])
    have herb : (eraseIdx J b hb).val = {a} := by
      change J.val.erase b = {a}
      rw [hJ]; ext c; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hcb, rfl | rfl⟩
        · rfl
        · exact absurd rfl hcb
      · rintro rfl; exact ⟨hab, Or.inl rfl⟩
    have hea : e1 (eraseIdx J a ha) = b := by
      have h := Classical.choose_spec (Finset.card_eq_one.mp (eraseIdx J a ha).2)
      exact Finset.singleton_injective (h.symm.trans hera)
    have heb : e1 (eraseIdx J b hb) = a := by
      have h := Classical.choose_spec (Finset.card_eq_one.mp (eraseIdx J b hb).2)
      exact Finset.singleton_injective (h.symm.trans herb)
    simp only [ω, sp_smul_apply, hea, heb, hA a b]
    have hsa : J.val.erase a = {b} := hera
    have hsb : J.val.erase b = {a} := herb
    rw [hsa, hsb]
    by_cases hlt : a < b
    · have hnot : ¬ b < a := not_lt.mpr hlt.le
      have h1 : wedgeSign a {b} = 1 := by
        rw [wedgeSign, Finset.filter_singleton, ite_eq_right hnot]; norm_num
      have h2 : wedgeSign b {a} = -1 := by
        rw [wedgeSign, Finset.filter_singleton, ite_eq_left hlt]; norm_num
      rw [h1, h2]; ring
    · have hlt' : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
      have h1 : wedgeSign a {b} = -1 := by
        rw [wedgeSign, Finset.filter_singleton, ite_eq_left hlt']; norm_num
      have h2 : wedgeSign b {a} = 1 := by
        rw [wedgeSign, Finset.filter_singleton, ite_eq_right hlt]; norm_num
      rw [h1, h2]; ring
  let Ω : AllSobolevForm n 1 := spFormEquivAllSobolev n 1 ω
  have hdΩ : smoothD n 1 Ω = 0 := by
    rw [← spFormEquivAllSobolev_d, hdω, map_zero]
  obtain ⟨h, αG, βG, hdec, rfl, rfl, rfl⟩ := smoothHodge_decomp n 1 Ω
  have hdG : smoothD n 1 (smoothGreen n 1 Ω) = 0 := by
    funext J; ext t ξ
    change ((smoothD n 1 (smoothGreen n 1 Ω) J).atLevel t).coeff ξ = 0
    have hcomm : ((smoothD n 1 (smoothGreen n 1 Ω) J).atLevel t).coeff ξ =
        (if ξ = 0 then (0 : ℂ) else (((1 / ((2 * Real.pi) ^ 2 * freqNormSq ξ) : ℝ) : ℂ))) *
        ((smoothD n 1 Ω J).atLevel t).coeff ξ := by
      rw [show ((smoothD n 1 (smoothGreen n 1 Ω) J).atLevel t).coeff ξ =
          ∑ j : Fin n, (if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) • partialDeriv n j t (t + 1) (by linarith)
              ((smoothGreen n 1 Ω (eraseIdx J j hj)).atLevel (t + 1))
          else 0).coeff ξ from scalarSumCoeff Finset.univ _ ξ,
        show ((smoothD n 1 Ω J).atLevel t).coeff ξ =
          ∑ j : Fin n, (if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) • partialDeriv n j t (t + 1) (by linarith)
              ((Ω (eraseIdx J j hj)).atLevel (t + 1))
          else 0).coeff ξ from scalarSumCoeff Finset.univ _ ξ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J.val
      · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, smoothGreen_coeff]; ring
      · simp [hj]
    rw [hcomm, hdΩ]
    have h0 : ((0 : AllSobolevForm n (1 + 1)) J).atLevel t = 0 := rfl
    rw [h0, SobolevScalar.zero_coeff, mul_zero]
  rw [hdG, map_zero, add_zero] at hdec
  let φ0 : SPForm n 0 := (spFormEquivAllSobolev n 0).symm (smoothCodiff n 0 (smoothGreen n 1 Ω))
  let I0 : FormIdx n 0 := ⟨∅, Finset.card_empty⟩
  refine ⟨φ0 I0, fun j => ?_⟩
  let Ij : FormIdx n 1 := ⟨{j}, Finset.card_singleton j⟩
  have hω_eq : ω Ij = A j := by
    change A (e1 Ij) = A j
    have h := Classical.choose_spec (Finset.card_eq_one.mp Ij.2)
    congr 1; exact Finset.singleton_injective h.symm
  have hcomp := congrFun hdec Ij
  have hh_eq : (spFormEquivAllSobolev n 1).symm (smoothHarmProj n 1 Ω) Ij =
      spConst n (holonomyVec A j) := by
    apply (smoothPeriodicEquivAllSobolev n).injective; ext t ξ
    rw [show (spFormEquivAllSobolev n 1).symm (smoothHarmProj n 1 Ω) Ij =
        (smoothPeriodicEquivAllSobolev n).symm (smoothHarmProj n 1 Ω Ij) from rfl,
      LinearEquiv.apply_symm_apply]
    change ((smoothHarmProj n 1 Ω Ij).atLevel t).coeff ξ =
      ((smoothPeriodicEquivAllSobolev n (spConst n (holonomyVec A j))).atLevel t).coeff ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : ((smoothHarmProj n 1 Ω Ij).atLevel t).coeff 0 =
          ((Ω Ij).atLevel t).coeff 0 := by
        simp only [smoothHarmProj, SobolevScalar.constCLM, SobolevScalar.meanCLM,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
        have hherm := ((Ω Ij).atLevel t).herm 0; simp only [neg_zero] at hherm
        exact Complex.conj_eq_iff_re.mp hherm.symm
      rw [h0]
      change periodicFourierCoeff n (ω Ij).toFun 0 =
        periodicFourierCoeff n (spConst n (holonomyVec A j)).toFun 0
      rw [hω_eq, periodicFourierCoeff, periodicFourierCoeff]
      simp only [neg_zero, torusChar_zero, mul_one, holonomyVec, spIntegral, spConst]
      rw [show (∫ x in unitCube n, ((A j x : ℝ) : ℂ)) =
            ((∫ x in unitCube n, A j x : ℝ) : ℂ) from integral_ofReal,
        MeasureTheory.setIntegral_const, Complex.real_smul,
        show MeasureTheory.volume.real (unitCube n) = 1 by
          rw [MeasureTheory.measureReal_def, unitCube, MeasureTheory.volume_pi_pi]; simp]
      simp
    · have h0 : ((smoothHarmProj n 1 Ω Ij).atLevel t).coeff ξ = 0 := by
        simp [smoothHarmProj, SobolevScalar.constCLM, hξ]
      rw [h0]
      change (0 : ℂ) = periodicFourierCoeff n (fun _ => holonomyVec A j) ξ
      rw [periodicFourierCoeff]
      have : ∫ x in unitCube n, ((holonomyVec A j : ℝ) : ℂ) * torusChar n (-ξ) x =
          ((holonomyVec A j : ℝ) : ℂ) * ∫ x in unitCube n, torusChar n (-ξ) x :=
        MeasureTheory.integral_const_mul _ _
      rw [this, integral_torusChar n (-ξ), ite_eq_right (neg_ne_zero.mpr hξ), mul_zero]
  have hd_eq : (spFormEquivAllSobolev n 1).symm (smoothDDstarGreen n 1 Ω) Ij =
      SmoothPeriodic.partialDeriv n j (φ0 I0) := by
    have hsp : smoothDDstarGreen n 1 Ω = smoothD n 0 (spFormEquivAllSobolev n 0 φ0) := by
      change smoothD n 0 (smoothCodiff n 0 (smoothGreen n 1 Ω)) = _
      congr 1; exact (LinearEquiv.apply_symm_apply _ _).symm
    rw [hsp, ← spFormEquivAllSobolev_d, LinearEquiv.symm_apply_apply]
    change (∑ l : Fin n, if hl : l ∈ Ij.val then
      wedgeSign l (Ij.val.erase l) • SmoothPeriodic.partialDeriv n l (φ0 (eraseIdx Ij l hl))
      else 0) = _
    have hj_mem : j ∈ Ij.val := Finset.mem_singleton_self j
    rw [Finset.sum_eq_single j (fun l _ hlj => by
          have : l ∉ Ij.val := by simp [Ij, hlj]
          rw [dite_eq_right this]) (fun h => absurd (Finset.mem_univ _) h),
        dite_eq_left hj_mem]
    have hws : wedgeSign j (Ij.val.erase j) = 1 := by
      have : Ij.val.erase j = ∅ := by simp [Ij]
      rw [this]; simp [wedgeSign]
    have her : eraseIdx Ij j hj_mem = I0 := Subtype.ext (by simp [eraseIdx, Ij, I0])
    rw [hws, one_smul, her]
  have heq := congrArg (fun η => (spFormEquivAllSobolev n 1).symm η Ij) hdec
  rw [LinearEquiv.symm_apply_apply, map_add, Pi.add_apply, hh_eq, hd_eq, hω_eq] at heq
  exact heq

/-- Degree predecessor for `CSPForm` (`Complexify FlatZeroSpace` at `k = 0`). -/
abbrev cspDegPred (n : ℕ) (k : Fin (n + 1)) : Type :=
  Complexify (spDegPred n k)

/-- Degree-adjusted incoming twisted differential `d_A` (`0` at `k = 0`). -/
def twistedDIn {n : ℕ} (A : Fin n → SmoothPeriodic n) (k : Fin (n + 1)) :
    cspDegPred n k →ₗ[ℂ] CSPForm n k.1 :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨i + 1, _⟩ => twistedD A i

/-- Exact **twisted `U(1)` de Rham cohomology** `H^k_{d_A}(𝕋ⁿ; ℂ)`. -/
abbrev TwistedDeRham {n : ℕ} (A : Fin n → SmoothPeriodic n) (k : Fin (n + 1)) : Type :=
  LinearMap.ker (twistedD A k.1) ⧸
    (LinearMap.range (twistedDIn A k)).comap (LinearMap.ker (twistedD A k.1)).subtype

/-- Unitary gauge equivalence on twisted de Rham cohomology:
`H^k_{d_A}(𝕋ⁿ; ℂ) ≃ₗ[ℂ] H^k_{d_α}(𝕋ⁿ; ℂ)` when `A_j = α_j + ∂_j φ`. -/
def twistedDeRhamGaugeEquiv {n : ℕ} (A α : Fin n → SmoothPeriodic n) (φ : SmoothPeriodic n)
    (hA : ∀ j : Fin n, A j = α j + SmoothPeriodic.partialDeriv n j φ) (k : Fin (n + 1)) :
    TwistedDeRham A k ≃ₗ[ℂ] TwistedDeRham α k := by
  let e := u1GaugeEquiv φ k.1
  have hker : ∀ ω : CSPForm n k.1, twistedD A k.1 ω = 0 ↔ twistedD α k.1 (e ω) = 0 := fun ω => by
    have hi := u1GaugeEquiv_intertwines A α φ hA k.1 (e ω)
    rw [LinearEquiv.symm_apply_apply] at hi
    rw [← hi]
    exact ⟨fun h => by rw [h, map_zero],
      fun h => (u1GaugeEquiv φ (k.1 + 1)).injective (h.trans (map_zero _).symm)⟩
  have him : ∀ ω : CSPForm n k.1,
      ω ∈ LinearMap.range (twistedDIn A k) ↔ e ω ∈ LinearMap.range (twistedDIn α k) := fun ω => by
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [twistedDIn, LinearMap.range_zero, Submodule.mem_bot]
      exact ⟨fun h => by rw [h, map_zero], fun h => e.injective (h.trans (map_zero _).symm)⟩
    | succ r =>
      constructor
      · rintro ⟨η, rfl⟩
        refine ⟨u1GaugeEquiv φ r η, ?_⟩
        have hi := u1GaugeEquiv_intertwines A α φ hA r (u1GaugeEquiv φ r η)
        rw [LinearEquiv.symm_apply_apply] at hi
        exact hi.symm
      · rintro ⟨η, hη⟩
        refine ⟨(u1GaugeEquiv φ r).symm η, ?_⟩
        apply e.injective
        exact (u1GaugeEquiv_intertwines A α φ hA r η).trans hη
  let eKer : LinearMap.ker (twistedD A k.1) ≃ₗ[ℂ] LinearMap.ker (twistedD α k.1) :=
    { toFun := fun ⟨ω, hω⟩ => ⟨e ω, (hker ω).mp hω⟩
      invFun := fun ⟨η, hη⟩ => ⟨e.symm η, (hker (e.symm η)).mpr (by simpa using hη)⟩
      map_add' := fun a b => Subtype.ext (e.map_add a.1 b.1)
      map_smul' := fun c a => Subtype.ext (e.map_smul c a.1)
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (e.apply_symm_apply a.1) }
  exact Submodule.Quotient.equiv _ _ eKer (by
    ext ⟨η, hη⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨⟨ω, _⟩, hmem, heq⟩
      have hval : e ω = η := congrArg Subtype.val heq
      exact hval ▸ (him ω).mp hmem
    · intro hmem; exact ⟨eKer.symm ⟨η, hη⟩, (him (e.symm η)).mpr (by simpa using hmem),
        eKer.apply_symm_apply ⟨η, hη⟩⟩)


end BotgeAnalysis2Lean.Frontiers
