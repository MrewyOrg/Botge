/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.ParaAdjoint

/-!
# Symbolic Calculus of Toroidal Paradifferential Operators (Theorem 4.3)

This module proves **Theorem 4.3 (4) (Commutator)** and exports the capstone theorem
**Theorem 4.3** (`BotgeAnalysis3Lean.Paradifferential.thm_paradifferential_calculus`) of
Analysis Book Three, bundling:
1. Mapping (`paraOpCLM` with seminorm control by `|β| ≤ n + 2`, plus Bony paraproduct reduction).
2. Composition (`paraCompRemainderCLM` realizing `T_a ∘ T_b - T_{a #_r b}`).
3. Adjoint (`paraAdjointRemainderCLM : SobolevH n s →L[ℂ] SobolevH n (s - m + r)` realizing
   `(T_a)^* - T_{a^{*_r}}`, together with exact `L^2(𝕋ⁿ)` Parseval duality on `SmoothPeriodic n`).
4. Commutator (`paraCommutatorCLM` realizing `[T_a, T_b]` of order `m₁ + m₂ - min 1 r`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

section Commutator

/-- Linearity of `iteratedFDeriv` over finite sums at a point. -/
private theorem iteratedFDeriv_finset_sum_comm {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (S : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin n) → E) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n))
    (hg : ∀ i ∈ S, ContDiffAt ℝ k (g i) ξ) :
    iteratedFDeriv ℝ k (fun y => ∑ i ∈ S, g i y) ξ =
      ∑ i ∈ S, iteratedFDeriv ℝ k (g i) ξ := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rcases k with _ | k'
    · ext; simp
    · change iteratedFDeriv ℝ (k' + 1) (fun _ : EuclideanSpace ℝ (Fin n) => (0 : E)) ξ = 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hgx := hg x (Finset.mem_insert_self x s)
    have hgs : ContDiffAt ℝ k (fun y => ∑ i ∈ s, g i y) ξ :=
      ContDiffAt.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)
    change iteratedFDeriv ℝ k (g x + fun y => ∑ i ∈ s, g i y) ξ = _
    rw [iteratedFDeriv_add_apply hgx hgs, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- Single higher-order term `(i^{|α|} α!)⁻¹ ∂_ξ^α a · ∂_x^α b` (`1 ≤ |α| < r`) of `a #_r b`,
weakened to order `m₁ + m₂ - 1` in `Γ^{m₁ + m₂ - 1}_{symResidReg r}(𝕋ⁿ)`. -/
def symCompTermOrder1 {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (α : MultiIndex n) (hα1 : 1 ≤ Paradifferential.multiIndexAbs α)
    (hα : (Paradifferential.multiIndexAbs α : ℝ) < r) :
    SymbolClass n (m₁ + m₂ - 1) (symResidReg r) := by
  have hα_abs : Paradifferential.multiIndexAbs α = LittlewoodPaley.multiIndexAbs α := rfl
  have hceil : Paradifferential.multiIndexAbs α < Nat.ceil r := Nat.lt_ceil.mpr hα
  have hdiff_le : Paradifferential.multiIndexAbs α ≤ Nat.ceil r - 1 := by omega
  set d : ℕ := (Nat.ceil r - 1) - Paradifferential.multiIndexAbs α
  have hreg_eq : r - (LittlewoodPaley.multiIndexAbs α : ℝ) - (d : ℝ) = symResidReg r := by
    unfold symResidReg
    have hd : (d : ℝ) = ((Nat.ceil r - 1 : ℕ) : ℝ) - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
      rw [← hα_abs]; exact Nat.cast_sub hdiff_le
    linarith
  have hd_lt : (d : ℝ) < r - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
    linarith [symResidReg_pos hr]
  have ha_sub_lt : ((Nat.ceil r - 1 : ℕ) : ℝ) < r := by
    have hpos := symResidReg_pos hr; unfold symResidReg at hpos; linarith
  let a1 : SymbolClass n (m₁ - (Paradifferential.multiIndexAbs α : ℝ)) (symResidReg r) :=
    symSubNatReg (Nat.ceil r - 1) ha_sub_lt (symDerivXi α a)
  let b0 : SymbolClass n m₂ (r - (LittlewoodPaley.multiIndexAbs α : ℝ) - (d : ℝ)) :=
    symSubNatReg d hd_lt (symDerivX α (by rw [← hα_abs]; exact hα.le) b)
  let b1 : SymbolClass n m₂ (symResidReg r) := symCastReg hreg_eq b0
  let prod0 : SymbolClass n (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂) (symResidReg r) :=
    symMul (symResidReg_pos hr) a1 b1
  have hord : m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂ ≤ m₁ + m₂ - 1 := by
    have h1 : (1 : ℝ) ≤ (Paradifferential.multiIndexAbs α : ℝ) := by exact_mod_cast hα1
    linarith
  exact symSmul ((Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹)
    (symWeakenOrder hord prod0)

/-- Nonzero-index part `∑_{1 ≤ |α| < r} (i^{|α|} α!)⁻¹ ∂_ξ^α a · ∂_x^α b` of `a #_r b` in
`Γ^{m₁ + m₂ - 1}_{symResidReg r}(𝕋ⁿ)`. -/
def symCompHigher {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    SymbolClass n (m₁ + m₂ - 1) (symResidReg r) :=
  let S := ((multiIndexBall n (Nat.ceil r)).erase 0).attach
  let term : {α : MultiIndex n // α ∈ (multiIndexBall n (Nat.ceil r)).erase 0} →
      SymbolClass n (m₁ + m₂ - 1) (symResidReg r) := fun ⟨α, hα⟩ =>
    symCompTermOrder1 hr a b α
      (by
        have hne : α ≠ 0 := (Finset.mem_erase.mp hα).1
        by_contra hlt; push Not at hlt
        have h0 : Paradifferential.multiIndexAbs α = 0 := by omega
        apply hne; ext i
        have hi : α i ≤ ∑ j : Fin n, α j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        change α i = 0
        have hsum0 : ∑ j : Fin n, α j = 0 := h0
        omega)
      (Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp (Finset.mem_erase.mp hα).2))
  { val := fun ξ => ∑ x ∈ S, (term x).val ξ
    smooth := ContDiffOn.sum fun x _ => (term x).smooth
    deriv_bound := fun k => by
      let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
      have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
      refine ⟨∑ x ∈ S, symbolSeminorm k (term x),
        Finset.sum_nonneg fun x _ => symbolSeminorm_nonneg k (term x), fun ξ hξ => ?_⟩
      have hcd : ∀ x ∈ S, ContDiffAt ℝ k (term x).val ξ := fun x _ =>
        ((term x).smooth.contDiffAt
          (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le (by simp)
      rw [iteratedFDeriv_finset_sum_comm S (fun x y => (term x).val y) k ξ hcd]
      calc (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂ - 1)) *
              ‖∑ x ∈ S, iteratedFDeriv ℝ k (term x).val ξ‖
          ≤ (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂ - 1)) *
              ∑ x ∈ S, ‖iteratedFDeriv ℝ k (term x).val ξ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg (eucBracket_pos ξ).le _)
        _ = ∑ x ∈ S, (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂ - 1)) *
              ‖iteratedFDeriv ℝ k (term x).val ξ‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ S, symbolSeminorm k (term x) :=
            Finset.sum_le_sum fun x _ => le_symbolSeminorm le_rfl (term x) hξ }

/-- Underlying distribution formula for `symCompHigher`. -/
theorem symCompHigher_val_toDist {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symCompHigher hr a b).val ξ).toDist =
      ∑ α ∈ (multiIndexBall n (Nat.ceil r)).erase 0,
        if hα : (Paradifferential.multiIndexAbs α : ℝ) < r then
          (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
            continuousToDist n
              (metivierToContinuous n hr (partialDerivMulti α a.val ξ) *
                metivierToContinuous n (sub_pos.mpr hα)
                  (metivierDerivCLM n α hα.le (b.val ξ)))
        else 0 := by
  unfold symCompHigher; dsimp only
  have htoDist_sum :
      ∀ (F : Finset {α : MultiIndex n // α ∈ (multiIndexBall n (Nat.ceil r)).erase 0})
        (g : {α : MultiIndex n // α ∈ (multiIndexBall n (Nat.ceil r)).erase 0} →
          MetivierSpace n (symResidReg r)),
      (∑ x ∈ F, g x).toDist = ∑ x ∈ F, (g x).toDist := fun F g => by
    classical
    induction F using Finset.induction with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact congrArg ((g x).toDist + ·) ih
  rw [htoDist_sum, ← Finset.sum_attach ((multiIndexBall n (Nat.ceil r)).erase 0)]
  refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ => ?_
  have hα_lt : (Paradifferential.multiIndexAbs α : ℝ) < r :=
    Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp (Finset.mem_erase.mp hα).2)
  simp only [hα_lt, ↓reduceDIte]
  unfold symCompTermOrder1 symSmul symWeakenOrder symMul symSubNatReg symDerivXi symDerivX
  dsimp only
  change (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
      continuousToDist n
        (metivierToContinuous n (symResidReg_pos hr) _ *
          metivierToContinuous n (symResidReg_pos hr) _) = _
  refine congrArg _ (congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · apply continuousToDist_injective n
    exact (continuousToDist_metivierToContinuous (symResidReg_pos hr) _).trans
      (continuousToDist_metivierToContinuous hr _).symm
  · apply continuousToDist_injective n
    refine (continuousToDist_metivierToContinuous (symResidReg_pos hr) _).trans ?_
    refine Eq.trans ?_ (continuousToDist_metivierToContinuous (sub_pos.mpr hα_lt) _).symm
    have hcast : ∀ {r₁ r₂ : ℝ} (h : r₁ = r₂) (w : SymbolClass n m₂ r₁),
        ((symCastReg h w).val ξ).toDist = (w.val ξ).toDist := by
      rintro r₁ _ rfl w; rfl
    exact hcast _ _

/-- Principal-term cancellation in `a #_r b - b #_r a`: the `α = 0` terms agree by commutativity
of pointwise multiplication on `C(𝕋ⁿ, ℂ)`, leaving `symCompHigher a b - symCompHigher b a`. -/
theorem symComp_sub_val_toDist {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symComp hr a b).val ξ).toDist - ((symComp hr b a).val ξ).toDist =
      ((symCompHigher hr a b).val ξ).toDist - ((symCompHigher hr b a).val ξ).toDist := by
  rw [symComp_val_toDist hr a b ξ, symComp_val_toDist hr b a ξ,
    symCompHigher_val_toDist hr a b ξ, symCompHigher_val_toDist hr b a ξ]
  have h0_mem : (0 : MultiIndex n) ∈ multiIndexBall n (Nat.ceil r) :=
    mem_multiIndexBall_iff.mpr (by
      change ∑ _ : Fin n, (0 : ℕ) < Nat.ceil r
      simp [Nat.ceil_pos.mpr hr])
  have h0_abs : Paradifferential.multiIndexAbs (0 : MultiIndex n) = 0 := by
    change ∑ _ : Fin n, (0 : ℕ) = 0; simp
  have h0_lt : (Paradifferential.multiIndexAbs (0 : MultiIndex n) : ℝ) < r := by
    rw [h0_abs]; simpa using hr
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem]
  have h0_eq :
      (if hα : (Paradifferential.multiIndexAbs (0 : MultiIndex n) : ℝ) < r then
        (Complex.I ^ Paradifferential.multiIndexAbs (0 : MultiIndex n) *
            (multiIndexFact (0 : MultiIndex n) : ℂ))⁻¹ •
          continuousToDist n
            (metivierToContinuous n hr (partialDerivMulti 0 a.val ξ) *
              metivierToContinuous n (sub_pos.mpr hα)
                (metivierDerivCLM n 0 hα.le (b.val ξ)))
      else 0) =
      (if hα : (Paradifferential.multiIndexAbs (0 : MultiIndex n) : ℝ) < r then
        (Complex.I ^ Paradifferential.multiIndexAbs (0 : MultiIndex n) *
            (multiIndexFact (0 : MultiIndex n) : ℂ))⁻¹ •
          continuousToDist n
            (metivierToContinuous n hr (partialDerivMulti 0 b.val ξ) *
              metivierToContinuous n (sub_pos.mpr hα)
                (metivierDerivCLM n 0 hα.le (a.val ξ)))
      else 0) := by
    simp only [h0_lt, ↓reduceDIte]
    congr 1; congr 1
    have hpd0 : ∀ {o : ℝ} (w : SymbolClass n o r), partialDerivMulti 0 w.val ξ = w.val ξ :=
      fun w => by
        unfold partialDerivMulti
        have hgen : ∀ (k : ℕ) (_ : k = 0) (v : Fin k → EuclideanSpace ℝ (Fin n)),
            iteratedFDeriv ℝ k w.val ξ v = w.val ξ := by
          rintro _ rfl v; exact iteratedFDeriv_zero_apply v
        exact hgen _ h0_abs _
    have hmd0 : ∀ (f : MetivierSpace n r),
        metivierToContinuous n (sub_pos.mpr h0_lt) (metivierDerivCLM n 0 h0_lt.le f) =
          metivierToContinuous n hr f := fun f => by
      apply continuousToDist_injective n
      refine (continuousToDist_metivierToContinuous (sub_pos.mpr h0_lt) _).trans ?_
      refine Eq.trans ?_ (continuousToDist_metivierToContinuous hr f).symm
      change PeriodicDist.distDeriv (0 : MultiIndex n) f.toDist = f.toDist
      apply (PeriodicDist.distFourierEquiv n).injective; ext k
      change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv 0 f.toDist) k =
        PeriodicDist.fourierCoeff n f.toDist k
      rw [PeriodicDist.fourierCoeff_distDeriv]
      simp [fourierDerivSymbol]
    rw [hpd0 a, hpd0 b, hmd0 (b.val ξ), hmd0 (a.val ξ), mul_comm]
  rw [h0_eq]; abel

/-- When `r ≤ 1`, `symCompHigher hr a b` is identically zero. -/
theorem symCompHigher_val_eq_zero_of_le_one {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symCompHigher hr a b).val ξ).toDist = 0 := by
  rw [symCompHigher_val_toDist hr a b ξ]
  have hceil1 : Nat.ceil r = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hr1))
      (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne')
  refine Finset.sum_eq_zero fun α hα => ?_
  exfalso
  have hne : α ≠ 0 := (Finset.mem_erase.mp hα).1
  have hlt : Paradifferential.multiIndexAbs α < 1 := by
    rw [← hceil1]; exact mem_multiIndexBall_iff.mp (Finset.mem_erase.mp hα).2
  apply hne; ext i
  have hi : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsum0 : ∑ j : Fin n, α j = 0 := by
    have : Paradifferential.multiIndexAbs α = 0 := by omega
    exact this
  change α i = 0; omega

/-- Distributional operator identity when four symbols satisfy `(a₁ - a₂).toDist = (c₁ - c₂).toDist`
at every frequency `ξ`. -/
private theorem paraOp_sub_eq_of_val_toDist_sub_eq {n : ℕ} {m₁ m₂ m₃ m₄ r₁ r₂ r₃ r₄ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    (a₁ : SymbolClass n m₁ r₁) (a₂ : SymbolClass n m₂ r₂)
    (c₁ : SymbolClass n m₃ r₃) (c₂ : SymbolClass n m₄ r₄)
    (hval : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (a₁.val ξ).toDist - (a₂.val ξ).toDist = (c₁.val ξ).toDist - (c₂.val ξ).toDist)
    (u : PeriodicDist n) :
    paraOp hr₁ a₁ u - paraOp hr₂ a₂ u = paraOp hr₃ c₁ u - paraOp hr₄ c₂ u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp hr₁ a₁ u) ξm -
      PeriodicDist.fourierCoeff n (paraOp hr₂ a₂ u) ξm =
    PeriodicDist.fourierCoeff n (paraOp hr₃ c₁ u) ξm -
      PeriodicDist.fourierCoeff n (paraOp hr₄ c₂ u) ξm
  rw [fourierCoeff_paraOp, fourierCoeff_paraOp, fourierCoeff_paraOp, fourierCoeff_paraOp]
  unfold paraOpCoeff
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [fourierCoeff_paraBlockSmooth a₁ hj2, fourierCoeff_paraBlockSmooth a₂ hj2,
    fourierCoeff_paraBlockSmooth c₁ hj2, fourierCoeff_paraBlockSmooth c₂ hj2]
  simp_rw [← fourierCoeff_lpLowSmooth]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← mul_sub]; congr 1
  have hsub := congrArg (fun d => (lpLowSmooth (j - 2) d).fourierCoeff (ξm - k))
    (hval ((2 * Real.pi) • freqToEuc k))
  simpa only [map_sub, fourierCoeff_sub_smooth] using hsub

/-- Distributional commutator `[T_a, T_b] = T_a ∘ T_b - T_b ∘ T_a : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)`. -/
def paraCommutator {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    PeriodicDist n →ₗ[ℂ] PeriodicDist n :=
  (paraOp hr a).comp (paraOp hr b) - (paraOp hr b).comp (paraOp hr a)

theorem paraCommutator_apply {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (u : PeriodicDist n) :
    paraCommutator hr a b u = paraOp hr a (paraOp hr b u) - paraOp hr b (paraOp hr a u) :=
  rfl

/-- **Theorem 4.3 (4) — Besov Commutator Bound (`1 ≤ p, q ≤ ∞`):**
For `a ∈ Γ^{m₁}_r(𝕋ⁿ)` and `b ∈ Γ^{m₂}_r(𝕋ⁿ)` (`r > 0`),
`[T_a, T_b] : B^s_{p,q}(𝕋ⁿ) → B^{s - m₁ - m₂ + min 1 r}_{p,q}(𝕋ⁿ)` is bounded. -/
theorem exists_besovNorm_paraCommutator_le {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s - m₁ - m₂ + min 1 r) p q (paraCommutator hr a b u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  obtain ⟨Cab, hCab0, hCab⟩ := exists_besovNorm_paraComp_sub_le hr s hp hq a b
  obtain ⟨Cba, hCba0, hCba⟩ := exists_besovNorm_paraComp_sub_le hr s hp hq b a
  have hsub_le : ∀ {s' : ℝ} (u1 u2 : PeriodicDist n),
      besovNorm s' p q (u1 - u2) ≤ besovNorm s' p q u1 + besovNorm s' p q u2 := fun u1 u2 => by
    rw [sub_eq_add_neg]; exact (besovNorm_add_le _ hp hq u1 (-u2)).trans (by rw [besovNorm_neg])
  by_cases hr1 : r ≤ 1
  · -- Case `0 < r ≤ 1`: `a #_r b = b #_r a`, so `[T_a, T_b] = R_{a,b} - R_{b,a}`.
    refine ⟨Cab + Cba, add_nonneg hCab0 hCba0, fun u => ?_⟩
    have hmin : min 1 r = r := min_eq_right hr1
    have hs1 : s - m₁ - m₂ + min 1 r = s - (m₁ + m₂ - r) := by rw [hmin]; ring
    have hs2 : s - m₁ - m₂ + min 1 r = s - (m₂ + m₁ - r) := by rw [hmin]; ring
    have hcomp_eq : paraOp (symResidReg_pos hr) (symComp hr a b) u -
        paraOp (symResidReg_pos hr) (symComp hr b a) u = 0 := by
      have h0 := paraOp_sub_eq_of_val_toDist_sub_eq (symResidReg_pos hr) (symResidReg_pos hr)
        (symResidReg_pos hr) (symResidReg_pos hr)
        (symComp hr a b) (symComp hr b a) (symCompHigher hr a b) (symCompHigher hr b a)
        (symComp_sub_val_toDist hr a b) u
      have hzero : ∀ {m' : ℝ} (w : SymbolClass n m' (symResidReg r)),
          (∀ ξ, (w.val ξ).toDist = 0) → paraOp (symResidReg_pos hr) w u = 0 := fun w hw => by
        apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
        change PeriodicDist.fourierCoeff n (paraOp (symResidReg_pos hr) w u) ξm = 0
        rw [fourierCoeff_paraOp]; unfold paraOpCoeff
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [fourierCoeff_paraBlockSmooth w (Finset.mem_Icc.mp hj).1]
        refine Finset.sum_eq_zero fun k _ => by
          rw [hw, map_zero]; change _ * (_ * (0 : ℂ)) = 0; ring
      have h1 := hzero (symCompHigher hr a b) (symCompHigher_val_eq_zero_of_le_one hr hr1 a b)
      have h2 := hzero (symCompHigher hr b a) (symCompHigher_val_eq_zero_of_le_one hr hr1 b a)
      rw [h0, h1, h2, sub_self]
    have hcomm_split : paraCommutator hr a b u =
        (paraOp hr a (paraOp hr b u) - paraOp (symResidReg_pos hr) (symComp hr a b) u) -
        (paraOp hr b (paraOp hr a u) - paraOp (symResidReg_pos hr) (symComp hr b a) u) := by
      rw [paraCommutator_apply, sub_sub_sub_comm, hcomp_eq, sub_zero]
    rw [hcomm_split]
    refine (hsub_le _ _).trans ?_
    have h1 : besovNorm (s - m₁ - m₂ + min 1 r) p q
        (paraOp hr a (paraOp hr b u) - paraOp (symResidReg_pos hr) (symComp hr a b) u) ≤
        ENNReal.ofReal Cab * besovNorm s p q u := by rw [hs1]; exact hCab u
    have h2 : besovNorm (s - m₁ - m₂ + min 1 r) p q
        (paraOp hr b (paraOp hr a u) - paraOp (symResidReg_pos hr) (symComp hr b a) u) ≤
        ENNReal.ofReal Cba * besovNorm s p q u := by rw [hs2]; exact hCba u
    exact (add_le_add h1 h2).trans_eq (by rw [← add_mul, ← ENNReal.ofReal_add hCab0 hCba0])
  · -- Case `1 < r`: `min 1 r = 1 < r`, combine composition remainders + `symCompHigher`.
    push Not at hr1
    have hmin : min 1 r = 1 := min_eq_left hr1.le
    set s1 : ℝ := s - m₁ - m₂ + 1
    set sR : ℝ := s - (m₁ + m₂ - r)
    have hs_lt : s1 < sR := by dsimp only [s1, sR]; linarith
    have hsc_ne : besovScaleConst sR s1 ≠ (∞ : ℝ≥0∞) := by
      unfold besovScaleConst; exact ENNReal.ofReal_ne_top
    set Ksc : ℝ := (besovScaleConst sR s1).toReal
    have hKsc0 : 0 ≤ Ksc := ENNReal.toReal_nonneg
    have hKsc_eq : besovScaleConst sR s1 = ENNReal.ofReal Ksc := (ENNReal.ofReal_toReal hsc_ne).symm
    set M1 : ℝ := lpUniformConst n * paraBlockConst n (m₁ + m₂ - 1) (symResidReg_pos hr) *
      (2 : ℝ) ^ (2 * |m₁ + m₂ - 1|) * symbolSeminorm (n + 2) (symCompHigher hr a b) *
      (besovBandedConst 2 s1).toReal
    set M2 : ℝ := lpUniformConst n * paraBlockConst n (m₂ + m₁ - 1) (symResidReg_pos hr) *
      (2 : ℝ) ^ (2 * |m₂ + m₁ - 1|) * symbolSeminorm (n + 2) (symCompHigher hr b a) *
      (besovBandedConst 2 s1).toReal
    have hM10 : 0 ≤ M1 := by
      positivity [lpUniformConst_nonneg n,
        paraBlockConst_nonneg n (m₁ + m₂ - 1) (symResidReg_pos hr),
        symbolSeminorm_nonneg (n + 2) (symCompHigher hr a b)]
    have hM20 : 0 ≤ M2 := by
      positivity [lpUniformConst_nonneg n,
        paraBlockConst_nonneg n (m₂ + m₁ - 1) (symResidReg_pos hr),
        symbolSeminorm_nonneg (n + 2) (symCompHigher hr b a)]
    set C_tot : ℝ := Ksc * (Cab + Cba) + (M1 + M2)
    refine ⟨C_tot, add_nonneg (mul_nonneg hKsc0 (add_nonneg hCab0 hCba0)) (add_nonneg hM10 hM20),
      fun u => ?_⟩
    rw [hmin]; change besovNorm s1 p q (paraCommutator hr a b u) ≤ _
    have hcomp_diff := paraOp_sub_eq_of_val_toDist_sub_eq
      (symResidReg_pos hr) (symResidReg_pos hr) (symResidReg_pos hr) (symResidReg_pos hr)
      (symComp hr a b) (symComp hr b a) (symCompHigher hr a b) (symCompHigher hr b a)
      (symComp_sub_val_toDist hr a b) u
    have hsplit : paraCommutator hr a b u =
        ((paraOp hr a (paraOp hr b u) - paraOp (symResidReg_pos hr) (symComp hr a b) u) -
          (paraOp hr b (paraOp hr a u) - paraOp (symResidReg_pos hr) (symComp hr b a) u)) +
        (paraOp (symResidReg_pos hr) (symCompHigher hr a b) u -
          paraOp (symResidReg_pos hr) (symCompHigher hr b a) u) := by
      rw [paraCommutator_apply, ← hcomp_diff]; abel
    rw [hsplit]
    have hR1 : besovNorm s1 p q
        (paraOp hr a (paraOp hr b u) - paraOp (symResidReg_pos hr) (symComp hr a b) u) ≤
        ENNReal.ofReal (Ksc * Cab) * besovNorm s p q u := by
      refine ((besovNorm_lt_s hs_lt p hq hq _).trans
        (mul_le_mul' le_rfl (hCab u))).trans_eq ?_
      rw [← mul_assoc, hKsc_eq, ← ENNReal.ofReal_mul hKsc0]
    have hR2 : besovNorm s1 p q
        (paraOp hr b (paraOp hr a u) - paraOp (symResidReg_pos hr) (symComp hr b a) u) ≤
        ENNReal.ofReal (Ksc * Cba) * besovNorm s p q u := by
      have hsR2 : s - (m₂ + m₁ - r) = sR := by dsimp only [sR]; ring
      refine ((besovNorm_lt_s hs_lt p hq hq _).trans
        (mul_le_mul' le_rfl (hsR2 ▸ hCba u))).trans_eq ?_
      rw [← mul_assoc, hKsc_eq, ← ENNReal.ofReal_mul hKsc0]
    have hband_eq : besovBandedConst 2 s1 = ENNReal.ofReal (besovBandedConst 2 s1).toReal :=
      (ENNReal.ofReal_toReal (by unfold besovBandedConst; exact ENNReal.ofReal_ne_top)).symm
    have hH1 : besovNorm s1 p q (paraOp (symResidReg_pos hr) (symCompHigher hr a b) u) ≤
        ENNReal.ofReal M1 * besovNorm s p q u := by
      have hs_eq : s - (m₁ + m₂ - 1) = s1 := by dsimp only [s1]; ring
      have hb := besovNorm_paraOp_le (symResidReg_pos hr) s hp hq (symCompHigher hr a b) u
      rw [hs_eq, hband_eq, ← ENNReal.ofReal_mul (by
        positivity [lpUniformConst_nonneg n,
          paraBlockConst_nonneg n (m₁ + m₂ - 1) (symResidReg_pos hr),
          symbolSeminorm_nonneg (n + 2) (symCompHigher hr a b)])] at hb
      exact hb
    have hH2 : besovNorm s1 p q (paraOp (symResidReg_pos hr) (symCompHigher hr b a) u) ≤
        ENNReal.ofReal M2 * besovNorm s p q u := by
      have hs_eq : s - (m₂ + m₁ - 1) = s1 := by dsimp only [s1]; ring
      have hb := besovNorm_paraOp_le (symResidReg_pos hr) s hp hq (symCompHigher hr b a) u
      rw [hs_eq, hband_eq, ← ENNReal.ofReal_mul (by
        positivity [lpUniformConst_nonneg n,
          paraBlockConst_nonneg n (m₂ + m₁ - 1) (symResidReg_pos hr),
          symbolSeminorm_nonneg (n + 2) (symCompHigher hr b a)])] at hb
      exact hb
    have hpart1 : besovNorm s1 p q
        ((paraOp hr a (paraOp hr b u) - paraOp (symResidReg_pos hr) (symComp hr a b) u) -
          (paraOp hr b (paraOp hr a u) - paraOp (symResidReg_pos hr) (symComp hr b a) u)) ≤
        ENNReal.ofReal (Ksc * (Cab + Cba)) * besovNorm s p q u :=
      ((hsub_le _ _).trans (add_le_add hR1 hR2)).trans_eq (by
        rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hKsc0 hCab0) (mul_nonneg hKsc0 hCba0)]
        congr 2; ring)
    have hpart2 : besovNorm s1 p q
        (paraOp (symResidReg_pos hr) (symCompHigher hr a b) u -
          paraOp (symResidReg_pos hr) (symCompHigher hr b a) u) ≤
        ENNReal.ofReal (M1 + M2) * besovNorm s p q u :=
      ((hsub_le _ _).trans (add_le_add hH1 hH2)).trans_eq (by
        rw [← add_mul, ← ENNReal.ofReal_add hM10 hM20])
    exact ((besovNorm_add_le s1 hp hq _ _).trans (add_le_add hpart1 hpart2)).trans_eq (by
      rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hKsc0 (add_nonneg hCab0 hCba0))
        (add_nonneg hM10 hM20)])

/-- **Theorem 4.3 (4) — Bundled Commutator CLM:**
`[T_a, T_b] : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m₁ - m₂ + min 1 r) p q`. -/
def paraCommutatorCLM {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    BesovSpace n s p q →L[ℂ] BesovSpace n (s - m₁ - m₂ + min 1 r) p q := by
  have hex := exists_besovNorm_paraCommutator_le hr s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) a b
  set C : ℝ := Classical.choose hex
  have hC0 : 0 ≤ C := (Classical.choose_spec hex).1
  have hC_bd := (Classical.choose_spec hex).2
  exact LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨paraCommutator hr a b u.toDist,
          (hC_bd u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => BesovSpace.ext (by
        change paraCommutator hr a b (u.toDist + v.toDist) =
          paraCommutator hr a b u.toDist + paraCommutator hr a b v.toDist
        exact map_add _ _ _)
      map_smul' := fun c u => BesovSpace.ext (by
        change paraCommutator hr a b (c • u.toDist) = c • paraCommutator hr a b u.toDist
        exact map_smul _ _ _) }
    C fun u => by
      change (besovNorm (s - m₁ - m₂ + min 1 r) p q (paraCommutator hr a b u.toDist)).toReal ≤
        C * ‖u‖
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (hC_bd u.toDist)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr

theorem paraCommutatorCLM_toDist {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (u : BesovSpace n s p q) :
    (paraCommutatorCLM hr s a b u).toDist =
      paraOp hr a (paraOp hr b u.toDist) - paraOp hr b (paraOp hr a u.toDist) :=
  rfl

end Commutator

section Capstone

/-- **Theorem 4.3 (Symbolic Calculus of Toroidal Paradifferential Operators `Γ^m_r(𝕋ⁿ)`):**
For every `n : ℕ`, `s, m, m₁, m₂ ∈ ℝ`, `r > 0`, and `1 ≤ p, q ≤ ∞`:
1. **Mapping:** Every `a ∈ Γ^m_r(𝕋ⁿ)` defines a bounded operator
   `T_a : B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^{s - m}_{p,q}(𝕋ⁿ)` with norm controlled by
   `symbolSeminorm (n + 2) a` (seminorms `|β| ≤ n + 2`), and reduces identically to the Bony
   paraproduct when `a` is independent of `ξ`.
2. **Composition:** For `a ∈ Γ^{m₁}_r(𝕋ⁿ)` and `b ∈ Γ^{m₂}_r(𝕋ⁿ)`,
   `T_a ∘ T_b - T_{a #_r b} : B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^{s - m₁ - m₂ + r}_{p,q}(𝕋ⁿ)` is bounded.
3. **Adjoint:** For `a ∈ Γ^m_r(𝕋ⁿ)`,
   `(T_a)^* - T_{a^{*_r}} : H^s(𝕋ⁿ) →L[ℂ] H^{s - m + r}(𝕋ⁿ)` is bounded, where `(T_a)^*`
   satisfies the exact `L^2(𝕋ⁿ)` Parseval duality identity on `SmoothPeriodic n`.
4. **Commutator:** For `a ∈ Γ^{m₁}_r(𝕋ⁿ)` and `b ∈ Γ^{m₂}_r(𝕋ⁿ)`,
   `[T_a, T_b] : B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^{s - m₁ - m₂ + min 1 r}_{p,q}(𝕋ⁿ)` is bounded. -/
theorem thm_paradifferential_calculus (n : ℕ) (s m m₁ m₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    -- (1) Mapping + seminorm control + Bony paraproduct reduction
    ((∀ a : SymbolClass n m r,
        ∃ T : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m) p q,
          (∀ u : BesovSpace n s p q, (T u).toDist = paraOp hr a u.toDist) ∧
          ‖T‖ ≤ lpUniformConst n * paraBlockConst n m hr * (2 : ℝ) ^ (2 * |m|) *
            symbolSeminorm (n + 2) a * (besovBandedConst 2 (s - m)).toReal) ∧
      (∀ (f : MetivierSpace n r) {j : ℤ}, 2 ≤ j → ∀ u : PeriodicDist n,
        paraBlockSmooth (symOfSpatial f) j u = lpLowSmooth (j - 2) f.toDist * lpBlockSmooth j u)) ∧
    -- (2) Composition
    (∀ (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r),
      ∃ R : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m₁ - m₂ + r) p q,
        ∀ u : BesovSpace n s p q,
          (R u).toDist =
            paraOp hr a (paraOp hr b u.toDist) -
              paraOp (symResidReg_pos hr) (symComp hr a b) u.toDist) ∧
    -- (3) Adjoint on H^s(𝕋ⁿ) + exact L^2 Parseval duality
    (∀ a : SymbolClass n m r,
      (∃ A : SobolevH n s →L[ℂ] SobolevH n (s - m + r),
        ∀ v : SobolevH n s,
          (A v).toDist =
            paraAdjoint hr a v.toDist -
              paraOp (symResidReg_pos hr) (symAdjoint hr a) v.toDist) ∧
      (∀ u v : SmoothPeriodic n,
        ∑' ξ : Freq n,
          PeriodicDist.fourierCoeff n (paraOp hr a (smoothToDist n u)) ξ * star (v.fourierCoeff ξ) =
        ∑' k : Freq n,
          u.fourierCoeff k *
            star (PeriodicDist.fourierCoeff n (paraAdjoint hr a (smoothToDist n v)) k))) ∧
    -- (4) Commutator
    (∀ (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r),
      ∃ K : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m₁ - m₂ + min 1 r) p q,
        ∀ u : BesovSpace n s p q,
          (K u).toDist =
            paraOp hr a (paraOp hr b u.toDist) - paraOp hr b (paraOp hr a u.toDist)) := by
  refine ⟨⟨fun a => ⟨paraOpCLM hr s a, fun _ => rfl, ?_⟩,
      fun f _ hj u => paraBlockSmooth_symOfSpatial f hj u⟩,
    fun a b => ⟨paraCompRemainderCLM hr s a b, fun _ => rfl⟩,
    fun a => ⟨⟨paraAdjointRemainderCLM hr s a, fun _ => rfl⟩,
      fun u v => tsum_fourierCoeff_paraOp_mul_star_eq hr a u v⟩,
    fun a b => ⟨paraCommutatorCLM hr s a b, fun _ => rfl⟩⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (by positivity [lpUniformConst_nonneg n, paraBlockConst_nonneg n m hr,
      symbolSeminorm_nonneg (n + 2) a]) fun u => ?_
  change (besovNorm (s - m) p q (paraOp hr a u.toDist)).toReal ≤ _ * ‖u‖
  have hbd := besovNorm_paraOp_le hr s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) a u.toDist
  have hband_eq : besovBandedConst 2 (s - m) = ENNReal.ofReal (besovBandedConst 2 (s - m)).toReal :=
    (ENNReal.ofReal_toReal (by unfold besovBandedConst; exact ENNReal.ofReal_ne_top)).symm
  rw [hband_eq, ← ENNReal.ofReal_mul (by
    positivity [lpUniformConst_nonneg n, paraBlockConst_nonneg n m hr,
      symbolSeminorm_nonneg (n + 2) a])] at hbd
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) hbd
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
    positivity [lpUniformConst_nonneg n, paraBlockConst_nonneg n m hr,
      symbolSeminorm_nonneg (n + 2) a])] at htr
  exact htr

end Capstone

end BotgeAnalysis3Lean.Paradifferential
