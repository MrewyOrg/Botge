/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.FourierL2
public import BotgeQuantum2Lean.PhaseSpace.WeylHeisenberg
public import BotgeQuantum2Lean.PhaseSpace.Metaplectic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded Symbols, Smooth Unit Partition of Unity, and Symplectic Integration by Parts

Provides the symbol-space and localization infrastructure used by the Calderón–Vaillancourt
theorem and the sharp Gårding inequality on `ℝⁿ × ℝⁿ`:

* `IsBoundedSymbol n N a`, `symbolOrderNorm m a`, `symbolNorm N a`: `C^N` symbols with uniformly
  bounded Fréchet derivatives of order `≤ N`, plus scaling, translation, conjugation, and
  Leibniz product bounds.
* `iterDirDeriv v m f`: iterated directional derivative along `v`, proved equal to the diagonal
  evaluation of `iteratedFDeriv ℝ m f`, with norm bound and 1D Leibniz rule.
* `phaseBasis n l`: standard basis vectors of `Rn n × Rn n` indexed by `Fin n ⊕ Fin n`.
* `integral_exp_symp_mul_eq_iterDirDeriv`: repeated 1D integration by parts against the
  oscillatory phase `e^{-2 i σ(z, w)}` for compactly supported `C^N` functions.
* `phasePartition n`: smooth compactly supported unit partition of unity on `ℝⁿ × ℝⁿ`
  (`0 ≤ χ ≤ 1`, `tsupport χ ⊆ [-1, 1]^{2n}`, and `∑_{k ∈ ℤ^{2n}} χ(z - k) = 1`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum2Lean.Semiclassical

/-! ### Bounded symbol spaces and seminorms -/

section BoundedSymbols

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate that `a : ℝⁿ × ℝⁿ → ℂ` is `C^N` with uniformly bounded Fréchet derivatives
of all orders `m ≤ N`. -/
def IsBoundedSymbol (n N : ℕ) (a : Rn n × Rn n → ℂ) : Prop :=
  ContDiff ℝ N a ∧ ∀ m ≤ N, ∃ C : ℝ, ∀ z : Rn n × Rn n, ‖iteratedFDeriv ℝ m a z‖ ≤ C

/-- Uniform `C^m` seminorm `sup_z ‖D^m a(z)‖` of a phase-space symbol. -/
def symbolOrderNorm {n : ℕ} (m : ℕ) (a : Rn n × Rn n → ℂ) : ℝ :=
  ⨆ z : Rn n × Rn n, ‖iteratedFDeriv ℝ m a z‖

/-- Total bounded-symbol norm `∑_{m=0}^N sup_z ‖D^m a(z)‖`. -/
def symbolNorm {n : ℕ} (N : ℕ) (a : Rn n × Rn n → ℂ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), symbolOrderNorm m a

theorem symbolOrderNorm_nonneg {n : ℕ} (m : ℕ) (a : Rn n × Rn n → ℂ) :
    0 ≤ symbolOrderNorm m a :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem symbolNorm_nonneg {n : ℕ} (N : ℕ) (a : Rn n × Rn n → ℂ) :
    0 ≤ symbolNorm N a :=
  Finset.sum_nonneg fun m _ => symbolOrderNorm_nonneg m a

theorem norm_iteratedFDeriv_le_symbolOrderNorm {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) {m : ℕ} (hm : m ≤ N) (z : Rn n × Rn n) :
    ‖iteratedFDeriv ℝ m a z‖ ≤ symbolOrderNorm m a := by
  obtain ⟨C, hC⟩ := ha.2 m hm
  exact le_ciSup ⟨C, by rintro _ ⟨w, rfl⟩; exact hC w⟩ z

theorem symbolOrderNorm_le_of_bound {n : ℕ} {a : Rn n × Rn n → ℂ} {m : ℕ} {C : ℝ}
    (_hC : 0 ≤ C) (h : ∀ z, ‖iteratedFDeriv ℝ m a z‖ ≤ C) :
    symbolOrderNorm m a ≤ C :=
  ciSup_le h

theorem IsBoundedSymbol.mono {n N₁ N₂ : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N₂ a) (hle : N₁ ≤ N₂) : IsBoundedSymbol n N₁ a :=
  ⟨ha.1.of_le (by exact_mod_cast hle), fun m hm => ha.2 m (hm.trans hle)⟩

theorem IsBoundedSymbol.const (n N : ℕ) (c : ℂ) :
    IsBoundedSymbol n N (fun _ => c) := by
  refine ⟨contDiff_const, fun m _ => ⟨‖c‖, fun z => ?_⟩⟩
  cases m with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ m =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact norm_nonneg c

theorem IsBoundedSymbol.add {n N : ℕ} {a b : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (hb : IsBoundedSymbol n N b) :
    IsBoundedSymbol n N (a + b) := by
  refine ⟨ha.1.add hb.1, fun m hm => ?_⟩
  obtain ⟨Ca, hCa⟩ := ha.2 m hm
  obtain ⟨Cb, hCb⟩ := hb.2 m hm
  refine ⟨Ca + Cb, fun z => ?_⟩
  rw [iteratedFDeriv_add_apply (ha.1.contDiffAt.of_le (by exact_mod_cast hm))
    (hb.1.contDiffAt.of_le (by exact_mod_cast hm))]
  exact (norm_add_le _ _).trans (add_le_add (hCa z) (hCb z))

theorem IsBoundedSymbol.smul {n N : ℕ} {a : Rn n × Rn n → ℂ} (c : ℂ)
    (ha : IsBoundedSymbol n N a) : IsBoundedSymbol n N (c • a) := by
  refine ⟨ha.1.const_smul c, fun m hm => ?_⟩
  obtain ⟨Ca, hCa⟩ := ha.2 m hm
  refine ⟨‖c‖ * max Ca 0, fun z => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (ha.1.contDiffAt.of_le (by exact_mod_cast hm)), norm_smul]
  exact mul_le_mul_of_nonneg_left ((hCa z).trans (le_max_left _ _)) (norm_nonneg c)

theorem IsBoundedSymbol.sub {n N : ℕ} {a b : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (hb : IsBoundedSymbol n N b) :
    IsBoundedSymbol n N (a - b) := by
  have heq : a - b = a + (-1 : ℂ) • b := by ext z; simp [sub_eq_add_neg]
  rw [heq]; exact ha.add (hb.smul (-1))

theorem IsBoundedSymbol.star_comp {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) : IsBoundedSymbol n N (star ∘ a) := by
  refine ⟨(Complex.conjCLE.contDiff.comp ha.1), fun m hm => ?_⟩
  obtain ⟨Ca, hCa⟩ := ha.2 m hm
  refine ⟨max Ca 0, fun z => ?_⟩
  have hcomp : iteratedFDeriv ℝ m (Complex.conjCLE.toContinuousLinearMap ∘ a) z =
      Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ m a z) :=
    Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
      (ha.1.contDiffAt.of_le (by exact_mod_cast hm)) le_rfl
  change ‖iteratedFDeriv ℝ m (Complex.conjCLE.toContinuousLinearMap ∘ a) z‖ ≤ _
  rw [hcomp]
  have hnorm : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
      (iteratedFDeriv ℝ m a z)‖ ≤ ‖iteratedFDeriv ℝ m a z‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
    change ‖star (iteratedFDeriv ℝ m a z v)‖ ≤ _
    rw [norm_star]
    exact ContinuousMultilinearMap.le_opNorm _ _
  exact hnorm.trans ((hCa z).trans (le_max_left _ _))

theorem IsBoundedSymbol.translate {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (z₀ : Rn n × Rn n) :
    IsBoundedSymbol n N (fun z => a (z + z₀)) := by
  refine ⟨ha.1.comp (contDiff_id.add contDiff_const), fun m hm => ?_⟩
  obtain ⟨Ca, hCa⟩ := ha.2 m hm
  refine ⟨Ca, fun z => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact hCa (z + z₀)

theorem IsBoundedSymbol.scale {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (r : ℝ) :
    IsBoundedSymbol n N (fun z => a (r • z)) := by
  refine ⟨ha.1.comp (contDiff_id.const_smul r), fun m hm => ?_⟩
  obtain ⟨Ca, hCa⟩ := ha.2 m hm
  refine ⟨|r| ^ m * max Ca 0, fun z => ?_⟩
  have hcomp : iteratedFDeriv ℝ m (fun w => a (r • w)) z =
      r ^ m • iteratedFDeriv ℝ m a (r • z) :=
    congrFun (iteratedFDeriv_comp_const_smul r (ha.1.of_le (by exact_mod_cast hm))) z
  rw [hcomp, norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left ((hCa (r • z)).trans (le_max_left _ _)) (by positivity)

theorem symbolOrderNorm_scale {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) {m : ℕ} (hm : m ≤ N) {r : ℝ} (hr : r ≠ 0) :
    symbolOrderNorm m (fun z => a (r • z)) = |r| ^ m * symbolOrderNorm m a := by
  have hpt : ∀ z, ‖iteratedFDeriv ℝ m (fun w => a (r • w)) z‖ =
      |r| ^ m * ‖iteratedFDeriv ℝ m a (r • z)‖ := fun z => by
    have hcomp : iteratedFDeriv ℝ m (fun w => a (r • w)) z =
        r ^ m • iteratedFDeriv ℝ m a (r • z) :=
      congrFun (iteratedFDeriv_comp_const_smul r (ha.1.of_le (by exact_mod_cast hm))) z
    rw [hcomp, norm_smul, Real.norm_eq_abs, abs_pow]
  unfold symbolOrderNorm
  simp_rw [hpt]
  obtain ⟨C, hC⟩ := ha.2 m hm
  have hC_bdd : BddAbove (Set.range fun w => ‖iteratedFDeriv ℝ m a w‖) :=
    ⟨C, by rintro _ ⟨w, rfl⟩; exact hC w⟩
  have hscaled_bdd : BddAbove (Set.range fun z => ‖iteratedFDeriv ℝ m a (r • z)‖) :=
    ⟨C, by rintro _ ⟨z, rfl⟩; exact hC (r • z)⟩
  have hsup_eq : (⨆ z, ‖iteratedFDeriv ℝ m a (r • z)‖) = ⨆ w, ‖iteratedFDeriv ℝ m a w‖ := by
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun z => le_ciSup hC_bdd (r • z)
    · exact ciSup_le fun w => by
        have hw : w = r • (r⁻¹ • w) := by rw [smul_inv_smul₀ hr]
        rw [hw]; exact le_ciSup hscaled_bdd (r⁻¹ • w)
  have hmul : (⨆ z, |r| ^ m * ‖iteratedFDeriv ℝ m a (r • z)‖) =
      |r| ^ m * ⨆ z, ‖iteratedFDeriv ℝ m a (r • z)‖ :=
    (Real.mul_iSup_of_nonneg (pow_nonneg (abs_nonneg r) m) _).symm
  rw [hmul, hsup_eq]

theorem norm_iteratedFDeriv_mul_symbol_le {n N : ℕ} {a b : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (hb : IsBoundedSymbol n N b)
    {m : ℕ} (hm : m ≤ N) (z : Rn n × Rn n) :
    ‖iteratedFDeriv ℝ m (fun w => a w * b w) z‖ ≤
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * symbolOrderNorm i a * symbolOrderNorm (m - i) b := by
  have h := norm_iteratedFDeriv_mul_le (n := m) ha.1 hb.1 z (by exact_mod_cast hm)
  refine h.trans (Finset.sum_le_sum fun i hi => ?_)
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have ha_le := norm_iteratedFDeriv_le_symbolOrderNorm ha (hi_le.trans hm) z
  have hb_le := norm_iteratedFDeriv_le_symbolOrderNorm hb ((Nat.sub_le m i).trans hm) z
  have h1 := mul_le_mul ha_le hb_le (norm_nonneg _) (symbolOrderNorm_nonneg i a)
  nlinarith [Nat.cast_nonneg (α := ℝ) (m.choose i)]

theorem IsBoundedSymbol.mul {n N : ℕ} {a b : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (hb : IsBoundedSymbol n N b) :
    IsBoundedSymbol n N (fun z => a z * b z) :=
  ⟨ha.1.mul hb.1, fun m hm =>
    ⟨∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * symbolOrderNorm i a * symbolOrderNorm (m - i) b,
     fun z => norm_iteratedFDeriv_mul_symbol_le ha hb hm z⟩⟩

end BoundedSymbols

/-! ### Iterated directional derivatives and coordinate integration by parts -/

section DirDerivAndIBP

/-- `m`-fold directional derivative of `f : E → ℂ` along a fixed direction `v : E`. -/
def iterDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ℕ → (E → ℂ) → (E → ℂ)
  | 0, f => f
  | m + 1, f => fun z => fderiv ℝ (iterDirDeriv v m f) z v

theorem iterDirDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (f : E → ℂ) (z : E) : iterDirDeriv v 0 f z = f z := rfl

theorem iterDirDeriv_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (m : ℕ) (f : E → ℂ) (z : E) :
    iterDirDeriv v (m + 1) f z = fderiv ℝ (iterDirDeriv v m f) z v := rfl

/-- `iterDirDeriv v m f z` equals the constant-tuple evaluation of `iteratedFDeriv ℝ m f z`. -/
theorem iterDirDeriv_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {N : ℕ} {f : E → ℂ} (hf : ContDiff ℝ N f) :
    ∀ {m : ℕ}, m ≤ N → ∀ z : E,
      iterDirDeriv v m f z = iteratedFDeriv ℝ m f z (fun _ => v)
  | 0, _, z => by simp [iterDirDeriv, iteratedFDeriv_zero_apply]
  | m + 1, hm, z => by
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have hfun : iterDirDeriv v m f =
          fun w => iteratedFDeriv ℝ m f w (fun _ => v) :=
        funext (iterDirDeriv_eq_iteratedFDeriv v hf hm_le)
      rw [iterDirDeriv_succ, hfun]
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) z :=
        (hf.contDiffAt.of_le (by exact_mod_cast hm : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ N))
          |>.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
      have heval : fderiv ℝ (fun w => iteratedFDeriv ℝ m f w (fun _ => v)) z =
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℂ (fun _ => v)).comp
            (fderiv ℝ (iteratedFDeriv ℝ m f) z) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℂ (fun _ => v)).hasFDerivAt.comp
          z hdiff.hasFDerivAt |>.fderiv
      rw [heval, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        iteratedFDeriv_succ_apply_left]
      rfl

theorem norm_iterDirDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {N m : ℕ} {f : E → ℂ} (hf : ContDiff ℝ N f) (hm : m ≤ N) (z : E) :
    ‖iterDirDeriv v m f z‖ ≤ ‖iteratedFDeriv ℝ m f z‖ * ‖v‖ ^ m := by
  rw [iterDirDeriv_eq_iteratedFDeriv v hf hm z]
  calc ‖iteratedFDeriv ℝ m f z (fun _ => v)‖
      ≤ ‖iteratedFDeriv ℝ m f z‖ * ∏ _i : Fin m, ‖v‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ m f z‖ * ‖v‖ ^ m := by simp

theorem contDiff_iterDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {N : ℕ} {f : E → ℂ} (hf : ContDiff ℝ N f) :
    ∀ {m : ℕ}, m ≤ N → ContDiff ℝ (N - m : ℕ) (iterDirDeriv v m f)
  | 0, _ => by simpa [iterDirDeriv] using hf
  | m + 1, hm => by
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have ih := contDiff_iterDirDeriv v hf hm_le
      have hsub : ((N - m : ℕ) : WithTop ℕ∞) = ((N - (m + 1) : ℕ) : WithTop ℕ∞) + 1 := by
        exact_mod_cast (by omega : N - m = N - (m + 1) + 1)
      rw [hsub] at ih
      exact ih.fderiv_right le_rfl |>.clm_apply contDiff_const

theorem hasCompactSupport_iterDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {f : E → ℂ} (hf : HasCompactSupport f) :
    ∀ m : ℕ, HasCompactSupport (iterDirDeriv v m f)
  | 0 => hf
  | m + 1 => by
      have ih := hasCompactSupport_iterDirDeriv v hf m
      refine HasCompactSupport.of_support_subset_isCompact ih.isCompact ?_
      intro z hz
      by_contra hnot
      have heq : iterDirDeriv v m f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      apply hz
      rw [iterDirDeriv_succ, heq.fderiv_eq, fderiv_zero]; simp

/-- Standard coordinate basis vectors on phase space `ℝⁿ × ℝⁿ`, indexed by `Fin n ⊕ Fin n`. -/
def phaseBasis (n : ℕ) : Fin n ⊕ Fin n → Rn n × Rn n
  | Sum.inl j => (EuclideanSpace.single j (1 : ℝ), 0)
  | Sum.inr j => (0, EuclideanSpace.single j (1 : ℝ))

theorem norm_phaseBasis (n : ℕ) (l : Fin n ⊕ Fin n) : ‖phaseBasis n l‖ = 1 := by
  have hsingle : ∀ j : Fin n, ‖(EuclideanSpace.single j (1 : ℝ) : Rn n)‖ = 1 := fun j => by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i : Fin n, ‖(EuclideanSpace.single j (1 : ℝ) : Rn n).ofLp i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j
        (fun i _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ j) h)]
      simp
    rw [this, Real.sqrt_one]
  cases l with
  | inl j => simp [phaseBasis, Prod.norm_def, hsingle j]
  | inr j => simp [phaseBasis, Prod.norm_def, hsingle j]

theorem sympForm_phaseBasis (n : ℕ) (l : Fin n ⊕ Fin n) (w : Rn n × Rn n) :
    sympForm (phaseBasis n l) w =
      match l with
      | Sum.inl j => w.2.ofLp j
      | Sum.inr j => -w.1.ofLp j := by
  cases l with
  | inl j =>
      simp [phaseBasis, sympForm, EuclideanSpace.inner_single_left]
  | inr j =>
      simp [phaseBasis, sympForm, EuclideanSpace.inner_single_left]

/-- Linear equivalence identifying `ℝⁿ × ℝⁿ` with `Fin n ⊕ Fin n → ℝ` (as a continuous linear
equivalence for measure-preserving Fubini). -/
def phaseCoordCLE (n : ℕ) : (Rn n × Rn n) ≃L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := phaseToSum n
      invFun := sumToPhase n
      map_add' := fun z₁ z₂ => by ext (j | j) <;> rfl
      map_smul' := fun r z => by ext (j | j) <;> rfl
      left_inv := sumToPhase_phaseToSum n
      right_inv := phaseToSum_sumToPhase n }

theorem phaseCoordCLE_measurePreserving (n : ℕ) :
    MeasurePreserving (phaseCoordCLE n) volume volume := by
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ⊕ Fin n => ℝ)
    (fun x => x.isLeft = true)
  have hsplit : MeasurePreserving eSplit volume volume :=
    volume_preserving_piEquivPiSubtypeProd _ _
  let eqL : {x : Fin n ⊕ Fin n // x.isLeft = true} ≃ Fin n :=
    { toFun := fun ⟨x, hx⟩ => match x, hx with
        | Sum.inl j, _ => j
        | Sum.inr _, h => nomatch h
      invFun := fun j => ⟨Sum.inl j, rfl⟩
      left_inv := fun ⟨x, hx⟩ => by cases x with | inl j => rfl | inr _ => cases hx
      right_inv := fun _ => rfl }
  let eqR : {x : Fin n ⊕ Fin n // ¬x.isLeft = true} ≃ Fin n :=
    { toFun := fun ⟨x, hx⟩ => match x, hx with
        | Sum.inr j, _ => j
        | Sum.inl _, h => absurd rfl h
      invFun := fun j => ⟨Sum.inr j, by simp⟩
      left_inv := fun ⟨x, hx⟩ => by cases x with | inr j => rfl | inl _ => exact absurd rfl hx
      right_inv := fun _ => rfl }
  let eL : ({x : Fin n ⊕ Fin n // x.isLeft = true} → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqL
  let eR : ({x : Fin n ⊕ Fin n // ¬x.isLeft = true} → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqR
  have hL : MeasurePreserving eL volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) eqL
  have hR : MeasurePreserving eR volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) eqR
  have hsum : MeasurePreserving (eL.prodCongr eR).symm volume volume :=
    (hL.prod hR).symm
  have hinv := (hsplit.symm.comp hsum).comp
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).prod
     (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)))
  have heq : (⇑(phaseCoordCLE n) : Rn n × Rn n → (Fin n ⊕ Fin n → ℝ)) =
      fun z => eSplit.symm ((eL.prodCongr eR).symm
        (((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm z.1,
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm z.2))) := by
    funext z; funext l
    cases l with
    | inl j =>
        change z.1.ofLp j =
          eL.symm ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm z.1) ⟨Sum.inl j, rfl⟩
        exact (by simp [eL, eqL, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] : _ = _).symm
    | inr j =>
        change z.2.ofLp j =
          eR.symm ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm z.2) ⟨Sum.inr j, by simp⟩
        exact (by simp [eR, eqR, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] : _ = _).symm
  rw [heq]
  exact hinv

/-- Single-step integration by parts on `ℝ` for a compactly supported `C¹` function `g : ℝ → ℂ`
and nonzero frequency `freq : ℝ`:
`∫ t, exp (I * freq * t) * g t = (-1 / (I * freq)) * ∫ t, exp (I * freq * t) * deriv g t`. -/
theorem integral_exp_I_mul_ibp_1d {freq : ℝ} (hfreq : freq ≠ 0) {g : ℝ → ℂ}
    (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) :
    ∫ t : ℝ, Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * g t =
      (-(Complex.I * (freq : ℂ))⁻¹) *
        ∫ t : ℝ, Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * deriv g t := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := max R 0 + 1
  have hpos_A : 0 < A := by positivity
  have hsupp_zero : ∀ t : ℝ, A ≤ |t| → g t = 0 := fun t ht => by
    by_contra hne
    have hmem := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_left R 0]
  have hdg_zero : ∀ t : ℝ, A ≤ |t| → deriv g t = 0 := fun t ht => by
    have hnot : t ∉ tsupport g := fun hmem => by
      have hm := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
      linarith [le_max_left R 0]
    have heq := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [heq.deriv_eq]; simp
  have hIω_ne : Complex.I * (freq : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hfreq)
  let F : ℝ → ℂ := fun t =>
    (Complex.I * (freq : ℂ))⁻¹ * Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * g t
  have hderiv : ∀ t : ℝ, HasDerivAt F
      (Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * g t +
        (Complex.I * (freq : ℂ))⁻¹ *
          Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * deriv g t) t :=
    fun t => by
      have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (freq : ℂ) * (s : ℂ)))
          (Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * (Complex.I * (freq : ℂ))) t := by
        have hlin : HasDerivAt (fun s : ℝ => Complex.I * (freq : ℂ) * (s : ℂ))
            (Complex.I * (freq : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (freq : ℂ))
        exact hlin.cexp
      have hgd : HasDerivAt g (deriv g t) t := (hg.differentiable one_ne_zero t).hasDerivAt
      have hprod := (he.const_mul (Complex.I * (freq : ℂ))⁻¹).mul hgd
      refine hprod.congr_deriv ?_
      have hfc : (freq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfreq
      field_simp [hIω_ne, hfc]
  have hint1 : Integrable (fun t : ℝ =>
      Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * g t) volume :=
    (Continuous.integrable_of_hasCompactSupport
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * g t)
      hcs.mul_left)
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hint2 : Integrable (fun t : ℝ =>
      Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * deriv g t) volume := by
    have hcs_d : HasCompactSupport (deriv g) := hcs.deriv
    exact ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * deriv g t)).integrable_of_hasCompactSupport
      hcs_d.mul_left
  have hftc : ∫ t in (-A)..A,
      (Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * g t +
        (Complex.I * (freq : ℂ))⁻¹ *
          Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * deriv g t) =
      F A - F (-A) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((hint1.add (by simpa [mul_assoc] using
        hint2.const_mul (Complex.I * (freq : ℂ))⁻¹)).intervalIntegrable)
  have hFA : F A = 0 := by simp [F, hsupp_zero A (by rw [abs_of_pos hpos_A])]
  have hFnegA : F (-A) = 0 := by
    simp [F, hsupp_zero (-A) (by rw [abs_neg, abs_of_pos hpos_A])]
  rw [hFA, hFnegA, sub_self] at hftc
  have hwhole : ∫ t : ℝ,
      (Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * g t +
        (Complex.I * (freq : ℂ))⁻¹ *
          Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * deriv g t) = 0 := by
    rw [← hftc, intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have habs : A ≤ |t| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hsupp_zero t habs, hdg_zero t habs]
  rw [integral_add hint1 (by simpa [mul_assoc] using hint2.const_mul (Complex.I * (freq : ℂ))⁻¹)]
    at hwhole
  have hmul_out : ∫ t : ℝ,
      (Complex.I * (freq : ℂ))⁻¹ * Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * deriv g t =
      (Complex.I * (freq : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * deriv g t := by
    simp_rw [mul_assoc]; exact integral_const_mul _ _
  rw [hmul_out] at hwhole
  linear_combination hwhole

/-- Repeated 1D integration by parts on `ℝⁿ × ℝⁿ` along any coordinate basis vector
`phaseBasis n l`, for compactly supported `C^N` functions `F` and nonzero symplectic component
`freq := sympForm (phaseBasis n l) w`. -/
theorem integral_exp_symp_mul_eq_iterDirDeriv (n : ℕ) (l : Fin n ⊕ Fin n)
    {w : Rn n × Rn n} (hω : sympForm (phaseBasis n l) w ≠ 0)
    {F : Rn n × Rn n → ℂ} {N : ℕ} (hF : ContDiff ℝ N F) (hcs : HasCompactSupport F) :
    ∫ z : Rn n × Rn n, Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) * F z =
      ((2 * Complex.I * (sympForm (phaseBasis n l) w : ℂ))⁻¹) ^ N *
        ∫ z : Rn n × Rn n,
          Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
            iterDirDeriv (phaseBasis n l) N F z := by
  have hstep : ∀ {G : Rn n × Rn n → ℂ}, ContDiff ℝ 1 G → HasCompactSupport G →
      ∫ z : Rn n × Rn n, Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) * G z =
        (2 * Complex.I * (sympForm (phaseBasis n l) w : ℂ))⁻¹ *
          ∫ z : Rn n × Rn n,
            Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
              fderiv ℝ G z (phaseBasis n l) := by
    intro G hG hGcs
    set freq : ℝ := -2 * sympForm (phaseBasis n l) w
    have hω_ne : freq ≠ 0 := mul_ne_zero (by norm_num) hω
    let e := phaseCoordCLE n
    have hmp := phaseCoordCLE_measurePreserving n
    let H : (Fin n ⊕ Fin n → ℝ) → ℂ := fun u => G (e.symm u)
    let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ⊕ Fin n => ℝ) (· = l)
    have hmp_split : MeasurePreserving eSplit volume volume := by
      convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ⊕ Fin n => ℝ) (· = l)
    let eUnit : ({x : Fin n ⊕ Fin n // x = l} → ℝ) ≃ᵐ ℝ :=
      { toFun := fun f => f ⟨l, rfl⟩
        invFun := fun t _ => t
        left_inv := fun f => by funext ⟨x, hx⟩; subst hx; rfl
        right_inv := fun _ => rfl
        measurable_toFun := measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_id }
    have hmp_unit : MeasurePreserving eUnit volume volume :=
      volume_preserving_funUnique {x : Fin n ⊕ Fin n // x = l} ℝ
    have hline_eq : ∀ (u : Fin n ⊕ Fin n → ℝ) (t : ℝ),
        e.symm (Function.update u l t) =
          e.symm (Function.update u l 0) + t • phaseBasis n l := fun u t => by
      have hupd : Function.update u l t =
          Function.update u l 0 + t • (Pi.single l (1 : ℝ)) := by
        funext i; by_cases hi : i = l <;> simp [hi]
      rw [hupd, map_add, map_smul]
      congr 2
      cases l with
      | inl j =>
          ext i <;> simp [e, phaseCoordCLE, sumToPhase, phaseBasis, Pi.single_apply]
      | inr j =>
          ext i <;> simp [e, phaseCoordCLE, sumToPhase, phaseBasis, Pi.single_apply]
    have h1d : ∀ u : Fin n ⊕ Fin n → ℝ,
        ∫ t : ℝ, Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * H (Function.update u l t) =
          (-(Complex.I * (freq : ℂ))⁻¹) *
            ∫ t : ℝ, Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) *
              fderiv ℝ G (e.symm (Function.update u l t)) (phaseBasis n l) := fun u => by
      let g : ℝ → ℂ := fun t => H (Function.update u l t)
      have hg_eq : g = fun t => G (e.symm (Function.update u l 0) + t • phaseBasis n l) :=
        funext fun t => by dsimp only [g, H]; rw [hline_eq]
      have hg_cd : ContDiff ℝ 1 g := by
        rw [hg_eq]
        exact hG.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hg_cs : HasCompactSupport g := by
        obtain ⟨R, hR⟩ := hGcs.isBounded.subset_closedBall (0 : Rn n × Rn n)
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℝ) (max R 0 + ‖e.symm (Function.update u l 0)‖)) ?_
        intro t ht
        have hmem := hR (subset_tsupport G (by rwa [hg_eq] at ht))
        rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        have h1 : ‖t • phaseBasis n l‖ = |t| := by
          rw [norm_smul, norm_phaseBasis, mul_one, Real.norm_eq_abs]
        have h2 : ‖t • phaseBasis n l‖ ≤
            ‖e.symm (Function.update u l 0) + t • phaseBasis n l‖ +
              ‖e.symm (Function.update u l 0)‖ := by
          calc ‖t • phaseBasis n l‖
              = ‖(e.symm (Function.update u l 0) + t • phaseBasis n l) -
                  e.symm (Function.update u l 0)‖ := by simp
            _ ≤ _ := norm_sub_le _ _
        rw [Real.norm_eq_abs]
        linarith [le_max_left R 0, norm_nonneg (e.symm (Function.update u l 0)), h1, h2, hmem]
      have hdg : ∀ t : ℝ, deriv g t =
          fderiv ℝ G (e.symm (Function.update u l t)) (phaseBasis n l) := fun t => by
        rw [hg_eq]
        have hlin : HasDerivAt (fun s : ℝ => e.symm (Function.update u l 0) + s • phaseBasis n l)
            (phaseBasis n l) t := by
          have h1 : HasDerivAt (fun s : ℝ => s • phaseBasis n l) (phaseBasis n l) t := by
            simpa using (hasDerivAt_id t).smul_const (phaseBasis n l)
          exact h1.const_add (e.symm (Function.update u l 0))
        have hcomp := (hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hlin
        rw [hline_eq u t]
        exact hcomp.deriv
      have hibp := integral_exp_I_mul_ibp_1d hω_ne hg_cd hg_cs
      simpa only [hdg] using hibp
    let eAll : (Rn n × Rn n) ≃ᵐ ℝ × ({x : Fin n ⊕ Fin n // ¬x = l} → ℝ) :=
      (e.toHomeomorph.toMeasurableEquiv.trans eSplit).trans
        (eUnit.prodCongr (MeasurableEquiv.refl _))
    have hmp_all : MeasurePreserving eAll volume volume :=
      (hmp_unit.prod (MeasurePreserving.id volume)).comp (hmp_split.comp hmp)
    have hsymp_split : ∀ z : Rn n × Rn n,
        -2 * Complex.I * (sympForm z w : ℂ) =
          -2 * Complex.I * (sympForm (e.symm (Function.update (e z) l 0)) w : ℂ) +
          Complex.I * (freq : ℂ) * ((e z l : ℝ) : ℂ) := fun z => by
      have hz : z = e.symm (Function.update (e z) l 0) + (e z l) • phaseBasis n l := by
        rw [← hline_eq (e z) (e z l), Function.update_eq_self, e.symm_apply_apply]
      conv_lhs => rw [hz]
      rw [sympForm_add_left, sympForm_smul_left]
      dsimp only [freq]; push_cast; ring
    have hconst_eq : -(Complex.I * (freq : ℂ))⁻¹ =
        (2 * Complex.I * (sympForm (phaseBasis n l) w : ℂ))⁻¹ := by
      dsimp only [freq]; push_cast; field_simp
    have hsymp_cont : Continuous (fun z : Rn n × Rn n => sympForm z w) := by
      unfold sympForm
      exact (continuous_fst.inner continuous_const).sub (continuous_snd.inner continuous_const)
    have hL_int : Integrable (fun p : ℝ × ({x : Fin n ⊕ Fin n // ¬x = l} → ℝ) =>
        Complex.exp (-2 * Complex.I * (sympForm (eAll.symm p) w : ℂ)) * G (eAll.symm p)) volume :=
      (hmp_all.symm.integrable_comp_of_integrable
        ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp hsymp_cont))).mul hG.continuous
          |>.integrable_of_hasCompactSupport hGcs.mul_left))
    have hR_int : Integrable (fun p : ℝ × ({x : Fin n ⊕ Fin n // ¬x = l} → ℝ) =>
        Complex.exp (-2 * Complex.I * (sympForm (eAll.symm p) w : ℂ)) *
          fderiv ℝ G (eAll.symm p) (phaseBasis n l)) volume := by
      have hdg_cs : HasCompactSupport (fun z => fderiv ℝ G z (phaseBasis n l)) :=
        hasCompactSupport_iterDirDeriv (phaseBasis n l) hGcs 1
      have hdg_cont : Continuous (fun z => fderiv ℝ G z (phaseBasis n l)) :=
        (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact hmp_all.symm.integrable_comp_of_integrable
        ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp hsymp_cont))).mul hdg_cont
          |>.integrable_of_hasCompactSupport hdg_cs.mul_left)
    rw [← hmp_all.symm.integral_comp' (g := fun z =>
          Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) * G z),
      ← hmp_all.symm.integral_comp' (g := fun z =>
          Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
            fderiv ℝ G z (phaseBasis n l))]
    have hL_prod : ∫ z : ℝ × ({x : Fin n ⊕ Fin n // ¬x = l} → ℝ),
        Complex.exp (-2 * Complex.I * (sympForm (eAll.symm z) w : ℂ)) * G (eAll.symm z) =
        ∫ v, ∫ t, Complex.exp (-2 * Complex.I * (sympForm (eAll.symm (t, v)) w : ℂ)) *
          G (eAll.symm (t, v)) := integral_prod_symm _ hL_int
    have hR_prod : ∫ z : ℝ × ({x : Fin n ⊕ Fin n // ¬x = l} → ℝ),
        Complex.exp (-2 * Complex.I * (sympForm (eAll.symm z) w : ℂ)) *
          fderiv ℝ G (eAll.symm z) (phaseBasis n l) =
        ∫ v, ∫ t, Complex.exp (-2 * Complex.I * (sympForm (eAll.symm (t, v)) w : ℂ)) *
          fderiv ℝ G (eAll.symm (t, v)) (phaseBasis n l) := integral_prod_symm _ hR_int
    rw [hL_prod, hR_prod, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    let u : Fin n ⊕ Fin n → ℝ := eSplit.symm (eUnit.symm 0, v)
    have hupd_eq : ∀ t : ℝ, eAll.symm (t, v) = e.symm (Function.update u l t) := fun t => by
      change e.symm (eSplit.symm (eUnit.symm t, v)) = e.symm (Function.update u l t)
      congr 1; funext i
      by_cases hi : i = l <;> simp [u, eSplit, eUnit, hi]
    have hL_v : ∫ t : ℝ, Complex.exp (-2 * Complex.I * (sympForm (eAll.symm (t, v)) w : ℂ)) *
          G (eAll.symm (t, v)) =
        Complex.exp (-2 * Complex.I * (sympForm (e.symm (Function.update u l 0)) w : ℂ)) *
          ∫ t : ℝ, Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) * H (Function.update u l t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hupd_eq t, hsymp_split (e.symm (Function.update u l t)), e.apply_symm_apply,
        Function.update_idem, Function.update_self, Complex.exp_add]
      dsimp only [H]; ring
    have hR_v : ∫ t : ℝ, Complex.exp (-2 * Complex.I * (sympForm (eAll.symm (t, v)) w : ℂ)) *
          fderiv ℝ G (eAll.symm (t, v)) (phaseBasis n l) =
        Complex.exp (-2 * Complex.I * (sympForm (e.symm (Function.update u l 0)) w : ℂ)) *
          ∫ t : ℝ, Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) *
            fderiv ℝ G (e.symm (Function.update u l t)) (phaseBasis n l) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hupd_eq t, hsymp_split (e.symm (Function.update u l t)), e.apply_symm_apply,
        Function.update_idem, Function.update_self, Complex.exp_add]
      ring
    dsimp only
    rw [hL_v, hR_v, h1d u, hconst_eq]; ring
  induction N generalizing F with
  | zero => simp [iterDirDeriv]
  | succ N ih =>
      have hcd1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
      rw [hstep hcd1 hcs]
      have hd_cd : ContDiff ℝ N (iterDirDeriv (phaseBasis n l) 1 F) := by
        simpa [Nat.succ_sub_one] using
          contDiff_iterDirDeriv (phaseBasis n l) hF (Nat.succ_le_succ (Nat.zero_le N))
      have hd_cs : HasCompactSupport (iterDirDeriv (phaseBasis n l) 1 F) :=
        hasCompactSupport_iterDirDeriv (phaseBasis n l) hcs 1
      have hih := ih hd_cd hd_cs
      have hiter_eq : iterDirDeriv (phaseBasis n l) N (iterDirDeriv (phaseBasis n l) 1 F) =
          iterDirDeriv (phaseBasis n l) (N + 1) F := by
        have hcomp : ∀ k, iterDirDeriv (phaseBasis n l) k (iterDirDeriv (phaseBasis n l) 1 F) =
            iterDirDeriv (phaseBasis n l) (k + 1) F := fun k => by
          induction k with
          | zero => rfl
          | succ k ihk =>
              funext z; rw [iterDirDeriv_succ, ihk, ← iterDirDeriv_succ]
        exact hcomp N
      have hiter_step : ∀ z, fderiv ℝ F z (phaseBasis n l) =
          iterDirDeriv (phaseBasis n l) 1 F z := fun _ => rfl
      simp_rw [hiter_step]
      rw [hih, hiter_eq, ← mul_assoc, ← pow_succ']

end DirDerivAndIBP

/-! ### Smooth compactly supported unit partition of unity on `ℝⁿ × ℝⁿ` -/

section PartitionOfUnity

/-- Reference 1D smooth bump function on `ℝ` equal to `1` on `[-1/2, 1/2]` and supported on
`(-1, 1)`. -/
def refBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Locally finite 1D periodic sum `S(t) = ∑_{m ∈ ℤ} refBump1D (t - m)`, everywhere `≥ 1`. -/
def refBump1DSum (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), refBump1D (t - m)

private lemma refBump1DSum_eq_finset {t : ℝ} {B : Finset ℤ}
    (hsub : Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1) ⊆ B) :
    refBump1DSum t = ∑ m ∈ B, refBump1D (t - m) := by
  refine Finset.sum_subset hsub fun m _ hnot => ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  have hdist : 1 ≤ |t - m| := by
    rcases hnot with hl | hr
    · have : (m : ℝ) ≤ (⌊t⌋ : ℝ) - 2 := by exact_mod_cast (by omega : m ≤ ⌊t⌋ - 2)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (⌊t⌋ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌊t⌋ + 2 ≤ m)
      rw [abs_of_nonpos (by linarith)]; linarith
  by_contra hne
  have hmem : t - m ∈ Function.support refBump1D := hne
  rw [refBump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  exact not_lt_of_ge hdist hmem

theorem refBump1DSum_ge_one (t : ℝ) : 1 ≤ refBump1DSum t := by
  have hm_mem : ⌊t⌋ ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1) := by
    rw [Finset.mem_Icc]; omega
  have hdist : |t - (⌊t⌋ : ℝ)| ≤ 1 / 2 ∨ |t - ((⌊t⌋ + 1 : ℤ) : ℝ)| ≤ 1 / 2 := by
    have h1 := Int.floor_le t
    have h2 := Int.lt_floor_add_one t
    by_cases hmid : t ≤ (⌊t⌋ : ℝ) + 1 / 2
    · left; rw [abs_of_nonneg (by linarith)]; linarith
    · right; push_cast; rw [abs_of_nonpos (by linarith)]; linarith
  rcases hdist with hL | hR
  · have hval : refBump1D (t - (⌊t⌋ : ℝ)) = 1 :=
      refBump1D.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hL)
    exact hval ▸ Finset.single_le_sum (f := fun m : ℤ => refBump1D (t - m))
      (fun _ _ => refBump1D.nonneg) hm_mem
  · have hm2 : ⌊t⌋ + 1 ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1) := by
      rw [Finset.mem_Icc]; omega
    have hval : refBump1D (t - ((⌊t⌋ + 1 : ℤ) : ℝ)) = 1 :=
      refBump1D.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hR)
    exact hval ▸ Finset.single_le_sum (f := fun m : ℤ => refBump1D (t - m))
      (fun _ _ => refBump1D.nonneg) hm2

theorem refBump1DSum_contDiff : ContDiff ℝ ∞ refBump1DSum := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let B : Finset ℤ := Finset.Icc (⌊t⌋ - 2) (⌊t⌋ + 2)
  have hcdB : ContDiff ℝ ∞ (fun s : ℝ => ∑ m ∈ B, refBump1D (s - m)) :=
    ContDiff.sum fun m _ => refBump1D.contDiff.comp (contDiff_id.sub contDiff_const)
  refine hcdB.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have hs_fl : ⌊t⌋ - 1 ≤ ⌊s⌋ ∧ ⌊s⌋ ≤ ⌊t⌋ + 1 := by
    have ht1 := Int.floor_le t; have ht2 := Int.lt_floor_add_one t
    have hab := abs_lt.mp hs
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith [hab.1])
    · have hlt : ⌊s⌋ < ⌊t⌋ + 2 := Int.floor_lt.mpr (by push_cast; linarith [hab.2])
      omega
  exact refBump1DSum_eq_finset fun m hm => by
    rw [Finset.mem_Icc] at hm ⊢; omega

/-- Normalized 1D smooth compactly supported partition function `χ₁(t) = b(t) / ∑_m b(t - m)`. -/
def unitBump1D (t : ℝ) : ℝ := refBump1D t / refBump1DSum t

theorem unitBump1D_contDiff : ContDiff ℝ ∞ unitBump1D :=
  refBump1D.contDiff.div refBump1DSum_contDiff fun t => by linarith [refBump1DSum_ge_one t]

theorem unitBump1D_nonneg (t : ℝ) : 0 ≤ unitBump1D t :=
  div_nonneg refBump1D.nonneg (by linarith [refBump1DSum_ge_one t])

theorem unitBump1D_le_one (t : ℝ) : unitBump1D t ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by linarith [refBump1DSum_ge_one t])
  exact refBump1D.le_one.trans (refBump1DSum_ge_one t)

theorem unitBump1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : unitBump1D t = 0 := by
  have hb0 : refBump1D t = 0 := by
    by_contra hne
    have hmem : t ∈ Function.support refBump1D := hne
    rw [refBump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    exact not_lt_of_ge ht hmem
  simp [unitBump1D, hb0]

theorem unitBump1D_hasCompactSupport : HasCompactSupport unitBump1D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 1) fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra hlt; push Not at hlt
    exact ht (unitBump1D_eq_zero_of_one_le_abs hlt.le)

theorem refBump1DSum_sub_int (t : ℝ) (m : ℤ) : refBump1DSum (t - m) = refBump1DSum t := by
  have hfl : ⌊t - (m : ℝ)⌋ = ⌊t⌋ - m := Int.floor_sub_intCast t m
  unfold refBump1DSum
  rw [hfl]
  refine Finset.sum_bij (fun k _ => k + m) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ _ k₂ _ h; omega
  · intro k hk; refine ⟨k - m, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩
  · intro k _; congr 1; push_cast; ring

theorem sum_unitBump1D_eq_one (t : ℝ) {B : Finset ℤ}
    (hsub : Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1) ⊆ B) :
    ∑ m ∈ B, unitBump1D (t - m) = 1 := by
  unfold unitBump1D
  simp_rw [refBump1DSum_sub_int]
  rw [← Finset.sum_div, ← refBump1DSum_eq_finset hsub]
  exact div_self (by linarith [refBump1DSum_ge_one t])

/-- Lattice embedding `k = (k_q, k_p) ∈ ℤⁿ × ℤⁿ ↦ (k_q, k_p) ∈ ℝⁿ × ℝⁿ`. -/
def latticePoint {n : ℕ} (k : (Fin n → ℤ) × (Fin n → ℤ)) : Rn n × Rn n :=
  (WithLp.equiv 2 (Fin n → ℝ) |>.symm fun j => (k.1 j : ℝ),
   WithLp.equiv 2 (Fin n → ℝ) |>.symm fun j => (k.2 j : ℝ))

/-- Tensor-product smooth compactly supported unit partition of unity on `ℝⁿ × ℝⁿ`. -/
def phasePartition (n : ℕ) (z : Rn n × Rn n) : ℝ :=
  ∏ l : Fin n ⊕ Fin n, unitBump1D (phaseToSum n z l)

theorem phasePartition_contDiff (n : ℕ) : ContDiff ℝ ∞ (phasePartition n) :=
  contDiff_prod fun l _ =>
    unitBump1D_contDiff.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l).comp
      (phaseCoordCLE n).toContinuousLinearMap).contDiff

theorem phasePartition_nonneg (n : ℕ) (z : Rn n × Rn n) : 0 ≤ phasePartition n z :=
  Finset.prod_nonneg fun _ _ => unitBump1D_nonneg _

theorem phasePartition_le_one (n : ℕ) (z : Rn n × Rn n) : phasePartition n z ≤ 1 := by
  unfold phasePartition
  have h : ∏ l : Fin n ⊕ Fin n, unitBump1D (phaseToSum n z l) ≤
      ∏ _l : Fin n ⊕ Fin n, (1 : ℝ) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin n ⊕ Fin n)) (by simp) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (unitBump1D_le_one _) ih
      (Finset.prod_nonneg fun _ _ => unitBump1D_nonneg _) zero_le_one
  simpa using h

theorem phasePartition_eq_zero_of_one_le_coord {n : ℕ} {z : Rn n × Rn n}
    (l : Fin n ⊕ Fin n) (hl : 1 ≤ |phaseToSum n z l|) : phasePartition n z = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ l) (unitBump1D_eq_zero_of_one_le_abs hl)

theorem phasePartition_eq_zero_of_sqrt_n_le_norm {n : ℕ} {z : Rn n × Rn n}
    (hn : 0 < n) (hz : Real.sqrt n ≤ ‖z‖) : phasePartition n z = 0 := by
  have hex : ∃ l : Fin n ⊕ Fin n, 1 ≤ |phaseToSum n z l| := by
    by_contra hall; push Not at hall
    have hnorm_lt : ∀ u : Rn n, (∀ j : Fin n, |u.ofLp j| < 1) → ‖u‖ < Real.sqrt n := fun u hu => by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
      have hpos : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
      calc ∑ j : Fin n, ‖u.ofLp j‖ ^ 2
          < ∑ _j : Fin n, (1 : ℝ) ^ 2 := Finset.sum_lt_sum_of_nonempty hpos fun j _ =>
            pow_lt_pow_left₀ (by simpa [Real.norm_eq_abs] using hu j) (norm_nonneg _)
              (by norm_num)
        _ = n := by simp
    rw [Prod.norm_def] at hz
    exact not_lt_of_ge hz (max_lt (hnorm_lt z.1 fun j => hall (Sum.inl j))
      (hnorm_lt z.2 fun j => hall (Sum.inr j)))
  obtain ⟨l, hl⟩ := hex
  exact phasePartition_eq_zero_of_one_le_coord l hl

theorem phasePartition_hasCompactSupport (n : ℕ) : HasCompactSupport (phasePartition n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Rn n) (Real.sqrt n)).prod
      (isCompact_closedBall (0 : Rn n) (Real.sqrt n))) ?_
  intro z hz
  have hcoord : ∀ l : Fin n ⊕ Fin n, |phaseToSum n z l| ≤ 1 := fun l => by
    by_contra hlt; push Not at hlt
    exact hz (phasePartition_eq_zero_of_one_le_coord l hlt.le)
  have hnorm_half : ∀ u : Rn n, (∀ j : Fin n, |u.ofLp j| ≤ 1) → ‖u‖ ≤ Real.sqrt n := fun u hu => by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin n, ‖u.ofLp j‖ ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hu j) 2
      _ = n := by simp
  exact ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm_half z.1 fun j => hcoord (Sum.inl j),
    by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm_half z.2 fun j => hcoord (Sum.inr j)⟩

/-- Finite lattice box `[-R, R]^{2n} ∩ ℤ^{2n}`. -/
def latticeBox (n R : ℕ) : Finset ((Fin n → ℤ) × (Fin n → ℤ)) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ
    Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(R : ℤ)) (R : ℤ))

/-- Exact finite partition of unity identity on any lattice box covering the `ℓ^∞` ball around `z`
of radius `2`. -/
theorem sum_phasePartition_eq_one {n : ℕ} (z : Rn n × Rn n)
    {B : Finset ((Fin n → ℤ) × (Fin n → ℤ))}
    (hsub : ∀ k : (Fin n → ℤ) × (Fin n → ℤ),
      (∀ l : Fin n ⊕ Fin n, ⌊phaseToSum n z l⌋ - 1 ≤ Sum.elim k.1 k.2 l ∧
        Sum.elim k.1 k.2 l ≤ ⌊phaseToSum n z l⌋ + 1) → k ∈ B) :
    ∑ k ∈ B, phasePartition n (z - latticePoint k) = 1 := by
  let B0 : Finset ((Fin n → ℤ) × (Fin n → ℤ)) :=
    Fintype.piFinset (fun j : Fin n => Finset.Icc (⌊z.1.ofLp j⌋ - 1) (⌊z.1.ofLp j⌋ + 1)) ×ˢ
      Fintype.piFinset (fun j : Fin n => Finset.Icc (⌊z.2.ofLp j⌋ - 1) (⌊z.2.ofLp j⌋ + 1))
  have hB0_sub : B0 ⊆ B := fun k hk => hsub k fun l => by
    simp only [B0, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hk
    cases l with
    | inl j => exact hk.1 j
    | inr j => exact hk.2 j
  have hred : ∑ k ∈ B, phasePartition n (z - latticePoint k) =
      ∑ k ∈ B0, phasePartition n (z - latticePoint k) := by
    refine (Finset.sum_subset hB0_sub fun k _ hnot => ?_).symm
    have hex : ∃ l : Fin n ⊕ Fin n,
        1 ≤ |phaseToSum n (z - latticePoint k) l| := by
      simp only [B0, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, not_and_or,
        not_forall] at hnot
      have hbad : ∀ (t : ℝ) (m : ℤ), (¬⌊t⌋ - 1 ≤ m ∨ ¬m ≤ ⌊t⌋ + 1) → 1 ≤ |t - m| := by
        intro t m hm
        have h1 := Int.floor_le t; have h2 := Int.lt_floor_add_one t
        rcases hm with hl | hr
        · have : (m : ℝ) ≤ (⌊t⌋ : ℝ) - 2 := by exact_mod_cast (by omega : m ≤ ⌊t⌋ - 2)
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (⌊t⌋ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌊t⌋ + 2 ≤ m)
          rw [abs_of_nonpos (by linarith)]; linarith
      rcases hnot with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨Sum.inl j, hbad (z.1.ofLp j) (k.1 j) hj⟩
      · exact ⟨Sum.inr j, hbad (z.2.ofLp j) (k.2 j) hj⟩
    obtain ⟨l, hl⟩ := hex
    exact phasePartition_eq_zero_of_one_le_coord l hl
  rw [hred]
  have hprod_eq : ∑ k ∈ B0, phasePartition n (z - latticePoint k) =
      (∏ j : Fin n, ∑ m ∈ Finset.Icc (⌊z.1.ofLp j⌋ - 1) (⌊z.1.ofLp j⌋ + 1),
          unitBump1D (z.1.ofLp j - m)) *
      (∏ j : Fin n, ∑ m ∈ Finset.Icc (⌊z.2.ofLp j⌋ - 1) (⌊z.2.ofLp j⌋ + 1),
          unitBump1D (z.2.ofLp j - m)) := by
    have hfactor : ∀ (u : Rn n),
        ∏ j : Fin n, ∑ m ∈ Finset.Icc (⌊u.ofLp j⌋ - 1) (⌊u.ofLp j⌋ + 1),
            unitBump1D (u.ofLp j - m) =
        ∑ k ∈ Fintype.piFinset (fun j : Fin n => Finset.Icc (⌊u.ofLp j⌋ - 1) (⌊u.ofLp j⌋ + 1)),
            ∏ j : Fin n, unitBump1D (u.ofLp j - k j) := fun u => by
      rw [Finset.prod_sum]
      refine Finset.sum_bij (fun p _ j => p j (Finset.mem_univ j)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Fintype.mem_piFinset.mpr fun j => Finset.mem_pi.mp hp j (Finset.mem_univ j)
      · intro p₁ _ p₂ _ h
        funext j _; exact congrFun h j
      · intro k hk
        refine ⟨fun j _ => k j, Finset.mem_pi.mpr fun j _ => Fintype.mem_piFinset.mp hk j, ?_⟩
        funext j; rfl
      · intro p _
        exact Finset.prod_attach (Finset.univ : Finset (Fin n))
          (fun j => unitBump1D (u.ofLp j - p j (Finset.mem_univ j)))
    rw [hfactor z.1, hfactor z.2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold phasePartition
    rw [Fintype.prod_sum_type]; rfl
  rw [hprod_eq]
  simp [sum_unitBump1D_eq_one _ Finset.Subset.rfl]

/-- Support overlap bound: if `z ∈ supp(χ_j)` and `z - w ∈ supp(χ_k)`, then
`|w_l - (j_l - k_l)| ≤ 2` for every coordinate `l`. -/
theorem phasePartition_pair_coord_bound {n : ℕ} {z w : Rn n × Rn n}
    {j k : (Fin n → ℤ) × (Fin n → ℤ)}
    (hj : phasePartition n (z - latticePoint j) ≠ 0)
    (hk : phasePartition n (z - w - latticePoint k) ≠ 0) :
    ∀ l : Fin n ⊕ Fin n,
      |phaseToSum n w l - ((Sum.elim j.1 j.2 l - Sum.elim k.1 k.2 l : ℤ) : ℝ)| ≤ 2 := by
  intro l
  have h1 : |phaseToSum n (z - latticePoint j) l| < 1 := by
    by_contra hge; push Not at hge
    exact hj (phasePartition_eq_zero_of_one_le_coord l hge)
  have h2 : |phaseToSum n (z - w - latticePoint k) l| < 1 := by
    by_contra hge; push Not at hge
    exact hk (phasePartition_eq_zero_of_one_le_coord l hge)
  have hsub : phaseToSum n w l - ((Sum.elim j.1 j.2 l - Sum.elim k.1 k.2 l : ℤ) : ℝ) =
      phaseToSum n (z - latticePoint j) l - phaseToSum n (z - w - latticePoint k) l := by
    cases l <;> simp [phaseToSum, latticePoint] <;> ring
  rw [hsub]
  have := abs_sub (phaseToSum n (z - latticePoint j) l) (phaseToSum n (z - w - latticePoint k) l)
  linarith

end PartitionOfUnity

end BotgeQuantum2Lean.Semiclassical
