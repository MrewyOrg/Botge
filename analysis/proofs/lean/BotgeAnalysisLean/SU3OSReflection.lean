/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Lattice
public import BotgeAnalysisLean.SU3ReflectionPositivity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Slice Osterwalder–Schrader Reflection Positivity and Transfer Operator `T_β`

Establishes:
1. Gauge-averaged spatial-slice transfer kernel `su3SliceTransferKernel β u v` on `Fin L → SU3`,
   proving positivity, uniform bounds, continuity, periodic slice gauge invariance, symmetry, and
   the Haar doubling identity.
2. Core Frobenius-Gram integral positivity `su3SliceTransferKernel_integral_pos` via
   `integral_tsum`, Fubini, and complex norm-square factorization.
3. Multi-slice Osterwalder–Schrader reflection positivity `su3_os_reflection_positivity` (and real
   version `su3_os_reflection_positivity_real`) for all bounded continuous half-space observables
   `F : CylinderLinkConfig L T → ℂ` on `ReflectConfig L T`.
4. Bounded self-adjoint positive gauge-invariant transfer operator `su3TransferOp L β` on
   `L²(Fin L → SU3, rowHaar L)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped ENNReal InnerProductSpace

open Complex Matrix MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### Gauge-Averaged Spatial-Slice Transfer Kernel -/

private theorem SU3.abs_trace_re_le_three (U : SU3) : |U.mat.trace.re| ≤ 3 := by
  have h1 : U.mat.trace.re ≤ 3 := U.trace_re_le_three
  have hre_sum : U.mat.trace.re = ∑ i : Fin 3, (U.mat i i).re := by
    simp [Matrix.trace, Complex.re_sum]
  have hcol : ∀ i : Fin 3, -(1 : ℝ) ≤ (U.mat i i).re := by
    intro i
    have hdiag : (U.matᴴ * U.mat) i i = 1 := by rw [U.conjTranspose_mul_self]; simp
    have hc := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
    have hnsq : Complex.normSq (U.mat i i) ≤ 1 := by
      have hsum : ∑ k : Fin 3, Complex.normSq (U.mat k i) = 1 := by
        rw [← hc, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
          ← Complex.normSq_eq_norm_sq]
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k i)) (Finset.mem_univ i)
    have hre_sq : (U.mat i i).re ^ 2 ≤ 1 := by
      have hsq : (U.mat i i).re ^ 2 ≤ Complex.normSq (U.mat i i) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (U.mat i i).im]
      linarith
    nlinarith
  have h2 : -(3 : ℝ) ≤ U.mat.trace.re := by
    rw [hre_sum]
    calc
      -(3 : ℝ) = ∑ _i : Fin 3, (-1 : ℝ) := by norm_num
      _ ≤ ∑ i : Fin 3, (U.mat i i).re := Finset.sum_le_sum fun i _ => hcol i
  exact abs_le.mpr ⟨h2, h1⟩

/-- Gauge-averaged cylinder spatial-slice Wilson transfer kernel on `Fin L → SU3`. -/
noncomputable def su3SliceTransferKernel {L : ℕ} (β : ℝ) (u v : Fin L → SU3) : ℝ :=
  ∫ c : Fin L → SU3, (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)) ∂rowHaar L

theorem su3TransferKernel_le_exp_abs (β : ℝ) (U V : SU3) :
    su3TransferKernel β U V ≤ Real.exp |β| := by
  unfold su3TransferKernel
  refine Real.exp_le_exp.mpr ?_
  have hre : |(U * V⁻¹).mat.trace.re| ≤ 3 := (U * V⁻¹).abs_trace_re_le_three
  have hmul : (β / 3) * (U * V⁻¹).mat.trace.re ≤ |(β / 3) * (U * V⁻¹).mat.trace.re| :=
    le_abs_self _
  have hbd : |(β / 3) * (U * V⁻¹).mat.trace.re| ≤ |β| := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc
      (|β| / 3) * |(U * V⁻¹).mat.trace.re| ≤ (|β| / 3) * 3 :=
        mul_le_mul_of_nonneg_left hre (by positivity)
      _ = |β| := by ring
  exact hmul.trans hbd

theorem exp_neg_abs_le_su3TransferKernel (β : ℝ) (U V : SU3) :
    Real.exp (-|β|) ≤ su3TransferKernel β U V := by
  unfold su3TransferKernel
  refine Real.exp_le_exp.mpr ?_
  have hre : |(U * V⁻¹).mat.trace.re| ≤ 3 := (U * V⁻¹).abs_trace_re_le_three
  have hbd : |(β / 3) * (U * V⁻¹).mat.trace.re| ≤ |β| := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc
      (|β| / 3) * |(U * V⁻¹).mat.trace.re| ≤ (|β| / 3) * 3 :=
        mul_le_mul_of_nonneg_left hre (by positivity)
      _ = |β| := by ring
  exact (abs_le.mp hbd).1

private theorem continuous_slice_prod {L : ℕ} (β : ℝ) (u v : Fin L → SU3) :
    Continuous (fun c : Fin L → SU3 =>
      ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)) := by
  refine continuous_finsetProd _ fun r _ => ?_
  unfold su3TransferKernel sliceGaugeAct
  refine Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
    (SU3.continuous_trace.comp ?_)))
  exact (((continuous_apply r).mul continuous_const).mul
    ((continuous_apply (finWrapSucc r)).inv)).mul continuous_const

theorem su3SliceTransferKernel_pos {L : ℕ} (β : ℝ) (u v : Fin L → SU3) :
    0 < su3SliceTransferKernel β u v := by
  unfold su3SliceTransferKernel
  have hint : Integrable (fun c : Fin L → SU3 =>
      ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)) (rowHaar L) :=
    (continuous_slice_prod β u v).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlb : ∀ c : Fin L → SU3,
      Real.exp (-|β| * (L : ℝ)) ≤
        ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r) := fun c => by
    calc
      Real.exp (-|β| * (L : ℝ)) = Real.exp (-|β|) ^ L := by
        rw [← Real.exp_nat_mul]; ring_nf
      _ = ∏ _r : Fin L, Real.exp (-|β|) := by simp
      _ ≤ ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r) :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          fun r _ => exp_neg_abs_le_su3TransferKernel β _ _
  have hle : Real.exp (-|β| * (L : ℝ)) ≤
      ∫ c : Fin L → SU3, (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r))
        ∂rowHaar L := by
    have hconst : (∫ _c : Fin L → SU3, Real.exp (-|β| * (L : ℝ)) ∂rowHaar L) =
        Real.exp (-|β| * (L : ℝ)) := by simp [Measure.real]
    rw [← hconst]
    exact integral_mono (integrable_const _) hint hlb
  exact lt_of_lt_of_le (Real.exp_pos _) hle

theorem su3SliceTransferKernel_le {L : ℕ} (β : ℝ) (u v : Fin L → SU3) :
    su3SliceTransferKernel β u v ≤ Real.exp (|β| * (L : ℝ)) := by
  unfold su3SliceTransferKernel
  have hle : ∀ c : Fin L → SU3,
      (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)) ≤
        Real.exp (|β| * (L : ℝ)) := fun c => by
    calc
      (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r))
          ≤ ∏ _r : Fin L, Real.exp |β| :=
            Finset.prod_le_prod₀ (fun r _ => (su3TransferKernel_pos β _ _).le)
              (fun r _ => su3TransferKernel_le_exp_abs β _ _)
      _ = Real.exp |β| ^ L := by simp
      _ = Real.exp (|β| * (L : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
  calc
    ∫ c : Fin L → SU3, (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)) ∂rowHaar L
        ≤ ∫ _c : Fin L → SU3, Real.exp (|β| * (L : ℝ)) ∂rowHaar L :=
          integral_mono_of_nonneg (ae_of_all _ fun c =>
            Finset.prod_nonneg fun r _ => (su3TransferKernel_pos β _ _).le)
            (integrable_const _) (ae_of_all _ hle)
    _ = Real.exp (|β| * (L : ℝ)) := by simp [Measure.real]

theorem continuous_su3SliceTransferKernel {L : ℕ} (β : ℝ) :
    Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) =>
      su3SliceTransferKernel β p.1 p.2) := by
  let F : ((Fin L → SU3) × (Fin L → SU3)) → (Fin L → SU3) → ℝ := fun p c =>
    ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c p.1 r) (p.2 r)
  have hF_meas : ∀ p : (Fin L → SU3) × (Fin L → SU3), AEStronglyMeasurable (F p) (rowHaar L) :=
    fun p => (continuous_slice_prod β p.1 p.2).aestronglyMeasurable
  have hF_cont : ∀ c : Fin L → SU3, Continuous (fun p => F p c) := fun c => by
    dsimp [F]
    refine continuous_finsetProd _ fun r _ => ?_
    unfold su3TransferKernel sliceGaugeAct
    refine Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
      (SU3.continuous_trace.comp ?_)))
    have hp1 : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => p.1 r) :=
      (continuous_apply r).comp continuous_fst
    have hp2 : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => (p.2 r)⁻¹) :=
      ((continuous_apply r).comp continuous_snd).inv
    exact ((continuous_const.mul hp1).mul continuous_const).mul hp2
  refine continuous_of_dominated hF_meas (fun p => ae_of_all _ fun c => ?_)
    (integrable_const (Real.exp (|β| * (L : ℝ)))) (ae_of_all _ hF_cont)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun r _ =>
    (su3TransferKernel_pos β _ _).le)]
  calc
    F p c ≤ ∏ _r : Fin L, Real.exp |β| :=
        Finset.prod_le_prod₀ (fun r _ => (su3TransferKernel_pos β _ _).le)
          (fun r _ => su3TransferKernel_le_exp_abs β _ _)
    _ = Real.exp (|β| * (L : ℝ)) := by
        simp [← Real.exp_nat_mul, mul_comm]

theorem su3SliceTransferKernel_gauge {L : ℕ} (β : ℝ) (g h u v : Fin L → SU3) :
    su3SliceTransferKernel β (sliceGaugeAct g u) (sliceGaugeAct h v) =
      su3SliceTransferKernel β u v := by
  unfold su3SliceTransferKernel
  have hshift :
      (fun c : Fin L → SU3 =>
          ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c (sliceGaugeAct g u) r)
            (sliceGaugeAct h v r)) =
        fun c : Fin L → SU3 =>
          ∏ r : Fin L, su3TransferKernel β
            (sliceGaugeAct (fun s => (h s)⁻¹ * c s * g s) u r) (v r) := by
    funext c
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1 : sliceGaugeAct c (sliceGaugeAct g u) r =
        (h r) * sliceGaugeAct (fun s => (h s)⁻¹ * c s * g s) u r *
          (h (finWrapSucc r))⁻¹ := by
      simp [sliceGaugeAct, _root_.mul_inv_rev, mul_assoc]
    have h2 : sliceGaugeAct h v r = (h r) * v r * (h (finWrapSucc r))⁻¹ := rfl
    rw [h1, h2, su3TransferKernel_gauge]
  rw [hshift]
  let φ : (Fin L → SU3) → (Fin L → SU3) := fun c s => (h s)⁻¹ * c s * g s
  have hmp : MeasurePreserving φ (rowHaar L) (rowHaar L) := by
    have hinv_g : ∀ s, MeasurePreserving (fun x : SU3 => (h s)⁻¹ * x * g s) su3Haar su3Haar :=
      fun s => (measurePreserving_su3Haar_mul_right (g s)).comp
        (measurePreserving_su3Haar_mul_left (h s)⁻¹)
    refine ⟨measurable_pi_iff.mpr fun s => (hinv_g s).measurable.comp (measurable_pi_apply s), ?_⟩
    refine (Measure.pi_eq fun E hE => ?_).symm
    have hm : Measurable φ :=
      measurable_pi_iff.mpr fun s => (hinv_g s).measurable.comp (measurable_pi_apply s)
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
    have hpre : φ ⁻¹' (Set.univ.pi E) =
        Set.univ.pi fun s => (fun x => (h s)⁻¹ * x * g s) ⁻¹' E s := by
      ext c; simp [φ, Set.mem_pi]
    unfold rowHaar
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun s _ => (hinv_g s).measure_preimage (hE s).nullMeasurableSet
  have hmap_int :
      (∫ c : Fin L → SU3, ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)
          ∂rowHaar L) =
        ∫ c : Fin L → SU3, ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)
          ∂(Measure.map φ (rowHaar L)) := by
    rw [hmp.map_eq]
  rw [hmap_int, integral_map hmp.measurable.aemeasurable
    (continuous_slice_prod β u v).aestronglyMeasurable]

theorem su3SliceTransferKernel_symm {L : ℕ} (β : ℝ) (u v : Fin L → SU3) :
    su3SliceTransferKernel β u v = su3SliceTransferKernel β v u := by
  have h1 :
      su3SliceTransferKernel β u v =
        ∫ c : Fin L → SU3,
          (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct (fun s => (c s)⁻¹) v r) (u r))
          ∂rowHaar L := by
    unfold su3SliceTransferKernel
    refine integral_congr_ae (ae_of_all _ fun c => Finset.prod_congr rfl fun r _ => ?_)
    rw [su3TransferKernel_symm]
    have hg := su3TransferKernel_gauge β (c r)⁻¹ (c (finWrapSucc r))
      (sliceGaugeAct c u r) (v r)
    have hleft : (c r)⁻¹ * sliceGaugeAct c u r * c (finWrapSucc r) = u r := by
      simp [sliceGaugeAct, mul_assoc]
    have hright : (c r)⁻¹ * v r * c (finWrapSucc r) =
        sliceGaugeAct (fun s => (c s)⁻¹) v r := by
      simp [sliceGaugeAct]
    rw [hleft, hright] at hg
    rw [su3TransferKernel_symm, ← hg, su3TransferKernel_symm]
  rw [h1]
  have hmp := measurePreserving_rowHaar_inv L
  have hmap_int :
      (∫ c : Fin L → SU3, ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c v r) (u r)
          ∂rowHaar L) =
        ∫ c : Fin L → SU3, ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c v r) (u r)
          ∂(Measure.map (fun u : Fin L → SU3 => fun r => (u r)⁻¹) (rowHaar L)) := by
    rw [hmp.map_eq]
  change (∫ c : Fin L → SU3,
      ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct (fun s => (c s)⁻¹) v r) (u r)
      ∂rowHaar L) = su3SliceTransferKernel β v u
  unfold su3SliceTransferKernel
  rw [hmap_int, integral_map hmp.measurable.aemeasurable
    (continuous_slice_prod β v u).aestronglyMeasurable]

theorem su3SliceTransferKernel_eq_double_integral {L : ℕ} (β : ℝ) (u v : Fin L → SU3) :
    su3SliceTransferKernel β u v =
      ∫ g₁ : Fin L → SU3, ∫ g₂ : Fin L → SU3,
        (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct g₁ u r) (sliceGaugeAct g₂ v r))
        ∂rowHaar L ∂rowHaar L := by
  have hconst : ∀ g₂ : Fin L → SU3,
      su3SliceTransferKernel β u v =
        ∫ g₁ : Fin L → SU3,
          (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct g₁ u r) (sliceGaugeAct g₂ v r))
          ∂rowHaar L := fun g₂ => by
    have hg := su3SliceTransferKernel_gauge β (fun _ => 1) g₂ u v
    rw [sliceGaugeAct_one] at hg
    rw [← hg]
    rfl
  have havg : su3SliceTransferKernel β u v =
      ∫ g₂ : Fin L → SU3, ∫ g₁ : Fin L → SU3,
        (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct g₁ u r) (sliceGaugeAct g₂ v r))
        ∂rowHaar L ∂rowHaar L := by
    calc
      su3SliceTransferKernel β u v
          = ∫ _g₂ : Fin L → SU3, su3SliceTransferKernel β u v ∂rowHaar L := by
            simp [Measure.real]
      _ = ∫ g₂ : Fin L → SU3, ∫ g₁ : Fin L → SU3,
            (∏ r : Fin L, su3TransferKernel β (sliceGaugeAct g₁ u r) (sliceGaugeAct g₂ v r))
            ∂rowHaar L ∂rowHaar L := integral_congr_ae (ae_of_all _ hconst)
  rw [havg]
  have hcont : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) =>
      ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct p.1 u r) (sliceGaugeAct p.2 v r)) := by
    refine continuous_finsetProd _ fun r _ => ?_
    unfold su3TransferKernel sliceGaugeAct
    refine Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
      (SU3.continuous_trace.comp ?_)))
    have h1 : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => p.1 r) :=
      (continuous_apply r).comp continuous_fst
    have h2 : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => (p.1 (finWrapSucc r))⁻¹) :=
      ((continuous_apply (finWrapSucc r)).comp continuous_fst).inv
    have h3 : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => p.2 r) :=
      (continuous_apply r).comp continuous_snd
    have h4 : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => (p.2 (finWrapSucc r))⁻¹) :=
      ((continuous_apply (finWrapSucc r)).comp continuous_snd).inv
    exact ((h1.mul continuous_const).mul h2).mul (((h3.mul continuous_const).mul h4).inv)
  have hint : Integrable (fun p : (Fin L → SU3) × (Fin L → SU3) =>
      ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct p.1 u r) (sliceGaugeAct p.2 v r))
      ((rowHaar L).prod (rowHaar L)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (integral_integral_swap hint).symm

/-! ### Core Frobenius-Gram Integral Positivity -/

private theorem abs_su3Vec_le_one (U : SU3) (a : Fin 3 × Fin 3 × Bool) : |su3Vec U a| ≤ 1 := by
  have hcol : ∀ i j : Fin 3, Complex.normSq (U.mat i j) ≤ 1 := by
    intro i j
    have hdiag : (U.matᴴ * U.mat) j j = 1 := by rw [U.conjTranspose_mul_self]; simp
    have hc := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
    have hsum : ∑ k : Fin 3, Complex.normSq (U.mat k j) = 1 := by
      rw [← hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq]
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k j)) (Finset.mem_univ i)
  rcases a with ⟨i, j, b⟩
  cases b
  · dsimp [su3Vec]
    have hsq : (U.mat i j).re ^ 2 ≤ 1 := by
      have h1 : (U.mat i j).re ^ 2 ≤ Complex.normSq (U.mat i j) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (U.mat i j).im]
      exact h1.trans (hcol i j)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · dsimp [su3Vec]
    have hsq : (U.mat i j).im ^ 2 ≤ 1 := by
      have h1 : (U.mat i j).im ^ 2 ≤ Complex.normSq (U.mat i j) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (U.mat i j).re]
      exact h1.trans (hcol i j)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem su3SliceTransferKernel_integral_pos {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {L : ℕ} {β : ℝ} (hβ : 0 ≤ β) (b : α → Fin L → SU3)
    (hb : Measurable b) (w : α → ℂ) (hw : Integrable w μ) :
    0 ≤ (∫ x, ∫ y, star (w x) * (su3SliceTransferKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ).re ∧
      (∫ x, ∫ y, star (w x) * (su3SliceTransferKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ).im = 0 := by
  let ν : Measure (α × (Fin L → SU3)) := μ.prod (rowHaar L)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let slice : α × (Fin L → SU3) → Fin L → SU3 := fun p => sliceGaugeAct p.2 (b p.1)
  have hslice_meas : Measurable slice := by
    refine measurable_pi_iff.mpr fun r => ?_
    have hm1 : Measurable (fun p : α × (Fin L → SU3) => p.2 r) :=
      (measurable_pi_apply r).comp measurable_snd
    have hm2 : Measurable (fun p : α × (Fin L → SU3) => b p.1 r) :=
      (measurable_pi_apply r).comp (hb.comp measurable_fst)
    have hm3 : Measurable (fun p : α × (Fin L → SU3) => (p.2 (finWrapSucc r))⁻¹) :=
      continuous_inv.measurable.comp ((measurable_pi_apply (finWrapSucc r)).comp measurable_snd)
    exact (hm1.mul hm2).mul hm3
  have hw_ν : Integrable (fun p : α × (Fin L → SU3) => w p.1) ν := hw.comp_fst (ν := rowHaar L)
  have hw_star_ν : Integrable (fun p : α × (Fin L → SU3) => star (w p.1)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hw_ν
  have hw_prod_int : Integrable (fun pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)) =>
      ‖w pq.1.1‖ * ‖w pq.2.1‖) (ν.prod ν) :=
    (hw_ν.norm).mul_prod (hw_ν.norm)
  have hint_prod_norm :
      (∫ pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)), ‖w pq.1.1‖ * ‖w pq.2.1‖ ∂(ν.prod ν)) =
        (∫ x, ‖w x‖ ∂μ) ^ 2 := by
    rw [integral_prod_mul (f := fun p : α × (Fin L → SU3) => ‖w p.1‖)
      (g := fun q : α × (Fin L → SU3) => ‖w q.1‖)]
    have h1 : (∫ p : α × (Fin L → SU3), ‖w p.1‖ ∂ν) = ∫ x, ‖w x‖ ∂μ := by
      rw [integral_prod _ hw_ν.norm]
      simp [Measure.real]
    rw [h1, sq]
  let kern : (α × (Fin L → SU3)) × (α × (Fin L → SU3)) → ℝ := fun pq =>
    ∏ r : Fin L, su3TransferKernel β (slice pq.1 r) (slice pq.2 r)
  have hkern_meas : Measurable kern := by
    refine Finset.measurable_prod Finset.univ fun r _ => ?_
    unfold su3TransferKernel
    refine Real.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_re.measurable.comp (SU3.continuous_trace.measurable.comp ?_)))
    have ha : Measurable (fun pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)) =>
        slice pq.1 r) := (measurable_pi_apply r).comp (hslice_meas.comp measurable_fst)
    have hb' : Measurable (fun pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)) =>
        (slice pq.2 r)⁻¹) :=
      continuous_inv.measurable.comp
        ((measurable_pi_apply r).comp (hslice_meas.comp measurable_snd))
    exact ha.mul hb'
  have hkern_le : ∀ pq, 0 ≤ kern pq ∧ kern pq ≤ Real.exp (|β| * (L : ℝ)) := fun pq => by
    refine ⟨Finset.prod_nonneg fun r _ => (su3TransferKernel_pos β _ _).le, ?_⟩
    calc
      kern pq ≤ ∏ _r : Fin L, Real.exp |β| :=
        Finset.prod_le_prod₀ (fun r _ => (su3TransferKernel_pos β _ _).le)
          (fun r _ => su3TransferKernel_le_exp_abs β _ _)
      _ = Real.exp (|β| * (L : ℝ)) := by simp [← Real.exp_nat_mul, mul_comm]
  have hkern_eq_dot : ∀ pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)),
      kern pq = Real.exp ((β / 3) *
        ∑ ra : Fin L × (Fin 3 × Fin 3 × Bool),
          su3Vec (slice pq.1 ra.1) ra.2 * su3Vec (slice pq.2 ra.1) ra.2) := fun pq => by
    dsimp [kern]
    unfold su3TransferKernel
    rw [← Real.exp_sum]
    congr 1
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [trace_mul_inv_re_eq_dot]
  have hstep1 :
      (∫ x, ∫ y, star (w x) * (su3SliceTransferKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ) =
        ∫ pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)),
          star (w pq.1.1) * w pq.2.1 * (kern pq : ℂ) ∂(ν.prod ν) := by
    have hinner_eq : ∀ x y : α,
        star (w x) * (su3SliceTransferKernel β (b x) (b y) : ℂ) * w y =
          ∫ g₁ : Fin L → SU3, ∫ g₂ : Fin L → SU3,
            star (w x) * w y * (kern ((x, g₁), (y, g₂)) : ℂ) ∂rowHaar L ∂rowHaar L := by
      intro x y
      rw [su3SliceTransferKernel_eq_double_integral]
      have hreal :
          ((∫ g₁ : Fin L → SU3, ∫ g₂ : Fin L → SU3,
              kern ((x, g₁), (y, g₂)) ∂rowHaar L ∂rowHaar L : ℝ) : ℂ) =
            ∫ g₁ : Fin L → SU3, ∫ g₂ : Fin L → SU3,
              (kern ((x, g₁), (y, g₂)) : ℂ) ∂rowHaar L ∂rowHaar L := by
        have h1 : (fun g₁ : Fin L → SU3 =>
            ((∫ g₂ : Fin L → SU3, kern ((x, g₁), (y, g₂)) ∂rowHaar L : ℝ) : ℂ)) =
            fun g₁ => ∫ g₂ : Fin L → SU3, (kern ((x, g₁), (y, g₂)) : ℂ) ∂rowHaar L := by
          funext g₁; exact (integral_ofReal).symm
        calc
          ((∫ g₁ : Fin L → SU3,
              ∫ g₂ : Fin L → SU3, kern ((x, g₁), (y, g₂)) ∂rowHaar L ∂rowHaar L : ℝ) : ℂ)
              = ∫ g₁ : Fin L → SU3,
                  ((∫ g₂ : Fin L → SU3, kern ((x, g₁), (y, g₂)) ∂rowHaar L : ℝ) : ℂ)
                  ∂rowHaar L := (integral_ofReal).symm
          _ = ∫ g₁ : Fin L → SU3, ∫ g₂ : Fin L → SU3,
                (kern ((x, g₁), (y, g₂)) : ℂ) ∂rowHaar L ∂rowHaar L := by rw [h1]
      rw [hreal]
      have hconst1 :
          star (w x) *
              (∫ g₁ : Fin L → SU3, ∫ g₂ : Fin L → SU3,
                (kern ((x, g₁), (y, g₂)) : ℂ) ∂rowHaar L ∂rowHaar L) * w y =
            (star (w x) * w y) *
              ∫ g₁ : Fin L → SU3, ∫ g₂ : Fin L → SU3,
                (kern ((x, g₁), (y, g₂)) : ℂ) ∂rowHaar L ∂rowHaar L := by ring
      rw [hconst1, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun g₁ => ?_)
      exact (integral_const_mul (star (w x) * w y)
        (fun g₂ : Fin L → SU3 => (kern ((x, g₁), (y, g₂)) : ℂ))).symm
    let F_pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)) → ℂ := fun pq =>
      star (w pq.1.1) * w pq.2.1 * (kern pq : ℂ)
    have hF_int : Integrable F_pq (ν.prod ν) := by
      have hF_meas : AEStronglyMeasurable F_pq (ν.prod ν) :=
        (((hw_star_ν.aestronglyMeasurable.comp_fst).mul
          (hw_ν.aestronglyMeasurable.comp_snd)).mul
          (Complex.continuous_ofReal.measurable.comp hkern_meas).aestronglyMeasurable)
      refine (hw_prod_int.const_mul (Real.exp (|β| * (L : ℝ)))).mono' hF_meas
        (ae_of_all _ fun pq => ?_)
      dsimp [F_pq]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_nonneg (hkern_le pq).1]
      calc
        ‖w pq.1.1‖ * ‖w pq.2.1‖ * kern pq
            ≤ (‖w pq.1.1‖ * ‖w pq.2.1‖) * Real.exp (|β| * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left (hkern_le pq).2 (by positivity)
        _ = Real.exp (|β| * (L : ℝ)) * (‖w pq.1.1‖ * ‖w pq.2.1‖) := by ring
    rw [integral_prod _ hF_int]
    have houter :
        (∫ p : α × (Fin L → SU3), ∫ q : α × (Fin L → SU3), F_pq (p, q) ∂ν ∂ν) =
          ∫ x : α, ∫ g₁ : Fin L → SU3,
            (∫ y : α, ∫ g₂ : Fin L → SU3, F_pq ((x, g₁), (y, g₂)) ∂rowHaar L ∂μ)
            ∂rowHaar L ∂μ := by
      have hF_p_int : Integrable (fun p : α × (Fin L → SU3) =>
          ∫ q : α × (Fin L → SU3), F_pq (p, q) ∂ν) ν := hF_int.integral_prod_left
      rw [integral_prod _ hF_p_int]
      refine integral_congr_ae (ae_of_all _ fun x =>
        integral_congr_ae (ae_of_all _ fun g₁ => ?_))
      have hq_int : Integrable (fun q : α × (Fin L → SU3) => F_pq ((x, g₁), q)) ν := by
        have hqm : AEStronglyMeasurable (fun q : α × (Fin L → SU3) => F_pq ((x, g₁), q)) ν := by
          have hm1 : Measurable (fun q : α × (Fin L → SU3) => kern ((x, g₁), q)) :=
            hkern_meas.comp (measurable_const.prodMk measurable_id)
          dsimp [F_pq]
          exact (aestronglyMeasurable_const.mul hw_ν.aestronglyMeasurable).mul
            (Complex.continuous_ofReal.measurable.comp hm1).aestronglyMeasurable
        refine (hw_ν.norm.const_mul (‖w x‖ * Real.exp (|β| * (L : ℝ)))).mono' hqm
          (ae_of_all _ fun q => ?_)
        dsimp [F_pq]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
          abs_of_nonneg (hkern_le ((x, g₁), q)).1]
        calc
          ‖w x‖ * ‖w q.1‖ * kern ((x, g₁), q)
              ≤ ‖w x‖ * ‖w q.1‖ * Real.exp (|β| * (L : ℝ)) :=
                mul_le_mul_of_nonneg_left (hkern_le ((x, g₁), q)).2 (by positivity)
          _ = ‖w x‖ * Real.exp (|β| * (L : ℝ)) * ‖w q.1‖ := by ring
      exact integral_prod _ hq_int
    rw [houter]
    have hswap : ∀ x : α,
        (∫ g₁ : Fin L → SU3,
            ∫ y : α, ∫ g₂ : Fin L → SU3, F_pq ((x, g₁), (y, g₂)) ∂rowHaar L ∂μ ∂rowHaar L) =
          ∫ y : α, ∫ g₁ : Fin L → SU3,
            ∫ g₂ : Fin L → SU3, F_pq ((x, g₁), (y, g₂)) ∂rowHaar L ∂rowHaar L ∂μ := by
      intro x
      have hint_xy : Integrable (fun p : (Fin L → SU3) × α =>
          ∫ g₂ : Fin L → SU3, F_pq ((x, p.1), (p.2, g₂)) ∂rowHaar L) ((rowHaar L).prod μ) := by
        have hp_int : Integrable (fun r : (Fin L → SU3) × (α × (Fin L → SU3)) =>
            F_pq ((x, r.1), r.2)) ((rowHaar L).prod ν) := by
          have hm : AEStronglyMeasurable (fun r : (Fin L → SU3) × (α × (Fin L → SU3)) =>
              F_pq ((x, r.1), r.2)) ((rowHaar L).prod ν) := by
            have h1 : Measurable (fun r : (Fin L → SU3) × (α × (Fin L → SU3)) =>
                ((x, r.1), r.2)) :=
              (measurable_const.prodMk measurable_fst).prodMk measurable_snd
            have h2 : AEStronglyMeasurable (fun r : (Fin L → SU3) × (α × (Fin L → SU3)) =>
                w r.2.1) ((rowHaar L).prod ν) := hw_ν.aestronglyMeasurable.comp_snd
            dsimp [F_pq]
            exact (aestronglyMeasurable_const.mul h2).mul
              (Complex.continuous_ofReal.measurable.comp
                (hkern_meas.comp h1)).aestronglyMeasurable
          refine ((integrable_const (‖w x‖ * Real.exp (|β| * (L : ℝ)))).mul_prod hw_ν.norm).mono'
            hm (ae_of_all _ fun r => ?_)
          dsimp [F_pq]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
            abs_of_nonneg (hkern_le ((x, r.1), r.2)).1]
          calc
            ‖w x‖ * ‖w r.2.1‖ * kern ((x, r.1), r.2)
                ≤ ‖w x‖ * ‖w r.2.1‖ * Real.exp (|β| * (L : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hkern_le ((x, r.1), r.2)).2 (by positivity)
            _ = (‖w x‖ * Real.exp (|β| * (L : ℝ))) * ‖w r.2.1‖ := by ring
        have hpassoc := (MeasureTheory.measurePreserving_prodAssoc (rowHaar L) μ
          (rowHaar L)).integrable_comp_emb
          (MeasurableEquiv.prodAssoc (α := Fin L → SU3) (β := α)
            (γ := Fin L → SU3)).measurableEmbedding |>.mpr hp_int
        exact hpassoc.integral_prod_left
      exact integral_integral_swap hint_xy
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hswap x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [F_pq]
    exact hinner_eq x y
  rw [hstep1]
  let dotFn : (α × (Fin L → SU3)) × (α × (Fin L → SU3)) → ℝ := fun pq =>
    ∑ ra : Fin L × (Fin 3 × Fin 3 × Bool),
      su3Vec (slice pq.1 ra.1) ra.2 * su3Vec (slice pq.2 ra.1) ra.2
  have hdot_abs : ∀ pq, |dotFn pq| ≤ 3 * (L : ℝ) := fun pq => by
    have hre_sum : dotFn pq = ∑ r : Fin L, (slice pq.1 r * (slice pq.2 r)⁻¹).mat.trace.re := by
      dsimp [dotFn]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => (trace_mul_inv_re_eq_dot _ _).symm
    rw [hre_sum]
    calc
      |∑ r : Fin L, (slice pq.1 r * (slice pq.2 r)⁻¹).mat.trace.re|
          ≤ ∑ r : Fin L, |(slice pq.1 r * (slice pq.2 r)⁻¹).mat.trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin L, (3 : ℝ) :=
            Finset.sum_le_sum fun r _ => (slice pq.1 r * (slice pq.2 r)⁻¹).abs_trace_re_le_three
      _ = 3 * (L : ℝ) := by simp; ring
  let term : ℕ → (α × (Fin L → SU3)) × (α × (Fin L → SU3)) → ℂ := fun k pq =>
    star (w pq.1.1) * w pq.2.1 *
      (((β / 3) ^ k / (k.factorial : ℝ) * dotFn pq ^ k : ℝ) : ℂ)
  have hterm_meas : ∀ k, AEStronglyMeasurable (term k) (ν.prod ν) := fun k => by
    have hdot_m : Measurable dotFn := by
      refine Finset.measurable_sum Finset.univ fun ra _ => ?_
      have hvec_m : Measurable (fun U : SU3 => su3Vec U ra.2) := by
        rcases ra.2 with ⟨i, j, c⟩
        cases c
        · exact Complex.continuous_re.measurable.comp
            ((continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)).measurable
        · exact Complex.continuous_im.measurable.comp
            ((continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)).measurable
      exact (hvec_m.comp ((measurable_pi_apply ra.1).comp (hslice_meas.comp measurable_fst))).mul
        (hvec_m.comp ((measurable_pi_apply ra.1).comp (hslice_meas.comp measurable_snd)))
    exact ((hw_star_ν.aestronglyMeasurable.comp_fst).mul
      (hw_ν.aestronglyMeasurable.comp_snd)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (hdot_m.pow_const k)))).aestronglyMeasurable
  have hterm_sum : ∀ pq,
      star (w pq.1.1) * w pq.2.1 * (kern pq : ℂ) = ∑' k : ℕ, term k pq := fun pq => by
    rw [hkern_eq_dot]
    have hexp : Real.exp ((β / 3) * dotFn pq) =
        ∑' k : ℕ, (β / 3) ^ k / (k.factorial : ℝ) * dotFn pq ^ k := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun k => ?_
      rw [mul_pow]; ring
    have hs_r : Summable fun k : ℕ => (β / 3) ^ k / (k.factorial : ℝ) * dotFn pq ^ k := by
      refine (Real.summable_pow_div_factorial ((β / 3) * dotFn pq)).congr fun k => ?_
      rw [mul_pow]; ring
    rw [hexp, ← (Complex.hasSum_ofReal.mpr hs_r.hasSum).tsum_eq, ← tsum_mul_left]
  have hterm_bd : ∀ k pq, ‖term k pq‖ ≤
      ((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) * (‖w pq.1.1‖ * ‖w pq.2.1‖) := fun k pq => by
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_pow, abs_pow, abs_of_nonneg (div_nonneg hβ (by norm_num)),
      abs_of_nonneg (Nat.cast_nonneg k.factorial)]
    have hpow_le : |dotFn pq| ^ k ≤ (3 * (L : ℝ)) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (hdot_abs pq) k
    have hcoef : (β / 3) ^ k / (k.factorial : ℝ) * |dotFn pq| ^ k ≤
        (β * (L : ℝ)) ^ k / (k.factorial : ℝ) := by
      calc
        (β / 3) ^ k / (k.factorial : ℝ) * |dotFn pq| ^ k
            ≤ (β / 3) ^ k / (k.factorial : ℝ) * (3 * (L : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (β * (L : ℝ)) ^ k / (k.factorial : ℝ) := by
              rw [div_mul_eq_mul_div, ← mul_pow]
              congr 1
              have h3 : (β / 3) * (3 * (L : ℝ)) = β * (L : ℝ) := by ring
              rw [h3]
    calc
      ‖w pq.1.1‖ * ‖w pq.2.1‖ * ((β / 3) ^ k / (k.factorial : ℝ) * |dotFn pq| ^ k)
          ≤ (‖w pq.1.1‖ * ‖w pq.2.1‖) * ((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = ((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) * (‖w pq.1.1‖ * ‖w pq.2.1‖) := by ring
  have hterm_norm : ∀ k, ∫⁻ pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)),
      ‖term k pq‖ₑ ∂(ν.prod ν) ≤
      ENNReal.ofReal (((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) * (∫ x, ‖w x‖ ∂μ) ^ 2) := fun k => by
    have hlint : ∫⁻ pq, ‖term k pq‖ₑ ∂(ν.prod ν) ≤
        ∫⁻ pq, ENNReal.ofReal (((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) *
          (‖w pq.1.1‖ * ‖w pq.2.1‖)) ∂(ν.prod ν) :=
      lintegral_mono fun pq => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hterm_bd k pq)
    have hint_k : Integrable (fun pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)) =>
        ((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) * (‖w pq.1.1‖ * ‖w pq.2.1‖)) (ν.prod ν) :=
      hw_prod_int.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => by positivity)] at hlint
    rw [integral_const_mul, hint_prod_norm] at hlint
    exact hlint
  have htsum_ne_top :
      (∑' k : ℕ, ∫⁻ pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)),
        ‖term k pq‖ₑ ∂(ν.prod ν)) ≠ ⊤ := by
    have hs_dom : Summable fun k : ℕ =>
        ((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) * (∫ x, ‖w x‖ ∂μ) ^ 2 :=
      (Real.summable_pow_div_factorial (β * (L : ℝ))).mul_right _
    have hsum_le :
        (∑' k : ℕ, ∫⁻ pq, ‖term k pq‖ₑ ∂(ν.prod ν)) ≤
          ∑' k : ℕ, ENNReal.ofReal (((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) *
            (∫ x, ‖w x‖ ∂μ) ^ 2) :=
      tsum_le_tsum hterm_norm
    have hlt_top : (∑' k : ℕ, ENNReal.ofReal (((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) *
        (∫ x, ‖w x‖ ∂μ) ^ 2)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs_dom]
      exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt hsum_le hlt_top).ne
  simp_rw [hterm_sum]
  rw [integral_tsum hterm_meas htsum_ne_top]
  have hk_val : ∀ k : ℕ,
      ∃ a : ℝ, 0 ≤ a ∧
        (∫ pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)), term k pq ∂(ν.prod ν)) = (a : ℂ) := by
    intro k
    let ψ : (Fin k → Fin L × (Fin 3 × Fin 3 × Bool)) → (α × (Fin L → SU3)) → ℂ := fun s p =>
      ((∏ m : Fin k, su3Vec (slice p (s m).1) (s m).2 : ℝ) : ℂ)
    have hψ_meas : ∀ s, Measurable (ψ s) := fun s => by
      refine Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_prod Finset.univ fun m _ => ?_)
      rcases (s m).2 with ⟨i, j, c⟩
      have hU : Measurable (fun p : α × (Fin L → SU3) => slice p (s m).1) :=
        (measurable_pi_apply (s m).1).comp hslice_meas
      cases c
      · exact (Complex.continuous_re.measurable.comp
          ((continuous_apply j).comp
            ((continuous_apply i).comp SU3.continuous_mat)).measurable).comp hU
      · exact (Complex.continuous_im.measurable.comp
          ((continuous_apply j).comp
            ((continuous_apply i).comp SU3.continuous_mat)).measurable).comp hU
    have hψ_bd : ∀ s p, ‖ψ s p‖ ≤ 1 := fun s p => by
      dsimp [ψ]
      rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun m _ => abs_su3Vec_le_one _ _
    have hterm_eq : ∀ pq, term k pq =
        (((β / 3) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
          ∑ s : Fin k → Fin L × (Fin 3 × Fin 3 × Bool),
            (star (w pq.1.1) * ψ s pq.1) * (w pq.2.1 * ψ s pq.2) := fun pq => by
      dsimp [term, dotFn, ψ]
      rw [Fintype.sum_pow]
      push_cast
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [Finset.prod_mul_distrib]
      ring
    have hs_int : ∀ s : Fin k → Fin L × (Fin 3 × Fin 3 × Bool),
        Integrable (fun pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)) =>
          (star (w pq.1.1) * ψ s pq.1) * (w pq.2.1 * ψ s pq.2)) (ν.prod ν) := fun s => by
      have h1 : Integrable (fun p : α × (Fin L → SU3) => star (w p.1) * ψ s p) ν := by
        simpa [mul_comm] using
          hw_star_ν.bdd_mul (hψ_meas s).aestronglyMeasurable (ae_of_all _ (hψ_bd s))
      have h2 : Integrable (fun q : α × (Fin L → SU3) => w q.1 * ψ s q) ν := by
        simpa [mul_comm] using
          hw_ν.bdd_mul (hψ_meas s).aestronglyMeasurable (ae_of_all _ (hψ_bd s))
      exact h1.mul_prod h2
    simp_rw [hterm_eq]
    rw [integral_const_mul, integral_finsetSum _ fun s _ => hs_int s]
    have hprod_s : ∀ s : Fin k → Fin L × (Fin 3 × Fin 3 × Bool),
        (∫ pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)),
          (star (w pq.1.1) * ψ s pq.1) * (w pq.2.1 * ψ s pq.2) ∂(ν.prod ν)) =
        (Complex.normSq (∫ q : α × (Fin L → SU3), w q.1 * ψ s q ∂ν) : ℂ) := fun s => by
      rw [integral_prod_mul (f := fun p : α × (Fin L → SU3) => star (w p.1) * ψ s p)
        (g := fun q : α × (Fin L → SU3) => w q.1 * ψ s q)]
      have hstar : (fun p : α × (Fin L → SU3) => star (w p.1) * ψ s p) =
          fun p => starRingEnd ℂ (w p.1 * ψ s p) := by
        funext p
        dsimp [ψ]
        simp
      rw [hstar, integral_conj, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.normSq_eq_norm_sq]
    simp_rw [hprod_s]
    refine ⟨((β / 3) ^ k / (k.factorial : ℝ)) *
      ∑ s : Fin k → Fin L × (Fin 3 × Fin 3 × Bool),
        Complex.normSq (∫ q : α × (Fin L → SU3), w q.1 * ψ s q ∂ν),
      mul_nonneg (div_nonneg (pow_nonneg (div_nonneg hβ (by norm_num)) k)
        (Nat.cast_nonneg k.factorial))
        (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _), by push_cast; rfl⟩
  choose a ha_nn ha_eq using hk_val
  simp_rw [ha_eq]
  have hs_c : Summable fun k : ℕ =>
      ∫ pq : (α × (Fin L → SU3)) × (α × (Fin L → SU3)), term k pq ∂(ν.prod ν) := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (β * (L : ℝ))).mul_right ((∫ x, ‖w x‖ ∂μ) ^ 2))
      fun k => by
        have h1 := norm_integral_le_integral_norm (term k) (μ := ν.prod ν)
        have h2 := hterm_norm k
        have hnn : 0 ≤ ((β * (L : ℝ)) ^ k / (k.factorial : ℝ)) * (∫ x, ‖w x‖ ∂μ) ^ 2 := by
          positivity
        have hnorm_int : Integrable (fun pq => ‖term k pq‖) (ν.prod ν) := by
          refine (hw_prod_int.const_mul ((β * (L : ℝ)) ^ k / (k.factorial : ℝ))).mono'
            (hterm_meas k).norm (ae_of_all _ fun pq => ?_)
          rw [Real.norm_eq_abs, abs_norm]
          exact hterm_bd k pq
        simp_rw [← ofReal_norm] at h2
        rw [← ofReal_integral_eq_lintegral_ofReal hnorm_int (ae_of_all _ fun _ => norm_nonneg _)]
          at h2
        exact h1.trans ((ENNReal.ofReal_le_ofReal_iff hnn).mp h2)
  have hs_a : Summable a := (Complex.reCLM.hasSum (hs_c.congr ha_eq).hasSum).summable
  have htsum_eq : (∑' k : ℕ, (a k : ℂ)) = ((∑' k : ℕ, a k : ℝ) : ℂ) :=
    (Complex.hasSum_ofReal.mpr hs_a.hasSum).tsum_eq
  rw [htsum_eq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨tsum_nonneg ha_nn, rfl⟩

/-! ### Multi-Slice Osterwalder–Schrader Reflection Positivity -/

private theorem integral_reflectCrossAction_eq {L T : ℕ} (β : ℝ)
    (neg pos : CylinderLinkConfig L T) :
    ∫ cross : Fin L → SU3, Real.exp (-reflectCrossAction β ⟨neg, pos, cross⟩) ∂rowHaar L =
      Real.exp (-β * (L : ℝ)) *
        su3SliceTransferKernel β (fun r => neg.horiz r 0) (fun r => pos.horiz r 0) := by
  have hinv_eq : ∀ c : Fin L → SU3,
      Real.exp (-reflectCrossAction β ⟨neg, pos, fun r => (c r)⁻¹⟩) =
        Real.exp (-β * (L : ℝ)) *
          ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c (fun s => neg.horiz s 0) r)
            (pos.horiz r 0) := fun c => by
    unfold reflectCrossAction su3TransferKernel
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    have htr : ∀ r : Fin L,
        (reflectCrossPlaquette ⟨neg, pos, fun s => (c s)⁻¹⟩ r).mat.trace.re =
          (sliceGaugeAct c (fun s => neg.horiz s 0) r * (pos.horiz r 0)⁻¹).mat.trace.re := by
      intro r
      have hc_conj :
          c r * reflectCrossPlaquette ⟨neg, pos, fun s => (c s)⁻¹⟩ r * (c r)⁻¹ =
            sliceGaugeAct c (fun s => neg.horiz s 0) r * (pos.horiz r 0)⁻¹ := by
        unfold reflectCrossPlaquette sliceGaugeAct
        simp only [inv_inv, mul_assoc, mul_inv_cancel, mul_one]
      rw [← hc_conj, SU3.trace_conj]
    simp_rw [htr]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← Finset.mul_sum]
    ring
  have hmp := measurePreserving_rowHaar_inv L
  have hcont : Continuous (fun cross : Fin L → SU3 =>
      Real.exp (-reflectCrossAction β ⟨neg, pos, cross⟩)) := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul
      (continuous_finsetSum _ fun r _ => continuous_const.sub (Complex.continuous_re.comp
        (SU3.continuous_trace.comp ?_)))))
    unfold reflectCrossPlaquette
    dsimp only
    exact ((continuous_const.mul (continuous_apply (finWrapSucc r))).mul continuous_const).mul
      ((continuous_apply r).inv)
  have hmap_int :
      (∫ cross : Fin L → SU3, Real.exp (-reflectCrossAction β ⟨neg, pos, cross⟩) ∂rowHaar L) =
        ∫ cross : Fin L → SU3, Real.exp (-reflectCrossAction β ⟨neg, pos, cross⟩)
          ∂(Measure.map (fun u : Fin L → SU3 => fun r => (u r)⁻¹) (rowHaar L)) := by
    rw [hmp.map_eq]
  rw [hmap_int, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  simp_rw [hinv_eq]
  rw [integral_const_mul]
  rfl

theorem su3_os_reflection_positivity {L T : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {F : CylinderLinkConfig L T → ℂ} (hF : Continuous F) :
    0 ≤ (∫ U : ReflectConfig L T,
        F U.pos * star (F (reflectTheta U).pos) * (Real.exp (-reflectWilsonAction β U) : ℂ)
        ∂reflectHaar L T).re ∧
      (∫ U : ReflectConfig L T,
        F U.pos * star (F (reflectTheta U).pos) * (Real.exp (-reflectWilsonAction β U) : ℂ)
        ∂reflectHaar L T).im = 0 := by
  let b : CylinderLinkConfig L T → Fin L → SU3 := fun U r => U.horiz r 0
  have hb : Measurable b :=
    (measurable_pi_iff.mpr fun r =>
      (continuous_apply (0 : Fin (T + 1))).measurable.comp
        ((continuous_apply r).measurable.comp
          (continuous_fst.measurable.comp (cylinderLinkHomeomorph L T).continuous.measurable)))
  let w : CylinderLinkConfig L T → ℂ := fun U =>
    F U * (Real.exp (-cylinderWilsonAction β U) : ℂ)
  have hw_cont : Continuous w :=
    hF.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_cylinderWilsonAction β).neg))
  have hw : Integrable w (cylinderHaar L T) :=
    hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcore := su3SliceTransferKernel_integral_pos (cylinderHaar L T) hβ b hb w hw
  have hint_eq :
      (∫ U : ReflectConfig L T,
          F U.pos * star (F (reflectTheta U).pos) * (Real.exp (-reflectWilsonAction β U) : ℂ)
          ∂reflectHaar L T) =
        (Real.exp (-β * (L : ℝ)) : ℂ) *
          ∫ neg : CylinderLinkConfig L T, ∫ pos : CylinderLinkConfig L T,
            star (w neg) * (su3SliceTransferKernel β (b neg) (b pos) : ℂ) * w pos
            ∂cylinderHaar L T ∂cylinderHaar L T := by
    rw [integral_reflectHaar]
    let G : CylinderLinkConfig L T × (CylinderLinkConfig L T × (Fin L → SU3)) → ℂ := fun p =>
      F p.2.1 * star (F p.1) * (Real.exp (-reflectWilsonAction β ⟨p.1, p.2.1, p.2.2⟩) : ℂ)
    have hG_cont : Continuous G := by
      have hG_eq : G = fun p =>
          F p.2.1 * star (F p.1) *
            (Real.exp (-reflectWilsonAction β ((reflectConfigHomeomorph L T).symm p)) : ℂ) := rfl
      rw [hG_eq]
      exact ((hF.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_star.comp (hF.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_reflectWilsonAction β).comp
            (reflectConfigHomeomorph L T).symm.continuous).neg))
    have hG_int : Integrable G ((cylinderHaar L T).prod ((cylinderHaar L T).prod (rowHaar L))) :=
      hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ p, G p ∂((cylinderHaar L T).prod ((cylinderHaar L T).prod (rowHaar L))) = _
    rw [integral_prod _ hG_int]
    have hinner1 : ∀ neg : CylinderLinkConfig L T,
        Integrable (fun q : CylinderLinkConfig L T × (Fin L → SU3) => G (neg, q))
          ((cylinderHaar L T).prod (rowHaar L)) := fun neg =>
      (hG_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hneg_eq : ∀ neg : CylinderLinkConfig L T,
        (∫ q : CylinderLinkConfig L T × (Fin L → SU3), G (neg, q)
            ∂((cylinderHaar L T).prod (rowHaar L))) =
          (Real.exp (-β * (L : ℝ)) : ℂ) *
            ∫ pos : CylinderLinkConfig L T,
              star (w neg) * (su3SliceTransferKernel β (b neg) (b pos) : ℂ) * w pos
              ∂cylinderHaar L T := by
      intro neg
      rw [integral_prod _ (hinner1 neg)]
      have hcross_step : ∀ pos : CylinderLinkConfig L T,
          (∫ cross : Fin L → SU3, G (neg, (pos, cross)) ∂rowHaar L) =
            (Real.exp (-β * (L : ℝ)) : ℂ) *
              (star (w neg) * (su3SliceTransferKernel β (b neg) (b pos) : ℂ) * w pos) := by
        intro pos
        have hsplit : ∀ cross : Fin L → SU3,
            G (neg, (pos, cross)) =
              (star (w neg) * w pos) *
                (Real.exp (-reflectCrossAction β ⟨neg, pos, cross⟩) : ℂ) := by
          intro cross
          dsimp [G, w]
          unfold reflectWilsonAction
          have hexp :
              Real.exp (-(cylinderWilsonAction β neg + cylinderWilsonAction β pos +
                reflectCrossAction β ⟨neg, pos, cross⟩)) =
                Real.exp (-cylinderWilsonAction β neg) * Real.exp (-cylinderWilsonAction β pos) *
                  Real.exp (-reflectCrossAction β ⟨neg, pos, cross⟩) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul, map_mul,
            Complex.conj_ofReal]
          ring
        simp_rw [hsplit]
        have hco :
            (∫ cross : Fin L → SU3,
                (Real.exp (-reflectCrossAction β ⟨neg, pos, cross⟩) : ℂ) ∂rowHaar L) =
              ((∫ cross : Fin L → SU3,
                  Real.exp (-reflectCrossAction β ⟨neg, pos, cross⟩) ∂rowHaar L : ℝ) : ℂ) :=
          integral_ofReal
        rw [integral_const_mul, hco, integral_reflectCrossAction_eq, Complex.ofReal_mul]
        ring
      simp_rw [hcross_step, integral_const_mul]
    simp_rw [hneg_eq, integral_const_mul]
  rw [hint_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcore.2]
  exact ⟨by nlinarith [Real.exp_pos (-β * (L : ℝ))], by ring⟩

theorem su3_os_reflection_positivity_real {L T : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {F : CylinderLinkConfig L T → ℝ} (hF : Continuous F) :
    0 ≤ ∫ U : ReflectConfig L T,
      F U.pos * F (reflectTheta U).pos * Real.exp (-reflectWilsonAction β U) ∂reflectHaar L T := by
  have hC := su3_os_reflection_positivity hβ (Complex.continuous_ofReal.comp hF)
  simp only [Function.comp_apply] at hC
  have hid :
      (∫ U : ReflectConfig L T,
          (F U.pos : ℂ) * star (F (reflectTheta U).pos : ℂ) *
            (Real.exp (-reflectWilsonAction β U) : ℂ) ∂reflectHaar L T) =
        ((∫ U : ReflectConfig L T,
            F U.pos * F (reflectTheta U).pos * Real.exp (-reflectWilsonAction β U)
            ∂reflectHaar L T : ℝ) : ℂ) := by
    have hr :
        ((∫ U : ReflectConfig L T,
            F U.pos * F (reflectTheta U).pos * Real.exp (-reflectWilsonAction β U)
            ∂reflectHaar L T : ℝ) : ℂ) =
          ∫ U : ReflectConfig L T,
            ((F U.pos * F (reflectTheta U).pos * Real.exp (-reflectWilsonAction β U) : ℝ) : ℂ)
            ∂reflectHaar L T := (integral_ofReal).symm
    rw [hr]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [hid, Complex.ofReal_re] at hC
  exact hC.1

end

/-! ### Self-Adjoint Positive Gauge-Invariant Transfer Operator `T_β` on `L²(SU(3)^L)` -/

public section

open Complex Matrix MeasureTheory
open scoped ENNReal InnerProductSpace

private theorem aestronglyMeasurable_sliceKernel_right {L : ℕ} (β : ℝ) (u : Fin L → SU3) :
    AEStronglyMeasurable (fun v : Fin L → SU3 => (su3SliceTransferKernel β u v : ℂ))
      (rowHaar L) :=
  (Complex.continuous_ofReal.measurable.comp
    ((continuous_su3SliceTransferKernel β).measurable.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable

private theorem continuous_sliceKernel_left {L : ℕ} (β : ℝ) (v : Fin L → SU3) :
    Continuous (fun u : Fin L → SU3 => (su3SliceTransferKernel β u v : ℂ)) := by
  refine Complex.continuous_ofReal.comp ?_
  unfold su3SliceTransferKernel
  let F : (Fin L → SU3) → (Fin L → SU3) → ℝ := fun u c =>
    ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)
  have hF_meas : ∀ u : Fin L → SU3, AEStronglyMeasurable (F u) (rowHaar L) :=
    fun u => (continuous_slice_prod β u v).aestronglyMeasurable
  have hF_cont : ∀ c : Fin L → SU3, Continuous (fun u => F u c) := fun c => by
    dsimp [F]
    refine continuous_finsetProd _ fun r _ => ?_
    unfold su3TransferKernel sliceGaugeAct
    refine Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
      (SU3.continuous_trace.comp ?_)))
    exact ((continuous_const.mul (continuous_apply r)).mul continuous_const).mul continuous_const
  refine continuous_of_dominated hF_meas (fun u => ae_of_all _ fun c => ?_)
    (integrable_const (Real.exp (|β| * (L : ℝ)))) (ae_of_all _ hF_cont)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun r _ =>
    (su3TransferKernel_pos β _ _).le)]
  calc
    F u c ≤ ∏ _r : Fin L, Real.exp |β| :=
      Finset.prod_le_prod₀ (fun r _ => (su3TransferKernel_pos β _ _).le)
        (fun r _ => su3TransferKernel_le_exp_abs β _ _)
    _ = Real.exp (|β| * (L : ℝ)) := by simp [← Real.exp_nat_mul, mul_comm]

/-- Pointwise integral operator `(T_β ψ)(u) = ∫ K_L(u, v) ψ(v) dμ(v)` on `Fin L → SU3`. -/
@[expose] noncomputable def su3TransferRaw (L : ℕ) (β : ℝ) (ψ : Lp ℂ 2 (rowHaar L))
    (u : Fin L → SU3) : ℂ :=
  ∫ v : Fin L → SU3, (su3SliceTransferKernel β u v : ℂ) * ψ v ∂rowHaar L

theorem su3TransferRaw_apply (L : ℕ) (β : ℝ) (ψ : Lp ℂ 2 (rowHaar L))
    (u : Fin L → SU3) :
    su3TransferRaw L β ψ u =
      ∫ v : Fin L → SU3, (su3SliceTransferKernel β u v : ℂ) * ψ v ∂rowHaar L := rfl

private theorem continuous_su3TransferRaw (L : ℕ) (β : ℝ) (ψ : Lp ℂ 2 (rowHaar L)) :
    Continuous (su3TransferRaw L β ψ) := by
  have hψ_int : Integrable (fun v : Fin L → SU3 => ψ v) (rowHaar L) :=
    (Lp.memLp ψ).integrable (by norm_num)
  have hmeas : ∀ u : Fin L → SU3,
      AEStronglyMeasurable (fun v : Fin L → SU3 =>
        (su3SliceTransferKernel β u v : ℂ) * ψ v) (rowHaar L) := fun u =>
    (aestronglyMeasurable_sliceKernel_right β u).mul (Lp.aestronglyMeasurable ψ)
  unfold su3TransferRaw
  refine continuous_of_dominated hmeas (fun u => ae_of_all _ fun v => ?_)
    (hψ_int.norm.const_mul (Real.exp (|β| * (L : ℝ)))) (ae_of_all _ fun v => ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (su3SliceTransferKernel_pos β u v).le]
    exact mul_le_mul_of_nonneg_right (su3SliceTransferKernel_le β u v) (norm_nonneg _)
  · exact (continuous_sliceKernel_left β v).mul continuous_const

private theorem norm_su3TransferRaw_le (L : ℕ) (β : ℝ) (ψ : Lp ℂ 2 (rowHaar L))
    (u : Fin L → SU3) :
    ‖su3TransferRaw L β ψ u‖ ≤ Real.exp (|β| * (L : ℝ)) * ‖ψ‖ := by
  have hψ_int : Integrable (fun v : Fin L → SU3 => ψ v) (rowHaar L) :=
    (Lp.memLp ψ).integrable (by norm_num)
  have hle_exp : ∫ v : Fin L → SU3, ‖(su3SliceTransferKernel β u v : ℂ) * ψ v‖ ∂rowHaar L ≤
      Real.exp (|β| * (L : ℝ)) * ∫ v : Fin L → SU3, ‖ψ v‖ ∂rowHaar L := by
    rw [← integral_const_mul]
    have hk : AEStronglyMeasurable (fun v : Fin L → SU3 =>
        (su3SliceTransferKernel β u v : ℂ) * ψ v) (rowHaar L) :=
      (aestronglyMeasurable_sliceKernel_right β u).mul (Lp.aestronglyMeasurable ψ)
    refine integral_mono (hψ_int.norm.const_mul _ |>.mono' hk.norm
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (su3SliceTransferKernel_pos β u v).le]
        exact mul_le_mul_of_nonneg_right (su3SliceTransferKernel_le β u v) (norm_nonneg _)))
      (hψ_int.norm.const_mul _) (fun v => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (su3SliceTransferKernel_pos β u v).le]
    exact mul_le_mul_of_nonneg_right (su3SliceTransferKernel_le β u v) (norm_nonneg _)
  have hint_norm_le : ∫ v : Fin L → SU3, ‖ψ v‖ ∂rowHaar L ≤ ‖ψ‖ := by
    have h1 : (∫ v : Fin L → SU3, ‖ψ v‖ ∂rowHaar L) = (eLpNorm ψ 1 (rowHaar L)).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm]
      · have hl : (∫⁻ v : Fin L → SU3, ‖ψ v‖ₑ ∂rowHaar L) =
            ENNReal.ofReal (∫ v : Fin L → SU3, ‖ψ v‖ ∂rowHaar L) := by
          simp_rw [← ofReal_norm]
          exact (ofReal_integral_eq_lintegral_ofReal hψ_int.norm
            (ae_of_all _ fun _ => norm_nonneg _)).symm
        rw [hl, ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      · exact Lp.aestronglyMeasurable ψ
    rw [h1, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp ψ).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  exact (norm_integral_le_integral_norm _).trans
    (hle_exp.trans (mul_le_mul_of_nonneg_left hint_norm_le (Real.exp_pos _).le))

private theorem integrable_slice_kernel_mul {L : ℕ} (β : ℝ) (ψ : Lp ℂ 2 (rowHaar L))
    (u : Fin L → SU3) :
    Integrable (fun v : Fin L → SU3 => (su3SliceTransferKernel β u v : ℂ) * ψ v) (rowHaar L) := by
  have hψ_int : Integrable (fun v : Fin L → SU3 => ψ v) (rowHaar L) :=
    (Lp.memLp ψ).integrable (by norm_num)
  refine (hψ_int.norm.const_mul (Real.exp (|β| * (L : ℝ)))).mono'
    ((aestronglyMeasurable_sliceKernel_right β u).mul (Lp.aestronglyMeasurable ψ))
    (ae_of_all _ fun v => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (su3SliceTransferKernel_pos β u v).le]
  exact mul_le_mul_of_nonneg_right (su3SliceTransferKernel_le β u v) (norm_nonneg _)

private theorem memLp_su3TransferRaw (L : ℕ) (β : ℝ) (ψ : Lp ℂ 2 (rowHaar L)) :
    MemLp (su3TransferRaw L β ψ) 2 (rowHaar L) :=
  MemLp.of_bound (continuous_su3TransferRaw L β ψ).aestronglyMeasurable
    (Real.exp (|β| * (L : ℝ)) * ‖ψ‖) (ae_of_all _ (norm_su3TransferRaw_le L β ψ))

private theorem su3TransferRaw_add (L : ℕ) (β : ℝ) (φ ψ : Lp ℂ 2 (rowHaar L)) :
    su3TransferRaw L β (φ + ψ) = fun u => su3TransferRaw L β φ u + su3TransferRaw L β ψ u := by
  funext u
  unfold su3TransferRaw
  have hae : (fun v : Fin L → SU3 => (su3SliceTransferKernel β u v : ℂ) * (φ + ψ) v) =ᵐ[rowHaar L]
      fun v => (su3SliceTransferKernel β u v : ℂ) * φ v +
        (su3SliceTransferKernel β u v : ℂ) * ψ v := by
    filter_upwards [Lp.coeFn_add φ ψ] with v hv
    rw [Pi.add_apply] at hv
    rw [hv, mul_add]
  rw [integral_congr_ae hae,
    integral_add (integrable_slice_kernel_mul β φ u) (integrable_slice_kernel_mul β ψ u)]

private theorem su3TransferRaw_smul (L : ℕ) (β : ℝ) (c : ℂ) (ψ : Lp ℂ 2 (rowHaar L)) :
    su3TransferRaw L β (c • ψ) = fun u => c * su3TransferRaw L β ψ u := by
  funext u
  unfold su3TransferRaw
  have hae : (fun v : Fin L → SU3 => (su3SliceTransferKernel β u v : ℂ) * (c • ψ) v) =ᵐ[rowHaar L]
      fun v => c * ((su3SliceTransferKernel β u v : ℂ) * ψ v) := by
    filter_upwards [Lp.coeFn_smul c ψ] with v hv
    rw [Pi.smul_apply, smul_eq_mul] at hv
    rw [hv]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

private noncomputable def su3TransferLinear (L : ℕ) (β : ℝ) :
    Lp ℂ 2 (rowHaar L) →ₗ[ℂ] Lp ℂ 2 (rowHaar L) where
  toFun ψ := (memLp_su3TransferRaw L β ψ).toLp (su3TransferRaw L β ψ)
  map_add' φ ψ := by
    ext
    have h1 := MemLp.coeFn_toLp (memLp_su3TransferRaw L β (φ + ψ))
    have h2 := Lp.coeFn_add ((memLp_su3TransferRaw L β φ).toLp (su3TransferRaw L β φ))
      ((memLp_su3TransferRaw L β ψ).toLp (su3TransferRaw L β ψ))
    have h3 := MemLp.coeFn_toLp (memLp_su3TransferRaw L β φ)
    have h4 := MemLp.coeFn_toLp (memLp_su3TransferRaw L β ψ)
    filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
    rw [hv1, su3TransferRaw_add, hv2, Pi.add_apply, hv3, hv4]
  map_smul' c ψ := by
    ext
    have h1 := MemLp.coeFn_toLp (memLp_su3TransferRaw L β (c • ψ))
    have h2 := Lp.coeFn_smul c ((memLp_su3TransferRaw L β ψ).toLp (su3TransferRaw L β ψ))
    have h3 := MemLp.coeFn_toLp (memLp_su3TransferRaw L β ψ)
    filter_upwards [h1, h2, h3] with v hv1 hv2 hv3
    rw [hv1, su3TransferRaw_smul, RingHom.id_apply, hv2, Pi.smul_apply, smul_eq_mul, hv3]

/-- Bounded linear Wilson transfer operator `T_β` on `L²(Fin L → SU3, rowHaar L)`. -/
noncomputable def su3TransferOp (L : ℕ) (β : ℝ) :
    Lp ℂ 2 (rowHaar L) →L[ℂ] Lp ℂ 2 (rowHaar L) :=
  (su3TransferLinear L β).mkContinuous (Real.exp (|β| * (L : ℝ))) fun ψ => by
    change ‖(memLp_su3TransferRaw L β ψ).toLp (su3TransferRaw L β ψ)‖ ≤
      Real.exp (|β| * (L : ℝ)) * ‖ψ‖
    rw [Lp.norm_toLp]
    have hbd := eLpNorm_le_of_ae_bound (μ := rowHaar L) (p := 2)
      (continuous_su3TransferRaw L β ψ).measurable.aestronglyMeasurable
      (ae_of_all _ (norm_su3TransferRaw_le L β ψ))
    have hprob : (rowHaar L Set.univ) ^ (ENNReal.toReal 2)⁻¹ = 1 := by simp
    rw [hprob, one_mul] at hbd
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))

theorem su3TransferOp_apply_ae (L : ℕ) (β : ℝ) (ψ : Lp ℂ 2 (rowHaar L)) :
    su3TransferOp L β ψ =ᵐ[rowHaar L] su3TransferRaw L β ψ :=
  MemLp.coeFn_toLp (memLp_su3TransferRaw L β ψ)

theorem su3TransferOp_isSymmetric (L : ℕ) (β : ℝ) :
    (su3TransferOp L β).toLinearMap.IsSymmetric := by
  intro φ ψ
  rw [L2.inner_def, L2.inner_def]
  have h1 :
      (∫ u : Fin L → SU3, ⟪(su3TransferOp L β φ) u, ψ u⟫_ℂ ∂rowHaar L) =
        ∫ u : Fin L → SU3,
          (∫ v : Fin L → SU3, star (φ v) * (su3SliceTransferKernel β u v : ℂ) * ψ u ∂rowHaar L)
          ∂rowHaar L := by
    refine integral_congr_ae ?_
    filter_upwards [su3TransferOp_apply_ae L β φ] with u hu
    rw [hu, RCLike.inner_apply]
    unfold su3TransferRaw
    have hstar :
        starRingEnd ℂ (∫ v : Fin L → SU3, (su3SliceTransferKernel β u v : ℂ) * φ v ∂rowHaar L) =
          ∫ v : Fin L → SU3, star (φ v) * (su3SliceTransferKernel β u v : ℂ) ∂rowHaar L := by
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp [mul_comm]
    rw [hstar, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => by ring)
  have h2 :
      (∫ u : Fin L → SU3, ⟪φ u, (su3TransferOp L β ψ) u⟫_ℂ ∂rowHaar L) =
        ∫ u : Fin L → SU3,
          (∫ v : Fin L → SU3, star (φ u) * (su3SliceTransferKernel β u v : ℂ) * ψ v ∂rowHaar L)
          ∂rowHaar L := by
    refine integral_congr_ae ?_
    filter_upwards [su3TransferOp_apply_ae L β ψ] with u hu
    rw [hu, RCLike.inner_apply, starRingEnd_apply]
    unfold su3TransferRaw
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v => by ring)
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [h1, h2]
  have hφ_int : Integrable (fun u : Fin L → SU3 => φ u) (rowHaar L) :=
    (Lp.memLp φ).integrable (by norm_num)
  have hψ_int : Integrable (fun v : Fin L → SU3 => ψ v) (rowHaar L) :=
    (Lp.memLp ψ).integrable (by norm_num)
  have hint_prod : Integrable (fun p : (Fin L → SU3) × (Fin L → SU3) =>
      star (φ p.2) * (su3SliceTransferKernel β p.1 p.2 : ℂ) * ψ p.1)
      ((rowHaar L).prod (rowHaar L)) := by
    have hm : AEStronglyMeasurable (fun p : (Fin L → SU3) × (Fin L → SU3) =>
        star (φ p.2) * (su3SliceTransferKernel β p.1 p.2 : ℂ) * ψ p.1)
        ((rowHaar L).prod (rowHaar L)) :=
      (((Complex.conjCLE.toContinuousLinearMap.integrable_comp
          (hφ_int.comp_snd (μ := rowHaar L))).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.measurable.comp
          (continuous_su3SliceTransferKernel β).measurable).aestronglyMeasurable).mul
        (hψ_int.aestronglyMeasurable.comp_fst)
    refine (((hψ_int.norm.const_mul (Real.exp (|β| * (L : ℝ)))).mul_prod hφ_int.norm)).mono' hm
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (su3SliceTransferKernel_pos β p.1 p.2).le]
    calc
      ‖φ p.2‖ * su3SliceTransferKernel β p.1 p.2 * ‖ψ p.1‖
          ≤ ‖φ p.2‖ * Real.exp (|β| * (L : ℝ)) * ‖ψ p.1‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (su3SliceTransferKernel_le β p.1 p.2) (norm_nonneg _))
              (norm_nonneg _)
      _ = Real.exp (|β| * (L : ℝ)) * ‖ψ p.1‖ * ‖φ p.2‖ := by ring
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u => ?_))
  dsimp only
  rw [su3SliceTransferKernel_symm]

theorem su3TransferOp_isSelfAdjoint (L : ℕ) (β : ℝ) : IsSelfAdjoint (su3TransferOp L β) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (su3TransferOp_isSymmetric L β)

theorem su3TransferOp_pos_semidef (L : ℕ) {β : ℝ} (hβ : 0 ≤ β) (ψ : Lp ℂ 2 (rowHaar L)) :
    0 ≤ (⟪ψ, su3TransferOp L β ψ⟫_ℂ).re ∧ (⟪ψ, su3TransferOp L β ψ⟫_ℂ).im = 0 := by
  have hψ_int : Integrable (fun u : Fin L → SU3 => ψ u) (rowHaar L) :=
    (Lp.memLp ψ).integrable (by norm_num)
  have hinner :
      ⟪ψ, su3TransferOp L β ψ⟫_ℂ =
        ∫ u : Fin L → SU3, ∫ v : Fin L → SU3,
          star (ψ u) * (su3SliceTransferKernel β u v : ℂ) * ψ v ∂rowHaar L ∂rowHaar L := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [su3TransferOp_apply_ae L β ψ] with u hu
    rw [hu, RCLike.inner_apply, starRingEnd_apply]
    unfold su3TransferRaw
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v => by ring)
  rw [hinner]
  exact su3SliceTransferKernel_integral_pos (rowHaar L) hβ id measurable_id (fun u => ψ u) hψ_int

theorem su3TransferOp_comp_gaugeAct (L : ℕ) (β : ℝ) (g : Fin L → SU3)
    (ψ : Lp ℂ 2 (rowHaar L)) :
    su3TransferOp L β (Lp.compMeasurePreserving (sliceGaugeAct g)
      (measurePreserving_sliceGaugeAct L g) ψ) = su3TransferOp L β ψ := by
  ext
  have h1 := su3TransferOp_apply_ae L β (Lp.compMeasurePreserving (sliceGaugeAct g)
    (measurePreserving_sliceGaugeAct L g) ψ)
  have h2 := su3TransferOp_apply_ae L β ψ
  filter_upwards [h1, h2] with u' hu1 hu2
  rw [hu1, hu2]
  unfold su3TransferRaw
  have hcoe := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_sliceGaugeAct L g)
  have hae : (fun v : Fin L → SU3 => (su3SliceTransferKernel β u' v : ℂ) *
      (Lp.compMeasurePreserving (sliceGaugeAct g)
        (measurePreserving_sliceGaugeAct L g) ψ) v) =ᵐ[rowHaar L]
      fun v => (su3SliceTransferKernel β u' (sliceGaugeAct g v) : ℂ) *
        ψ (sliceGaugeAct g v) := by
    filter_upwards [hcoe] with v hv
    rw [hv, Function.comp_apply, ← su3SliceTransferKernel_gauge β (fun _ => 1) g u' v,
      sliceGaugeAct_one]
  rw [integral_congr_ae hae]
  have hmp := measurePreserving_sliceGaugeAct L g
  have hmeas_map : AEStronglyMeasurable (fun v => (su3SliceTransferKernel β u' v : ℂ) * ψ v)
      (Measure.map (sliceGaugeAct g) (rowHaar L)) := by
    have hψ_meas : AEStronglyMeasurable (fun v => (su3SliceTransferKernel β u' v : ℂ) * ψ v)
        (rowHaar L) :=
      (aestronglyMeasurable_sliceKernel_right β u').mul (Lp.aestronglyMeasurable ψ)
    rwa [hmp.map_eq]
  have hmap : (∫ v : Fin L → SU3,
      (su3SliceTransferKernel β u' (sliceGaugeAct g v) : ℂ) * ψ (sliceGaugeAct g v)
      ∂rowHaar L) =
      ∫ v : Fin L → SU3, (su3SliceTransferKernel β u' v : ℂ) * ψ v
        ∂(Measure.map (sliceGaugeAct g) (rowHaar L)) :=
    (integral_map hmp.measurable.aemeasurable hmeas_map).symm
  rw [hmap, hmp.map_eq]

theorem gaugeAct_comp_su3TransferOp (L : ℕ) (β : ℝ) (g : Fin L → SU3)
    (ψ : Lp ℂ 2 (rowHaar L)) :
    Lp.compMeasurePreserving (sliceGaugeAct g) (measurePreserving_sliceGaugeAct L g)
      (su3TransferOp L β ψ) = su3TransferOp L β ψ := by
  ext
  have hcoe := Lp.coeFn_compMeasurePreserving (su3TransferOp L β ψ)
    (measurePreserving_sliceGaugeAct L g)
  have h1 := su3TransferOp_apply_ae L β ψ
  have hmp := measurePreserving_sliceGaugeAct L g
  have h1_comp : (fun u' => (su3TransferOp L β ψ) (sliceGaugeAct g u')) =ᵐ[rowHaar L]
      fun u' => su3TransferRaw L β ψ (sliceGaugeAct g u') := hmp.quasiMeasurePreserving.ae h1
  filter_upwards [hcoe, h1, h1_comp] with u' hu_coe hu1 hu1_c
  rw [hu_coe, Function.comp_apply, hu1_c, hu1]
  unfold su3TransferRaw
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hg := su3SliceTransferKernel_gauge β g (fun _ => 1) u' v
  rw [sliceGaugeAct_one] at hg
  dsimp only
  rw [hg]

end

end BotgeAnalysisLean
