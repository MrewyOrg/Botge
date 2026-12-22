/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.RoughMetric

/-!
# Tier B (Part 1): Lipschitz metrics and `H¹` metric weight operators

For any uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric `g`, this module proves:

* `LipschitzMetric n extends RoughMetric n` with entrywise Lipschitz bound `K : NNReal`.
* Entrywise Lipschitz regularity of `det g`, `√(det g)`, `(√(det g))⁻¹`, `g⁻¹`,
  `compoundMatrix k g⁻¹`, `metricWeightMatrix k g`, and `metricWeightInvMatrix k g`.
* Bounded `H¹` metric weight operators `metricH1Op` and `metricH1InvOp` via `Flat.mulLipH1CLM`,
  together with `H¹ ↪ dom(d_g) ∩ dom(d*_g)` and exact `d` / `d*_g` formulas on `H¹`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators
open Filter Topology MeasureTheory

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 1: Lipschitz metric structure and elementary Lipschitz closure lemmas -/

/-- A uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric on `𝕋ⁿ`. -/
structure LipschitzMetric (n : ℕ) extends RoughMetric n where
  /-- Common Lipschitz constant for every entry `g_{ij}`. -/
  K : NNReal
  /-- Entrywise Lipschitz continuity with respect to the sup norm on `ℝⁿ`. -/
  lip : ∀ i j : Fin n, LipschitzWith K (fun x => g x i j)

private theorem lip_const {n : ℕ} (c : ℝ) :
    ∃ L : NNReal, LipschitzWith L (fun _ : Fin n → ℝ => c) :=
  ⟨0, LipschitzWith.const c⟩

private theorem lip_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : ∃ L : NNReal, LipschitzWith L f) (hg : ∃ L : NNReal, LipschitzWith L g) :
    ∃ L : NNReal, LipschitzWith L (fun x => f x + g x) := by
  obtain ⟨Lf, hLf⟩ := hf
  obtain ⟨Lg, hLg⟩ := hg
  exact ⟨Lf + Lg, hLf.add hLg⟩

private theorem lip_mul_bounded {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : ∃ L : NNReal, LipschitzWith L f) (hfb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M)
    (hg : ∃ L : NNReal, LipschitzWith L g) (hgb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) :
    ∃ L : NNReal, LipschitzWith L (fun x => f x * g x) := by
  obtain ⟨Lf, hLf⟩ := hf
  obtain ⟨Mf, hMf, hfM⟩ := hfb
  obtain ⟨Lg, hLg⟩ := hg
  obtain ⟨Mg, hMg, hgM⟩ := hgb
  let L : NNReal := ⟨Mf * (Lg : ℝ) + Mg * (Lf : ℝ), by positivity⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq]
  have h1 : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [h1]
  have hdf : |f x - f y| ≤ (Lf : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hLf.dist_le_mul x y
  have hdg : |g x - g y| ≤ (Lg : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hLg.dist_le_mul x y
  calc |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ Mf * ((Lg : ℝ) * dist x y) + ((Lf : ℝ) * dist x y) * Mg :=
        add_le_add (mul_le_mul (hfM x) hdg (abs_nonneg _) hMf)
          (mul_le_mul hdf (hgM y) (abs_nonneg _) (mul_nonneg Lf.coe_nonneg dist_nonneg))
    _ = (L : ℝ) * dist x y := by change _ = (Mf * (Lg : ℝ) + Mg * (Lf : ℝ)) * dist x y; ring

private theorem lip_const_mul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : ∃ L : NNReal, LipschitzWith L f) :
    ∃ L : NNReal, LipschitzWith L (fun x => c * f x) := by
  obtain ⟨Lf, hLf⟩ := hf
  let L : NNReal := ⟨|c| * (Lf : ℝ), by positivity⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  have hdf : |f x - f y| ≤ (Lf : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hLf.dist_le_mul x y
  calc |c| * |f x - f y| ≤ |c| * ((Lf : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left hdf (abs_nonneg c)
    _ = (L : ℝ) * dist x y := by change _ = (|c| * (Lf : ℝ)) * dist x y; ring

private theorem lip_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, ∃ L : NNReal, LipschitzWith L (f i)) :
    ∃ L : NNReal, LipschitzWith L (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lip_const (n := n) 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact lip_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem lip_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, ∃ L : NNReal, LipschitzWith L (f i))
    (hfb : ∀ i ∈ s, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f i x| ≤ M) :
    (∃ L : NNReal, LipschitzWith L (fun x => ∏ i ∈ s, f i x)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |∏ i ∈ s, f i x| ≤ M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ⟨1, by norm_num, fun _ => by simp⟩⟩
    simpa using lip_const (n := n) 1
  | insert a s ha ih =>
    have ⟨ihL, ihB⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfb i (Finset.mem_insert_of_mem hi))
    obtain ⟨Ma, hMa, haM⟩ := hfb a (Finset.mem_insert_self a s)
    obtain ⟨Ms, hMs, hsM⟩ := ihB
    constructor
    · simp_rw [Finset.prod_insert ha]
      exact lip_mul_bounded (hf a (Finset.mem_insert_self a s)) ⟨Ma, hMa, haM⟩
        ihL ⟨Ms, hMs, hsM⟩
    · refine ⟨Ma * Ms, mul_nonneg hMa hMs, fun x => ?_⟩
      rw [Finset.prod_insert ha, abs_mul]
      exact mul_le_mul (haM x) (hsM x) (abs_nonneg _) hMa

private theorem lip_inv_of_ge {n : ℕ} {f : (Fin n → ℝ) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∃ L : NNReal, LipschitzWith L f) (hge : ∀ x, δ ≤ f x) :
    ∃ L : NNReal, LipschitzWith L (fun x => (f x)⁻¹) := by
  obtain ⟨Lf, hLf⟩ := hf
  let L : NNReal := ⟨(Lf : ℝ) / δ ^ 2, by positivity⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hfx : 0 < f x := lt_of_lt_of_le hδ (hge x)
  have hfy : 0 < f y := lt_of_lt_of_le hδ (hge y)
  have hprod : δ ^ 2 ≤ f x * f y := by
    rw [pow_two]; exact mul_le_mul (hge x) (hge y) hδ.le hfx.le
  rw [Real.dist_eq, show (f x)⁻¹ - (f y)⁻¹ = (f y - f x) / (f x * f y) by
      field_simp [hfx.ne', hfy.ne'],
    abs_div, abs_of_pos (mul_pos hfx hfy), abs_sub_comm]
  have hdf : |f x - f y| ≤ (Lf : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hLf.dist_le_mul x y
  calc |f x - f y| / (f x * f y)
      ≤ |f x - f y| / δ ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    _ ≤ ((Lf : ℝ) * dist x y) / δ ^ 2 :=
        div_le_div_of_nonneg_right hdf (by positivity)
    _ = (L : ℝ) * dist x y := by change _ = ((Lf : ℝ) / δ ^ 2) * dist x y; ring

private theorem lip_sqrt_of_ge {n : ℕ} {f : (Fin n → ℝ) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∃ L : NNReal, LipschitzWith L f) (hge : ∀ x, δ ≤ f x) :
    ∃ L : NNReal, LipschitzWith L (fun x => Real.sqrt (f x)) := by
  obtain ⟨Lf, hLf⟩ := hf
  let L : NNReal := ⟨(Lf : ℝ) / (2 * Real.sqrt δ), by positivity⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hsx : Real.sqrt δ ≤ Real.sqrt (f x) := Real.sqrt_le_sqrt (hge x)
  have hsy : Real.sqrt δ ≤ Real.sqrt (f y) := Real.sqrt_le_sqrt (hge y)
  have hsum_pos : 0 < Real.sqrt (f x) + Real.sqrt (f y) := by
    linarith [Real.sqrt_pos.mpr hδ]
  have hdiff_eq : Real.sqrt (f x) - Real.sqrt (f y) =
      (f x - f y) / (Real.sqrt (f x) + Real.sqrt (f y)) := by
    rw [eq_div_iff hsum_pos.ne']
    have hx := Real.sq_sqrt (le_trans hδ.le (hge x))
    have hy := Real.sq_sqrt (le_trans hδ.le (hge y))
    nlinarith
  rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hsum_pos]
  have hdf : |f x - f y| ≤ (Lf : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hLf.dist_le_mul x y
  calc |f x - f y| / (Real.sqrt (f x) + Real.sqrt (f y))
      ≤ |f x - f y| / (2 * Real.sqrt δ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    _ ≤ ((Lf : ℝ) * dist x y) / (2 * Real.sqrt δ) :=
        div_le_div_of_nonneg_right hdf (by positivity)
    _ = (L : ℝ) * dist x y := by change _ = ((Lf : ℝ) / (2 * Real.sqrt δ)) * dist x y; ring

namespace LipschitzMetric

variable {n : ℕ} (g : LipschitzMetric n)

theorem entry_bound (x : Fin n → ℝ) (i j : Fin n) : |g.g x i j| ≤ g.C₀ :=
  abs_entry_le_of_spectral g.hc₀ (g.symm x) (g.elliptic_lo x) (g.elliptic_hi x) i j

theorem inv_entry_bound (x : Fin n → ℝ) (i j : Fin n) : |(g.g x)⁻¹ i j| ≤ g.c₀⁻¹ := by
  have hinv := isSpectralBounded_inv (g.isSpectralBounded x)
  exact abs_entry_le_of_spectral (inv_pos.mpr (lt_of_lt_of_le g.hc₀ g.hle))
    hinv.2.2.1 hinv.2.2.2.1 hinv.2.2.2.2 i j

theorem det_lipschitz : ∃ L : NNReal, LipschitzWith L (fun x => (g.g x).det) := by
  have heq : (fun x => (g.g x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ i : Fin n, g.g x (σ i) i :=
    funext fun x => Matrix.det_apply' (g.g x)
  rw [heq]
  exact lip_finset_sum Finset.univ _ fun σ _ =>
    lip_const_mul _ (lip_finset_prod Finset.univ _
      (fun i _ => ⟨g.K, g.lip (σ i) i⟩)
      (fun i _ => ⟨g.C₀, le_trans g.hc₀.le g.hle, fun x => g.entry_bound x (σ i) i⟩)).1

theorem sqrt_det_lipschitz : ∃ L : NNReal, LipschitzWith L (fun x => Real.sqrt (g.g x).det) :=
  lip_sqrt_of_ge (pow_pos g.hc₀ n) g.det_lipschitz fun x =>
    (det_bounds (g.isSpectralBounded x)).1

theorem inv_sqrt_det_lipschitz :
    ∃ L : NNReal, LipschitzWith L (fun x => (Real.sqrt (g.g x).det)⁻¹) :=
  lip_inv_of_ge (Real.sqrt_pos.mpr (pow_pos g.hc₀ n)) g.sqrt_det_lipschitz fun x =>
    Real.sqrt_le_sqrt (det_bounds (g.isSpectralBounded x)).1

theorem inv_entry_lipschitz (i j : Fin n) :
    ∃ L : NNReal, LipschitzWith L (fun x => (g.g x)⁻¹ i j) := by
  have hdet_inv : ∃ L : NNReal, LipschitzWith L (fun x => (g.g x).det⁻¹) :=
    lip_inv_of_ge (pow_pos g.hc₀ n) g.det_lipschitz fun x =>
      (det_bounds (g.isSpectralBounded x)).1
  have hdet_inv_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |(g.g x).det⁻¹| ≤ M :=
    ⟨(g.c₀ ^ n)⁻¹, inv_nonneg.mpr (pow_nonneg g.hc₀.le n), fun x => by
      have hpos : 0 < (g.g x).det := lt_of_lt_of_le (pow_pos g.hc₀ n)
        (det_bounds (g.isSpectralBounded x)).1
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact inv_anti₀ (pow_pos g.hc₀ n) (det_bounds (g.isSpectralBounded x)).1⟩
  have hadj_lip : ∃ L : NNReal, LipschitzWith L (fun x => (g.g x).adjugate i j) := by
    have heq : (fun x => (g.g x).adjugate i j) =
        fun x => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
            ∏ a : Fin n, (Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ))) (σ a) a :=
      funext fun x => by rw [Matrix.adjugate_apply, Matrix.det_apply']
    rw [heq]
    refine lip_finset_sum Finset.univ _ fun σ _ => lip_const_mul _ ?_
    refine (lip_finset_prod Finset.univ _ (fun a _ => ?_) (fun a _ => ?_)).1
    · by_cases h : σ a = j
      · have hfn : (fun x => Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ)) (σ a) a) =
            fun _ => ((Pi.single i (1 : ℝ) : Fin n → ℝ) a) := funext fun x => by
          rw [h, Matrix.updateRow_self]
        rw [hfn]; exact lip_const _
      · have hfn : (fun x => Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ)) (σ a) a) =
            fun x => g.g x (σ a) a := funext fun x => by rw [Matrix.updateRow_ne h]
        rw [hfn]; exact ⟨g.K, g.lip (σ a) a⟩
    · refine ⟨max g.C₀ 1, by positivity, fun x => ?_⟩
      by_cases h : σ a = j
      · rw [h, Matrix.updateRow_self]
        by_cases ha : a = i
        · simp [ha]
        · simp [ha]
      · rw [Matrix.updateRow_ne h]
        exact (g.entry_bound x (σ a) a).trans (le_max_left _ _)
  have hadj_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |(g.g x).adjugate i j| ≤ M := by
    refine ⟨(Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (max g.C₀ 1) ^ n, by positivity, fun x => ?_⟩
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    calc |∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
            ∏ a : Fin n, (Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ))) (σ a) a|
        ≤ ∑ σ : Equiv.Perm (Fin n), |((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
            ∏ a : Fin n, (Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ))) (σ a) a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (max g.C₀ 1) ^ n := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [abs_mul, show |((Equiv.Perm.sign σ : ℤˣ) : ℝ)| = 1 by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
            one_mul, Finset.abs_prod]
          calc ∏ a : Fin n, |(Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ))) (σ a) a|
              ≤ ∏ _a : Fin n, max g.C₀ 1 :=
                prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun a _ => by
                  by_cases h : σ a = j
                  · rw [h, Matrix.updateRow_self]
                    by_cases ha : a = i <;> simp [ha]
                  · rw [Matrix.updateRow_ne h]
                    exact (g.entry_bound x (σ a) a).trans (le_max_left _ _)
            _ = (max g.C₀ 1) ^ n := by simp
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (max g.C₀ 1) ^ n := by
          simp [Finset.sum_const]
  have heq : (fun x => (g.g x)⁻¹ i j) =
      fun x => (g.g x).det⁻¹ * (g.g x).adjugate i j := funext fun x => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact lip_mul_bounded hdet_inv hdet_inv_bd hadj_lip hadj_bd

theorem compound_lipschitz {k : ℕ} {B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hB_lip : ∀ i j, ∃ L : NNReal, LipschitzWith L (fun x => B x i j))
    (M : ℝ) (hM : 0 ≤ M) (hB_bd : ∀ x i j, |B x i j| ≤ M) (I J : FormIdx n k) :
    ∃ L : NNReal, LipschitzWith L (fun x => compoundMatrix k (B x) I J) := by
  have heq : (fun x => compoundMatrix k (B x) I J) =
      fun x => ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ a : Fin k, B x (formEmb I (σ a)) (formEmb J a) :=
    funext fun x => by
      change ((B x).submatrix (formEmb I) (formEmb J)).det = _
      rw [Matrix.det_apply']; simp [Matrix.submatrix_apply]
  rw [heq]
  exact lip_finset_sum Finset.univ _ fun σ _ =>
    lip_const_mul _ (lip_finset_prod Finset.univ _
      (fun a _ => hB_lip (formEmb I (σ a)) (formEmb J a))
      (fun a _ => ⟨M, hM, fun x => hB_bd x (formEmb I (σ a)) (formEmb J a)⟩)).1

theorem compound_entry_bound {k : ℕ} {B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (M : ℝ) (_hM : 0 ≤ M) (hB_bd : ∀ x i j, |B x i j| ≤ M)
    (x : Fin n → ℝ) (I J : FormIdx n k) :
    |compoundMatrix k (B x) I J| ≤ (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * M ^ k := by
  change |((B x).submatrix (formEmb I) (formEmb J)).det| ≤ _
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
          ∏ a : Fin k, B x (formEmb I (σ a)) (formEmb J a)|
      ≤ ∑ σ : Equiv.Perm (Fin k), |((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
          ∏ a : Fin k, B x (formEmb I (σ a)) (formEmb J a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), M ^ k := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, show |((Equiv.Perm.sign σ : ℤˣ) : ℝ)| = 1 by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
          one_mul, Finset.abs_prod]
        calc ∏ a : Fin k, |B x (formEmb I (σ a)) (formEmb J a)|
            ≤ ∏ _a : Fin k, M :=
              prod_le_prod_nonneg (fun _ _ => abs_nonneg _)
                fun a _ => hB_bd x (formEmb I (σ a)) (formEmb J a)
          _ = M ^ k := by simp
    _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * M ^ k := by simp [Finset.sum_const]

theorem weight_lipschitz (k : ℕ) (I J : FormIdx n k) :
    ∃ L : NNReal, LipschitzWith L (fun x => metricWeightMatrix k (g.g x) I J) := by
  change ∃ L : NNReal,
    LipschitzWith L (fun x => Real.sqrt (g.g x).det * compoundMatrix k (g.g x)⁻¹ I J)
  have hsd_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |Real.sqrt (g.g x).det| ≤ M :=
    ⟨Real.sqrt (g.C₀ ^ n), Real.sqrt_nonneg _, fun x => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (det_bounds (g.isSpectralBounded x)).2⟩
  exact lip_mul_bounded g.sqrt_det_lipschitz hsd_bd
    (compound_lipschitz g.inv_entry_lipschitz g.c₀⁻¹ (inv_nonneg.mpr g.hc₀.le)
      g.inv_entry_bound I J)
    ⟨(Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (g.c₀⁻¹) ^ k, by
        have := g.hc₀; positivity,
      fun x => compound_entry_bound g.c₀⁻¹ (inv_nonneg.mpr g.hc₀.le) g.inv_entry_bound x I J⟩

theorem weightInv_lipschitz (k : ℕ) (I J : FormIdx n k) :
    ∃ L : NNReal, LipschitzWith L (fun x => metricWeightInvMatrix k (g.g x) I J) := by
  change ∃ L : NNReal,
    LipschitzWith L (fun x => (Real.sqrt (g.g x).det)⁻¹ * compoundMatrix k (g.g x) I J)
  have hisd_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |(Real.sqrt (g.g x).det)⁻¹| ≤ M :=
    ⟨(Real.sqrt (g.c₀ ^ n))⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _), fun x => by
      have hpos : 0 < Real.sqrt (g.g x).det := Real.sqrt_pos.mpr
        (lt_of_lt_of_le (pow_pos g.hc₀ n) (det_bounds (g.isSpectralBounded x)).1)
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact inv_anti₀ (Real.sqrt_pos.mpr (pow_pos g.hc₀ n))
        (Real.sqrt_le_sqrt (det_bounds (g.isSpectralBounded x)).1)⟩
  exact lip_mul_bounded g.inv_sqrt_det_lipschitz hisd_bd
    (compound_lipschitz (fun i j => ⟨g.K, g.lip i j⟩) g.C₀ (le_trans g.hc₀.le g.hle)
      g.entry_bound I J)
    ⟨(Fintype.card (Equiv.Perm (Fin k)) : ℝ) * g.C₀ ^ k, by
        have := lt_of_lt_of_le g.hc₀ g.hle; positivity,
      fun x => compound_entry_bound g.C₀ (le_trans g.hc₀.le g.hle) g.entry_bound x I J⟩

theorem uniform_lip_of_forall {n : ℕ} {ι : Type*} [Finite ι]
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i, ∃ L : NNReal, LipschitzWith L (f i)) :
    ∃ L : NNReal, ∀ i, LipschitzWith L (f i) := by
  let _ := Fintype.ofFinite ι
  choose L hL using hf
  refine ⟨Finset.univ.sup L, fun i => ?_⟩
  have hle : L i ≤ Finset.univ.sup L := Finset.le_sup (Finset.mem_univ i)
  exact (hL i).weaken hle

/-- Uniform Lipschitz constant over all entries of `metricWeightMatrix k (g.g x)`. -/
def weightLipConst (k : ℕ) : NNReal :=
  Classical.choose (uniform_lip_of_forall fun p : FormIdx n k × FormIdx n k =>
    g.weight_lipschitz k p.1 p.2)

theorem weight_lip_uniform (k : ℕ) (I J : FormIdx n k) :
    LipschitzWith (g.weightLipConst k) (fun x => metricWeightMatrix k (g.g x) I J) :=
  Classical.choose_spec (uniform_lip_of_forall fun p : FormIdx n k × FormIdx n k =>
    g.weight_lipschitz k p.1 p.2) (I, J)

/-- Uniform Lipschitz constant over all entries of `metricWeightInvMatrix k (g.g x)`. -/
def weightInvLipConst (k : ℕ) : NNReal :=
  Classical.choose (uniform_lip_of_forall fun p : FormIdx n k × FormIdx n k =>
    g.weightInv_lipschitz k p.1 p.2)

theorem weightInv_lip_uniform (k : ℕ) (I J : FormIdx n k) :
    LipschitzWith (g.weightInvLipConst k) (fun x => metricWeightInvMatrix k (g.g x) I J) :=
  Classical.choose_spec (uniform_lip_of_forall fun p : FormIdx n k × FormIdx n k =>
    g.weightInv_lipschitz k p.1 p.2) (I, J)

end LipschitzMetric

/-! ### Part 2: Lifted `H¹` metric operators and `H¹ ↪ dom(d_g) ∩ dom(d*_g)` -/

/-- Bounded matrix multiplier on `SobolevForm n k 1` built from `Flat.mulLipH1CLM`. -/
def matMulH1FormCLM {n k : ℕ}
    (A : (Fin n → ℝ) → Matrix (FormIdx n k) (FormIdx n k) ℝ)
    {L : NNReal} (hA_lip : ∀ I J, LipschitzWith L (fun x => A x I J))
    (hA_per : ∀ I J, IsPeriodicZ (fun x => A x I J))
    (M : ℝ) (hM : 0 ≤ M) (hA_bd : ∀ x I J, |A x I J| ≤ M) :
    SobolevForm n k 1 →L[ℝ] SobolevForm n k 1 :=
  let c : ℝ := (Fintype.card (FormIdx n k) : ℝ) *
    Real.sqrt (2 * M ^ 2 + 2 * (n : ℝ) * (L : ℝ) ^ 2)
  let T : SobolevForm n k 1 →ₗ[ℝ] SobolevForm n k 1 :=
    { toFun := fun ω => WithLp.toLp 2 fun I =>
        ∑ J : FormIdx n k, mulLipH1CLM (fun x => A x I J) (hA_lip I J) (hA_per I J) M hM
          (fun x => hA_bd x I J) (ω.ofLp J)
      map_add' := fun ω η => WithLp.ofLp_injective 2 (funext fun I => by
        simp only [WithLp.ofLp_add, Pi.add_apply, map_add, Finset.sum_add_distrib])
      map_smul' := fun r ω => WithLp.ofLp_injective 2 (funext fun I => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, RingHom.id_apply,
          Finset.smul_sum]) }
  LinearMap.mkContinuous T c fun ω => by
    have hcoord : ∀ I : FormIdx n k,
        ‖(T ω).ofLp I‖ ^ 2 ≤
          (Fintype.card (FormIdx n k) : ℝ) *
            (2 * M ^ 2 + 2 * (n : ℝ) * (L : ℝ) ^ 2) * ‖ω‖ ^ 2 := fun I => by
      let b : ℝ := Real.sqrt (2 * M ^ 2 + 2 * (n : ℝ) * (L : ℝ) ^ 2)
      have h1 : ‖(T ω).ofLp I‖ ≤ b * ∑ J : FormIdx n k, ‖ω.ofLp J‖ := by
        calc ‖∑ J : FormIdx n k, mulLipH1CLM (fun x => A x I J) (hA_lip I J) (hA_per I J) M hM
                (fun x => hA_bd x I J) (ω.ofLp J)‖
            ≤ ∑ J : FormIdx n k, ‖mulLipH1CLM (fun x => A x I J) (hA_lip I J) (hA_per I J) M hM
                (fun x => hA_bd x I J) (ω.ofLp J)‖ := norm_sum_le _ _
          _ ≤ ∑ J : FormIdx n k, b * ‖ω.ofLp J‖ := Finset.sum_le_sum fun J _ =>
              ((mulLipH1CLM _ _ _ _ _ _).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (opNorm_mulLipH1CLM_le _ _ _ _ _ _) (norm_nonneg _))
          _ = b * ∑ J : FormIdx n k, ‖ω.ofLp J‖ := (Finset.mul_sum _ _ _).symm
      have hcs : (∑ J : FormIdx n k, ‖ω.ofLp J‖) ^ 2 ≤
          (Fintype.card (FormIdx n k) : ℝ) * ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2 := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
          (f := fun _ : FormIdx n k => (1 : ℝ)) (g := fun J => ‖ω.ofLp J‖)
        have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (by simpa only [one_mul] using h) 2
        simpa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.sum_const] using hsq
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq1
      rw [sobolevForm_norm_sq_eq_sum]
      calc ‖(T ω).ofLp I‖ ^ 2
          ≤ (2 * M ^ 2 + 2 * (n : ℝ) * (L : ℝ) ^ 2) * (∑ J : FormIdx n k, ‖ω.ofLp J‖) ^ 2 := hsq1
        _ ≤ (2 * M ^ 2 + 2 * (n : ℝ) * (L : ℝ) ^ 2) *
              ((Fintype.card (FormIdx n k) : ℝ) * ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (Fintype.card (FormIdx n k) : ℝ) *
              (2 * M ^ 2 + 2 * (n : ℝ) * (L : ℝ) ^ 2) * ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2 := by
            ring
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg ω))
    rw [sobolevForm_norm_sq_eq_sum]
    calc ∑ I : FormIdx n k, ‖(T ω).ofLp I‖ ^ 2
        ≤ ∑ _I : FormIdx n k, (Fintype.card (FormIdx n k) : ℝ) *
            (2 * M ^ 2 + 2 * (n : ℝ) * (L : ℝ) ^ 2) * ‖ω‖ ^ 2 :=
          Finset.sum_le_sum fun I _ => hcoord I
      _ = (c * ‖ω‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, mul_pow]
          rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * M ^ 2 + 2 * (n : ℝ) * (L : ℝ) ^ 2)]
          ring

theorem embed_matMulH1FormCLM {n k : ℕ}
    (A : (Fin n → ℝ) → Matrix (FormIdx n k) (FormIdx n k) ℝ)
    {L : NNReal} (hA_lip : ∀ I J, LipschitzWith L (fun x => A x I J))
    (hA_per : ∀ I J, IsPeriodicZ (fun x => A x I J))
    (M : ℝ) (hM : 0 ≤ M) (hA_bd : ∀ x I J, |A x I J| ≤ M) (ω : SobolevForm n k 1) :
    flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1)
        (matMulH1FormCLM A hA_lip hA_per M hM hA_bd ω) =
      matMulL2FormCLM A (fun I J => (hA_lip I J).continuous.measurable) M hM hA_bd
        (flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω) := by
  apply WithLp.ofLp_injective 2; funext I
  change sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
      (∑ J : FormIdx n k, mulLipH1CLM (fun x => A x I J) (hA_lip I J) (hA_per I J) M hM
        (fun x => hA_bd x I J) (ω.ofLp J)) =
    ∑ J : FormIdx n k, mulL2PeriodicCLM (fun x => A x I J) (hA_lip I J).continuous.measurable M hM
      (fun x => hA_bd x I J) (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (ω.ofLp J))
  rw [map_sum]
  exact Finset.sum_congr rfl fun J _ => mulLipH1CLM_embed _ _ _ _ _ _ _

/-- Lifted `H¹` metric operator `M_k(g) : H¹(Λ^k) →L[ℝ] H¹(Λ^k)`. -/
def metricH1Op {n : ℕ} (g : LipschitzMetric n) (k : ℕ) :
    SobolevForm n k 1 →L[ℝ] SobolevForm n k 1 :=
  matMulH1FormCLM (fun x => metricWeightMatrix k (g.g x)) (g.weight_lip_uniform k)
    (g.toRoughMetric.weight_periodic k) (metricHi g.c₀ g.C₀ n k) (metricHi_pos g.hc₀ g.hle n k).le
    (fun x I J => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) I J)

/-- Lifted `H¹` inverse metric operator `M_k(g)⁻¹ : H¹(Λ^k) →L[ℝ] H¹(Λ^k)`. -/
def metricH1InvOp {n : ℕ} (g : LipschitzMetric n) (k : ℕ) :
    SobolevForm n k 1 →L[ℝ] SobolevForm n k 1 :=
  matMulH1FormCLM (fun x => metricWeightInvMatrix k (g.g x)) (g.weightInv_lip_uniform k)
    (g.toRoughMetric.weightInv_periodic k) (metricLo g.c₀ g.C₀ n k)⁻¹
    (inv_nonneg.mpr (metricLo_pos g.hc₀ g.hle n k).le)
    (fun x I J => metricWeightInvMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) I J)

theorem embed_metricH1Op {n : ℕ} (g : LipschitzMetric n) (k : ℕ) (ω : SobolevForm n k 1) :
    flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) (metricH1Op g k ω) =
      metricOp g.toRoughMetric k (flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω) :=
  embed_matMulH1FormCLM _ _ _ _ _ _ ω

theorem embed_metricH1InvOp {n : ℕ} (g : LipschitzMetric n) (k : ℕ) (ω : SobolevForm n k 1) :
    flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) (metricH1InvOp g k ω) =
      metricInvOp g.toRoughMetric k (flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω) :=
  embed_matMulH1FormCLM _ _ _ _ _ _ ω

theorem flatFormEmbed_injective {n k : ℕ} {s t : ℝ} (hst : s ≤ t) :
    Function.Injective (flatFormEmbed n k hst) := fun _ _ h =>
  WithLp.ofLp_injective 2 (funext fun I =>
    sobolevEmbed_injective hst (congrFun (congrArg WithLp.ofLp h) I))

theorem metricH1InvOp_metricH1Op {n : ℕ} (g : LipschitzMetric n) (k : ℕ) (ω : SobolevForm n k 1) :
    metricH1InvOp g k (metricH1Op g k ω) = ω :=
  flatFormEmbed_injective (by norm_num : (0 : ℝ) ≤ 1) (by
    rw [embed_metricH1InvOp, embed_metricH1Op, metricInvOp_metricOp])

theorem metricH1Op_metricH1InvOp {n : ℕ} (g : LipschitzMetric n) (k : ℕ) (ω : SobolevForm n k 1) :
    metricH1Op g k (metricH1InvOp g k ω) = ω :=
  flatFormEmbed_injective (by norm_num : (0 : ℝ) ≤ 1) (by
    rw [embed_metricH1Op, embed_metricH1InvOp, metricOp_metricInvOp])

theorem flatFormEmbed_mem_flatDOp_adjoint {n k : ℕ} (η : SobolevForm n (k + 1) 1) :
    flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η ∈ (flatDOp n k)†.domain :=
  (flatDOp_adjoint_mem_of_symbol _ fun I => by
    have heq : (fun m => flatCodiffSymbol n k m
        (fun J => ((flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η).ofLp J).coeff m) I) =
        fun m => ((flatCodiff n k 0 1 (by norm_num) η).ofLp I).coeff m := by
      ext m
      rw [flatCodiff_apply, scalarSumCoeff, flatCodiffSymbol]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ I.val
      · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
          flatFormEmbed_apply, sobolevEmbed_coeff]
        push_cast; ring
      · rw [dite_eq_right hj, dite_eq_right hj, SobolevScalar.zero_coeff]
    rw [heq]
    have h := ((flatCodiff n k 0 1 (by norm_num) η).ofLp I).memℓp
    simpa [sobolevWeight_zero] using h).1

theorem flatDOp_adjoint_apply_embed {n k : ℕ} (η : SobolevForm n (k + 1) 1) :
    (flatDOp n k)† ⟨flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η,
      flatFormEmbed_mem_flatDOp_adjoint η⟩ = flatCodiff n k 0 1 (by norm_num) η := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatDOp_adjoint_apply_coeff, flatCodiff_apply, scalarSumCoeff, flatCodiffSymbol]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∉ I.val
  · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
      flatFormEmbed_apply, sobolevEmbed_coeff]
    push_cast; ring
  · rw [dite_eq_right hj, dite_eq_right hj, SobolevScalar.zero_coeff]

theorem flatFormEmbed_mem_curvedDOp {n : ℕ} (g : LipschitzMetric n) (k : ℕ)
    (ω : SobolevForm n k 1) :
    (⟨flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω⟩ : CurvedL2Form g.toRoughMetric k) ∈
      (curvedDOp g.toRoughMetric k).domain :=
  flatFormEmbed_mem_flatDOp ω

theorem flatFormEmbed_mem_curvedDOp_adjoint {n : ℕ} (g : LipschitzMetric n) (k : ℕ)
    (η : SobolevForm n (k + 1) 1) :
    (⟨flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η⟩ :
        CurvedL2Form g.toRoughMetric (k + 1)) ∈
      (curvedDOp g.toRoughMetric k)†.domain := by
  rw [curvedDOp_adjoint_iff]
  change metricOp g.toRoughMetric (k + 1)
    (flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η) ∈ (flatDOp n k)†.domain
  rw [← embed_metricH1Op g (k + 1) η]
  exact flatFormEmbed_mem_flatDOp_adjoint (metricH1Op g (k + 1) η)

theorem curvedDOp_adjoint_apply_embed {n : ℕ} (g : LipschitzMetric n) (k : ℕ)
    (η : SobolevForm n (k + 1) 1) :
    ((curvedDOp g.toRoughMetric k)†
      ⟨⟨flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η⟩,
        flatFormEmbed_mem_curvedDOp_adjoint g k η⟩).ofFlat =
      metricInvOp g.toRoughMetric k
        (flatCodiff n k 0 1 (by norm_num) (metricH1Op g (k + 1) η)) := by
  rw [curvedDOp_adjoint_apply]
  congr 1
  have heq : (⟨metricOp g.toRoughMetric (k + 1)
      (flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η),
      (curvedDOp_adjoint_iff g.toRoughMetric k _).mp
        (flatFormEmbed_mem_curvedDOp_adjoint g k η)⟩ : (flatDOp n k)†.domain) =
      ⟨flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) (metricH1Op g (k + 1) η),
        flatFormEmbed_mem_flatDOp_adjoint (metricH1Op g (k + 1) η)⟩ :=
    Subtype.ext (embed_metricH1Op g (k + 1) η).symm
  rw [heq, flatDOp_adjoint_apply_embed]

/-! ### Part 4: Cast-free smooth multipliers, constant-metric forms, and frozen Clifford bound -/

theorem abs_wedgeSign {n : ℕ} (j : Fin n) (S : Finset (Fin n)) :
    |wedgeSign j S| = 1 := by
  have h := wedgeSign_sq j S
  nlinarith [sq_abs (wedgeSign j S), abs_nonneg (wedgeSign j S)]

theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem norm_add_sq_ge_half {E : Type*} [NormedAddCommGroup E] (a b : E) :
    (1 / 2 : ℝ) * ‖b‖ ^ 2 - ‖a‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have h : ‖b‖ = ‖(a + b) - a‖ := by rw [add_sub_cancel_left]
  have h1 := pow_le_pow_left₀ (norm_nonneg b) (h ▸ norm_sub_le (a + b) a) 2
  nlinarith [sq_nonneg (‖a + b‖ - ‖a‖)]

theorem norm_sum_sq_le_card {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (f : ι → E) :
    ‖∑ i : ι, f i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖f i‖ ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
    (f := fun _ : ι => (1 : ℝ)) (g := fun i => ‖f i‖)
  have h1 : ‖∑ i : ι, f i‖ ≤ Real.sqrt (Fintype.card ι : ℝ) *
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) :=
    (norm_sum_le _ _).trans (by simpa [one_mul, Finset.sum_const] using hcs)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq

theorem form_h1_norm_sq_split {n k : ℕ} (ω : SobolevForm n k 1) :
    ‖ω‖ ^ 2 = ‖flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω‖ ^ 2 +
      ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
        partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n k)‖ ^ 2 := by
  rw [sobolevForm_norm_sq_eq_sum ω, sobolevForm_norm_sq_eq_sum]
  simp_rw [sobolevForm_norm_sq_eq_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [SobolevScalar.norm_sq_eq_tsum (ω.ofLp I), flatFormEmbed_apply,
    SobolevScalar.norm_sq_eq_tsum (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (ω.ofLp I))]
  simp_rw [SobolevScalar.norm_sq_eq_tsum]
  have hsum_j : ∀ j : Fin n, Summable (fun m : Freq n =>
      (sobolevWeight 0 m) ^ 2 * ‖(partialDeriv n j 0 1 (by norm_num) (ω.ofLp I)).coeff m‖ ^ 2) :=
    fun j => (partialDeriv n j 0 1 (by norm_num) (ω.ofLp I)).summable_weighted_norm_sq
  have hsum_0 : Summable (fun m : Freq n =>
      (sobolevWeight 0 m) ^ 2 *
        ‖(sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (ω.ofLp I)).coeff m‖ ^ 2) :=
    (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (ω.ofLp I)).summable_weighted_norm_sq
  rw [← Summable.tsum_finsetSum (fun j _ => hsum_j j),
    ← hsum_0.tsum_add (summable_sum fun j _ => hsum_j j)]
  refine tsum_congr fun m => ?_
  simp only [sobolevEmbed_coeff, partialDeriv_coeff, sobolevWeight_zero, one_pow, one_mul,
    sobolevWeight_one_sq, freqBracketSq, freqNormSq]
  have hj_eq : ∑ j : Fin n,
      ‖((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff m‖ ^ 2 =
      (2 * Real.pi) ^ 2 * (∑ j : Fin n, (m j : ℝ) ^ 2) * ‖(ω.ofLp I).coeff m‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  rw [hj_eq]; ring

theorem coeff_finset_sum {n : ℕ} {r : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → SobolevScalar n r) (m : Freq n) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SobolevScalar.zero_coeff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SobolevScalar.add_coeff, ih]

/-- Continuous linear cast between equal Sobolev regularity indices `s = t`. -/
def sobolevCast {n : ℕ} {s t : ℝ} (h : s = t) :
    SobolevScalar n s →L[ℝ] SobolevScalar n t :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.coeff, u.herm, by simpa [h] using u.memℓp⟩
      map_add' := fun _ _ => by ext m; rfl
      map_smul' := fun _ _ => by ext m; rfl }
    1 fun u => by
      subst h; rw [one_mul]; exact le_of_eq (by
        refine le_antisymm ?_ ?_ <;> exact le_of_sq_le_sq (by
          simp [SobolevScalar.norm_sq_eq_tsum]) (norm_nonneg _))

theorem sobolevCast_coeff {n : ℕ} {s t : ℝ} (h : s = t) (u : SobolevScalar n s) (m : Freq n) :
    (sobolevCast h u).coeff m = u.coeff m := rfl

/-- Cast-free smooth multiplier on `SobolevScalar n 0`. -/
def mulSmooth0CLM {n : ℕ} (φ : SmoothPeriodic n) : SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 :=
  (sobolevCast (Nat.cast_zero (R := ℝ))).comp
    ((mulSmoothCLM φ 0).comp (sobolevCast (Nat.cast_zero (R := ℝ)).symm))

/-- Cast-free smooth multiplier on `SobolevScalar n 1`. -/
def mulSmooth1CLM {n : ℕ} (φ : SmoothPeriodic n) : SobolevScalar n 1 →L[ℝ] SobolevScalar n 1 :=
  (sobolevCast (Nat.cast_one (R := ℝ))).comp
    ((mulSmoothCLM φ 1).comp (sobolevCast (Nat.cast_one (R := ℝ)).symm))

/-- Cast-free smooth multiplier on `L2Form n k`. -/
def mulSmooth0FormCLM {n k : ℕ} (φ : SmoothPeriodic n) : L2Form n k →L[ℝ] L2Form n k :=
  sobolevFormMap (mulSmooth0CLM φ)

/-- Cast-free smooth multiplier on `SobolevForm n k 1`. -/
def mulSmooth1FormCLM {n k : ℕ} (φ : SmoothPeriodic n) :
    SobolevForm n k 1 →L[ℝ] SobolevForm n k 1 :=
  sobolevFormMap (mulSmooth1CLM φ)

theorem mulSmooth0CLM_eq_mulL2 {n : ℕ} (φ : SmoothPeriodic n)
    (M : ℝ) (hM : 0 ≤ M) (hbd : ∀ x, |φ x| ≤ M) (u : SobolevScalar n 0) :
    mulSmooth0CLM φ u = mulL2PeriodicCLM φ.toFun φ.continuous.measurable M hM hbd u := by
  have h : mulSmooth0CLM φ u = mulSmoothL2 φ u := by
    ext m
    have hm := congrArg (fun v => v.coeff m)
      (mulSmoothCLM_embedL2 φ 0 (sobolevCast (Nat.cast_zero (R := ℝ)).symm u))
    have hu : sobolevEmbed (by simp : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
        (sobolevCast (Nat.cast_zero (R := ℝ)).symm u) = u := by
      ext r; simp [sobolevEmbed_coeff, sobolevCast_coeff]
    rw [hu, sobolevEmbed_coeff] at hm
    change (mulSmoothCLM φ 0 (sobolevCast (Nat.cast_zero (R := ℝ)).symm u)).coeff m =
      (mulSmoothL2 φ u).coeff m
    exact hm
  rw [h, mulSmoothL2_eq φ M hM hbd]

theorem mulSmooth1CLM_embed {n : ℕ} (φ : SmoothPeriodic n) (u : SobolevScalar n 1) :
    sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u) =
      mulSmooth0CLM φ (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) := by
  ext m
  have h1 := congrArg (fun v => v.coeff m)
    (mulSmoothCLM_embedL2 φ 1 (sobolevCast (Nat.cast_one (R := ℝ)).symm u))
  have h2 := congrArg (fun v => v.coeff m)
    (mulSmoothCLM_embedL2 φ 0 (sobolevCast (Nat.cast_zero (R := ℝ)).symm
      (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)))
  have heq : sobolevEmbed (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
        (sobolevCast (Nat.cast_one (R := ℝ)).symm u) =
      sobolevEmbed (by simp : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
        (sobolevCast (Nat.cast_zero (R := ℝ)).symm
          (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)) := by
    ext r; simp [sobolevEmbed_coeff, sobolevCast_coeff]
  rw [sobolevEmbed_coeff] at h1 h2 ⊢
  change (mulSmoothCLM φ 1 (sobolevCast (Nat.cast_one (R := ℝ)).symm u)).coeff m =
    (mulSmoothCLM φ 0 (sobolevCast (Nat.cast_zero (R := ℝ)).symm
      (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u))).coeff m
  rw [h1, h2, heq]

theorem mulSmooth1CLM_leibniz {n : ℕ} (φ : SmoothPeriodic n) (j : Fin n) (u : SobolevScalar n 1) :
    partialDeriv n j 0 1 (by norm_num) (mulSmooth1CLM φ u) =
      mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ)
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
      mulSmooth0CLM φ (partialDeriv n j 0 1 (by norm_num) u) := by
  have h := mulSmoothCLM_leibniz φ 0 j (sobolevCast (Nat.cast_one (R := ℝ)).symm u)
  have he1 : sobolevEmbed (by norm_num : ((0 : ℕ) : ℝ) ≤ ((0 + 1 : ℕ) : ℝ))
        (sobolevCast (Nat.cast_one (R := ℝ)).symm u) =
      sobolevCast (Nat.cast_zero (R := ℝ)).symm
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) := by
    ext r; simp [sobolevEmbed_coeff, sobolevCast_coeff]
  have he2 : partialDeriv n j (0 : ℕ) ((0 + 1 : ℕ) : ℝ) (by norm_num)
        (sobolevCast (Nat.cast_one (R := ℝ)).symm u) =
      sobolevCast (Nat.cast_zero (R := ℝ)).symm
        (partialDeriv n j 0 1 (by norm_num) u) := by
    ext r; simp [partialDeriv_coeff, sobolevCast_coeff]
  ext m
  have hm := congrArg (fun v => v.coeff m) h
  rw [he1, he2] at hm
  simp only [SobolevScalar.add_coeff] at hm ⊢
  rw [partialDeriv_coeff]
  change ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I *
      (mulSmoothCLM φ 1 (sobolevCast (Nat.cast_one (R := ℝ)).symm u)).coeff m =
    (mulSmoothCLM (SmoothPeriodic.partialDeriv n j φ) 0
      (sobolevCast (Nat.cast_zero (R := ℝ)).symm
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u))).coeff m +
    (mulSmoothCLM φ 0
      (sobolevCast (Nat.cast_zero (R := ℝ)).symm
        (partialDeriv n j 0 1 (by norm_num) u))).coeff m
  rw [← partialDeriv_coeff]
  exact hm

theorem mulSmooth0FormCLM_eq_mulL2 {n k : ℕ} (φ : SmoothPeriodic n)
    (M : ℝ) (hM : 0 ≤ M) (hbd : ∀ x, |φ x| ≤ M) (ω : L2Form n k) :
    mulSmooth0FormCLM φ ω = WithLp.toLp 2 fun I =>
      mulL2PeriodicCLM φ.toFun φ.continuous.measurable M hM hbd (ω.ofLp I) :=
  WithLp.ofLp_injective 2 (funext fun I => mulSmooth0CLM_eq_mulL2 φ M hM hbd (ω.ofLp I))

theorem mulSmooth1FormCLM_embed {n k : ℕ} (φ : SmoothPeriodic n) (ω : SobolevForm n k 1) :
    flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1FormCLM φ ω) =
      mulSmooth0FormCLM φ (flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω) :=
  WithLp.ofLp_injective 2 (funext fun I => mulSmooth1CLM_embed φ (ω.ofLp I))

theorem mulSmooth0CLM_partial_norm_le {n : ℕ} (φ : SmoothPeriodic n) (j : Fin n)
    (B : ℝ) (hB : 0 ≤ B) (hbd : ∀ x, |SmoothPeriodic.partialDeriv n j φ x| ≤ B)
    (u : SobolevScalar n 0) :
    ‖mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) u‖ ≤ B * ‖u‖ := by
  rw [mulSmooth0CLM_eq_mulL2 _ B hB hbd]
  exact ((mulL2PeriodicCLM _ _ B hB hbd).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ _ _ _) (norm_nonneg u))

/-- Constant-matrix multiplier on `L2Form n k`. -/
def matMulConstFormCLM {n k : ℕ} (B : Matrix (FormIdx n k) (FormIdx n k) ℝ) :
    L2Form n k →L[ℝ] L2Form n k :=
  LinearMap.mkContinuous
    { toFun := fun ω => WithLp.toLp 2 fun I => ∑ J : FormIdx n k, B I J • ω.ofLp J
      map_add' := fun ω η => WithLp.ofLp_injective 2 (funext fun I => by
        change ∑ J : FormIdx n k, B I J • (ω.ofLp J + η.ofLp J) =
          (∑ J, B I J • ω.ofLp J) + (∑ J, B I J • η.ofLp J)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun J _ => smul_add _ _ _)
      map_smul' := fun r ω => WithLp.ofLp_injective 2 (funext fun I => by
        change ∑ J : FormIdx n k, B I J • (r • ω.ofLp J) = r • ∑ J, B I J • ω.ofLp J
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun J _ => smul_comm _ _ _) }
    (Real.sqrt (∑ I : FormIdx n k, ∑ J : FormIdx n k, (B I J) ^ 2)) fun ω => by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg ω))
      have hsqB : (Real.sqrt (∑ I : FormIdx n k, ∑ J : FormIdx n k, (B I J) ^ 2)) ^ 2 =
          ∑ I : FormIdx n k, ∑ J : FormIdx n k, (B I J) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [sobolevForm_norm_sq_eq_sum, mul_pow, hsqB,
        sobolevForm_norm_sq_eq_sum ω, Finset.sum_mul]
      refine Finset.sum_le_sum fun I _ => ?_
      change ‖∑ J : FormIdx n k, B I J • ω.ofLp J‖ ^ 2 ≤ _
      have h1 : ‖∑ J : FormIdx n k, B I J • ω.ofLp J‖ ≤ ∑ J : FormIdx n k, |B I J| * ‖ω.ofLp J‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => by
          rw [norm_smul, Real.norm_eq_abs])
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
        (f := fun J : FormIdx n k => |B I J|) (g := fun J => ‖ω.ofLp J‖)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (h1.trans hcs) 2
      simpa only [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_abs]
        using hsq

theorem matMulConstFormCLM_coeff {n k : ℕ} (B : Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (ω : L2Form n k) (I : FormIdx n k) (m : Freq n) :
    ((matMulConstFormCLM B ω).ofLp I).coeff m =
      ∑ J : FormIdx n k, (B I J : ℂ) * (ω.ofLp J).coeff m := by
  have heq : (matMulConstFormCLM B ω).ofLp I = ∑ J : FormIdx n k, B I J • ω.ofLp J := rfl
  rw [heq, coeff_finset_sum]
  exact Finset.sum_congr rfl fun J _ => SobolevScalar.smul_coeff _ _ _

private theorem summable_inner_coord {n k : ℕ} (B : Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (ω : L2Form n k) (I : FormIdx n k) :
    Summable (fun m : Freq n =>
      ((ω.ofLp I).coeff m * starRingEnd ℂ (((matMulConstFormCLM B ω).ofLp I).coeff m)).re) := by
  have h1 : Summable (fun m : Freq n => ‖(ω.ofLp I).coeff m‖ ^ 2) := by
    simpa [sobolevWeight_zero] using (ω.ofLp I).summable_weighted_norm_sq
  have h2 : Summable (fun m : Freq n => ‖((matMulConstFormCLM B ω).ofLp I).coeff m‖ ^ 2) := by
    simpa [sobolevWeight_zero] using ((matMulConstFormCLM B ω).ofLp I).summable_weighted_norm_sq
  exact Summable.of_norm_bounded
    (g := fun m => (1 / 2 : ℝ) * (‖(ω.ofLp I).coeff m‖ ^ 2 +
      ‖((matMulConstFormCLM B ω).ofLp I).coeff m‖ ^ 2))
    ((h1.add h2).mul_left _)
    fun m => by
      rw [Real.norm_eq_abs]
      calc |((ω.ofLp I).coeff m *
              starRingEnd ℂ (((matMulConstFormCLM B ω).ofLp I).coeff m)).re|
          ≤ ‖(ω.ofLp I).coeff m *
              starRingEnd ℂ (((matMulConstFormCLM B ω).ofLp I).coeff m)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖(ω.ofLp I).coeff m‖ * ‖((matMulConstFormCLM B ω).ofLp I).coeff m‖ := by
            rw [norm_mul, Complex.norm_conj]
        _ ≤ (1 / 2 : ℝ) * (‖(ω.ofLp I).coeff m‖ ^ 2 +
              ‖((matMulConstFormCLM B ω).ofLp I).coeff m‖ ^ 2) := by
            nlinarith [sq_nonneg (‖(ω.ofLp I).coeff m‖ -
              ‖((matMulConstFormCLM B ω).ofLp I).coeff m‖)]

theorem matQuadC_bounds_of_real {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) {lo hi : ℝ}
    (hreal : ∀ v : ι → ℝ, lo * ∑ i : ι, (v i) ^ 2 ≤ dotProduct v (M.mulVec v) ∧
      dotProduct v (M.mulVec v) ≤ hi * ∑ i : ι, (v i) ^ 2)
    (z : ι → ℂ) :
    lo * ∑ i : ι, ‖z i‖ ^ 2 ≤ matQuadC M z ∧ matQuadC M z ≤ hi * ∑ i : ι, ‖z i‖ ^ 2 := by
  let u : ι → ℝ := fun i => (z i).re
  let v : ι → ℝ := fun i => (z i).im
  have _ := hM
  have hquad : matQuadC M z = dotProduct u (M.mulVec u) + dotProduct v (M.mulVec v) := by
    have hre : matQuadC M z =
        ∑ i : ι, ∑ j : ι, M i j * (u i * u j + v i * v j) := by
      simp only [matQuadC, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [u, v, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hre]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm : ∑ i : ι, ‖z i‖ ^ 2 = (∑ i : ι, (u i) ^ 2) + (∑ i : ι, (v i) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hquad, hnorm]
  exact ⟨by linarith [(hreal u).1, (hreal v).1], by linarith [(hreal u).2, (hreal v).2]⟩

private theorem matQuadC_eq_re_inner {n k : ℕ} (B : Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (ω : L2Form n k) (m : Freq n) :
    ∑ I : FormIdx n k,
      ((ω.ofLp I).coeff m * starRingEnd ℂ (((matMulConstFormCLM B ω).ofLp I).coeff m)).re =
    matQuadC B (fun I => (ω.ofLp I).coeff m) := by
  simp only [matQuadC, matMulConstFormCLM_coeff, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem summable_matQuadC {n k : ℕ} (B : Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (ω : L2Form n k) :
    Summable (fun m : Freq n => matQuadC B (fun I => (ω.ofLp I).coeff m)) :=
  (summable_sum fun I _ => summable_inner_coord B ω I).congr (matQuadC_eq_re_inner B ω)

theorem matMulConstFormCLM_inner_eq_tsum {n k : ℕ} (B : Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (ω : L2Form n k) :
    ⟪matMulConstFormCLM B ω, ω⟫ =
      ∑' m : Freq n, matQuadC B (fun I => (ω.ofLp I).coeff m) := by
  rw [real_inner_comm, sobolevForm_inner_eq_sum]
  simp_rw [l2Scalar_inner_eq_tsum]
  rw [← Summable.tsum_finsetSum (fun I _ => summable_inner_coord B ω I)]
  exact tsum_congr (matQuadC_eq_re_inner B ω)

theorem matMulConst_quad_bounds {n k : ℕ} (B : Matrix (FormIdx n k) (FormIdx n k) ℝ)
    {lo hi : ℝ}
    (hpt : ∀ v : FormIdx n k → ℂ,
      lo * (∑ I : FormIdx n k, ‖v I‖ ^ 2) ≤ matQuadC B v ∧
        matQuadC B v ≤ hi * (∑ I : FormIdx n k, ‖v I‖ ^ 2))
    (ω : L2Form n k) :
    lo * ‖ω‖ ^ 2 ≤ ⟪matMulConstFormCLM B ω, ω⟫ ∧
      ⟪matMulConstFormCLM B ω, ω⟫ ≤ hi * ‖ω‖ ^ 2 := by
  have hs_n : Summable (fun m : Freq n => ∑ I : FormIdx n k, ‖(ω.ofLp I).coeff m‖ ^ 2) :=
    summable_sum fun I _ => by simpa [sobolevWeight_zero] using (ω.ofLp I).summable_weighted_norm_sq
  have hnorm_eq : ∑' m : Freq n, ∑ I : FormIdx n k, ‖(ω.ofLp I).coeff m‖ ^ 2 = ‖ω‖ ^ 2 := by
    have hsi : ∀ I : FormIdx n k, Summable (fun m : Freq n => ‖(ω.ofLp I).coeff m‖ ^ 2) :=
      fun I => by simpa [sobolevWeight_zero] using (ω.ofLp I).summable_weighted_norm_sq
    rw [Summable.tsum_finsetSum (s := Finset.univ) (fun I _ => hsi I)]
    simp [sobolevForm_norm_sq_eq_sum, SobolevScalar.norm_sq_eq_tsum, sobolevWeight_zero]
  rw [matMulConstFormCLM_inner_eq_tsum]
  constructor
  · have h := (hs_n.mul_left lo).tsum_le_tsum (fun m => (hpt _).1) (summable_matQuadC B ω)
    rwa [tsum_mul_left, hnorm_eq] at h
  · have h := (summable_matQuadC B ω).tsum_le_tsum (fun m => (hpt _).2) (hs_n.mul_left hi)
    rwa [tsum_mul_left, hnorm_eq] at h

theorem matQuadC_smul_unit {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (c : ι → ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) :
    matQuadC M (fun i => z * c i) = matQuadC M c := by
  simp only [matQuadC]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hzz : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have : starRingEnd ℂ (z * c i) * (z * c j) = starRingEnd ℂ (c i) * c j := by
    rw [map_mul, show starRingEnd ℂ z * starRingEnd ℂ (c i) * (z * c j) =
      (starRingEnd ℂ z * z) * (starRingEnd ℂ (c i) * c j) by ring, hzz, one_mul]
  calc starRingEnd ℂ (z * c i) * (M i j : ℂ) * (z * c j)
      = (M i j : ℂ) * (starRingEnd ℂ (z * c i) * (z * c j)) := by ring
    _ = (M i j : ℂ) * (starRingEnd ℂ (c i) * c j) := by rw [this]
    _ = starRingEnd ℂ (c i) * (M i j : ℂ) * c j := by ring

private theorem matQuadC_smul_real_I {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (c : ι → ℂ) (r : ℝ) :
    matQuadC M (fun i => (r : ℂ) * Complex.I * c i) = r ^ 2 * matQuadC M c := by
  simp only [matQuadC, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : starRingEnd ℂ ((r : ℂ) * Complex.I * c i) * ((r : ℂ) * Complex.I * c j) =
      ((r ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (c i) * c j) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_pow]
    calc (r : ℂ) * (-Complex.I) * starRingEnd ℂ (c i) * ((r : ℂ) * Complex.I * c j)
        = (r : ℂ) ^ 2 * (-(Complex.I * Complex.I)) * (starRingEnd ℂ (c i) * c j) := by ring
      _ = (r : ℂ) ^ 2 * (starRingEnd ℂ (c i) * c j) := by rw [Complex.I_mul_I]; ring
  calc (starRingEnd ℂ ((r : ℂ) * Complex.I * c i) * (M i j : ℂ) *
          ((r : ℂ) * Complex.I * c j)).re
      = ((M i j : ℂ) * (starRingEnd ℂ ((r : ℂ) * Complex.I * c i) *
          ((r : ℂ) * Complex.I * c j))).re := by congr 1; ring
    _ = (((r ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (c i) * (M i j : ℂ) * c j)).re := by
          rw [h1]; congr 1; ring
    _ = r ^ 2 * (starRingEnd ℂ (c i) * (M i j : ℂ) * c j).re := Complex.re_ofReal_mul _ _

private theorem matQuadC_flatD_eq {n k : ℕ} (M : Matrix (FormIdx n (k + 1)) (FormIdx n (k + 1)) ℝ)
    (v : SobolevForm n k 1) (ξ : Freq n) :
    matQuadC M (fun J => ((flatD n k 0 1 (by norm_num) v).ofLp J).coeff ξ) =
      matQuadC M (wedgeSym (fun j => 2 * Real.pi * (ξ j : ℝ)) (fun I => (v.ofLp I).coeff ξ)) := by
  have hwd : (fun J => ((flatD n k 0 1 (by norm_num) v).ofLp J).coeff ξ) =
      fun J => Complex.I * wedgeSym (fun j => 2 * Real.pi * (ξ j : ℝ))
        (fun I => (v.ofLp I).coeff ξ) J := funext fun J => by
    rw [← flatDOp_apply_embed v, flatDOp_apply_coeff, flatDSymbol, wedgeSym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, flatFormEmbed_apply, sobolevEmbed_coeff]; ring
    · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]
  rw [hwd]; exact matQuadC_smul_unit _ _ Complex.I Complex.norm_I

private theorem frozen_clifford_lhs_eq {n k : ℕ} (g : LipschitzMetric n)
    (x₀ : Fin n → ℝ) (v : SobolevForm n k 1) (ξ : Freq n) :
    g.C₀⁻¹ * ∑ j : Fin n, matQuadC (metricWeightMatrix k (g.g x₀))
        (fun I => (partialDeriv n j 0 1 (by norm_num) (v.ofLp I)).coeff ξ) =
    g.C₀⁻¹ * (∑ j : Fin n, (2 * Real.pi * (ξ j : ℝ)) ^ 2) *
      matQuadC (metricWeightMatrix k (g.g x₀)) (fun I => (v.ofLp I).coeff ξ) := by
  rw [mul_assoc]; congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfn : (fun I => (partialDeriv n j 0 1 (by norm_num) (v.ofLp I)).coeff ξ) =
      fun I => ((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * (v.ofLp I).coeff ξ :=
    funext fun I => partialDeriv_coeff n j 0 1 (by norm_num) (v.ofLp I) ξ
  rw [hfn, matQuadC_smul_real_I]

/-- Frozen-metric `H¹` Clifford lower bound at degree `0`. -/
theorem frozen_clifford_H1_zero {n : ℕ} (g : LipschitzMetric n)
    (x₀ : Fin n → ℝ) (v : SobolevForm n 0 1) :
    g.C₀⁻¹ * (∑ j : Fin n, ⟪matMulConstFormCLM (metricWeightMatrix 0 (g.g x₀))
        (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)),
        WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)⟫) ≤
      ⟪matMulConstFormCLM (metricWeightMatrix 1 (g.g x₀))
          (flatD n 0 0 1 (by norm_num) v),
        flatD n 0 0 1 (by norm_num) v⟫ := by
  let dj : Fin n → L2Form n 0 := fun j =>
    WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)
  have hs_j : ∀ j : Fin n, Summable (fun ξ : Freq n =>
      matQuadC (metricWeightMatrix 0 (g.g x₀)) (fun I => ((dj j).ofLp I).coeff ξ)) :=
    fun j => summable_matQuadC (metricWeightMatrix 0 (g.g x₀)) (dj j)
  have hs_d := summable_matQuadC (metricWeightMatrix 1 (g.g x₀)) (flatD n 0 0 1 (by norm_num) v)
  have hlhs : g.C₀⁻¹ * (∑ j : Fin n,
        ⟪matMulConstFormCLM (metricWeightMatrix 0 (g.g x₀)) (dj j), dj j⟫) =
      ∑' ξ : Freq n, g.C₀⁻¹ * ∑ j : Fin n,
        matQuadC (metricWeightMatrix 0 (g.g x₀)) (fun I => ((dj j).ofLp I).coeff ξ) := by
    simp_rw [matMulConstFormCLM_inner_eq_tsum]
    rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => hs_j j), ← tsum_mul_left]
  have hrhs : ⟪matMulConstFormCLM (metricWeightMatrix 1 (g.g x₀))
        (flatD n 0 0 1 (by norm_num) v), flatD n 0 0 1 (by norm_num) v⟫ =
      ∑' ξ : Freq n, matQuadC (metricWeightMatrix 1 (g.g x₀))
        (fun J => ((flatD n 0 0 1 (by norm_num) v).ofLp J).coeff ξ) :=
    matMulConstFormCLM_inner_eq_tsum _ _
  change g.C₀⁻¹ * (∑ j : Fin n,
    ⟪matMulConstFormCLM (metricWeightMatrix 0 (g.g x₀)) (dj j), dj j⟫) ≤ _
  rw [hlhs, hrhs]
  refine ((summable_sum fun j _ => hs_j j).mul_left g.C₀⁻¹).tsum_le_tsum (fun ξ => ?_) hs_d
  have hlb := constMetric_clifford_lower_bound (g.toRoughMetric.isSpectralBounded x₀)
    (fun j => 2 * Real.pi * (ξ j : ℝ)) (fun I => (v.ofLp I).coeff ξ)
  simp only [add_zero] at hlb
  rw [show (fun j : Fin n =>
      matQuadC (metricWeightMatrix 0 (g.g x₀)) (fun I => ((dj j).ofLp I).coeff ξ)) =
      fun j => matQuadC (metricWeightMatrix 0 (g.g x₀))
        (fun I => (partialDeriv n j 0 1 (by norm_num) (v.ofLp I)).coeff ξ) from rfl,
    frozen_clifford_lhs_eq g x₀ v ξ, matQuadC_flatD_eq]
  exact hlb

/-- Frozen-metric `H¹` Clifford lower bound at degree `k' + 1`. -/
theorem frozen_clifford_H1_succ {n k' : ℕ} (g : LipschitzMetric n)
    (x₀ : Fin n → ℝ) (v : SobolevForm n (k' + 1) 1) :
    let w : SobolevForm n (k' + 1) 1 := WithLp.toLp 2 fun J =>
      ∑ L : FormIdx n (k' + 1), metricWeightMatrix (k' + 1) (g.g x₀) J L • v.ofLp L
    g.C₀⁻¹ * (∑ j : Fin n, ⟪matMulConstFormCLM (metricWeightMatrix (k' + 1) (g.g x₀))
        (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)),
        WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)⟫) ≤
      ⟪matMulConstFormCLM (metricWeightMatrix (k' + 2) (g.g x₀))
          (flatD n (k' + 1) 0 1 (by norm_num) v),
        flatD n (k' + 1) 0 1 (by norm_num) v⟫ +
      ⟪matMulConstFormCLM (metricWeightInvMatrix k' (g.g x₀))
          (flatCodiff n k' 0 1 (by norm_num) w),
        flatCodiff n k' 0 1 (by norm_num) w⟫ := by
  intro w
  let dj : Fin n → L2Form n (k' + 1) := fun j =>
    WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)
  have hs_j : ∀ j : Fin n, Summable (fun ξ : Freq n =>
      matQuadC (metricWeightMatrix (k' + 1) (g.g x₀)) (fun I => ((dj j).ofLp I).coeff ξ)) :=
    fun j => summable_matQuadC (metricWeightMatrix (k' + 1) (g.g x₀)) (dj j)
  have hs_d := summable_matQuadC (metricWeightMatrix (k' + 2) (g.g x₀))
    (flatD n (k' + 1) 0 1 (by norm_num) v)
  have hs_c := summable_matQuadC (metricWeightInvMatrix k' (g.g x₀))
    (flatCodiff n k' 0 1 (by norm_num) w)
  have hlhs : g.C₀⁻¹ * (∑ j : Fin n,
        ⟪matMulConstFormCLM (metricWeightMatrix (k' + 1) (g.g x₀)) (dj j), dj j⟫) =
      ∑' ξ : Freq n, g.C₀⁻¹ * ∑ j : Fin n,
        matQuadC (metricWeightMatrix (k' + 1) (g.g x₀)) (fun I => ((dj j).ofLp I).coeff ξ) := by
    simp_rw [matMulConstFormCLM_inner_eq_tsum]
    rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => hs_j j), ← tsum_mul_left]
  have hrhs : ⟪matMulConstFormCLM (metricWeightMatrix (k' + 2) (g.g x₀))
          (flatD n (k' + 1) 0 1 (by norm_num) v),
        flatD n (k' + 1) 0 1 (by norm_num) v⟫ +
      ⟪matMulConstFormCLM (metricWeightInvMatrix k' (g.g x₀))
          (flatCodiff n k' 0 1 (by norm_num) w),
        flatCodiff n k' 0 1 (by norm_num) w⟫ =
      ∑' ξ : Freq n, (matQuadC (metricWeightMatrix (k' + 2) (g.g x₀))
          (fun J => ((flatD n (k' + 1) 0 1 (by norm_num) v).ofLp J).coeff ξ) +
        matQuadC (metricWeightInvMatrix k' (g.g x₀))
          (fun I => ((flatCodiff n k' 0 1 (by norm_num) w).ofLp I).coeff ξ)) := by
    rw [matMulConstFormCLM_inner_eq_tsum, matMulConstFormCLM_inner_eq_tsum, ← hs_d.tsum_add hs_c]
  change g.C₀⁻¹ * (∑ j : Fin n,
    ⟪matMulConstFormCLM (metricWeightMatrix (k' + 1) (g.g x₀)) (dj j), dj j⟫) ≤ _
  rw [hlhs, hrhs]
  refine ((summable_sum fun j _ => hs_j j).mul_left g.C₀⁻¹).tsum_le_tsum
    (fun ξ => ?_) (hs_d.add hs_c)
  have hlb := constMetric_clifford_lower_bound (g.toRoughMetric.isSpectralBounded x₀)
    (fun j => 2 * Real.pi * (ξ j : ℝ)) (fun I => (v.ofLp I).coeff ξ)
  have hrhs2 : matQuadC (metricWeightInvMatrix k' (g.g x₀))
        (fun I => ((flatCodiff n k' 0 1 (by norm_num) w).ofLp I).coeff ξ) =
      matQuadC (metricWeightInvMatrix k' (g.g x₀))
        (interiorSym (fun j => 2 * Real.pi * (ξ j : ℝ))
          (fun J => ∑ L, (metricWeightMatrix (k' + 1) (g.g x₀) J L : ℂ) *
            (v.ofLp L).coeff ξ)) := by
    have hcd : (fun I => ((flatCodiff n k' 0 1 (by norm_num) w).ofLp I).coeff ξ) =
        fun I => (-Complex.I) * interiorSym (fun j => 2 * Real.pi * (ξ j : ℝ))
          (fun J => ∑ L, (metricWeightMatrix (k' + 1) (g.g x₀) J L : ℂ) *
            (v.ofLp L).coeff ξ) I := funext fun I => by
      rw [← flatDOp_adjoint_apply_embed w, flatDOp_adjoint_apply_coeff, flatCodiffSymbol,
        interiorSym, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ I.val
      · rw [dite_eq_left hj, dite_eq_left hj, flatFormEmbed_apply, sobolevEmbed_coeff]
        change ((-wedgeSign j I.val * (2 * Real.pi * (ξ j : ℝ)) : ℝ) : ℂ) * Complex.I *
          (∑ L : FormIdx n (k' + 1),
            metricWeightMatrix (k' + 1) (g.g x₀) (insertIdx I j hj) L • v.ofLp L).coeff ξ = _
        rw [coeff_finset_sum]
        simp_rw [SobolevScalar.smul_coeff]
        push_cast; ring
      · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]
    rw [hcd]; exact matQuadC_smul_unit _ _ (-Complex.I) (by simp)
  rw [show (fun j : Fin n =>
      matQuadC (metricWeightMatrix (k' + 1) (g.g x₀)) (fun I => ((dj j).ofLp I).coeff ξ)) =
      fun j => matQuadC (metricWeightMatrix (k' + 1) (g.g x₀))
        (fun I => (partialDeriv n j 0 1 (by norm_num) (v.ofLp I)).coeff ξ) from rfl,
    frozen_clifford_lhs_eq g x₀ v ξ, matQuadC_flatD_eq, hrhs2]
  exact hlb

end BotgeAnalysis2Lean.Curved
