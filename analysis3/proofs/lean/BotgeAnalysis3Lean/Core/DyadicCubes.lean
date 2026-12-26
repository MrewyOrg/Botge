/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.TorusGeometry
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Dyadic Cubes and Periodic Calderón–Zygmund Decomposition on `𝕋ⁿ`

Constructs the dyadic cube hierarchy `𝒬_k` on `𝕋ⁿ = UnitAddTorus (Fin n) ≅ [0, 1)ⁿ`, the dyadic
maximal function and dyadic Lebesgue differentiation theorem, and the periodic Calderón–Zygmund
stopping-cube decomposition (Theorem 0.4, Part 1):

* `torusCoords`: canonical coordinate map `𝕋ⁿ → [0, 1)ⁿ` via `AddCircle.equivIco 1 0`.
* `DyadicCube n`: generation `k : ℕ` and grid index `idx : Fin n → Fin (2 ^ k)`, with
  `sideLength = 2^{-k}`, Haar measure `2^{-kn}`, `center`, `halfDiam = √n 2^{-k-1}`, `parent`,
  and `dyadicCubeOf k x`.
* `dyadicMaximal`, `volume_dyadicMaximal_gt_le`, `dyadic_lebesgue_differentiation`: weak-type
  `(1, 1)` bound with constant `1` and a.e. dyadic differentiation for `f ∈ L¹(𝕋ⁿ)`.
* `IsCZCube`, `czGood`, `czBad`, `calderon_zygmund_decomposition`: stopping-cube decomposition
  `f = g + ∑_j b_j` at height `λ > ‖f‖_{L¹}` satisfying `‖g‖_{L^∞} ≤ 2^n λ`,
  `‖g‖_{L¹} ≤ ‖f‖_{L¹}`, `supp b_j ⊆ Q_j`, `∫_{Q_j} b_j = 0`, `‖b_j‖_{L¹} ≤ 2^{n+1} λ μ(Q_j)`,
  and `∑_j μ(Q_j) ≤ λ⁻¹ ‖f‖_{L¹}`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set

namespace BotgeAnalysis3Lean.Core

/-! ### Coordinate identification `𝕋ⁿ ≅ [0, 1)ⁿ` -/

/-- Canonical coordinate map `𝕋ⁿ → [0, 1)ⁿ` induced by `AddCircle.equivIco 1 0`. -/
def torusCoords {n : ℕ} (x : UnitAddTorus (Fin n)) (i : Fin n) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 (x i)).1

theorem torusCoords_mem_Ico {n : ℕ} (x : UnitAddTorus (Fin n)) (i : Fin n) :
    torusCoords x i ∈ Set.Ico (0 : ℝ) 1 := by
  simpa [torusCoords] using (AddCircle.equivIco (1 : ℝ) 0 (x i)).2

theorem torusCoords_nonneg {n : ℕ} (x : UnitAddTorus (Fin n)) (i : Fin n) :
    0 ≤ torusCoords x i :=
  (torusCoords_mem_Ico x i).1

theorem torusCoords_lt_one {n : ℕ} (x : UnitAddTorus (Fin n)) (i : Fin n) :
    torusCoords x i < 1 :=
  (torusCoords_mem_Ico x i).2

theorem torusProj_torusCoords {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusProj (torusCoords x) = x := by
  ext i
  exact AddCircle.coe_equivIco

theorem torusCoords_torusProj {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, v i ∈ Set.Ico (0 : ℝ) 1) (i : Fin n) :
    torusCoords (torusProj v) i = v i := by
  simpa [torusCoords, torusProj] using
    AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ)) (y := v i) (by simpa using hv i)

private theorem equivIco_val_eq_ite (t : UnitAddCircle) :
    (AddCircle.equivIco (1 : ℝ) 0 t).1 =
      if (AddCircle.equivIoc (1 : ℝ) 0 t).1 = 1 then 0
      else (AddCircle.equivIoc (1 : ℝ) 0 t).1 := by
  set y : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 t).1
  have hy : y ∈ Set.Ioc (0 : ℝ) 1 := by simpa [y] using (AddCircle.equivIoc (1 : ℝ) 0 t).2
  have ht : (y : UnitAddCircle) = t := AddCircle.coe_equivIoc
  by_cases h1 : y = 1
  · simp only [y, h1, ↓reduceIte]
    have ht0 : t = (0 : UnitAddCircle) := by
      rw [← ht, h1]
      exact AddCircle.coe_period (1 : ℝ)
    rw [ht0]
    have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by norm_num
    simpa using AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ)) h0
  · simp only [y, h1, ↓reduceIte]
    have hmem : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy.1.le, by
      simpa using lt_of_le_of_ne hy.2 h1⟩
    have hcoe : (AddCircle.equivIco (1 : ℝ) 0 (y : UnitAddCircle)).1 = y :=
      AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ)) hmem
    rw [← ht]
    exact hcoe.trans (by rw [ht])

theorem measurable_torusCoords_coord {n : ℕ} (i : Fin n) :
    Measurable (fun x : UnitAddTorus (Fin n) => torusCoords x i) := by
  have h1 : Measurable (fun t : UnitAddCircle => (AddCircle.equivIoc (1 : ℝ) 0 t).1) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable
  have h2 : Measurable (fun t : UnitAddCircle => (AddCircle.equivIco (1 : ℝ) 0 t).1) := by
    have hfun : (fun t : UnitAddCircle => (AddCircle.equivIco (1 : ℝ) 0 t).1) =
        fun t => if (AddCircle.equivIoc (1 : ℝ) 0 t).1 = 1 then 0
          else (AddCircle.equivIoc (1 : ℝ) 0 t).1 :=
      funext equivIco_val_eq_ite
    rw [hfun]
    exact Measurable.ite (measurableSet_eq_fun h1 measurable_const) measurable_const h1
  exact h2.comp (measurable_pi_apply i)

theorem volume_torusCoords_box {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 1) :
    volume {x : UnitAddTorus (Fin n) | ∀ i : Fin n, torusCoords x i ∈ Set.Ico (l i) (u i)} =
      ∏ i : Fin n, ENNReal.ofReal (u i - l i) := by
  let S : Set (UnitAddTorus (Fin n)) :=
    {x | ∀ i : Fin n, torusCoords x i ∈ Set.Ico (l i) (u i)}
  have hmeasS : MeasurableSet S := by
    have hEq : S = ⋂ i : Fin n, (fun x : UnitAddTorus (Fin n) => torusCoords x i) ⁻¹'
        Set.Ico (l i) (u i) := by
      ext x; simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_torusCoords_coord i)
  let a : Fin n → ℝ := fun _ => 0
  let I : Set (Fin n → ℝ) := Set.univ.pi fun i : Fin n => Set.Ioc (a i) (a i + 1)
  let B : Set (Fin n → ℝ) := Set.univ.pi fun i => Set.Ioo (l i) (u i)
  let B' : Set (Fin n → ℝ) := Set.univ.pi fun i => Set.Ico (l i) (u i)
  let O : Set (Fin n → ℝ) := Set.univ.pi fun i => Set.Ioo (0 : ℝ) 1
  rw [volume_torus_eq_preimage_Ioc a hmeasS]
  have hB_sub : B ⊆ I ∩ (torusProj ⁻¹' S) := by
    intro v hv
    have hvIco : ∀ i, v i ∈ Set.Ico (0 : ℝ) 1 := fun i =>
      ⟨le_trans (hlu i).1 (hv i (Set.mem_univ i)).1.le,
       lt_of_lt_of_le (hv i (Set.mem_univ i)).2 (hlu i).2.2⟩
    refine ⟨fun i _ => ?_, fun i => ?_⟩
    · simp only [a, zero_add]
      exact ⟨lt_of_le_of_lt (hlu i).1 (hv i (Set.mem_univ i)).1,
        le_trans (hv i (Set.mem_univ i)).2.le (hlu i).2.2⟩
    · rw [torusCoords_torusProj hvIco i]
      exact Set.Ioo_subset_Ico_self (hv i (Set.mem_univ i))
  have hnull : volume (I \ O) = 0 := by
    have hsub : I \ O ⊆ ⋃ i : Fin n, {v : Fin n → ℝ | v i = 1} := by
      intro v ⟨hvI, hvO⟩
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
      apply hvO
      intro i _
      have hi : v i ∈ Set.Ioc (0 : ℝ) 1 := by simpa [I, a] using hvI i (Set.mem_univ i)
      exact ⟨hi.1, lt_of_le_of_ne hi.2 (hnot i)⟩
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]
    intro i
    have hEq : {v : Fin n → ℝ | v i = 1} =
        Set.univ.pi (Function.update (fun _ : Fin n => (Set.univ : Set ℝ)) i {1}) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hv j
        by_cases hj : j = i
        · subst hj; simpa using hv
        · simp [hj]
      · intro hv
        simpa using hv i
    rw [hEq, volume_pi_pi, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp
  have hupper : I ∩ (torusProj ⁻¹' S) ⊆ B' ∪ (I \ O) := by
    intro v ⟨hvI, hvS⟩
    by_cases hvO : v ∈ O
    · left
      intro i _
      have hvIco : ∀ j, v j ∈ Set.Ico (0 : ℝ) 1 := fun j =>
        Set.Ioo_subset_Ico_self (hvO j (Set.mem_univ j))
      have hi := hvS i
      rwa [torusCoords_torusProj hvIco i] at hi
    · exact Or.inr ⟨hvI, hvO⟩
  have hvolB : volume B = ∏ i : Fin n, ENNReal.ofReal (u i - l i) := by
    rw [volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ => Real.volume_Ioo
  have hvolB' : volume B' = ∏ i : Fin n, ENNReal.ofReal (u i - l i) := by
    rw [volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ => Real.volume_Ico
  refine le_antisymm ?_ (hvolB.symm.trans_le (measure_mono hB_sub))
  calc volume (I ∩ (torusProj ⁻¹' S))
      ≤ volume (B' ∪ (I \ O)) := measure_mono hupper
    _ ≤ volume B' + volume (I \ O) := measure_union_le _ _
    _ = ∏ i : Fin n, ENNReal.ofReal (u i - l i) := by rw [hvolB', hnull, add_zero]

/-! ### Dyadic cubes `𝒬_k` on `𝕋ⁿ` -/

/-- A dyadic cube in `𝕋ⁿ` of generation `level : ℕ` (side length `2^{-level}`) and
grid coordinate `idx : Fin n → Fin (2 ^ level)`. -/
structure DyadicCube (n : ℕ) where
  /-- Generation `k ≥ 0`. -/
  level : ℕ
  /-- Grid index `m ∈ {0, ..., 2^k - 1}ⁿ`. -/
  idx : Fin n → Fin (2 ^ level)
  deriving DecidableEq

namespace DyadicCube

/-- Side length `2^{-k}` of a dyadic cube of generation `k`. -/
def sideLength {n : ℕ} (Q : DyadicCube n) : ℝ :=
  (2 : ℝ)⁻¹ ^ Q.level

theorem sideLength_pos {n : ℕ} (Q : DyadicCube n) : 0 < Q.sideLength :=
  pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) Q.level

theorem sideLength_le_one {n : ℕ} (Q : DyadicCube n) : Q.sideLength ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- Underlying half-open dyadic cube subset of `𝕋ⁿ`. -/
def toSet {n : ℕ} (Q : DyadicCube n) : Set (UnitAddTorus (Fin n)) :=
  {x | ∀ i : Fin n,
    torusCoords x i ∈ Set.Ico
      ((Q.idx i : ℕ) * Q.sideLength) (((Q.idx i : ℕ) + 1) * Q.sideLength)}

/-- Geometric center of a dyadic cube in `𝕋ⁿ`. -/
def center {n : ℕ} (Q : DyadicCube n) : UnitAddTorus (Fin n) :=
  torusProj fun i => (((Q.idx i : ℕ) : ℝ) + 1 / 2) * Q.sideLength

/-- Half the Euclidean diameter of a dyadic cube: `r_Q = √n * 2^{-k-1}`. -/
def halfDiam {n : ℕ} (Q : DyadicCube n) : ℝ :=
  Real.sqrt n * Q.sideLength / 2

theorem halfDiam_nonneg {n : ℕ} (Q : DyadicCube n) : 0 ≤ Q.halfDiam :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg n) Q.sideLength_pos.le) (by norm_num)

/-- The unique generation-`0` root cube covering all of `𝕋ⁿ`. -/
def root (n : ℕ) : DyadicCube n :=
  ⟨0, fun _ => ⟨0, by norm_num⟩⟩

@[simp]
theorem root_toSet (n : ℕ) : (root n).toSet = Set.univ := by
  ext x
  simp only [toSet, root, sideLength, pow_zero, Nat.cast_zero, zero_mul, zero_add,
    one_mul, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact fun i => torusCoords_mem_Ico x i

/-- Parent cube in generation `k - 1` (or `root n` if already at generation `0`). -/
def parent {n : ℕ} (Q : DyadicCube n) : DyadicCube n :=
  match Q with
  | ⟨0, _⟩ => root n
  | ⟨k + 1, idx⟩ =>
    ⟨k, fun i => ⟨(idx i : ℕ) / 2,
      Nat.div_lt_of_lt_mul ((idx i).2.trans_eq (pow_succ' 2 k))⟩⟩

theorem parent_level {n : ℕ} {Q : DyadicCube n} (hQ : 0 < Q.level) :
    Q.parent.level = Q.level - 1 := by
  rcases Q with ⟨k, idx⟩
  cases k with
  | zero => exact (Nat.not_lt_zero 0 hQ).elim
  | succ k => rfl

theorem subset_parent {n : ℕ} (Q : DyadicCube n) : Q.toSet ⊆ Q.parent.toSet := by
  rcases Q with ⟨k, idx⟩
  cases k with
  | zero =>
    simp [parent]
  | succ k =>
    intro x hx i
    have hi := hx i
    simp only [parent, sideLength] at hi ⊢
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k / 2 := by
      rw [pow_succ]; ring
    rw [hpow] at hi
    have hdiv_le : (2 * ((idx i : ℕ) / 2) : ℕ) ≤ (idx i : ℕ) := Nat.mul_div_le _ 2
    have hlt_div : (idx i : ℕ) + 1 ≤ 2 * ((idx i : ℕ) / 2 + 1) := by omega
    have hdiv_le_r : (2 : ℝ) * (((idx i : ℕ) / 2 : ℕ) : ℝ) ≤ ((idx i : ℕ) : ℝ) := by
      exact_mod_cast hdiv_le
    have hlt_div_r : ((idx i : ℕ) : ℝ) + 1 ≤ (2 : ℝ) * ((((idx i : ℕ) / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt_div
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k
    constructor
    · calc (((idx i : ℕ) / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k
          = (2 * (((idx i : ℕ) / 2 : ℕ) : ℝ)) * ((2 : ℝ)⁻¹ ^ k / 2) := by ring
        _ ≤ ((idx i : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ k / 2) :=
            mul_le_mul_of_nonneg_right hdiv_le_r (by positivity)
        _ ≤ torusCoords x i := hi.1
    · calc torusCoords x i
          < (((idx i : ℕ) : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ k / 2) := hi.2
        _ ≤ (2 * ((((idx i : ℕ) / 2 : ℕ) : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ k / 2) :=
            mul_le_mul_of_nonneg_right hlt_div_r (by positivity)
        _ = ((((idx i : ℕ) / 2 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by ring

theorem measurableSet {n : ℕ} (Q : DyadicCube n) : MeasurableSet Q.toSet := by
  have hEq : Q.toSet = ⋂ i : Fin n, (fun x : UnitAddTorus (Fin n) => torusCoords x i) ⁻¹'
      Set.Ico ((Q.idx i : ℕ) * Q.sideLength) (((Q.idx i : ℕ) + 1) * Q.sideLength) := by
    ext x; simp [toSet]
  rw [hEq]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_torusCoords_coord i)

theorem volume_eq {n : ℕ} (Q : DyadicCube n) :
    volume Q.toSet = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (Q.level * n)) := by
  have hlu : ∀ i : Fin n,
      0 ≤ ((Q.idx i : ℕ) : ℝ) * Q.sideLength ∧
      ((Q.idx i : ℕ) : ℝ) * Q.sideLength ≤ (((Q.idx i : ℕ) : ℝ) + 1) * Q.sideLength ∧
      (((Q.idx i : ℕ) : ℝ) + 1) * Q.sideLength ≤ 1 := by
    intro i
    refine ⟨mul_nonneg (Nat.cast_nonneg _) Q.sideLength_pos.le,
      mul_le_mul_of_nonneg_right (by linarith) Q.sideLength_pos.le, ?_⟩
    have hlt : (Q.idx i : ℕ) + 1 ≤ 2 ^ Q.level := Nat.succ_le_of_lt (Q.idx i).2
    have hlt_r : ((Q.idx i : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ Q.level := by exact_mod_cast hlt
    calc (((Q.idx i : ℕ) : ℝ) + 1) * Q.sideLength
        ≤ (2 : ℝ) ^ Q.level * (2 : ℝ)⁻¹ ^ Q.level :=
          mul_le_mul_of_nonneg_right hlt_r Q.sideLength_pos.le
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hvol := volume_torusCoords_box
    (fun i => ((Q.idx i : ℕ) : ℝ) * Q.sideLength)
    (fun i => (((Q.idx i : ℕ) : ℝ) + 1) * Q.sideLength) hlu
  refine hvol.trans ?_
  have hsub : ∀ i : Fin n,
      (((Q.idx i : ℕ) : ℝ) + 1) * Q.sideLength - ((Q.idx i : ℕ) : ℝ) * Q.sideLength =
        Q.sideLength := fun _ => by ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow Q.sideLength_pos.le, sideLength, ← pow_mul]

theorem volume_real_eq {n : ℕ} (Q : DyadicCube n) :
    volume.real Q.toSet = (2 : ℝ)⁻¹ ^ (Q.level * n) := by
  rw [Measure.real, Q.volume_eq, ENNReal.toReal_ofReal (by positivity)]

theorem volume_pos {n : ℕ} (Q : DyadicCube n) : 0 < volume Q.toSet := by
  rw [Q.volume_eq]
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem volume_real_pos {n : ℕ} (Q : DyadicCube n) : 0 < volume.real Q.toSet := by
  rw [Q.volume_real_eq]
  positivity

theorem volume_real_parent {n : ℕ} {Q : DyadicCube n} (hQ : 0 < Q.level) :
    volume.real Q.parent.toSet = (2 : ℝ) ^ n * volume.real Q.toSet := by
  rw [Q.parent.volume_real_eq, Q.volume_real_eq, Q.parent_level hQ]
  have hlevel : Q.level = (Q.level - 1) + 1 := (Nat.sub_add_cancel hQ).symm
  conv_rhs => rw [hlevel, add_mul, one_mul, pow_add]
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ n), mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (by norm_num), one_pow, mul_one]

theorem dist_center_le {n : ℕ} {Q : DyadicCube n} {y : UnitAddTorus (Fin n)} (hy : y ∈ Q.toSet) :
    torusDist y Q.center ≤ Q.halfDiam := by
  rw [← torusProj_torusCoords y, center, torusDist_eq_iInf]
  have hbdd : BddBelow (Set.range fun k : Fin n → ℤ =>
      Real.sqrt (∑ i : Fin n,
        (torusCoords y i - (((Q.idx i : ℕ) : ℝ) + 1 / 2) * Q.sideLength + (k i : ℝ)) ^ 2)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine (ciInf_le hbdd (0 : Fin n → ℤ)).trans ?_
  have hsum : ∑ i : Fin n,
      (torusCoords y i - (((Q.idx i : ℕ) : ℝ) + 1 / 2) * Q.sideLength + ((0 : ℤ) : ℝ)) ^ 2 ≤
      (n : ℝ) * (Q.sideLength / 2) ^ 2 := by
    calc ∑ i : Fin n,
          (torusCoords y i - (((Q.idx i : ℕ) : ℝ) + 1 / 2) * Q.sideLength + ((0 : ℤ) : ℝ)) ^ 2
        ≤ ∑ _i : Fin n, (Q.sideLength / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hy i
          have hlo : -(Q.sideLength / 2) ≤
              torusCoords y i - (((Q.idx i : ℕ) : ℝ) + 1 / 2) * Q.sideLength := by
            linarith [hi.1]
          have hhi : torusCoords y i - (((Q.idx i : ℕ) : ℝ) + 1 / 2) * Q.sideLength ≤
              Q.sideLength / 2 := by
            linarith [hi.2]
          simpa using sq_le_sq' hlo hhi
      _ = (n : ℝ) * (Q.sideLength / 2) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n,
        (torusCoords y i - (((Q.idx i : ℕ) : ℝ) + 1 / 2) * Q.sideLength + ((0 : ℤ) : ℝ)) ^ 2)
      ≤ Real.sqrt ((n : ℝ) * (Q.sideLength / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * Real.sqrt ((Q.sideLength / 2) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Q.halfDiam := by
        have hpos : 0 ≤ Q.sideLength / 2 := div_nonneg Q.sideLength_pos.le (by norm_num)
        rw [Real.sqrt_sq hpos, halfDiam]
        ring

theorem dist_le_sideLength {n : ℕ} {Q : DyadicCube n} {x y : UnitAddTorus (Fin n)}
    (hx : x ∈ Q.toSet) (hy : y ∈ Q.toSet) :
    dist x y ≤ Q.sideLength := by
  rw [dist_pi_le_iff Q.sideLength_pos.le]
  intro i
  have hxi := hx i
  have hyi := hy i
  have h1 : x i = (torusCoords x i : UnitAddCircle) := congrFun (torusProj_torusCoords x).symm i
  have h2 : y i = (torusCoords y i : UnitAddCircle) := congrFun (torusProj_torusCoords y).symm i
  rw [h1, h2, dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  have hrl := round_le (torusCoords x i - torusCoords y i) 0
  simp only [Int.cast_zero, sub_zero] at hrl
  refine hrl.trans (abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩)

/-- Finite set of all `2^{kn}` dyadic cubes in generation `k`. -/
def generation (n k : ℕ) : Finset (DyadicCube n) :=
  (Finset.univ : Finset (Fin n → Fin (2 ^ k))).image fun idx => ⟨k, idx⟩

theorem card_generation (n k : ℕ) : (generation n k).card = 2 ^ (k * n) := by
  unfold generation
  rw [Finset.card_image_of_injective]
  · simp [pow_mul]
  · intro a b h
    cases h
    rfl

instance instCountable (n : ℕ) : Countable (DyadicCube n) :=
  Function.Injective.countable (f := fun Q : DyadicCube n =>
      (⟨Q.level, Q.idx⟩ : Σ k : ℕ, Fin n → Fin (2 ^ k))) fun a b h => by
    rcases a with ⟨ka, ia⟩
    rcases b with ⟨kb, ib⟩
    cases h
    rfl

end DyadicCube

/-- The unique dyadic cube of generation `k` containing `x : 𝕋ⁿ`. -/
def dyadicCubeOf {n : ℕ} (k : ℕ) (x : UnitAddTorus (Fin n)) : DyadicCube n :=
  ⟨k, fun i => ⟨Nat.floor (torusCoords x i * (2 : ℝ) ^ k), by
    have hlt : torusCoords x i * (2 : ℝ) ^ k < (2 ^ k : ℕ) := by
      have h1 : torusCoords x i < 1 := torusCoords_lt_one x i
      simpa using mul_lt_mul_of_pos_right h1 (pow_pos (by norm_num : (0 : ℝ) < 2) k)
    exact (Nat.floor_lt (mul_nonneg (torusCoords_nonneg x i) (by positivity))).mpr hlt⟩⟩

theorem mem_dyadicCubeOf {n : ℕ} (k : ℕ) (x : UnitAddTorus (Fin n)) :
    x ∈ (dyadicCubeOf k x).toSet := by
  intro i
  simp only [dyadicCubeOf, DyadicCube.sideLength, Set.mem_Ico]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv : (2 : ℝ)⁻¹ ^ k = ((2 : ℝ) ^ k)⁻¹ := inv_pow (2 : ℝ) k
  rw [hinv]
  have hfl₁ : (Nat.floor (torusCoords x i * (2 : ℝ) ^ k) : ℝ) ≤
      torusCoords x i * (2 : ℝ) ^ k :=
    Nat.floor_le (mul_nonneg (torusCoords_nonneg x i) hpos.le)
  have hfl₂ : torusCoords x i * (2 : ℝ) ^ k <
      (Nat.floor (torusCoords x i * (2 : ℝ) ^ k) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  constructor
  · calc (Nat.floor (torusCoords x i * (2 : ℝ) ^ k) : ℝ) * ((2 : ℝ) ^ k)⁻¹
        ≤ (torusCoords x i * (2 : ℝ) ^ k) * ((2 : ℝ) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right hfl₁ (by positivity)
      _ = torusCoords x i := mul_inv_cancel_right₀ hpos.ne' _
  · calc torusCoords x i
        = (torusCoords x i * (2 : ℝ) ^ k) * ((2 : ℝ) ^ k)⁻¹ :=
          (mul_inv_cancel_right₀ hpos.ne' _).symm
      _ < ((Nat.floor (torusCoords x i * (2 : ℝ) ^ k) : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ :=
          mul_lt_mul_of_pos_right hfl₂ (by positivity)

theorem mem_dyadicCube_iff_eq {n : ℕ} {Q : DyadicCube n} {x : UnitAddTorus (Fin n)} :
    x ∈ Q.toSet ↔ Q = dyadicCubeOf Q.level x := by
  constructor
  · intro hx
    rcases Q with ⟨k, idx⟩
    change (⟨k, idx⟩ : DyadicCube n) = dyadicCubeOf k x
    unfold dyadicCubeOf
    congr 1
    funext i
    apply Fin.ext
    have hi := hx i
    simp only [DyadicCube.sideLength, Set.mem_Ico] at hi
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    have hlo : ((idx i : ℕ) : ℝ) ≤ torusCoords x i * (2 : ℝ) ^ k := by
      have := mul_le_mul_of_nonneg_right hi.1 hpos.le
      rwa [mul_assoc, hmul, mul_one] at this
    have hhi : torusCoords x i * (2 : ℝ) ^ k < ((idx i : ℕ) : ℝ) + 1 := by
      have := mul_lt_mul_of_pos_right hi.2 hpos
      rwa [mul_assoc, hmul, mul_one] at this
    exact (Nat.floor_eq_iff (mul_nonneg (torusCoords_nonneg x i) hpos.le)).mpr ⟨hlo, hhi⟩ |>.symm
  · intro h
    rw [h]
    exact mem_dyadicCubeOf Q.level x

theorem dyadicCubeOf_parent {n : ℕ} (k : ℕ) (x : UnitAddTorus (Fin n)) :
    (dyadicCubeOf (k + 1) x).parent = dyadicCubeOf k x := by
  have hmem : x ∈ (dyadicCubeOf (k + 1) x).parent.toSet :=
    DyadicCube.subset_parent _ (mem_dyadicCubeOf (k + 1) x)
  have h := mem_dyadicCube_iff_eq.mp hmem
  have hlevel : (dyadicCubeOf (k + 1) x).parent.level = k := rfl
  rwa [hlevel] at h

theorem dyadicCubeOf_subset_of_le {n : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : UnitAddTorus (Fin n)) :
    (dyadicCubeOf k₂ x).toSet ⊆ (dyadicCubeOf k₁ x).toSet := by
  induction k₂, h using Nat.le_induction with
  | base => exact Set.Subset.refl _
  | succ m _ ih =>
    intro y hy
    have h1 : y ∈ (dyadicCubeOf (m + 1) x).parent.toSet := DyadicCube.subset_parent _ hy
    rw [dyadicCubeOf_parent] at h1
    exact ih h1

theorem DyadicCube.subset_of_inter_nonempty {n : ℕ} {Q₁ Q₂ : DyadicCube n}
    (hle : Q₁.level ≤ Q₂.level) (hne : (Q₁.toSet ∩ Q₂.toSet).Nonempty) :
    Q₂.toSet ⊆ Q₁.toSet := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  rw [mem_dyadicCube_iff_eq.mp hx₁, mem_dyadicCube_iff_eq.mp hx₂]
  exact dyadicCubeOf_subset_of_le hle x

theorem DyadicCube.eq_of_inter_nonempty_same_level {n : ℕ} {Q₁ Q₂ : DyadicCube n}
    (hl : Q₁.level = Q₂.level) (hne : (Q₁.toSet ∩ Q₂.toSet).Nonempty) :
    Q₁ = Q₂ := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  rw [mem_dyadicCube_iff_eq.mp hx₁, mem_dyadicCube_iff_eq.mp hx₂, hl]

/-! ### Cube averages, dyadic maximal function, and stopping cubes -/

/-- Average of `‖f‖` over a dyadic cube `Q`. -/
def cubeAbsAvg {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (Q : DyadicCube n) : ℝ :=
  (volume.real Q.toSet)⁻¹ * ∫ y in Q.toSet, ‖f y‖

/-- Average of `f` over a dyadic cube `Q`. -/
def cubeAvg {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (Q : DyadicCube n) : ℂ :=
  (volume.real Q.toSet)⁻¹ • ∫ y in Q.toSet, f y

theorem cubeAbsAvg_nonneg {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (Q : DyadicCube n) :
    0 ≤ cubeAbsAvg f Q :=
  mul_nonneg (inv_nonneg.mpr Q.volume_real_pos.le) (setIntegral_nonneg Q.measurableSet fun _ _ =>
    norm_nonneg _)

theorem norm_cubeAvg_le {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (Q : DyadicCube n) :
    ‖cubeAvg f Q‖ ≤ cubeAbsAvg f Q := by
  rw [cubeAvg, cubeAbsAvg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Q.volume_real_pos.le)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.mpr Q.volume_real_pos.le)

theorem cubeAbsAvg_root {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    cubeAbsAvg f (DyadicCube.root n) = ∫ y, ‖f y‖ := by
  rw [cubeAbsAvg, DyadicCube.volume_real_eq, DyadicCube.root_toSet, Measure.restrict_univ]
  simp [DyadicCube.root]

theorem cubeAbsAvg_le_two_pow_parent {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) {Q : DyadicCube n} (hQ : 0 < Q.level) :
    cubeAbsAvg f Q ≤ (2 : ℝ) ^ n * cubeAbsAvg f Q.parent := by
  rw [cubeAbsAvg, cubeAbsAvg]
  have hvol := Q.volume_real_parent hQ
  have hint : ∫ y in Q.toSet, ‖f y‖ ≤ ∫ y in Q.parent.toSet, ‖f y‖ :=
    setIntegral_mono_set hf.norm.integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall Q.subset_parent)
  have hinv : (volume.real Q.toSet)⁻¹ = (2 : ℝ) ^ n * (volume.real Q.parent.toSet)⁻¹ := by
    rw [hvol, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hinv, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Q.parent.volume_real_pos.le)) (by positivity)

/-- Maximal stopping cube predicate for the periodic Calderón–Zygmund decomposition of `f`
at height `lam`: `Q` exceeds `lam`, while every strict ancestor cube has average `≤ lam`. -/
def IsCZCube {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (lam : ℝ) (Q : DyadicCube n) : Prop :=
  lam < cubeAbsAvg f Q ∧
  ∀ Q' : DyadicCube n, Q'.level < Q.level → Q.toSet ⊆ Q'.toSet → cubeAbsAvg f Q' ≤ lam

theorem isCZCube_level_pos {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} {lam : ℝ}
    (hlam : ∫ y, ‖f y‖ < lam) {Q : DyadicCube n} (hQ : IsCZCube f lam Q) :
    0 < Q.level := by
  by_contra h0
  have hk : Q.level = 0 := Nat.eq_zero_of_not_pos h0
  have hQroot : Q = DyadicCube.root n := by
    rcases Q with ⟨k, idx⟩
    simp only at hk
    subst hk
    unfold DyadicCube.root
    congr 1
    funext i
    apply Fin.ext
    exact Nat.lt_one_iff.mp (idx i).2
  rw [hQroot] at hQ
  have h1 := hQ.1
  rw [cubeAbsAvg_root] at h1
  linarith

theorem isCZCube_avg_le {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) {Q : DyadicCube n} (hQ : IsCZCube f lam Q) :
    cubeAbsAvg f Q ≤ (2 : ℝ) ^ n * lam := by
  have hpos := isCZCube_level_pos hlam hQ
  have hpar_lt : Q.parent.level < Q.level := by
    rw [Q.parent_level hpos]; omega
  have hpar := hQ.2 Q.parent hpar_lt Q.subset_parent
  exact (cubeAbsAvg_le_two_pow_parent hf hpos).trans
    (mul_le_mul_of_nonneg_left hpar (by positivity))

theorem isCZCube_pairwiseDisjoint {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (lam : ℝ) :
    Set.PairwiseDisjoint {Q : DyadicCube n | IsCZCube f lam Q} DyadicCube.toSet := by
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  change Disjoint Q₁.toSet Q₂.toSet
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hnonempty
  have hinter : (Q₁.toSet ∩ Q₂.toSet).Nonempty := Set.nonempty_iff_ne_empty.mpr hnonempty
  rcases lt_trichotomy Q₁.level Q₂.level with hlt | heq | hgt
  · have hsub := DyadicCube.subset_of_inter_nonempty hlt.le hinter
    linarith [hQ₁.1, hQ₂.2 Q₁ hlt hsub]
  · exact hne (DyadicCube.eq_of_inter_nonempty_same_level heq hinter)
  · have hsub := DyadicCube.subset_of_inter_nonempty hgt.le (by rwa [Set.inter_comm])
    linarith [hQ₂.1, hQ₁.2 Q₂ hgt hsub]

theorem exists_isCZCube_of_gt {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} {lam : ℝ}
    {x : UnitAddTorus (Fin n)} (hex : ∃ k : ℕ, lam < cubeAbsAvg f (dyadicCubeOf k x)) :
    ∃ Q : DyadicCube n, IsCZCube f lam Q ∧ x ∈ Q.toSet := by
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀ : lam < cubeAbsAvg f (dyadicCubeOf k₀ x) := Nat.find_spec hex
  refine ⟨dyadicCubeOf k₀ x, ⟨hk₀, ?_⟩, mem_dyadicCubeOf k₀ x⟩
  intro Q' hlt hsub
  have hxQ' : x ∈ Q'.toSet := hsub (mem_dyadicCubeOf k₀ x)
  have hEq : Q' = dyadicCubeOf Q'.level x := mem_dyadicCube_iff_eq.mp hxQ'
  rw [hEq]
  exact not_lt.mp (Nat.find_min hex hlt)

/-- Periodic dyadic maximal function `M_d f(x) = sup_{k ≥ 0} μ(Q_k(x))⁻¹ ∫_{Q_k(x)} |f|`. -/
def dyadicMaximal {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (cubeAbsAvg f (dyadicCubeOf k x))

theorem dyadicMaximal_sublinear {n : ℕ} (f g : UnitAddTorus (Fin n) → ℂ)
    (hf : Integrable f volume) (hg : Integrable g volume) (x : UnitAddTorus (Fin n)) :
    dyadicMaximal (f + g) x ≤ dyadicMaximal f x + dyadicMaximal g x := by
  unfold dyadicMaximal
  refine iSup_le fun k => ?_
  have hle : cubeAbsAvg (f + g) (dyadicCubeOf k x) ≤
      cubeAbsAvg f (dyadicCubeOf k x) + cubeAbsAvg g (dyadicCubeOf k x) := by
    simp only [cubeAbsAvg, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (dyadicCubeOf k x).volume_real_pos.le)
    rw [← integral_add hf.norm.integrableOn hg.norm.integrableOn]
    exact setIntegral_mono_on (hf.add hg).norm.integrableOn
      (hf.norm.add hg.norm).integrableOn (dyadicCubeOf k x).measurableSet
      fun y _ => norm_add_le (f y) (g y)
  calc ENNReal.ofReal (cubeAbsAvg (f + g) (dyadicCubeOf k x))
      ≤ ENNReal.ofReal (cubeAbsAvg f (dyadicCubeOf k x) + cubeAbsAvg g (dyadicCubeOf k x)) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (cubeAbsAvg f (dyadicCubeOf k x)) +
          ENNReal.ofReal (cubeAbsAvg g (dyadicCubeOf k x)) :=
        ENNReal.ofReal_add (cubeAbsAvg_nonneg f _) (cubeAbsAvg_nonneg g _)
    _ ≤ (⨆ j : ℕ, ENNReal.ofReal (cubeAbsAvg f (dyadicCubeOf j x))) +
          (⨆ j : ℕ, ENNReal.ofReal (cubeAbsAvg g (dyadicCubeOf j x))) :=
        add_le_add
          (le_iSup (fun j => ENNReal.ofReal (cubeAbsAvg f (dyadicCubeOf j x))) k)
          (le_iSup (fun j => ENNReal.ofReal (cubeAbsAvg g (dyadicCubeOf j x))) k)

theorem czCubes_tsum_volume_le {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, volume Q.1.toSet ≤
      ENNReal.ofReal (lam⁻¹ * ∫ y, ‖f y‖) := by
  have hterm : ∀ Q : {Q : DyadicCube n // IsCZCube f lam Q},
      volume Q.1.toSet ≤ ENNReal.ofReal (lam⁻¹ * ∫ y in Q.1.toSet, ‖f y‖) := by
    intro Q
    have hgt : lam < cubeAbsAvg f Q.1 := Q.2.1
    rw [cubeAbsAvg, inv_mul_eq_div, lt_div_iff₀ Q.1.volume_real_pos] at hgt
    have hle : volume.real Q.1.toSet ≤ lam⁻¹ * ∫ y in Q.1.toSet, ‖f y‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hlam]
      linarith
    have hvol : volume Q.1.toSet = ENNReal.ofReal (volume.real Q.1.toSet) :=
      (ENNReal.ofReal_toReal (measure_ne_top volume _)).symm
    rw [hvol]
    exact ENNReal.ofReal_le_ofReal hle
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : {Q : DyadicCube n // IsCZCube f lam Q} =>
      Q.1.toSet) := fun Q₁ Q₂ hne =>
    isCZCube_pairwiseDisjoint f lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  have hlint : ∀ Q : {Q : DyadicCube n // IsCZCube f lam Q},
      ENNReal.ofReal (lam⁻¹ * ∫ y in Q.1.toSet, ‖f y‖) =
        ENNReal.ofReal lam⁻¹ * ∫⁻ y in Q.1.toSet, ‖f y‖ₑ := by
    intro Q
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
      ← ofReal_integral_norm_eq_lintegral_eNorm hf.integrableOn]
  calc ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, volume Q.1.toSet
      ≤ ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q},
          ENNReal.ofReal (lam⁻¹ * ∫ y in Q.1.toSet, ‖f y‖) := tsum_le_tsum hterm
    _ = ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q},
          ENNReal.ofReal lam⁻¹ * ∫⁻ y in Q.1.toSet, ‖f y‖ₑ := by simp_rw [hlint]
    _ = ENNReal.ofReal lam⁻¹ *
          ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, ∫⁻ y in Q.1.toSet, ‖f y‖ₑ :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal lam⁻¹ *
          ∫⁻ y in ⋃ Q : {Q : DyadicCube n // IsCZCube f lam Q}, Q.1.toSet, ‖f y‖ₑ := by
        rw [lintegral_iUnion (fun Q => Q.1.measurableSet) hdisj]
    _ ≤ ENNReal.ofReal lam⁻¹ * ∫⁻ y, ‖f y‖ₑ := by
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal (lam⁻¹ * ∫ y, ‖f y‖) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
          ← ofReal_integral_norm_eq_lintegral_eNorm hf]

/-- Weak-type `(1, 1)` inequality for the periodic dyadic maximal operator with constant `1`. -/
theorem volume_dyadicMaximal_gt_le {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) {lam : ℝ} (hlam : 0 < lam) :
    volume {x : UnitAddTorus (Fin n) | ENNReal.ofReal lam < dyadicMaximal f x} ≤
      ENNReal.ofReal (lam⁻¹ * ∫ y, ‖f y‖) := by
  have hsub : {x : UnitAddTorus (Fin n) | ENNReal.ofReal lam < dyadicMaximal f x} ⊆
      ⋃ Q : {Q : DyadicCube n // IsCZCube f lam Q}, Q.1.toSet := by
    intro x hx
    simp only [Set.mem_ofPred_eq, dyadicMaximal, lt_iSup_iff] at hx
    obtain ⟨k, hk⟩ := hx
    have hk' : lam < cubeAbsAvg f (dyadicCubeOf k x) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le).mp hk
    obtain ⟨Q, hQ, hxQ⟩ := exists_isCZCube_of_gt ⟨k, hk'⟩
    exact Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩
  calc volume {x : UnitAddTorus (Fin n) | ENNReal.ofReal lam < dyadicMaximal f x}
      ≤ volume (⋃ Q : {Q : DyadicCube n // IsCZCube f lam Q}, Q.1.toSet) := measure_mono hsub
    _ ≤ ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, volume Q.1.toSet := measure_iUnion_le _
    _ ≤ ENNReal.ofReal (lam⁻¹ * ∫ y, ‖f y‖) := czCubes_tsum_volume_le hf hlam

/-- Dyadic oscillation of `f` at `x`: `limsup_{k → ∞} μ(Q_k(x))⁻¹ ∫_{Q_k(x)} ‖f(y) - f(x)‖`. -/
def dyadicOsc {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℝ≥0∞ :=
  Filter.limsup
    (fun k : ℕ => ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
      ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖))
    Filter.atTop

private theorem dyadicOsc_tendsto_zero_of_continuous {n : ℕ} {g : UnitAddTorus (Fin n) → ℂ}
    (hg : Continuous g) (x : UnitAddTorus (Fin n)) :
    Filter.Tendsto
      (fun k : ℕ => ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
        ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖))
      Filter.atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε / 2)
    (half_pos hε)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr
    (dyadicCubeOf k x).volume_real_pos.le)
    (setIntegral_nonneg (dyadicCubeOf k x).measurableSet fun _ _ => norm_nonneg _))]
  have hside : (dyadicCubeOf k x).sideLength < δ := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    exact lt_of_le_of_lt hpow hK
  have hbound : ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖ ≤
      ∫ _y in (dyadicCubeOf k x).toSet, (ε / 2) := by
    refine setIntegral_mono_on
      ((hg.sub continuous_const).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
      (integrableOn_const (measure_ne_top volume _))
      (dyadicCubeOf k x).measurableSet fun y hy => ?_
    have hdist : dist y x < δ :=
      lt_of_le_of_lt (DyadicCube.dist_le_sideLength hy (mem_dyadicCubeOf k x)) hside
    simpa [dist_eq_norm] using (hball hdist).le
  rw [setIntegral_const, smul_eq_mul] at hbound
  have havg : (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
      ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖ ≤ ε / 2 := by
    calc (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
          ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖
        ≤ (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
            (volume.real (dyadicCubeOf k x).toSet * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (dyadicCubeOf k x).volume_real_pos.le)
      _ = ε / 2 := inv_mul_cancel_left₀ (dyadicCubeOf k x).volume_real_pos.ne' _
  linarith

/-- **Dyadic Lebesgue Differentiation Theorem on `𝕋ⁿ`.**
For every `f ∈ L¹(𝕋ⁿ)`, the averages of `‖f(y) - f(x)‖` over the shrinking dyadic cubes
`Q_k(x)` converge to `0` for `μ`-a.e. `x ∈ 𝕋ⁿ`. -/
theorem dyadic_lebesgue_differentiation {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) :
    ∀ᵐ x : UnitAddTorus (Fin n),
      Filter.Tendsto
        (fun k : ℕ => (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
          ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖)
        Filter.atTop (𝓝 0) := by
  have hzero : ∀ ε : ℝ, 0 < ε →
      volume {x : UnitAddTorus (Fin n) | ENNReal.ofReal ε < dyadicOsc f x} = 0 := by
    intro ε hε
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    rw [zero_add]
    let δ : ℝ := (η : ℝ) * ε / 4
    have hδ : 0 < δ := by
      have hη' : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
      positivity
    obtain ⟨g, _, hfg, hg_cont, hg_int⟩ := hf.exists_hasCompactSupport_integral_sub_le hδ
    have hosc_le : ∀ x : UnitAddTorus (Fin n),
        dyadicOsc f x ≤ dyadicMaximal (f - g) x + ‖f x - g x‖ₑ := by
      intro x
      have hpoint : ∀ k : ℕ,
          ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
            ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖) ≤
          (dyadicMaximal (f - g) x + ‖f x - g x‖ₑ) +
            ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
              ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖) := by
        intro k
        have hint1 : IntegrableOn (fun y => ‖(f - g) y‖) (dyadicCubeOf k x).toSet volume :=
          (hf.sub hg_int).norm.integrableOn
        have hint2 : IntegrableOn (fun y => ‖g y - g x‖) (dyadicCubeOf k x).toSet volume :=
          (hg_int.sub (integrable_const (g x))).norm.integrableOn
        have hint3 : IntegrableOn (fun _ => ‖f x - g x‖) (dyadicCubeOf k x).toSet volume :=
          integrableOn_const (measure_ne_top volume _)
        have htri : ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖ ≤
            ∫ y in (dyadicCubeOf k x).toSet, (‖(f - g) y‖ + ‖g y - g x‖ + ‖f x - g x‖) := by
          refine setIntegral_mono_on
            (hf.sub (integrable_const (f x))).norm.integrableOn
            ((hint1.add hint2).add hint3) (dyadicCubeOf k x).measurableSet fun y _ => ?_
          have h1 : f y - f x = (f y - g y) + (g y - g x) + (g x - f x) := by ring
          have h2 : ‖f y - f x‖ ≤ ‖(f y - g y) + (g y - g x)‖ + ‖g x - f x‖ := by
            rw [h1]; exact norm_add_le _ _
          have h3 : ‖(f y - g y) + (g y - g x)‖ ≤ ‖f y - g y‖ + ‖g y - g x‖ := norm_add_le _ _
          rw [norm_sub_rev (g x) (f x)] at h2
          change ‖f y - f x‖ ≤ ‖f y - g y‖ + ‖g y - g x‖ + ‖f x - g x‖
          linarith
        have hint12 : IntegrableOn (fun y => ‖(f - g) y‖ + ‖g y - g x‖)
            (dyadicCubeOf k x).toSet volume := hint1.add hint2
        have hsplit : ∫ y in (dyadicCubeOf k x).toSet, (‖(f - g) y‖ + ‖g y - g x‖ + ‖f x - g x‖) =
            (∫ y in (dyadicCubeOf k x).toSet, ‖(f - g) y‖) +
            (∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖) +
            volume.real (dyadicCubeOf k x).toSet * ‖f x - g x‖ := by
          rw [integral_add hint12 hint3, integral_add hint1 hint2,
            setIntegral_const, smul_eq_mul]
        rw [hsplit] at htri
        have hinv_nn : 0 ≤ (volume.real (dyadicCubeOf k x).toSet)⁻¹ :=
          inv_nonneg.mpr (dyadicCubeOf k x).volume_real_pos.le
        have havg_le : (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
            ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖ ≤
            (cubeAbsAvg (f - g) (dyadicCubeOf k x) + ‖f x - g x‖) +
            (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
              ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖ := by
          have := mul_le_mul_of_nonneg_left htri hinv_nn
          rw [mul_add, mul_add, inv_mul_cancel_left₀ (dyadicCubeOf k x).volume_real_pos.ne'] at this
          unfold cubeAbsAvg
          linarith
        have hnn1 : 0 ≤ cubeAbsAvg (f - g) (dyadicCubeOf k x) := cubeAbsAvg_nonneg _ _
        have hnn2 : 0 ≤ (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
            ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖ :=
          mul_nonneg hinv_nn (setIntegral_nonneg (dyadicCubeOf k x).measurableSet fun _ _ =>
            norm_nonneg _)
        calc ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
              ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖)
            ≤ ENNReal.ofReal ((cubeAbsAvg (f - g) (dyadicCubeOf k x) + ‖f x - g x‖) +
                (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
                  ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖) :=
              ENNReal.ofReal_le_ofReal havg_le
          _ = (ENNReal.ofReal (cubeAbsAvg (f - g) (dyadicCubeOf k x)) + ‖f x - g x‖ₑ) +
                ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
                  ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖) := by
              rw [ENNReal.ofReal_add (add_nonneg hnn1 (norm_nonneg _)) hnn2,
                ENNReal.ofReal_add hnn1 (norm_nonneg _), ofReal_norm]
          _ ≤ (dyadicMaximal (f - g) x + ‖f x - g x‖ₑ) +
                ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
                  ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖) := by
              gcongr
              exact le_iSup (fun j => ENNReal.ofReal (cubeAbsAvg (f - g) (dyadicCubeOf j x))) k
      have hlim_le : dyadicOsc f x ≤
          Filter.limsup (fun k : ℕ => (dyadicMaximal (f - g) x + ‖f x - g x‖ₑ) +
            ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
              ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖)) Filter.atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hpoint)
      have htend_rhs : Filter.Tendsto
          (fun k : ℕ => (dyadicMaximal (f - g) x + ‖f x - g x‖ₑ) +
            ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
              ∫ y in (dyadicCubeOf k x).toSet, ‖g y - g x‖))
          Filter.atTop (𝓝 ((dyadicMaximal (f - g) x + ‖f x - g x‖ₑ) + 0)) :=
        tendsto_const_nhds.add (dyadicOsc_tendsto_zero_of_continuous hg_cont x)
      rw [add_zero] at htend_rhs
      exact hlim_le.trans_eq htend_rhs.limsup_eq
    have hsub : {x : UnitAddTorus (Fin n) | ENNReal.ofReal ε < dyadicOsc f x} ⊆
        {x | ENNReal.ofReal (ε / 2) < dyadicMaximal (f - g) x} ∪
        {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
      by_contra hnot
      push Not at hnot
      have hsum : dyadicMaximal (f - g) x + ‖f x - g x‖ₑ ≤ ENNReal.ofReal ε := by
        have h1 := hnot.1
        have h2 := hnot.2.le
        calc dyadicMaximal (f - g) x + ‖f x - g x‖ₑ
            ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 h2
          _ = ENNReal.ofReal (ε / 2 + ε / 2) :=
              (ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le).symm
          _ = ENNReal.ofReal ε := by ring_nf
      exact not_le.mpr hx ((hosc_le x).trans hsum)
    have hmarkov : volume {x : UnitAddTorus (Fin n) | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ} ≤
        ENNReal.ofReal ((ε / 2)⁻¹ * ∫ y, ‖f y - g y‖) := by
      have hpos' : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
      have htop' : ENNReal.ofReal (ε / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hfg_int : Integrable (fun y => f y - g y) volume := hf.sub hg_int
      have h1 := mul_meas_ge_le_lintegral₀ hfg_int.aestronglyMeasurable.eNorm
        (ENNReal.ofReal (ε / 2))
      have h2 : volume {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ} ≤
          (ENNReal.ofReal (ε / 2))⁻¹ * ∫⁻ y, ‖f y - g y‖ₑ := by
        calc volume {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ}
            = (ENNReal.ofReal (ε / 2))⁻¹ *
                (ENNReal.ofReal (ε / 2) * volume {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hpos' htop', one_mul]
          _ ≤ (ENNReal.ofReal (ε / 2))⁻¹ * ∫⁻ y, ‖f y - g y‖ₑ := by
              gcongr
      refine h2.trans_eq ?_
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hfg_int,
        ← ENNReal.ofReal_inv_of_pos (half_pos hε),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (half_pos hε).le)]
    have hmax := volume_dyadicMaximal_gt_le (hf.sub hg_int) (half_pos hε)
    calc volume {x | ENNReal.ofReal ε < dyadicOsc f x}
        ≤ volume {x | ENNReal.ofReal (ε / 2) < dyadicMaximal (f - g) x} +
            volume {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((ε / 2)⁻¹ * ∫ y, ‖(f - g) y‖) +
            ENNReal.ofReal ((ε / 2)⁻¹ * ∫ y, ‖f y - g y‖) :=
          add_le_add hmax hmarkov
      _ ≤ ENNReal.ofReal ((ε / 2)⁻¹ * δ) + ENNReal.ofReal ((ε / 2)⁻¹ * δ) := by
          refine add_le_add ?_ ?_ <;>
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfg (by positivity))
      _ = ENNReal.ofReal (4 * δ / ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp; ring
      _ = (η : ℝ≥0∞) := by
          have heq : 4 * δ / ε = (η : ℝ) := by
            dsimp [δ]; field_simp
          rw [heq, ENNReal.ofReal_coe_nnreal]
  have hae_osc : ∀ᵐ x : UnitAddTorus (Fin n), dyadicOsc f x = 0 := by
    have hunion : {x : UnitAddTorus (Fin n) | dyadicOsc f x ≠ 0} =
        ⋃ m : ℕ, {x | ENNReal.ofReal (1 / ((m : ℝ) + 1)) < dyadicOsc f x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hne
        by_cases htop : dyadicOsc f x = ⊤
        · exact ⟨0, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
        · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hne htop)
          refine ⟨m, ?_⟩
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hne htop)).mpr hm
      · rintro ⟨m, hm⟩
        exact (lt_of_le_of_lt bot_le hm).ne'
    rw [ae_iff]
    change volume {x : UnitAddTorus (Fin n) | dyadicOsc f x ≠ 0} = 0
    rw [hunion, measure_iUnion_null_iff]
    intro m
    exact hzero (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hae_osc] with x hx
  have htend_enn : Filter.Tendsto
      (fun k : ℕ => ENNReal.ofReal ((volume.real (dyadicCubeOf k x).toSet)⁻¹ *
        ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖))
      Filter.atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le (by rw [← dyadicOsc, hx])
  have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn
  simp only [ENNReal.toReal_zero, Function.comp_def] at hreal
  refine hreal.congr fun k => ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (dyadicCubeOf k x).volume_real_pos.le)
    (setIntegral_nonneg (dyadicCubeOf k x).measurableSet fun _ _ => norm_nonneg _))

/-! ### Periodic Calderón–Zygmund decomposition -/

/-- Union `Ω = ⋃_j Q_j` of the selected Calderón–Zygmund stopping cubes at height `lam`. -/
def czBadUnion {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (lam : ℝ) : Set (UnitAddTorus (Fin n)) :=
  ⋃ Q : {Q : DyadicCube n // IsCZCube f lam Q}, Q.1.toSet

theorem measurableSet_czBadUnion {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (lam : ℝ) :
    MeasurableSet (czBadUnion f lam) :=
  MeasurableSet.iUnion fun Q => Q.1.measurableSet

/-- Good part `g` of the Calderón–Zygmund decomposition of `f` at height `lam`: equals `f` off
`Ω = ⋃_j Q_j` and the cube average `μ(Q_j)⁻¹ ∫_{Q_j} f` on each selected stopping cube `Q_j`. -/
def czGood {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (lam : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  by
    classical
    exact if h : ∃ Q : DyadicCube n, IsCZCube f lam Q ∧ x ∈ Q.toSet then
      cubeAvg f (Classical.choose h)
    else f x

/-- Bad piece `b_Q = (f - g) 1_Q` supported on a dyadic cube `Q`. -/
def czBad {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (Q : DyadicCube n)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  Q.toSet.indicator (fun y => f y - cubeAvg f Q) x

theorem czGood_eq_of_mem_cube {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} {lam : ℝ}
    {Q : DyadicCube n} (hQ : IsCZCube f lam Q) {x : UnitAddTorus (Fin n)} (hx : x ∈ Q.toSet) :
    czGood f lam x = cubeAvg f Q := by
  classical
  have hex : ∃ Q' : DyadicCube n, IsCZCube f lam Q' ∧ x ∈ Q'.toSet := ⟨Q, hQ, hx⟩
  simp only [czGood, hex, ↓reduceDIte]
  obtain ⟨hQ', hx'⟩ := Classical.choose_spec hex
  have heq : Classical.choose hex = Q := by
    by_contra hne
    exact Set.disjoint_left.mp (isCZCube_pairwiseDisjoint f lam hQ' hQ hne) hx' hx
  rw [heq]

theorem czGood_eq_of_notMem {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} {lam : ℝ}
    {x : UnitAddTorus (Fin n)} (hx : x ∉ czBadUnion f lam) :
    czGood f lam x = f x := by
  classical
  have hnot : ¬ ∃ Q : DyadicCube n, IsCZCube f lam Q ∧ x ∈ Q.toSet := by
    rintro ⟨Q, hQ, hxQ⟩
    exact hx (Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩)
  simp only [czGood, hnot, ↓reduceDIte]

theorem czBad_support_subset {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (Q : DyadicCube n) :
    Function.support (czBad f Q) ⊆ Q.toSet := by
  intro x hx
  by_contra hnot
  exact hx (Set.indicator_of_notMem hnot _)

theorem czBad_integrable {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    (Q : DyadicCube n) :
    Integrable (czBad f Q) volume :=
  (hf.sub (integrable_const (cubeAvg f Q))).integrableOn.integrable_indicator Q.measurableSet

theorem czBad_integral_eq_zero {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    (Q : DyadicCube n) :
    ∫ x in Q.toSet, czBad f Q x = 0 := by
  have hcongr : ∫ x in Q.toSet, czBad f Q x = ∫ x in Q.toSet, (f x - cubeAvg f Q) :=
    setIntegral_congr_fun Q.measurableSet fun x hx => Set.indicator_of_mem hx _
  rw [hcongr, integral_sub hf.integrableOn (integrableOn_const (measure_ne_top volume _)),
    setIntegral_const, cubeAvg, smul_smul,
    mul_inv_cancel₀ Q.volume_real_pos.ne', one_smul, sub_self]

theorem czBad_integral_univ_eq_zero {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) (Q : DyadicCube n) :
    ∫ x, czBad f Q x = 0 := by
  change ∫ x, Q.toSet.indicator (fun y => f y - cubeAvg f Q) x = 0
  rw [integral_indicator Q.measurableSet]
  have hcongr : ∫ x in Q.toSet, czBad f Q x = ∫ x in Q.toSet, (f x - cubeAvg f Q) :=
    setIntegral_congr_fun Q.measurableSet fun x hx => Set.indicator_of_mem hx _
  rw [← hcongr]
  exact czBad_integral_eq_zero hf Q

theorem czBad_l1_le_two_mul_cube {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) (Q : DyadicCube n) :
    ∫ x, ‖czBad f Q x‖ ≤ 2 * ∫ x in Q.toSet, ‖f x‖ := by
  have hind : (fun x => ‖czBad f Q x‖) = Q.toSet.indicator (fun y => ‖f y - cubeAvg f Q‖) := by
    ext x
    by_cases hx : x ∈ Q.toSet <;> simp [czBad, hx]
  rw [hind, integral_indicator Q.measurableSet]
  have htri : ∫ x in Q.toSet, ‖f x - cubeAvg f Q‖ ≤
      ∫ x in Q.toSet, (‖f x‖ + ‖cubeAvg f Q‖) := by
    refine setIntegral_mono_on
      (hf.sub (integrable_const _)).norm.integrableOn
      (hf.norm.add (integrable_const _)).integrableOn Q.measurableSet
      fun y _ => norm_sub_le (f y) (cubeAvg f Q)
  rw [integral_add hf.norm.integrableOn (integrableOn_const (measure_ne_top volume _)),
    setIntegral_const, smul_eq_mul] at htri
  have havg : volume.real Q.toSet * ‖cubeAvg f Q‖ ≤ ∫ x in Q.toSet, ‖f x‖ := by
    calc volume.real Q.toSet * ‖cubeAvg f Q‖
        ≤ volume.real Q.toSet * cubeAbsAvg f Q :=
          mul_le_mul_of_nonneg_left (norm_cubeAvg_le f Q) Q.volume_real_pos.le
      _ = ∫ x in Q.toSet, ‖f x‖ := by
          rw [cubeAbsAvg, mul_inv_cancel_left₀ Q.volume_real_pos.ne']
  linarith

theorem czBad_l1_le {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) {Q : DyadicCube n} (hQ : IsCZCube f lam Q) :
    ∫ x, ‖czBad f Q x‖ ≤ (2 : ℝ) ^ (n + 1) * lam * volume.real Q.toSet := by
  have h1 := czBad_l1_le_two_mul_cube hf Q
  have h2 : ∫ x in Q.toSet, ‖f x‖ = volume.real Q.toSet * cubeAbsAvg f Q := by
    rw [cubeAbsAvg, mul_inv_cancel_left₀ Q.volume_real_pos.ne']
  have h3 := isCZCube_avg_le hf hlam hQ
  have h4 : 2 * ∫ x in Q.toSet, ‖f x‖ ≤ 2 * (volume.real Q.toSet * ((2 : ℝ) ^ n * lam)) := by
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 Q.volume_real_pos.le) (by norm_num)
  calc ∫ x, ‖czBad f Q x‖
      ≤ 2 * ∫ x in Q.toSet, ‖f x‖ := h1
    _ ≤ 2 * (volume.real Q.toSet * ((2 : ℝ) ^ n * lam)) := h4
    _ = (2 : ℝ) ^ (n + 1) * lam * volume.real Q.toSet := by rw [pow_succ]; ring

theorem cz_pointwise_decomp {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (lam : ℝ)
    (x : UnitAddTorus (Fin n)) :
    f x = czGood f lam x + ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, czBad f Q.1 x := by
  by_cases hx : x ∈ czBadUnion f lam
  · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hx
    have hgood : czGood f lam x = cubeAvg f Q₀.1 := czGood_eq_of_mem_cube Q₀.2 hxQ₀
    have htsum : ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, czBad f Q.1 x =
        f x - cubeAvg f Q₀.1 := by
      rw [tsum_eq_single Q₀]
      · exact Set.indicator_of_mem hxQ₀ _
      · intro Q hne
        have hnot : x ∉ Q.1.toSet := fun hxQ =>
          Set.disjoint_left.mp (isCZCube_pairwiseDisjoint f lam Q.2 Q₀.2
            (fun h => hne (Subtype.ext h))) hxQ hxQ₀
        exact Set.indicator_of_notMem hnot _
    rw [hgood, htsum]
    ring
  · have hgood : czGood f lam x = f x := czGood_eq_of_notMem hx
    have hzero : ∀ Q : {Q : DyadicCube n // IsCZCube f lam Q}, czBad f Q.1 x = 0 := by
      intro Q
      have hnot : x ∉ Q.1.toSet := fun hxQ => hx (Set.mem_iUnion.mpr ⟨Q, hxQ⟩)
      exact Set.indicator_of_notMem hnot _
    simp [hgood, hzero]

theorem czGood_aestronglyMeasurable {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) (lam : ℝ) :
    AEStronglyMeasurable (czGood f lam) volume := by
  have hsum : czGood f lam = (czBadUnion f lam)ᶜ.indicator f +
      fun x => ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q},
        Q.1.toSet.indicator (fun _ => cubeAvg f Q.1) x := by
    ext x
    by_cases hx : x ∈ czBadUnion f lam
    · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hx
      have htsum : ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q},
          Q.1.toSet.indicator (fun _ => cubeAvg f Q.1) x = cubeAvg f Q₀.1 := by
        rw [tsum_eq_single Q₀]
        · exact Set.indicator_of_mem hxQ₀ _
        · intro Q hne
          have hnot : x ∉ Q.1.toSet := fun hxQ =>
            Set.disjoint_left.mp (isCZCube_pairwiseDisjoint f lam Q.2 Q₀.2
              (fun h => hne (Subtype.ext h))) hxQ hxQ₀
          exact Set.indicator_of_notMem hnot _
      have hxnot : x ∉ (czBadUnion f lam)ᶜ := not_not.mpr hx
      simp [czGood_eq_of_mem_cube Q₀.2 hxQ₀, Set.indicator_of_notMem hxnot, htsum]
    · have hzero : ∀ Q : {Q : DyadicCube n // IsCZCube f lam Q},
          Q.1.toSet.indicator (fun _ => cubeAvg f Q.1) x = 0 := fun Q =>
        Set.indicator_of_notMem (fun hxQ => hx (Set.mem_iUnion.mpr ⟨Q, hxQ⟩)) _
      have hxmem : x ∈ (czBadUnion f lam)ᶜ := hx
      simp [czGood_eq_of_notMem hx, Set.indicator_of_mem hxmem, hzero]
  rw [hsum]
  refine (hf.aestronglyMeasurable.indicator (measurableSet_czBadUnion f lam).compl).add ?_
  have hmeas_sum : Measurable (fun x : UnitAddTorus (Fin n) =>
      ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q},
        Q.1.toSet.indicator (fun _ => cubeAvg f Q.1) x) := by
    refine Measurable.tsum fun Q => ?_
    exact measurable_const.indicator Q.1.measurableSet
  exact hmeas_sum.aestronglyMeasurable

theorem czGood_ae_norm_le {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) :
    ∀ᵐ x : UnitAddTorus (Fin n), ‖czGood f lam x‖ ≤ (2 : ℝ) ^ n * lam := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (integral_nonneg fun _ => norm_nonneg _) hlam
  filter_upwards [dyadic_lebesgue_differentiation hf] with x hx
  by_cases hmem : x ∈ czBadUnion f lam
  · obtain ⟨Q, hxQ⟩ := Set.mem_iUnion.mp hmem
    rw [czGood_eq_of_mem_cube Q.2 hxQ]
    exact (norm_cubeAvg_le f Q.1).trans (isCZCube_avg_le hf hlam Q.2)
  · rw [czGood_eq_of_notMem hmem]
    have hle_lam : ‖f x‖ ≤ lam := by
      have hbound : ∀ k : ℕ,
          ‖f x‖ ≤ lam + (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
            ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖ := by
        intro k
        have havg_le : cubeAbsAvg f (dyadicCubeOf k x) ≤ lam := by
          by_contra hgt
          obtain ⟨Q, hQ, hxQ⟩ := exists_isCZCube_of_gt ⟨k, not_le.mp hgt⟩
          exact hmem (Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩)
        have hsub_int : IntegrableOn (fun y => ‖f y - f x‖) (dyadicCubeOf k x).toSet volume :=
          (hf.sub (integrable_const (f x))).norm.integrableOn
        have htri : ∫ _y in (dyadicCubeOf k x).toSet, ‖f x‖ ≤
            ∫ y in (dyadicCubeOf k x).toSet, (‖f y‖ + ‖f y - f x‖) := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top volume _))
            (hf.norm.integrableOn.add hsub_int)
            (dyadicCubeOf k x).measurableSet fun y _ => ?_
          have h := norm_sub_le (f y) (f y - f x)
          simpa [sub_sub_cancel] using h
        rw [setIntegral_const, smul_eq_mul, integral_add hf.norm.integrableOn hsub_int] at htri
        have hmul := mul_le_mul_of_nonneg_left htri
          (inv_nonneg.mpr (dyadicCubeOf k x).volume_real_pos.le)
        rw [inv_mul_cancel_left₀ (dyadicCubeOf k x).volume_real_pos.ne', mul_add] at hmul
        unfold cubeAbsAvg at havg_le
        linarith
      have htend : Filter.Tendsto
          (fun k : ℕ => lam + (volume.real (dyadicCubeOf k x).toSet)⁻¹ *
            ∫ y in (dyadicCubeOf k x).toSet, ‖f y - f x‖)
          Filter.atTop (𝓝 (lam + 0)) :=
        tendsto_const_nhds.add hx
      rw [add_zero] at htend
      exact ge_of_tendsto' htend hbound
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith

theorem czGood_integrable {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) :
    Integrable (czGood f lam) volume :=
  Integrable.of_bound (czGood_aestronglyMeasurable hf lam) ((2 : ℝ) ^ n * lam)
    (czGood_ae_norm_le hf hlam)

theorem czGood_l1_le {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) :
    ∫ x, ‖czGood f lam x‖ ≤ ∫ x, ‖f x‖ := by
  have hgood_int := czGood_integrable hf hlam
  have hsplit : ∫ x, ‖czGood f lam x‖ =
      (∫ x in czBadUnion f lam, ‖czGood f lam x‖) +
      (∫ x in (czBadUnion f lam)ᶜ, ‖czGood f lam x‖) :=
    (integral_add_compl (measurableSet_czBadUnion f lam) hgood_int.norm).symm
  have hf_split : ∫ x, ‖f x‖ =
      (∫ x in czBadUnion f lam, ‖f x‖) +
      (∫ x in (czBadUnion f lam)ᶜ, ‖f x‖) :=
    (integral_add_compl (measurableSet_czBadUnion f lam) hf.norm).symm
  have hcompl : ∫ x in (czBadUnion f lam)ᶜ, ‖czGood f lam x‖ =
      ∫ x in (czBadUnion f lam)ᶜ, ‖f x‖ :=
    setIntegral_congr_fun (measurableSet_czBadUnion f lam).compl fun x hx => by
      rw [czGood_eq_of_notMem hx]
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : {Q : DyadicCube n // IsCZCube f lam Q} =>
      Q.1.toSet) := fun Q₁ Q₂ hne =>
    isCZCube_pairwiseDisjoint f lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  have hbad_le : ∫ x in czBadUnion f lam, ‖czGood f lam x‖ ≤
      ∫ x in czBadUnion f lam, ‖f x‖ := by
    rw [czBadUnion,
      integral_iUnion (fun Q => Q.1.measurableSet) hdisj hgood_int.norm.integrableOn,
      integral_iUnion (fun Q => Q.1.measurableSet) hdisj hf.norm.integrableOn]
    refine Summable.tsum_le_tsum ?_ ?_ ?_
    · intro Q
      have hcongr : ∫ x in Q.1.toSet, ‖czGood f lam x‖ =
          ∫ _x in Q.1.toSet, ‖cubeAvg f Q.1‖ :=
        setIntegral_congr_fun Q.1.measurableSet fun x hx => by
          rw [czGood_eq_of_mem_cube Q.2 hx]
      rw [hcongr, setIntegral_const, smul_eq_mul]
      calc volume.real Q.1.toSet * ‖cubeAvg f Q.1‖
          ≤ volume.real Q.1.toSet * cubeAbsAvg f Q.1 :=
            mul_le_mul_of_nonneg_left (norm_cubeAvg_le f Q.1) Q.1.volume_real_pos.le
        _ = ∫ x in Q.1.toSet, ‖f x‖ := by
            rw [cubeAbsAvg, mul_inv_cancel_left₀ Q.1.volume_real_pos.ne']
    · exact (hasSum_integral_iUnion (fun Q => Q.1.measurableSet) hdisj
        hgood_int.norm.integrableOn).summable
    · exact (hasSum_integral_iUnion (fun Q => Q.1.measurableSet) hdisj
        hf.norm.integrableOn).summable
  linarith

theorem czBad_tsum_l1_le {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    (lam : ℝ) :
    ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, ∫ x, ‖czBad f Q.1 x‖ ≤ 2 * ∫ x, ‖f x‖ := by
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : {Q : DyadicCube n // IsCZCube f lam Q} =>
      Q.1.toSet) := fun Q₁ Q₂ hne =>
    isCZCube_pairwiseDisjoint f lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  have hsum_f : Summable (fun Q : {Q : DyadicCube n // IsCZCube f lam Q} =>
      ∫ x in Q.1.toSet, ‖f x‖) :=
    (hasSum_integral_iUnion (fun Q => Q.1.measurableSet) hdisj hf.norm.integrableOn).summable
  have hsum_b : Summable (fun Q : {Q : DyadicCube n // IsCZCube f lam Q} =>
      ∫ x, ‖czBad f Q.1 x‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun Q => czBad_l1_le_two_mul_cube hf Q.1) (hsum_f.mul_left 2)
  calc ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, ∫ x, ‖czBad f Q.1 x‖
      ≤ ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, (2 * ∫ x in Q.1.toSet, ‖f x‖) :=
        Summable.tsum_le_tsum (fun Q => czBad_l1_le_two_mul_cube hf Q.1) hsum_b
          (hsum_f.mul_left 2)
    _ = 2 * ∑' Q : {Q : DyadicCube n // IsCZCube f lam Q}, ∫ x in Q.1.toSet, ‖f x‖ :=
        tsum_mul_left
    _ = 2 * ∫ x in czBadUnion f lam, ‖f x‖ := by
        rw [czBadUnion, integral_iUnion (fun Q => Q.1.measurableSet) hdisj hf.norm.integrableOn]
    _ ≤ 2 * ∫ x, ‖f x‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _))
          (by norm_num)

/-- **Periodic Calderón–Zygmund Decomposition on `𝕋ⁿ` (Theorem 0.4, Part 1).**
For every `f ∈ L¹(𝕋ⁿ)` and `lam > ‖f‖_{L¹}`, the stopping-cube decomposition
`f = czGood f lam + ∑_Q czBad f Q` satisfies all bounds (a)–(c). -/
theorem calderon_zygmund_decomposition {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) :
    let cubes := {Q : DyadicCube n // IsCZCube f lam Q}
    (Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet)) ∧
    (∀ x, f x = czGood f lam x + ∑' Q : cubes, czBad f Q.1 x) ∧
    (∀ᵐ x, ‖czGood f lam x‖ ≤ (2 : ℝ) ^ n * lam) ∧
    (∫ x, ‖czGood f lam x‖ ≤ ∫ x, ‖f x‖) ∧
    (∀ Q : cubes, Function.support (czBad f Q.1) ⊆ Q.1.toSet ∧
      ∫ x in Q.1.toSet, czBad f Q.1 x = 0 ∧
      ∫ x, ‖czBad f Q.1 x‖ ≤ (2 : ℝ) ^ (n + 1) * lam * volume.real Q.1.toSet) ∧
    (∑' Q : cubes, volume Q.1.toSet ≤ ENNReal.ofReal (lam⁻¹ * ∫ y, ‖f y‖)) := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (integral_nonneg fun _ => norm_nonneg _) hlam
  refine ⟨fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint f lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h)),
    cz_pointwise_decomp f lam, czGood_ae_norm_le hf hlam, czGood_l1_le hf hlam,
    fun Q => ⟨czBad_support_subset f Q.1, czBad_integral_eq_zero hf Q.1,
      czBad_l1_le hf hlam Q.2⟩,
    czCubes_tsum_volume_le hf hlam_pos⟩

/-! ### Height truncations and `L²` convergence of the bad series -/

/-- Height truncation of a complex function on `𝕋ⁿ`: `f_k(x) = f(x)` if `‖f(x)‖ ≤ k`, else `0`. -/
def czTrunc {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (k : ℕ) (x : UnitAddTorus (Fin n)) : ℂ :=
  if ‖f x‖ ≤ (k : ℝ) then f x else 0

theorem czTrunc_norm_le {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (k : ℕ)
    (x : UnitAddTorus (Fin n)) : ‖czTrunc f k x‖ ≤ (k : ℝ) := by
  unfold czTrunc; split_ifs with h <;> [exact h; simp]

theorem czTrunc_norm_le_self {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) (k : ℕ)
    (x : UnitAddTorus (Fin n)) : ‖czTrunc f k x‖ ≤ ‖f x‖ := by
  unfold czTrunc; split_ifs <;> [exact le_rfl; simp]

theorem czTrunc_aestronglyMeasurable {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f volume) (k : ℕ) :
    AEStronglyMeasurable (czTrunc f k) volume := by
  let g := hf.mk f
  have hmeas_g : StronglyMeasurable (czTrunc g k) := by
    have hEq : czTrunc g k = {x | ‖g x‖ ≤ (k : ℝ)}.indicator g := by
      ext x; simp [czTrunc, Set.indicator]
    rw [hEq]
    exact hf.stronglyMeasurable_mk.indicator
      (measurableSet_Iic.preimage hf.stronglyMeasurable_mk.norm.measurable)
  refine hmeas_g.aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  simp [czTrunc, hx, g]

theorem czTrunc_memLp_top {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f volume) (k : ℕ) :
    MemLp (czTrunc f k) ∞ volume :=
  memLp_top_of_bound (czTrunc_aestronglyMeasurable hf k) (k : ℝ)
    (Eventually.of_forall (czTrunc_norm_le f k))

theorem cz_Lp2_norm_sq_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : UnitAddTorus (Fin n) → E) x‖ ^ 2 := by
  have heq : ENNReal.ofReal (‖u‖ ^ 2) =
      ENNReal.ofReal (∫ x, ‖(u : UnitAddTorus (Fin n) → E) x‖ ^ 2) := by
    have h1 : ENNReal.ofReal ‖u‖ = eLpNorm (u : UnitAddTorus (Fin n) → E) 2 volume := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
    rw [ENNReal.ofReal_pow (norm_nonneg u), h1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable u)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal (Lp.memLp u).norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two]
  have h2 := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at h2

theorem czTrunc_tendsto_L1 {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume) :
    Filter.Tendsto (fun k : ℕ => ∫ x, ‖f x - czTrunc f k x‖) Filter.atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _x : UnitAddTorus (Fin n), (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun k => (hf.aestronglyMeasurable.sub
      (czTrunc_aestronglyMeasurable hf.aestronglyMeasurable k)).norm)
    hf.norm (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (norm_nonneg _)]; unfold czTrunc; split_ifs <;> simp
  · obtain ⟨K, hK⟩ := exists_nat_ge ‖f x‖
    exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => by
      have hle : ‖f x‖ ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk); simp [czTrunc, hle]

theorem czTrunc_tendsto_L2 {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ} (hf : MemLp f 2 volume) :
    Filter.Tendsto
      (fun k : ℕ => ‖hf.toLp f - ((czTrunc_memLp_top hf.aestronglyMeasurable k).mono_exponent
        (le_top : (2 : ℝ≥0∞) ≤ ∞)).toLp (czTrunc f k)‖)
      Filter.atTop (𝓝 0) := by
  have hsq : Filter.Tendsto (fun k : ℕ => ∫ x, ‖f x - czTrunc f k x‖ ^ 2) Filter.atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : UnitAddTorus (Fin n), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
      (fun k => ((hf.aestronglyMeasurable.sub
        (czTrunc_aestronglyMeasurable hf.aestronglyMeasurable k)).norm.pow 2))
      hf.norm.integrable_sq (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; unfold czTrunc; split_ifs <;> simp
    · obtain ⟨K, hK⟩ := exists_nat_ge ‖f x‖
      exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => by
        have hle : ‖f x‖ ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk); simp [czTrunc, hle]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k => ?_
  dsimp only [Function.comp_def]
  rw [← Real.sqrt_sq (norm_nonneg _), cz_Lp2_norm_sq_eq]
  congr 1
  refine integral_congr_ae ?_
  let hfk := (czTrunc_memLp_top hf.aestronglyMeasurable k).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hfk.toLp (czTrunc f k)),
    hf.coeFn_toLp, hfk.coeFn_toLp] with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3]

theorem czBad_hasSum_L2 {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : MemLp f ∞ volume) {t : ℝ} (ht : ∫ y, ‖f y‖ < t) :
    let cubes := {Q : DyadicCube n // IsCZCube f t Q}
    let hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent le_top)
    let hg : MemLp (czGood f t) ∞ volume :=
      memLp_top_of_bound (czGood_aestronglyMeasurable hf1 t) ((2 : ℝ) ^ n * t)
        (czGood_ae_norm_le hf1 ht)
    let hb : MemLp (f - czGood f t) 2 volume :=
      (hf.sub hg).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)
    let hbQ : ∀ Q : cubes, MemLp (czBad f Q.1) 2 volume := fun Q =>
      (((hf.sub (memLp_const (cubeAvg f Q.1))).indicator
        Q.1.measurableSet.nullMeasurableSet).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞))
    HasSum (fun Q : cubes => (hbQ Q).toLp (czBad f Q.1)) (hb.toLp (f - czGood f t)) := by
  intro cubes hf1 hg hb hbQ
  have hb_top : MemLp (f - czGood f t) ∞ volume := hf.sub hg
  let M : ℝ := (eLpNorm (f - czGood f t) ∞ volume).toReal
  have hb_bound : ∀ᵐ x : UnitAddTorus (Fin n), ‖(f - czGood f t) x‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f - czGood f t) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top hb_top.aestronglyMeasurable] at hx
    simpa [toReal_eNorm] using ENNReal.toReal_mono hb_top.eLpNorm_ne_top hx
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) := fun Q₁ Q₂ hne =>
    isCZCube_pairwiseDisjoint f t Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  have hsum_vol : Summable (fun Q : cubes => volume.real Q.1.toSet) :=
    ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (czCubes_tsum_volume_le hf1 (lt_of_le_of_lt (integral_nonneg fun _ => norm_nonneg _) ht)))
  change Filter.Tendsto (fun s : Finset cubes => ∑ Q ∈ s, (hbQ Q).toLp (czBad f Q.1))
    Filter.atTop (𝓝 (hb.toLp (f - czGood f t)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hvol_tend : Filter.Tendsto (fun s : Finset cubes => ∑ Q ∈ s, volume.real Q.1.toSet)
      Filter.atTop (𝓝 (∑' Q : cubes, volume.real Q.1.toSet)) := hsum_vol.hasSum
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hvol_tend (ε ^ 2 / (M ^ 2 + 1)) (by positivity)
  refine ⟨s₀, fun s hs => ?_⟩
  have hsum_coe_all : ∀ s' : Finset cubes, ((∑ Q ∈ s', (hbQ Q).toLp (czBad f Q.1) : Lp ℂ 2 volume) :
      UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] fun x => ∑ Q ∈ s', czBad f Q.1 x := by
    intro s'
    classical
    induction s' using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add ((hbQ a).toLp (czBad f a.1))
        (∑ Q ∈ s', (hbQ Q).toLp (czBad f Q.1)), (hbQ a).coeFn_toLp, ih] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_insert ha]
  have hsum_coe := hsum_coe_all s
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  let R : Set (UnitAddTorus (Fin n)) := ⋃ Q : {Q : cubes // Q ∉ s}, Q.1.1.toSet
  have hR_meas : MeasurableSet R := MeasurableSet.iUnion fun Q => Q.1.1.measurableSet
  have hnorm_ae : ∀ᵐ x : UnitAddTorus (Fin n),
      ‖((∑ Q ∈ s, (hbQ Q).toLp (czBad f Q.1)) - hb.toLp (f - czGood f t) :
        Lp ℂ 2 volume) x‖ ^ 2 ≤ R.indicator (fun _ => M ^ 2) x := by
    filter_upwards [Lp.coeFn_sub (∑ Q ∈ s, (hbQ Q).toLp (czBad f Q.1)) (hb.toLp (f - czGood f t)),
      hsum_coe, hb.coeFn_toLp, hb_bound] with x hx1 hx2 hx3 hxM
    rw [hx1, Pi.sub_apply, hx2, hx3, Pi.sub_apply]
    by_cases hxR : x ∈ R
    · rw [Set.indicator_of_mem hxR]
      obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hxR
      have h0 : ∑ Q ∈ s, czBad f Q.1 x = 0 := Finset.sum_eq_zero fun Q hQs =>
        Set.indicator_of_notMem (fun hxQ =>
          Set.disjoint_left.mp (hdisj (fun h => Q₀.2 (by rwa [← h]))) hxQ hxQ₀) _
      rw [h0, zero_sub, norm_neg]
      exact sq_le_sq' (by linarith [norm_nonneg (f x - czGood f t x)]) hxM
    · rw [Set.indicator_of_notMem hxR]
      have hvan : (∑ Q ∈ s, czBad f Q.1 x) - (f x - czGood f t x) = 0 := by
        by_cases hmem : x ∈ czBadUnion f t
        · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hmem
          have hQ₀s : Q₀ ∈ s := by
            by_contra hnot; exact hxR (Set.mem_iUnion.mpr ⟨⟨Q₀, hnot⟩, hxQ₀⟩)
          have hs1 : ∑ Q ∈ s, czBad f Q.1 x = czBad f Q₀.1 x :=
            Finset.sum_eq_single Q₀ (fun Q _ hne => Set.indicator_of_notMem
              (fun hxQ => Set.disjoint_left.mp (hdisj hne) hxQ hxQ₀) _) (fun h => (h hQ₀s).elim)
          have hts : ∑' Q : cubes, czBad f Q.1 x = czBad f Q₀.1 x :=
            tsum_eq_single Q₀ fun Q hne => Set.indicator_of_notMem
              (fun hxQ => Set.disjoint_left.mp (hdisj hne) hxQ hxQ₀) _
          have hdec := cz_pointwise_decomp f t x
          rw [hs1, hdec, hts]; ring
        · have hs0 : ∑ Q ∈ s, czBad f Q.1 x = 0 := Finset.sum_eq_zero fun Q _ =>
            Set.indicator_of_notMem (fun hxQ => hmem (Set.mem_iUnion.mpr ⟨Q, hxQ⟩)) _
          rw [hs0, czGood_eq_of_notMem hmem]; ring
      rw [hvan, norm_zero, sq_eq_zero_iff.mpr rfl]
  have hvol_R : volume.real R =
      (∑' Q : cubes, volume.real Q.1.toSet) - ∑ Q ∈ s, volume.real Q.1.toSet := by
    have hdisjR : Pairwise (Function.onFun Disjoint fun Q : {Q : cubes // Q ∉ s} => Q.1.1.toSet) :=
      fun a b hab => hdisj (fun h => hab (Subtype.ext h))
    have hR_eq : volume R = ∑' Q : {Q : cubes // Q ∉ s}, volume Q.1.1.toSet :=
      measure_iUnion hdisjR (fun Q => Q.1.1.measurableSet)
    have hsplit : ∑' Q : cubes, volume.real Q.1.toSet =
        (∑ Q ∈ s, volume.real Q.1.toSet) +
          ∑' Q : {Q : cubes // Q ∉ s}, volume.real Q.1.1.toSet := by
      simpa [Finset.sum_coe_sort] using (hsum_vol.sum_add_tsum_subtype_compl s).symm
    have hto : volume.real R = ∑' Q : {Q : cubes // Q ∉ s}, volume.real Q.1.1.toSet := by
      simp_rw [Measure.real]
      rw [hR_eq, ← ENNReal.tsum_toReal_eq
        (fun Q : {Q : cubes // Q ∉ s} => measure_ne_top volume Q.1.1.toSet)]
    linarith
  have hle_sum : ∑ Q ∈ s, volume.real Q.1.toSet ≤ ∑' Q : cubes, volume.real Q.1.toSet :=
    hsum_vol.sum_le_tsum s (fun _ _ => ENNReal.toReal_nonneg)
  have hdist_s : (∑' Q : cubes, volume.real Q.1.toSet) - ∑ Q ∈ s, volume.real Q.1.toSet <
      ε ^ 2 / (M ^ 2 + 1) := by
    have h := hs₀ s hs
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_sum)] at h
  have hsq_lt : ‖(∑ Q ∈ s, (hbQ Q).toLp (czBad f Q.1)) - hb.toLp (f - czGood f t)‖ ^ 2 < ε ^ 2 := by
    calc ‖(∑ Q ∈ s, (hbQ Q).toLp (czBad f Q.1)) - hb.toLp (f - czGood f t)‖ ^ 2
        = ∫ x, ‖((∑ Q ∈ s, (hbQ Q).toLp (czBad f Q.1)) - hb.toLp (f - czGood f t) :
            Lp ℂ 2 volume) x‖ ^ 2 := cz_Lp2_norm_sq_eq _
      _ ≤ ∫ x, R.indicator (fun _ => M ^ 2) x :=
          integral_mono_ae (Lp.memLp _).norm.integrable_sq ((integrable_const _).indicator hR_meas)
            hnorm_ae
      _ = M ^ 2 * volume.real R := by
          rw [integral_indicator hR_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (M ^ 2 + 1) * ((∑' Q : cubes, volume.real Q.1.toSet) -
            ∑ Q ∈ s, volume.real Q.1.toSet) := by
          rw [hvol_R]; exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle_sum)
      _ < (M ^ 2 + 1) * (ε ^ 2 / (M ^ 2 + 1)) := mul_lt_mul_of_pos_left hdist_s (by positivity)
      _ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg ((∑ Q ∈ s, (hbQ Q).toLp (czBad f Q.1)) - hb.toLp (f - czGood f t))]

end BotgeAnalysis3Lean.Core
