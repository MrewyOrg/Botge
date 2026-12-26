/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Quotient Euclidean Geometry and Vitali Covering on `𝕋ⁿ`

Equips the unit `n`-torus `𝕋ⁿ = UnitAddTorus (Fin n)` (with normalized Haar probability measure
`volume`) with its quotient Euclidean metric:

* `torusProj`: canonical projection `ℝⁿ → 𝕋ⁿ`.
* `torusNorm`, `torusDist`: quotient Euclidean norm and distance
  `d(x, y) = √(∑ i, ‖x_i - y_i‖²) = inf_{k ∈ ℤⁿ} |x₀ - y₀ + k|`.
* `torusBall`, `torusClosedBall`: open and closed Euclidean balls on `𝕋ⁿ`.
* `euclideanUnitBallVol`: Euclidean unit ball volume `ω_n = π^{n/2} / Γ(n/2 + 1)`.
* `volume_torusBall_eq`: exact Haar volume `μ(B(x, r)) = ω_n r^n` for `0 < r ≤ 1/2`.
* `volume_torusBall_le`: upper bound `μ(B(x, R)) ≤ ω_n R^n` for all `R > 0`.
* `volume_torusBall_three_mul_le`: doubling bound `μ(B(x, 3r)) ≤ 3^n μ(B(x, r))` for `0 < r ≤ 1/2`.
* `vitali_covering_torus`: finite Vitali `3×` covering lemma on `𝕋ⁿ` (Lemma 0.3 / Vitali).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set

namespace BotgeAnalysis3Lean.Core

/-! ### Projection, quotient Euclidean norm, and metric -/

/-- Canonical quotient projection `ℝⁿ → 𝕋ⁿ = UnitAddTorus (Fin n)`. -/
def torusProj {n : ℕ} (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

/-- Quotient Euclidean norm on `𝕋ⁿ = UnitAddTorus (Fin n)`, defined coordinatewise via
the quotient norm on `UnitAddCircle = ℝ/ℤ`. -/
def torusNorm {n : ℕ} (x : UnitAddTorus (Fin n)) : ℝ :=
  Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)

/-- Quotient Euclidean distance on `𝕋ⁿ = UnitAddTorus (Fin n)`. -/
def torusDist {n : ℕ} (x y : UnitAddTorus (Fin n)) : ℝ :=
  torusNorm (x - y)

/-- Open ball of radius `r` around `x` in the quotient Euclidean metric on `𝕋ⁿ`. -/
def torusBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) : Set (UnitAddTorus (Fin n)) :=
  {y | torusDist y x < r}

/-- Closed ball of radius `r` around `x` in the quotient Euclidean metric on `𝕋ⁿ`. -/
def torusClosedBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) : Set (UnitAddTorus (Fin n)) :=
  {y | torusDist y x ≤ r}

/-- Volume `ω_n = √π^n / Γ(n / 2 + 1)` of the Euclidean unit ball in `ℝⁿ`. -/
def euclideanUnitBallVol (n : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

theorem euclideanUnitBallVol_pos (n : ℕ) : 0 < euclideanUnitBallVol n := by
  unfold euclideanUnitBallVol
  refine div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) ?_
  exact Real.Gamma_pos_of_pos (by positivity)

theorem torusNorm_nonneg {n : ℕ} (x : UnitAddTorus (Fin n)) : 0 ≤ torusNorm x :=
  Real.sqrt_nonneg _

theorem torusNorm_eq_euclidean {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusNorm x = ‖WithLp.toLp 2 (fun i : Fin n => ‖x i‖)‖ := by
  rw [torusNorm, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

@[simp]
theorem torusNorm_zero {n : ℕ} : torusNorm (0 : UnitAddTorus (Fin n)) = 0 := by
  simp [torusNorm]

@[simp]
theorem torusNorm_neg {n : ℕ} (x : UnitAddTorus (Fin n)) : torusNorm (-x) = torusNorm x := by
  simp [torusNorm]

theorem torusNorm_eq_zero {n : ℕ} {x : UnitAddTorus (Fin n)} :
    torusNorm x = 0 ↔ x = 0 := by
  rw [torusNorm_eq_euclidean, norm_eq_zero]
  constructor
  · intro h
    ext i
    have hi : ‖x i‖ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) h
    exact norm_eq_zero.mp hi
  · rintro rfl
    ext i
    simp

theorem torusNorm_add_le {n : ℕ} (x y : UnitAddTorus (Fin n)) :
    torusNorm (x + y) ≤ torusNorm x + torusNorm y := by
  rw [torusNorm_eq_euclidean, torusNorm_eq_euclidean, torusNorm_eq_euclidean]
  have hle :
      ‖WithLp.toLp 2 (fun i : Fin n => ‖(x + y) i‖)‖ ≤
        ‖WithLp.toLp 2 (fun i : Fin n => ‖x i‖) + WithLp.toLp 2 (fun i : Fin n => ‖y i‖)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have htri : ‖(x + y) i‖ ≤ ‖x i‖ + ‖y i‖ := norm_add_le (x i) (y i)
    have hnonneg : 0 ≤ ‖(x + y) i‖ := norm_nonneg _
    have hnonneg' : 0 ≤ ‖x i‖ + ‖y i‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hnonneg'] using
      sq_le_sq' (by linarith) htri
  exact hle.trans (norm_add_le _ _)

theorem torusNorm_le_half_sqrt {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusNorm x ≤ Real.sqrt n / 2 := by
  rw [torusNorm]
  have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ (n : ℝ) * (1 / 2) ^ 2 := by
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, ((1 / 2 : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖x i‖ ≤ 1 / 2 := by
            simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x i)
          exact sq_le_sq' (by linarith [norm_nonneg (x i)]) h1
      _ = (n : ℝ) * (1 / 2) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)
      ≤ Real.sqrt ((n : ℝ) * (1 / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n / 2 := by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring

theorem torusDist_nonneg {n : ℕ} (x y : UnitAddTorus (Fin n)) : 0 ≤ torusDist x y :=
  torusNorm_nonneg _

@[simp]
theorem torusDist_self {n : ℕ} (x : UnitAddTorus (Fin n)) : torusDist x x = 0 := by
  simp [torusDist]

theorem torusDist_eq_zero {n : ℕ} {x y : UnitAddTorus (Fin n)} :
    torusDist x y = 0 ↔ x = y := by
  rw [torusDist, torusNorm_eq_zero, sub_eq_zero]

theorem torusDist_comm {n : ℕ} (x y : UnitAddTorus (Fin n)) :
    torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, ← neg_sub y x, torusNorm_neg]

theorem torusDist_triangle {n : ℕ} (x y z : UnitAddTorus (Fin n)) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have hsub : x - z = (x - y) + (y - z) := by abel
  rw [torusDist, hsub]
  exact torusNorm_add_le (x - y) (y - z)

@[simp]
theorem torusDist_add_right {n : ℕ} (x y a : UnitAddTorus (Fin n)) :
    torusDist (x + a) (y + a) = torusDist x y := by
  simp [torusDist]

@[simp]
theorem torusDist_add_left {n : ℕ} (a x y : UnitAddTorus (Fin n)) :
    torusDist (a + x) (a + y) = torusDist x y := by
  simp [torusDist]

@[simp]
theorem torusDist_zero_right {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusDist x 0 = torusNorm x := by
  simp [torusDist]

@[simp]
theorem torusDist_zero_left {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusDist 0 x = torusNorm x := by
  simp [torusDist]

/-- Quotient Euclidean distance agrees with the infimum over integer lattice translates
`inf_{k ∈ ℤⁿ} |x₀ - y₀ + k|`. -/
theorem torusDist_eq_iInf {n : ℕ} (x₀ y₀ : Fin n → ℝ) :
    torusDist (torusProj x₀) (torusProj y₀) =
      ⨅ k : Fin n → ℤ, Real.sqrt (∑ i : Fin n, (x₀ i - y₀ i + (k i : ℝ)) ^ 2) := by
  have hle : ∀ k : Fin n → ℤ,
      torusDist (torusProj x₀) (torusProj y₀) ≤
        Real.sqrt (∑ i : Fin n, (x₀ i - y₀ i + (k i : ℝ)) ^ 2) := by
    intro k
    rw [torusDist, torusNorm]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have hcoord : ‖(torusProj x₀ - torusProj y₀) i‖ ≤ |x₀ i - y₀ i + (k i : ℝ)| := by
      have hmk : (torusProj x₀ - torusProj y₀) i = ((x₀ i - y₀ i : ℝ) : UnitAddCircle) := by
        simp [torusProj, QuotientAddGroup.mk_sub]
      rw [hmk, UnitAddCircle.norm_eq]
      have hrl := round_le (x₀ i - y₀ i) (-k i)
      simpa [sub_neg_eq_add] using hrl
    have hsq := sq_le_sq' (by linarith [norm_nonneg ((torusProj x₀ - torusProj y₀) i)]) hcoord
    simpa [sq_abs] using hsq
  have hbdd : BddBelow
      (Set.range fun k : Fin n → ℤ =>
        Real.sqrt (∑ i : Fin n, (x₀ i - y₀ i + (k i : ℝ)) ^ 2)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine le_antisymm (le_ciInf hle) ?_
  let k₀ : Fin n → ℤ := fun i => -round (x₀ i - y₀ i)
  refine (ciInf_le hbdd k₀).trans_eq ?_
  rw [torusDist, torusNorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmk : (torusProj x₀ - torusProj y₀) i = ((x₀ i - y₀ i : ℝ) : UnitAddCircle) := by
    simp [torusProj, QuotientAddGroup.mk_sub]
  rw [hmk, UnitAddCircle.norm_eq]
  simp [k₀, sub_eq_add_neg, sq_abs]

/-! ### Comparison with the product sup metric and topology -/

theorem dist_le_torusDist {n : ℕ} (x y : UnitAddTorus (Fin n)) :
    dist x y ≤ torusDist x y := by
  rw [dist_pi_le_iff (torusDist_nonneg x y)]
  intro i
  rw [dist_eq_norm, torusDist, torusNorm]
  have hle : ‖(x - y) i‖ ^ 2 ≤ ∑ j : Fin n, ‖(x - y) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(x - y) j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖x i - y i‖ = Real.sqrt (‖(x - y) i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ j : Fin n, ‖(x - y) j‖ ^ 2) := Real.sqrt_le_sqrt hle

theorem torusDist_le_sqrt_mul_dist {n : ℕ} (x y : UnitAddTorus (Fin n)) :
    torusDist x y ≤ Real.sqrt n * dist x y := by
  rw [torusDist, torusNorm]
  have hsum : ∑ i : Fin n, ‖(x - y) i‖ ^ 2 ≤ (n : ℝ) * dist x y ^ 2 := by
    calc ∑ i : Fin n, ‖(x - y) i‖ ^ 2
        ≤ ∑ _i : Fin n, dist x y ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : ‖(x - y) i‖ ≤ dist x y := by
            simpa [dist_eq_norm] using dist_le_pi_dist x y i
          exact sq_le_sq' (by linarith [norm_nonneg ((x - y) i)]) hi
      _ = (n : ℝ) * dist x y ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, ‖(x - y) i‖ ^ 2)
      ≤ Real.sqrt ((n : ℝ) * dist x y ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * Real.sqrt (dist x y ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n * dist x y := by rw [Real.sqrt_sq dist_nonneg]

theorem continuous_torusNorm (n : ℕ) : Continuous (torusNorm (n := n)) := by
  unfold torusNorm
  refine Real.continuous_sqrt.comp ?_
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun x : UnitAddTorus (Fin n) => ∑ i ∈ s, ‖x i‖ ^ 2) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using (continuous_const : Continuous (fun _ : UnitAddTorus (Fin n) => (0 : ℝ)))
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((continuous_apply a).norm).pow 2).add ih
  exact hsum Finset.univ

theorem continuous_torusDist (n : ℕ) :
    Continuous (fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) => torusDist p.1 p.2) :=
  (continuous_torusNorm n).comp (continuous_fst.sub continuous_snd)

/-! ### Open and closed balls on `𝕋ⁿ` -/

@[simp]
theorem mem_torusBall {n : ℕ} {x y : UnitAddTorus (Fin n)} {r : ℝ} :
    y ∈ torusBall x r ↔ torusDist y x < r := Iff.rfl

@[simp]
theorem mem_torusClosedBall {n : ℕ} {x y : UnitAddTorus (Fin n)} {r : ℝ} :
    y ∈ torusClosedBall x r ↔ torusDist y x ≤ r := Iff.rfl

theorem mem_torusBall_self {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr : 0 < r) :
    x ∈ torusBall x r := by
  simpa [torusBall] using hr

theorem torusBall_subset_torusBall {n : ℕ} {x : UnitAddTorus (Fin n)} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    torusBall x r₁ ⊆ torusBall x r₂ := fun _ hy => lt_of_lt_of_le hy h

theorem torusBall_subset_torusClosedBall {n : ℕ} {x : UnitAddTorus (Fin n)} {r : ℝ} :
    torusBall x r ⊆ torusClosedBall x r := fun _ hy => le_of_lt (mem_torusBall.mp hy)

theorem torusBall_eq_empty {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr : r ≤ 0) :
    torusBall x r = ∅ := by
  ext y
  simp only [mem_torusBall, mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (torusDist_nonneg y x)

theorem isOpen_torusBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    IsOpen (torusBall x r) := by
  have hcont : Continuous (fun y : UnitAddTorus (Fin n) => torusDist y x) :=
    (continuous_torusNorm n).comp (continuous_id.sub continuous_const)
  exact isOpen_Iio.preimage hcont

theorem isClosed_torusClosedBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    IsClosed (torusClosedBall x r) := by
  have hcont : Continuous (fun y : UnitAddTorus (Fin n) => torusDist y x) :=
    (continuous_torusNorm n).comp (continuous_id.sub continuous_const)
  exact isClosed_Iic.preimage hcont

theorem measurableSet_torusBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    MeasurableSet (torusBall x r) :=
  (isOpen_torusBall x r).measurableSet

theorem measurableSet_torusClosedBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    MeasurableSet (torusClosedBall x r) :=
  (isClosed_torusClosedBall x r).measurableSet

theorem torusBall_mem_nhds {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr : 0 < r) :
    torusBall x r ∈ 𝓝 x :=
  (isOpen_torusBall x r).mem_nhds (mem_torusBall_self x hr)

theorem metricBall_subset_torusBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    Metric.ball x (r / (Real.sqrt n + 1)) ⊆ torusBall x r := by
  intro y hy
  simp only [Metric.mem_ball] at hy
  simp only [mem_torusBall]
  have hpos : 0 < Real.sqrt n + 1 := by positivity
  calc torusDist y x
      ≤ Real.sqrt n * dist y x := torusDist_le_sqrt_mul_dist y x
    _ ≤ (Real.sqrt n + 1) * dist y x := by
        nlinarith [dist_nonneg (x := y) (y := x)]
    _ < (Real.sqrt n + 1) * (r / (Real.sqrt n + 1)) :=
        mul_lt_mul_of_pos_left hy hpos
    _ = r := mul_div_cancel₀ r hpos.ne'

theorem torusBall_subset_metricBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    torusBall x r ⊆ Metric.ball x r := fun _ hy =>
  lt_of_le_of_lt (dist_le_torusDist _ _) hy

theorem preimage_add_torusBall {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    (fun y => y + x) ⁻¹' torusBall x r = torusBall 0 r := by
  ext y
  simp [torusBall, torusDist]

theorem volume_torusBall_eq_zero {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    volume (torusBall x r) = volume (torusBall (0 : UnitAddTorus (Fin n)) r) := by
  have hmp : MeasurePreserving (fun y : UnitAddTorus (Fin n) => y + x) volume volume :=
    measurePreserving_add_right volume x
  rw [← hmp.measure_preimage (measurableSet_torusBall x r).nullMeasurableSet,
    preimage_add_torusBall]

/-! ### Exact Haar volume, general upper bound, and doubling -/

private theorem torusNorm_torusProj_eq_euclidean {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, v i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    torusNorm (torusProj v) = ‖WithLp.toLp 2 v‖ := by
  rw [torusNorm, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvi := hv i
  have habs : |v i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hvi.1], by linarith [hvi.2]⟩
  have hnorm : ‖(v i : UnitAddCircle)‖ = |v i| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using habs)
  simp [torusProj, hnorm, Real.norm_eq_abs]

/-- The quotient projection `ℝⁿ → 𝕋ⁿ` pushes the Lebesgue measure restricted to any unit
fundamental box `∏ i, (a_i, a_i + 1]` forward to the normalized Haar measure on `𝕋ⁿ`. -/
theorem torusProj_map_Ioc {n : ℕ} (a : Fin n → ℝ) :
    Measure.map (torusProj (n := n))
      ((volume : Measure (Fin n → ℝ)).restrict
        (Set.univ.pi fun i : Fin n => Set.Ioc (a i) (a i + 1))) =
      (volume : Measure (UnitAddTorus (Fin n))) := by
  have h1d : ∀ i : Fin n, Measure.map (fun x : ℝ => (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Set.Ioc (a i) (a i + 1))) =
      (volume : Measure UnitAddCircle) := fun i =>
    (AddCircle.measurePreserving_mk (T := (1 : ℝ)) (a i)).map_eq
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi fun i : Fin n => Set.Ioc (a i) (a i + 1)) =
      Measure.pi fun i : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (a i) (a i + 1)) := by
    rw [volume_pi, ← Measure.restrict_pi_pi]
  rw [hmeas]
  have hpi := Measure.pi_map_pi
    (μ := fun i : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (a i) (a i + 1)))
    (f := fun _ (x : ℝ) => (x : UnitAddCircle))
    (fun _ => QuotientAddGroup.continuous_mk.aemeasurable)
  change Measure.map (fun x i => (x i : UnitAddCircle))
      (Measure.pi fun i : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (a i) (a i + 1))) =
    Measure.pi fun _ : Fin n => (volume : Measure UnitAddCircle)
  rw [hpi]
  congr 1
  funext i
  exact h1d i

theorem continuous_torusProj (n : ℕ) : Continuous (torusProj (n := n)) :=
  continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)

/-- Measure of any measurable set `S ⊆ 𝕋ⁿ` equals the Lebesgue measure of its preimage inside
any unit fundamental box `∏ i, (a_i, a_i + 1]`. -/
theorem volume_torus_eq_preimage_Ioc {n : ℕ} (a : Fin n → ℝ)
    {S : Set (UnitAddTorus (Fin n))} (hS : MeasurableSet S) :
    volume S = volume ((Set.univ.pi fun i : Fin n => Set.Ioc (a i) (a i + 1)) ∩
      (torusProj ⁻¹' S)) := by
  have hmap := torusProj_map_Ioc a
  rw [← hmap, Measure.map_apply (continuous_torusProj n).measurable hS,
    Measure.restrict_apply (hS.preimage (continuous_torusProj n).measurable), Set.inter_comm]

private theorem volume_torusBall_zero_eq_inter {n : ℕ} (R : ℝ) :
    volume (torusBall (0 : UnitAddTorus (Fin n)) R) =
      volume ({v : Fin n → ℝ | ∀ i, v i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} ∩
        (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) := by
  let a : Fin n → ℝ := fun _ => -(1 / 2 : ℝ)
  rw [volume_torus_eq_preimage_Ioc a (measurableSet_torusBall 0 R)]
  congr 1
  ext v
  simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq, Set.mem_preimage,
    Metric.mem_ball, dist_zero_right, mem_torusBall, torusDist_zero_right]
  refine and_congr_right fun hv => ?_
  rw [torusNorm_torusProj_eq_euclidean hv]

/-- General upper bound `μ(B(x, R)) ≤ ω_n R^n` for every `R > 0`. -/
theorem volume_torusBall_le {n : ℕ} (x : UnitAddTorus (Fin n)) {R : ℝ} (hR : 0 < R) :
    volume (torusBall x R) ≤ ENNReal.ofReal (euclideanUnitBallVol n * R ^ n) := by
  rw [volume_torusBall_eq_zero]
  cases n with
  | zero =>
    have h1 : volume (torusBall (0 : UnitAddTorus (Fin 0)) R) ≤ volume (Set.univ :
        Set (UnitAddTorus (Fin 0))) := measure_mono (Set.subset_univ _)
    have huniv : volume (Set.univ : Set (UnitAddTorus (Fin 0))) = 1 := by
      simp [MeasureTheory.volume_pi]
    simpa [euclideanUnitBallVol, huniv] using h1
  | succ m =>
    rw [volume_torusBall_zero_eq_inter]
    calc volume ({v : Fin (m + 1) → ℝ |
            ∀ i, v i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} ∩
            (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
        ≤ volume (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
          measure_mono Set.inter_subset_right
      _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
          (PiLp.volume_preserving_toLp (Fin (m + 1))).measure_preimage
            Metric.isOpen_ball.measurableSet.nullMeasurableSet
      _ = ENNReal.ofReal R ^ (m + 1) * ENNReal.ofReal (euclideanUnitBallVol (m + 1)) := by
          simpa [euclideanUnitBallVol, Fintype.card_fin] using
            EuclideanSpace.volume_ball (Fin (m + 1)) 0 R
      _ = ENNReal.ofReal (euclideanUnitBallVol (m + 1) * R ^ (m + 1)) := by
          rw [mul_comm, ← ENNReal.ofReal_pow hR.le,
            ← ENNReal.ofReal_mul (euclideanUnitBallVol_pos _).le]

/-- Exact Haar volume `μ(B(x, r)) = ω_n r^n` for every `0 < r ≤ 1/2`. -/
theorem volume_torusBall_eq {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    volume (torusBall x r) = ENNReal.ofReal (euclideanUnitBallVol n * r ^ n) := by
  rw [volume_torusBall_eq_zero]
  cases n with
  | zero =>
    have huniv : torusBall (0 : UnitAddTorus (Fin 0)) r = Set.univ := by
      ext y
      simp only [mem_torusBall, Set.mem_univ, iff_true]
      have hy : y = 0 := Subsingleton.elim y 0
      simpa [hy] using hr₀
    rw [huniv]
    simp [euclideanUnitBallVol, MeasureTheory.volume_pi]
  | succ m =>
    rw [volume_torusBall_zero_eq_inter]
    have hsub :
        (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) ⊆
          {v : Fin (m + 1) → ℝ |
            ∀ i, v i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} := by
      intro v hv i
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hv
      have hi : |v i| < r := by
        have h1 : |v i| ≤ ‖WithLp.toLp 2 v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) i
        exact lt_of_le_of_lt h1 hv
      rw [abs_lt] at hi
      exact ⟨by linarith, by linarith⟩
    rw [Set.inter_eq_right.mpr hsub]
    rw [(PiLp.volume_preserving_toLp (Fin (m + 1))).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    have hvol := EuclideanSpace.volume_ball (Fin (m + 1)) 0 r
    simp only [Fintype.card_fin] at hvol
    rw [hvol, mul_comm, ← ENNReal.ofReal_pow hr₀.le]
    change ENNReal.ofReal (euclideanUnitBallVol (m + 1)) * ENNReal.ofReal (r ^ (m + 1)) = _
    rw [← ENNReal.ofReal_mul (euclideanUnitBallVol_pos _).le]

theorem volume_torusBall_pos {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr₀ : 0 < r) :
    0 < volume (torusBall x r) := by
  let r' : ℝ := min r (1 / 2)
  have hr'0 : 0 < r' := lt_min hr₀ (by norm_num)
  have hr'1 : r' ≤ 1 / 2 := min_le_right _ _
  have hmono : volume (torusBall x r') ≤ volume (torusBall x r) :=
    measure_mono (torusBall_subset_torusBall (min_le_left _ _))
  rw [volume_torusBall_eq x hr'0 hr'1] at hmono
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (mul_pos (euclideanUnitBallVol_pos n) (pow_pos hr'0 n))) hmono

theorem volume_torusBall_ne_zero {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr₀ : 0 < r) :
    volume (torusBall x r) ≠ 0 :=
  (volume_torusBall_pos x hr₀).ne'

theorem volume_torusBall_ne_top {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    volume (torusBall x r) ≠ ⊤ :=
  measure_ne_top volume _

theorem volume_real_torusBall_eq {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    volume.real (torusBall x r) = euclideanUnitBallVol n * r ^ n := by
  rw [Measure.real, volume_torusBall_eq x hr₀ hr₁,
    ENNReal.toReal_ofReal (mul_nonneg (euclideanUnitBallVol_pos n).le (pow_nonneg hr₀.le n))]

theorem volume_real_torusBall_pos {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr₀ : 0 < r) :
    0 < volume.real (torusBall x r) :=
  ENNReal.toReal_pos (volume_torusBall_ne_zero x hr₀) (volume_torusBall_ne_top x r)

theorem volume_real_torusBall_le {n : ℕ} (x : UnitAddTorus (Fin n)) {R : ℝ} (hR : 0 < R) :
    volume.real (torusBall x R) ≤ euclideanUnitBallVol n * R ^ n := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_torusBall_le x hR)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (euclideanUnitBallVol_pos n).le (pow_nonneg hR.le n))] at h

/-- Scaling inequality `μ(B(x, c r)) ≤ c^n μ(B(x, r))` for `0 < r ≤ 1/2` and `c > 0`. -/
theorem volume_torusBall_mul_le {n : ℕ} (x : UnitAddTorus (Fin n)) {r c : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (hc : 0 < c) :
    volume (torusBall x (c * r)) ≤ ENNReal.ofReal (c ^ n) * volume (torusBall x r) := by
  rw [volume_torusBall_eq x hr₀ hr₁]
  refine (volume_torusBall_le x (mul_pos hc hr₀)).trans_eq ?_
  rw [mul_pow, ← ENNReal.ofReal_mul (pow_nonneg hc.le n)]
  congr 1
  ring

/-- Doubling inequality `μ(B(x, 3r)) ≤ 3^n μ(B(x, r))` for every `0 < r ≤ 1/2`. -/
theorem volume_torusBall_three_mul_le {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    volume (torusBall x (3 * r)) ≤ (3 : ℝ≥0∞) ^ n * volume (torusBall x r) := by
  have h := volume_torusBall_mul_le x hr₀ hr₁ (by norm_num : (0 : ℝ) < 3)
  have h3 : ENNReal.ofReal ((3 : ℝ) ^ n) = (3 : ℝ≥0∞) ^ n := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  rwa [h3] at h

/-! ### Finite Vitali `3×` covering lemma on `𝕋ⁿ` -/

private theorem vitali_covering_torus_aux {n : ℕ} {ι : Type*}
    (x : ι → UnitAddTorus (Fin n)) (r : ι → ℝ) :
    ∀ k : ℕ, ∀ s : Finset ι, s.card ≤ k →
      (∀ i ∈ s, 0 < r i) →
      ∃ t ⊆ s,
        (t : Set ι).PairwiseDisjoint (fun i => torusBall (x i) (r i)) ∧
        (⋃ i ∈ s, torusBall (x i) (r i)) ⊆ (⋃ i ∈ t, torusBall (x i) (3 * r i)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hcard _
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hs
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | succ k ih =>
    intro s hcard hr
    by_cases hne : s.Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image r hne
      classical
      let s' : Finset ι :=
        s.filter fun i => Disjoint (torusBall (x i) (r i)) (torusBall (x i₀) (r i₀))
      have hi₀_not : i₀ ∉ s' := by
        simp only [s', Finset.mem_filter, not_and]
        intro _ hdisj
        have hmem := mem_torusBall_self (x i₀) (hr i₀ hi₀)
        exact Set.disjoint_left.mp hdisj hmem hmem
      have hs'_lt : s'.card < s.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => hi₀_not (hsub hi₀)⟩
      have hs'_le : s'.card ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le hs'_lt hcard)
      obtain ⟨t', ht'_sub, ht'_disj, ht'_cov⟩ :=
        ih s' hs'_le fun i hi => hr i (Finset.filter_subset _ _ hi)
      refine ⟨insert i₀ t', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hi₀ (ht'_sub.trans (Finset.filter_subset _ _))
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha
        · rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact (Finset.mem_filter.mp (ht'_sub hb)).2.symm
        · rcases hb with rfl | hb
          · exact (Finset.mem_filter.mp (ht'_sub ha)).2
          · exact ht'_disj ha hb hab
      · intro y hy
        simp only [Set.mem_iUnion] at hy
        obtain ⟨i, hi, hyi⟩ := hy
        by_cases his' : i ∈ s'
        · have hy' : y ∈ ⋃ j ∈ t', torusBall (x j) (3 * r j) :=
            ht'_cov (Set.mem_biUnion his' hyi)
          simp only [Set.mem_iUnion] at hy'
          obtain ⟨j, hj, hyj⟩ := hy'
          exact Set.mem_biUnion (Finset.mem_insert_of_mem hj) hyj
        · have hnotdisj : ¬ Disjoint (torusBall (x i) (r i)) (torusBall (x i₀) (r i₀)) := by
            intro hdisj
            exact his' (Finset.mem_filter.mpr ⟨hi, hdisj⟩)
          rw [Set.not_disjoint_iff] at hnotdisj
          obtain ⟨z, hzi, hzi₀⟩ := hnotdisj
          refine Set.mem_biUnion (Finset.mem_insert_self i₀ t') ?_
          simp only [mem_torusBall] at hyi hzi hzi₀ ⊢
          have hri : r i ≤ r i₀ := hmax i hi
          have h1 := torusDist_triangle y (x i) (x i₀)
          have h2 := torusDist_triangle (x i) z (x i₀)
          rw [torusDist_comm (x i) z] at h2
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- **Vitali Covering Lemma on `𝕋ⁿ` (Lemma 0.3).**
Every finite family of open Euclidean balls `{B(x_i, r_i)}_{i ∈ s}` on `𝕋ⁿ` with `0 < r_i ≤ 1/2`
admits a pairwise disjoint subfamily `t ⊆ s` whose `3×` dilates cover the union, yielding the
measure bound `μ(⋃_{i ∈ s} B(x_i, r_i)) ≤ 3^n ∑_{i ∈ t} μ(B(x_i, r_i))`. -/
theorem vitali_covering_torus {n : ℕ} {ι : Type*} (s : Finset ι)
    (x : ι → UnitAddTorus (Fin n)) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i ∧ r i ≤ 1 / 2) :
    ∃ t ⊆ s,
      (t : Set ι).PairwiseDisjoint (fun i => torusBall (x i) (r i)) ∧
      (⋃ i ∈ s, torusBall (x i) (r i)) ⊆ (⋃ i ∈ t, torusBall (x i) (3 * r i)) ∧
      volume (⋃ i ∈ s, torusBall (x i) (r i)) ≤
        (3 : ℝ≥0∞) ^ n * ∑ i ∈ t, volume (torusBall (x i) (r i)) := by
  classical
  obtain ⟨t, ht_sub, ht_disj, ht_cov⟩ :=
    vitali_covering_torus_aux x r s.card s le_rfl (fun i hi => (hr i hi).1)
  refine ⟨t, ht_sub, ht_disj, ht_cov, ?_⟩
  calc volume (⋃ i ∈ s, torusBall (x i) (r i))
      ≤ volume (⋃ i ∈ t, torusBall (x i) (3 * r i)) := measure_mono ht_cov
    _ ≤ ∑ i ∈ t, volume (torusBall (x i) (3 * r i)) := measure_biUnion_finset_le t _
    _ ≤ ∑ i ∈ t, (3 : ℝ≥0∞) ^ n * volume (torusBall (x i) (r i)) :=
        Finset.sum_le_sum fun i hi =>
          volume_torusBall_three_mul_le (x i) (hr i (ht_sub hi)).1 (hr i (ht_sub hi)).2
    _ = (3 : ℝ≥0∞) ^ n * ∑ i ∈ t, volume (torusBall (x i) (r i)) :=
        (Finset.mul_sum t _ _).symm

end BotgeAnalysis3Lean.Core
