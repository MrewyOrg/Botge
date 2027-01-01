/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.LeviCivita

/-!
# Smooth torus integration, covariant divergence, and curved Bochner–Weitzenböck identity

For any smooth uniformly elliptic `ℤⁿ`-periodic Riemannian metric `g : SmoothMetric n`, this
module proves:

* `spIntegral`: canonical integral `∫_{[0,1]^n} f(x) dx` on `SmoothPeriodic n`, with linearity,
  nonnegativity, strict positivity for nonnegative nonzero continuous periodic functions,
  `spIntegral_partialDeriv_eq_zero`, and `spIntegral_ibp`.
* `spIntegral_curvedDiv_eq_zero`: Riemannian divergence theorem on `𝕋ⁿ` using Voss–Weyl and
  upper metric compatibility.
* `spIntegral_covDeriv_ibp`: exact covariant integration by parts on smooth 1-forms and
  `(0,2)`-tensors.
* `bochner_weitzenbock_oneForm`: the exact integrated curved Bochner–Weitzenböck identity
  with verified **`+Ric_g`** sign:
  `‖dη‖²_{L²_g} + ‖d*_g η‖²_{L²_g} = ‖∇^g η‖²_{L²_g} + ∫_{𝕋ⁿ} Ric_g(η♯, η♯) √(det g) dx`.
* `parallel_of_harmonic_ricci_nonneg`: if `dη = 0`, `d*_g η = 0`, and `Ric_g ≥ 0`, then
  `∇^g η ≡ 0` and `Ric_g(η♯, η♯) ≡ 0` everywhere.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff
open MeasureTheory BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: Smooth periodic integral and divergence theorem on `𝕋ⁿ` -/

/-- Canonical torus integral `∫_{(0,1]^n} f(x) dx` of a smooth `ℤⁿ`-periodic function. -/
def spIntegral {n : ℕ} (f : SmoothPeriodic n) : ℝ :=
  ∫ x in unitCube n, f x

theorem spIntegral_integrable {n : ℕ} (f : SmoothPeriodic n) :
    IntegrableOn f.toFun (unitCube n) volume := by
  have hc : ContinuousOn f.toFun (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    f.continuous.continuousOn
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : unitCube n ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
    fun _ hx i hi => Set.Ioc_subset_Icc_self (hx i hi)
  exact (hc.integrableOn_compact hcomp).mono_set hsub

theorem spIntegral_add {n : ℕ} (f g : SmoothPeriodic n) :
    spIntegral (f + g) = spIntegral f + spIntegral g :=
  integral_add (spIntegral_integrable f) (spIntegral_integrable g)

theorem spIntegral_sub {n : ℕ} (f g : SmoothPeriodic n) :
    spIntegral (f - g) = spIntegral f - spIntegral g :=
  integral_sub (spIntegral_integrable f) (spIntegral_integrable g)

theorem spIntegral_neg {n : ℕ} (f : SmoothPeriodic n) :
    spIntegral (-f) = -spIntegral f :=
  integral_neg f.toFun

theorem spIntegral_smul {n : ℕ} (c : ℝ) (f : SmoothPeriodic n) :
    spIntegral (c • f) = c * spIntegral f :=
  integral_const_mul c f.toFun

theorem spIntegral_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SmoothPeriodic n) :
    spIntegral (∑ i ∈ s, f i) = ∑ i ∈ s, spIntegral (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spIntegral]
  | insert a s ha ih => simp [Finset.sum_insert ha, spIntegral_add, ih]

theorem spIntegral_nonneg {n : ℕ} {f : SmoothPeriodic n} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ spIntegral f :=
  setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => hf x

/-- A nonnegative smooth `ℤⁿ`-periodic function with zero integral vanishes identically. -/
theorem eq_zero_of_spIntegral_eq_zero {n : ℕ} {f : SmoothPeriodic n}
    (hf : ∀ x, 0 ≤ f x) (h0 : spIntegral f = 0) : ∀ x, f x = 0 := by
  intro x
  let k : Freq n := fun i => ⌊x i⌋
  let y : Fin n → ℝ := x + fun i => ((-k i : ℤ) : ℝ)
  have hfy : f y = f x := f.periodic x (-k)
  rw [← hfy]
  by_contra hne
  have hpos : 0 < f y := lt_of_le_of_ne (hf y) (Ne.symm hne)
  have hopen : IsOpen {z : Fin n → ℝ | f y / 2 < f z} :=
    isOpen_lt continuous_const f.continuous
  have hmem : y ∈ {z : Fin n → ℝ | f y / 2 < f z} := by
    change f y / 2 < f y; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hmem
  -- Shift by small amount inside (0,1)^n
  let z : Fin n → ℝ := fun i => if y i = 0 then min (ε / 4) (1 / 2)
    else if y i = 1 then 1 - min (ε / 4) (1 / 2) else y i
  have hzy_dist : dist z y < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    change |z i - y i| < ε
    dsimp only [z]
    split_ifs with h0i h1i
    · rw [h0i, sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · rw [h1i]
      have hm : 0 < min (ε / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
      rw [show 1 - min (ε / 4) (1 / 2) - 1 = -min (ε / 4) (1 / 2) by ring, abs_neg,
        abs_of_pos hm]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp [hε]
  have hz_cube : z ∈ Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) 1 := fun i _ => by
    have hylo : 0 ≤ y i := by
      simp only [y, Pi.add_apply, Int.cast_neg, k]; linarith [Int.floor_le (x i)]
    have hyhi : y i ≤ 1 := by
      simp only [y, Pi.add_apply, Int.cast_neg, k]; linarith [Int.lt_floor_add_one (x i)]
    have hm_pos : 0 < min (ε / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hm_le : min (ε / 4) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    dsimp only [z]
    split_ifs with h0i h1i
    · exact ⟨hm_pos, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨lt_of_le_of_ne hylo (Ne.symm h0i), lt_of_le_of_ne hyhi h1i⟩
  let U : Set (Fin n → ℝ) :=
    (Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ∩ {w | f y / 2 < f w}
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).inter hopen
  have hU_ne : U.Nonempty := ⟨z, hz_cube, hball hzy_dist⟩
  have hU_sub : U ⊆ unitCube n := fun w hw i hi => Set.Ioo_subset_Ioc_self (hw.1 i hi)
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_fin : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono hU_sub) (by
      rw [unitCube, volume_pi_pi]
      simp)
  have hlow : (f y / 2) * (volume U).toReal ≤ spIntegral f := by
    calc (f y / 2) * (volume U).toReal
        = ∫ _ in U, (f y / 2) := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ w in U, f w :=
          setIntegral_mono_on (integrableOn_const hU_fin.ne)
            ((spIntegral_integrable f).mono_set hU_sub) hU_open.measurableSet
            fun w hw => le_of_lt hw.2
      _ ≤ ∫ w in unitCube n, f w :=
          setIntegral_mono_set (spIntegral_integrable f)
            (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hU_sub)
  have hmul_pos : 0 < (f y / 2) * (volume U).toReal :=
    mul_pos (by linarith) (ENNReal.toReal_pos hU_pos.ne' hU_fin.ne)
  linarith

/-- Periodic divergence theorem on `𝕋ⁿ`: `∫_{𝕋ⁿ} ∂_j f = 0`. -/
theorem spIntegral_partialDeriv_eq_zero {n : ℕ} (j : Fin n) (f : SmoothPeriodic n) :
    spIntegral (SmoothPeriodic.partialDeriv n j f) = 0 := by
  have h := periodicFourierCoeff_partialDeriv n j f 0
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul] at h
  have hc : periodicFourierCoeff n (SmoothPeriodic.partialDeriv n j f) 0 =
      ((spIntegral (SmoothPeriodic.partialDeriv n j f) : ℝ) : ℂ) := by
    rw [periodicFourierCoeff, spIntegral]
    simp only [neg_zero, torusChar_zero, mul_one]
    exact integral_ofReal
  rw [hc] at h
  exact Complex.ofReal_eq_zero.mp h.symm

/-- Integration by parts on `𝕋ⁿ`: `∫ a · ∂_j b = - ∫ (∂_j a) · b`. -/
theorem spIntegral_ibp {n : ℕ} (j : Fin n) (a b : SmoothPeriodic n) :
    spIntegral (a * SmoothPeriodic.partialDeriv n j b) =
      -spIntegral (SmoothPeriodic.partialDeriv n j a * b) := by
  have h := spIntegral_partialDeriv_eq_zero j (a * b)
  rw [sp_pd_mul, spIntegral_add] at h
  linarith

/-- **Riemannian divergence theorem on `𝕋ⁿ`** for a smooth contravariant vector field `V`:
`∫_{𝕋ⁿ} (∑_i (∂_i V^i + ∑_k Γ^i_{ik} V^k)) √(det g) = 0`. -/
theorem spIntegral_covDivVec_eq_zero {n : ℕ} (g : SmoothMetric n)
    (V : Fin n → SmoothPeriodic n) :
    spIntegral (sqrtDetSmooth g *
      ∑ i : Fin n, (SmoothPeriodic.partialDeriv n i (V i) +
        ∑ k : Fin n, christoffel g i i k * V k)) = 0 := by
  have hpt : sqrtDetSmooth g *
      ∑ i : Fin n, (SmoothPeriodic.partialDeriv n i (V i) +
        ∑ k : Fin n, christoffel g i i k * V k) =
      ∑ i : Fin n, SmoothPeriodic.partialDeriv n i (sqrtDetSmooth g * V i) := by
    apply sp_ext; intro x
    rw [sp_mul_apply, sp_sum_apply, sp_sum_apply, Finset.mul_sum]
    have hpd : ∑ i : Fin n, SmoothPeriodic.partialDeriv n i (sqrtDetSmooth g * V i) x =
        (∑ i : Fin n, sqrtDetSmooth g x * SmoothPeriodic.partialDeriv n i (V i) x) +
        (∑ i : Fin n, ∑ k : Fin n, sqrtDetSmooth g x * christoffel g k i k x * V i x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply, partialDeriv_sqrtDetSmooth]
      rw [show sqrtDetSmooth g x * (∑ k : Fin n, christoffel g k i k x) * V i x =
        ∑ k : Fin n, sqrtDetSmooth g x * christoffel g k i k x * V i x by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring]
      ring
    rw [hpd]
    simp_rw [sp_add_apply, sp_sum_apply, sp_mul_apply, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show christoffel g i i k x = christoffel g i k i x from
      congrArg (fun f : SmoothPeriodic n => f x) (christoffel_symm g i i k)]
    ring
  rw [hpt, spIntegral_sum]
  exact Finset.sum_eq_zero fun i _ => spIntegral_partialDeriv_eq_zero i _

/-- Pointwise exterior derivative squared norm `|dη|²_g` of a smooth 1-form. -/
def d1NormSqPt {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n) : SmoothPeriodic n :=
  (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    gInvEntry g i a * gInvEntry g j b *
      (covDeriv1 g eta i j - covDeriv1 g eta j i) *
      (covDeriv1 g eta a b - covDeriv1 g eta b a)

/-- Pointwise codifferential `d*_g η = -∑_{i,j} g^{ij} (∇_i η)_j` of a smooth 1-form. -/
def dStar1Pt {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n) : SmoothPeriodic n :=
  - ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * covDeriv1 g eta i j

/-- Pointwise covariant derivative squared norm `|∇^g η|²_g`. -/
def covNormSqPt {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n) : SmoothPeriodic n :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    gInvEntry g i a * gInvEntry g j b * covDeriv1 g eta i j * covDeriv1 g eta a b

/-- Pointwise Ricci quadratic form `Ric_g(η♯, η♯)`. -/
def ricciQuadPt {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n) : SmoothPeriodic n :=
  ∑ i : Fin n, ∑ l : Fin n, ricci g i l *
    (∑ j : Fin n, gInvEntry g i j * eta j) *
    (∑ p : Fin n, gInvEntry g l p * eta p)

/-- Covariant derivative of the scalar `d*_g η`:
`∂_i (∑_{a,b} g^{ab} (∇_a η)_b) = ∑_{a,b} g^{ab} (∇²_{i,a} η)_b`. -/
private theorem partialDeriv_trace_covDeriv1 {n : ℕ} (g : SmoothMetric n)
    (eta : Fin n → SmoothPeriodic n) (i : Fin n) (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n i
      (∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b * covDeriv1 g eta a b) x =
    ∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b x * covDeriv2 g eta i a b x := by
  rw [sp_pd_sum, sp_sum_apply]
  simp_rw [sp_pd_sum, sp_sum_apply, sp_pd_mul, sp_add_apply, sp_mul_apply,
    partialDeriv_gInvEntry, covDeriv2, sp_sub_apply, sp_sum_apply, sp_mul_apply]
  have h1 : ∀ (a b : Fin n),
      (- ∑ l : Fin n, (christoffel g a i l x * gInvEntry g l b x +
                       christoffel g b i l x * gInvEntry g a l x)) * covDeriv1 g eta a b x +
      gInvEntry g a b x * SmoothPeriodic.partialDeriv n i (covDeriv1 g eta a b) x =
      gInvEntry g a b x * SmoothPeriodic.partialDeriv n i (covDeriv1 g eta a b) x -
      (∑ l : Fin n, christoffel g a i l x * gInvEntry g l b x * covDeriv1 g eta a b x) -
      (∑ l : Fin n, christoffel g b i l x * gInvEntry g a l x * covDeriv1 g eta a b x) :=
    fun a b => by
      rw [neg_mul, Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.sum_mul]; ring
  simp_rw [h1, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  have s1 : ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
      christoffel g a i l x * gInvEntry g l b x * covDeriv1 g eta a b x =
      ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
      gInvEntry g a b x * (christoffel g p i a x * covDeriv1 g eta p b x) := by
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
            christoffel g a i l x * gInvEntry g l b x * covDeriv1 g eta a b x
        = ∑ a : Fin n, ∑ l : Fin n, ∑ b : Fin n,
            christoffel g a i l x * gInvEntry g l b x * covDeriv1 g eta a b x :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            christoffel g a i l x * gInvEntry g l b x * covDeriv1 g eta a b x :=
          Finset.sum_comm
      _ = ∑ l : Fin n, ∑ b : Fin n, ∑ a : Fin n,
            gInvEntry g l b x * (christoffel g a i l x * covDeriv1 g eta a b x) :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s2 : ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
      christoffel g b i l x * gInvEntry g a l x * covDeriv1 g eta a b x =
      ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
      gInvEntry g a b x * (christoffel g p i b x * covDeriv1 g eta a p x) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
    have hsym := congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g a l)
    rw [hsym]; ring
  rw [s1, s2]

/-- Exact Riemannian divergence identity (summed over `i`):
`∑_i ∂_i (√det g · ∑_j g^{ij} U_j) = √det g · ∑_{i,j} g^{ij} (∇_i U)_j`. -/
theorem covDiv_eq_coordDiv {n : ℕ} (g : SmoothMetric n) (U : Fin n → SmoothPeriodic n)
    (x : Fin n → ℝ) :
    ∑ i : Fin n, SmoothPeriodic.partialDeriv n i
      (sqrtDetSmooth g * ∑ j : Fin n, gInvEntry g i j * U j) x =
    sqrtDetSmooth g x * ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * covDeriv1 g U i j x := by
  have h1 : ∀ i : Fin n,
      SmoothPeriodic.partialDeriv n i (sqrtDetSmooth g * ∑ j : Fin n, gInvEntry g i j * U j) x =
      (sqrtDetSmooth g x * ∑ k : Fin n, christoffel g k i k x) *
        (∑ j : Fin n, gInvEntry g i j x * U j x) +
      sqrtDetSmooth g x * ∑ j : Fin n,
        ((- ∑ l : Fin n, (christoffel g i i l x * gInvEntry g l j x +
                          christoffel g j i l x * gInvEntry g i l x)) * U j x +
         gInvEntry g i j x * SmoothPeriodic.partialDeriv n i (U j) x) := fun i => by
    rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply, sp_pd_sum, sp_sum_apply,
      partialDeriv_sqrtDetSmooth]
    rw [sp_sum_apply]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun (j : Fin n) _ => ?_
    rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply, partialDeriv_gInvEntry]
  simp_rw [h1]
  rw [Finset.sum_add_distrib]
  have hcancel :
      (∑ i : Fin n, (sqrtDetSmooth g x * ∑ k : Fin n, christoffel g k i k x) *
        (∑ j : Fin n, gInvEntry g i j x * U j x)) +
      (∑ i : Fin n, sqrtDetSmooth g x * ∑ j : Fin n,
        (- ∑ l : Fin n, christoffel g i i l x * gInvEntry g l j x) * U j x) = 0 := by
    have hL : ∑ i : Fin n, (sqrtDetSmooth g x * ∑ k : Fin n, christoffel g k i k x) *
        (∑ j : Fin n, gInvEntry g i j x * U j x) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        sqrtDetSmooth g x * christoffel g k i k x * (gInvEntry g i j x * U j x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hR : ∑ i : Fin n, sqrtDetSmooth g x * ∑ j : Fin n,
        (- ∑ l : Fin n, christoffel g i i l x * gInvEntry g l j x) * U j x =
      - ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        sqrtDetSmooth g x * (christoffel g i i l x * gInvEntry g l j x * U j x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum]
    rw [hL, hR, add_eq_zero_iff_eq_neg, neg_neg]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            sqrtDetSmooth g x * christoffel g k i k x * (gInvEntry g i j x * U j x)
        = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
            sqrtDetSmooth g x * christoffel g k i k x * (gInvEntry g i j x * U j x) :=
          Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
            sqrtDetSmooth g x * christoffel g k i k x * (gInvEntry g i j x * U j x) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            sqrtDetSmooth g x * christoffel g k i k x * (gInvEntry g i j x * U j x) :=
          Finset.sum_comm
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            sqrtDetSmooth g x * (christoffel g k k i x * gInvEntry g i j x * U j x) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => by
              rw [show christoffel g k i k x = christoffel g k k i x from
                congrArg (fun f : SmoothPeriodic n => f x) (christoffel_symm g k i k)]
              ring
  have hrem :
      ∑ i : Fin n, sqrtDetSmooth g x * ∑ j : Fin n,
        ((- ∑ l : Fin n, christoffel g j i l x * gInvEntry g i l x) * U j x +
         gInvEntry g i j x * SmoothPeriodic.partialDeriv n i (U j) x) =
      sqrtDetSmooth g x * ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * covDeriv1 g U i j x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [covDeriv1, sp_sub_apply, sp_sum_apply, sp_mul_apply, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, Finset.sum_mul]
    have hs : ∑ j : Fin n, ∑ l : Fin n,
        christoffel g j i l x * gInvEntry g i l x * U j x =
      ∑ j : Fin n, ∑ l : Fin n, gInvEntry g i j x * (christoffel g l i j x * U l x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hs]; ring
  have hsplit : ∑ i : Fin n, sqrtDetSmooth g x * ∑ j : Fin n,
        ((- ∑ l : Fin n, (christoffel g i i l x * gInvEntry g l j x +
                          christoffel g j i l x * gInvEntry g i l x)) * U j x +
         gInvEntry g i j x * SmoothPeriodic.partialDeriv n i (U j) x) =
      (∑ i : Fin n, sqrtDetSmooth g x * ∑ j : Fin n,
        (- ∑ l : Fin n, christoffel g i i l x * gInvEntry g l j x) * U j x) +
      (∑ i : Fin n, sqrtDetSmooth g x * ∑ j : Fin n,
        ((- ∑ l : Fin n, christoffel g j i l x * gInvEntry g i l x) * U j x +
         gInvEntry g i j x * SmoothPeriodic.partialDeriv n i (U j) x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]; ring
  rw [hsplit, ← add_assoc, hcancel, zero_add, hrem]

/-- Helper: covariant divergence of `V^i = ∑_j g^{ij} η_j · f` equals
`f · ∑_{i,j} g^{ij} (∇_i η)_j + ∑_{i,j} g^{ij} η_j · ∂_i f`. -/
theorem spIntegral_div_scalar_mul_oneForm {n : ℕ} (g : SmoothMetric n)
    (eta : Fin n → SmoothPeriodic n) (f : SmoothPeriodic n) :
    spIntegral (sqrtDetSmooth g *
      (f * ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * covDeriv1 g eta i j)) =
    -spIntegral (sqrtDetSmooth g *
      ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * eta j * SmoothPeriodic.partialDeriv n i f) := by
  have hdiv := spIntegral_covDivVec_eq_zero g
    (fun i => f * ∑ j : Fin n, gInvEntry g i j * eta j)
  have hpt : sqrtDetSmooth g *
      ∑ i : Fin n, (SmoothPeriodic.partialDeriv n i
          (f * ∑ j : Fin n, gInvEntry g i j * eta j) +
        ∑ k : Fin n, christoffel g i i k * (f * ∑ j : Fin n, gInvEntry g k j * eta j)) =
      sqrtDetSmooth g *
        (f * ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * covDeriv1 g eta i j) +
      sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * eta j *
          SmoothPeriodic.partialDeriv n i f := by
    apply sp_ext; intro x
    have hcov := covDiv_eq_coordDiv g eta x
    have hsd_div : sqrtDetSmooth g x *
        ∑ i : Fin n, (SmoothPeriodic.partialDeriv n i
            (f * ∑ j : Fin n, gInvEntry g i j * eta j) x +
          ∑ k : Fin n, christoffel g i i k x * (f x * ∑ j : Fin n, gInvEntry g k j x * eta j x)) =
        ∑ i : Fin n, SmoothPeriodic.partialDeriv n i
          (sqrtDetSmooth g * (f * ∑ j : Fin n, gInvEntry g i j * eta j)) x := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin n,
          SmoothPeriodic.partialDeriv n i
            (sqrtDetSmooth g * (f * ∑ j : Fin n, gInvEntry g i j * eta j)) x =
          sqrtDetSmooth g x * SmoothPeriodic.partialDeriv n i
            (f * ∑ j : Fin n, gInvEntry g i j * eta j) x +
          ∑ k : Fin n, sqrtDetSmooth g x * christoffel g k i k x *
            (f x * ∑ j : Fin n, gInvEntry g i j x * eta j x) := fun i => by
        rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply, sp_sum_apply,
          partialDeriv_sqrtDetSmooth]
        have hsum_i : (∑ i_1 : Fin n, (gInvEntry g i i_1 * eta i_1) x) =
            ∑ j : Fin n, gInvEntry g i j x * eta j x :=
          Finset.sum_congr rfl fun _ _ => rfl
        rw [hsum_i, show sqrtDetSmooth g x * (∑ k : Fin n, christoffel g k i k x) *
            (f x * ∑ j : Fin n, gInvEntry g i j x * eta j x) =
          ∑ k : Fin n, sqrtDetSmooth g x * christoffel g k i k x *
            (f x * ∑ j : Fin n, gInvEntry g i j x * eta j x) by
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring]
        rw [sp_mul_apply]
        ring
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      have hsym : christoffel g i i k x = christoffel g i k i x :=
        congrArg (fun h : SmoothPeriodic n => h x) (christoffel_symm g i i k)
      rw [hsym]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [sp_mul_apply, sp_add_apply, sp_sum_apply]
    rw [hsd_div]
    have hprod : ∑ i : Fin n, SmoothPeriodic.partialDeriv n i
        (sqrtDetSmooth g * (f * ∑ j : Fin n, gInvEntry g i j * eta j)) x =
        f x * ∑ i : Fin n, SmoothPeriodic.partialDeriv n i
          (sqrtDetSmooth g * ∑ j : Fin n, gInvEntry g i j * eta j) x +
        sqrtDetSmooth g x * ∑ i : Fin n, ∑ j : Fin n,
          gInvEntry g i j x * eta j x * SmoothPeriodic.partialDeriv n i f x := by
      have hr : ∀ i : Fin n,
          sqrtDetSmooth g * (f * ∑ j : Fin n, gInvEntry g i j * eta j) =
          f * (sqrtDetSmooth g * ∑ j : Fin n, gInvEntry g i j * eta j) :=
        fun i => sp_ext fun y => by simp only [sp_mul_apply]; ring
      simp_rw [hr, sp_pd_mul, sp_add_apply, sp_mul_apply, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
        exact congrArg (f x * ·) (Finset.sum_congr rfl fun i _ => by
          rw [sp_add_apply, sp_mul_apply, sp_mul_apply])
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sp_sum_apply, Finset.mul_sum]
        conv_lhs => rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [sp_mul_apply]; ring
    rw [hprod, hcov]; ring
  rw [hpt, spIntegral_add] at hdiv
  linarith

/-- Helper: integration by parts for the cross term of `‖dη‖²_g`:
`∫ ∑_{i,j,a,b} g^{ia} g^{jb} (∇_i η_j)(∇_b η_a) √det g =
 - ∫ ∑_{i,j,a,b} g^{ij} g^{ab} η_j (∇²_{b,i} η_a) √det g`. -/
private theorem spIntegral_cross_ibp {n : ℕ} (g : SmoothMetric n)
    (eta : Fin n → SmoothPeriodic n) :
    spIntegral (sqrtDetSmooth g *
      ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        gInvEntry g i a * gInvEntry g j b * covDeriv1 g eta i j * covDeriv1 g eta b a) =
    -spIntegral (sqrtDetSmooth g *
      ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        gInvEntry g i j * gInvEntry g a b * eta j * covDeriv2 g eta b i a) := by
  let W : Fin n → SmoothPeriodic n := fun b =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
      gInvEntry g i a * gInvEntry g j b * eta a * covDeriv1 g eta i j
  have hdiv := spIntegral_covDivVec_eq_zero g W
  have hpt : sqrtDetSmooth g *
      ∑ b : Fin n, (SmoothPeriodic.partialDeriv n b (W b) +
        ∑ k : Fin n, christoffel g b b k * W k) =
      sqrtDetSmooth g *
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i a * gInvEntry g j b * covDeriv1 g eta i j * covDeriv1 g eta b a) +
      sqrtDetSmooth g *
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i j * gInvEntry g a b * eta j * covDeriv2 g eta b i a) := by
    apply sp_ext; intro x
    simp only [sp_mul_apply, sp_add_apply, sp_sum_apply]
    have hrelabel :
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta b i a x =
        ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * eta a x * covDeriv2 g eta b i j x := by
      have h1 : ∀ i, ∑ j, ∑ a, ∑ b,
            gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta b i a x =
          ∑ b, ∑ a, ∑ j,
            gInvEntry g i a x * gInvEntry g j b x * eta a x * covDeriv2 g eta b i j x := fun i => by
        calc ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta b i a x
            = ∑ j : Fin n, ∑ b : Fin n, ∑ a : Fin n,
                gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta b i a x :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ b : Fin n, ∑ j : Fin n, ∑ a : Fin n,
                gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta b i a x :=
              Finset.sum_comm
          _ = ∑ b : Fin n, ∑ a : Fin n, ∑ j : Fin n,
                gInvEntry g i a x * gInvEntry g j b x * eta a x * covDeriv2 g eta b i j x :=
              Finset.sum_congr rfl fun b _ => by
                rw [Finset.sum_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by
        calc ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n,
                gInvEntry g i a x * gInvEntry g j b x * eta a x * covDeriv2 g eta b i j x
            = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
                gInvEntry g i a x * gInvEntry g j b x * eta a x * covDeriv2 g eta b i j x :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
                gInvEntry g i a x * gInvEntry g j b x * eta a x * covDeriv2 g eta b i j x := rfl
    rw [hrelabel]
    have hcross :
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x * covDeriv1 g eta b a x =
        ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta b a x *
            covDeriv1 g eta i j x := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x * covDeriv1 g eta b a x
          = ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ a : Fin n,
              gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x *
                covDeriv1 g eta b a x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n, ∑ a : Fin n,
              gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x *
                covDeriv1 g eta b a x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
              gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x *
                covDeriv1 g eta b a x := Finset.sum_comm
        _ = ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
              gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta b a x *
                covDeriv1 g eta i j x :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hcross]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [W]
    rw [sp_pd_sum, sp_sum_apply]
    simp only [sp_pd_sum, sp_sum_apply, sp_pd_mul, sp_add_apply, sp_mul_apply,
      partialDeriv_gInvEntry, covDeriv2, sp_sub_apply]
    -- Expand and cancel all 4 Christoffel sums pairwise
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, neg_mul]
    have c1 : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
        christoffel g i b l x * gInvEntry g l a x * gInvEntry g j b x * eta a x *
          covDeriv1 g eta i j x =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ p : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * eta a x *
          (christoffel g p b i x * covDeriv1 g eta p j x) := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
              christoffel g i b l x * gInvEntry g l a x * gInvEntry g j b x * eta a x *
                covDeriv1 g eta i j x
          = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ a : Fin n,
              christoffel g i b l x * gInvEntry g l a x * gInvEntry g j b x * eta a x *
                covDeriv1 g eta i j x :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, ∑ a : Fin n,
              christoffel g i b l x * gInvEntry g l a x * gInvEntry g j b x * eta a x *
                covDeriv1 g eta i j x :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
              christoffel g i b l x * gInvEntry g l a x * gInvEntry g j b x * eta a x *
                covDeriv1 g eta i j x := Finset.sum_comm
        _ = ∑ l : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ i : Fin n,
              gInvEntry g l a x * gInvEntry g j b x * eta a x *
                (christoffel g i b l x * covDeriv1 g eta i j x) :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have c2 : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
        christoffel g j b l x * gInvEntry g i a x * gInvEntry g l b x * eta a x *
          covDeriv1 g eta i j x =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ p : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * eta a x *
          (christoffel g p b j x * covDeriv1 g eta i p x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
              christoffel g j b l x * gInvEntry g i a x * gInvEntry g l b x * eta a x *
                covDeriv1 g eta i j x
          = ∑ j : Fin n, ∑ l : Fin n, ∑ a : Fin n,
              christoffel g j b l x * gInvEntry g i a x * gInvEntry g l b x * eta a x *
                covDeriv1 g eta i j x :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l : Fin n, ∑ j : Fin n, ∑ a : Fin n,
              christoffel g j b l x * gInvEntry g i a x * gInvEntry g l b x * eta a x *
                covDeriv1 g eta i j x := Finset.sum_comm
        _ = ∑ l : Fin n, ∑ a : Fin n, ∑ j : Fin n,
              gInvEntry g i a x * gInvEntry g l b x * eta a x *
                (christoffel g j b l x * covDeriv1 g eta i j x) :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have c3 : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
        christoffel g a b l x * gInvEntry g i l x * gInvEntry g j b x * eta a x *
          covDeriv1 g eta i j x =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ k : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * (christoffel g k b a x * eta k x) *
          covDeriv1 g eta i j x := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
    have c4 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
        christoffel g b b k x * (gInvEntry g i a x * gInvEntry g j k x * eta a x *
          covDeriv1 g eta i j x) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
        christoffel g b b l x * gInvEntry g i a x * gInvEntry g j l x * eta a x *
          covDeriv1 g eta i j x := by
      calc ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
              christoffel g b b k x * (gInvEntry g i a x * gInvEntry g j k x * eta a x *
                covDeriv1 g eta i j x)
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ a : Fin n,
              christoffel g b b k x * (gInvEntry g i a x * gInvEntry g j k x * eta a x *
                covDeriv1 g eta i j x) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n,
              christoffel g b b k x * (gInvEntry g i a x * gInvEntry g j k x * eta a x *
                covDeriv1 g eta i j x) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ k : Fin n,
              christoffel g b b k x * gInvEntry g i a x * gInvEntry g j k x * eta a x *
                covDeriv1 g eta i j x :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hcov_ba : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta b a x * covDeriv1 g eta i j x =
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * SmoothPeriodic.partialDeriv n b (eta a) x *
            covDeriv1 g eta i j x) -
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ k : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * (christoffel g k b a x * eta k x) *
            covDeriv1 g eta i j x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hba : covDeriv1 g eta b a x =
          SmoothPeriodic.partialDeriv n b (eta a) x -
            ∑ k : Fin n, christoffel g k b a x * eta k x := by
        simp only [covDeriv1, sp_sub_apply, sp_sum_apply, sp_mul_apply]
      rw [hba, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    have hL_exp : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
        ((-((∑ l : Fin n, christoffel g i b l x * gInvEntry g l a x +
             ∑ l : Fin n, christoffel g a b l x * gInvEntry g i l x) * gInvEntry g j b x) +
           gInvEntry g i a x *
             -(∑ l : Fin n, christoffel g j b l x * gInvEntry g l b x +
               ∑ l : Fin n, christoffel g b b l x * gInvEntry g j l x)) * eta a x +
          gInvEntry g i a x * gInvEntry g j b x * SmoothPeriodic.partialDeriv n b (eta a) x) *
          covDeriv1 g eta i j x =
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * SmoothPeriodic.partialDeriv n b (eta a) x *
            covDeriv1 g eta i j x) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
          christoffel g i b l x * gInvEntry g l a x * gInvEntry g j b x * eta a x *
            covDeriv1 g eta i j x) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
          christoffel g a b l x * gInvEntry g i l x * gInvEntry g j b x * eta a x *
            covDeriv1 g eta i j x) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
          christoffel g j b l x * gInvEntry g i a x * gInvEntry g l b x * eta a x *
            covDeriv1 g eta i j x) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n,
          christoffel g b b l x * gInvEntry g i a x * gInvEntry g j l x * eta a x *
            covDeriv1 g eta i j x) := by
      have hterm : ∀ i j a : Fin n,
          ((-((∑ l : Fin n, christoffel g i b l x * gInvEntry g l a x +
               ∑ l : Fin n, christoffel g a b l x * gInvEntry g i l x) * gInvEntry g j b x) +
             gInvEntry g i a x *
               -(∑ l : Fin n, christoffel g j b l x * gInvEntry g l b x +
                 ∑ l : Fin n, christoffel g b b l x * gInvEntry g j l x)) * eta a x +
            gInvEntry g i a x * gInvEntry g j b x * SmoothPeriodic.partialDeriv n b (eta a) x) *
            covDeriv1 g eta i j x =
          (gInvEntry g i a x * gInvEntry g j b x * SmoothPeriodic.partialDeriv n b (eta a) x *
            covDeriv1 g eta i j x) -
          (∑ l : Fin n, christoffel g i b l x * gInvEntry g l a x * gInvEntry g j b x * eta a x *
            covDeriv1 g eta i j x) -
          (∑ l : Fin n, christoffel g a b l x * gInvEntry g i l x * gInvEntry g j b x * eta a x *
            covDeriv1 g eta i j x) -
          (∑ l : Fin n, christoffel g j b l x * gInvEntry g i a x * gInvEntry g l b x * eta a x *
            covDeriv1 g eta i j x) -
          (∑ l : Fin n, christoffel g b b l x * gInvEntry g i a x * gInvEntry g j l x * eta a x *
            covDeriv1 g eta i j x) := fun i j a => by
        simp only [add_mul, neg_mul, mul_add, mul_neg, Finset.sum_mul, Finset.mul_sum]
        have he1 : ∑ l : Fin n, christoffel g i b l x * gInvEntry g l a x * gInvEntry g j b x *
            eta a x * covDeriv1 g eta i j x =
            ∑ l : Fin n, gInvEntry g j b x * eta a x * covDeriv1 g eta i j x *
              christoffel g i b l x * gInvEntry g l a x :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [he1]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
    rw [c4, hcov_ba, hL_exp, c1, c2, c3]
    ring
  rw [hpt, spIntegral_add] at hdiv
  linarith

/-- **Curved Bochner–Weitzenböck identity on smooth 1-forms** (verified **`+Ric_g`** sign):
`∫_{𝕋ⁿ} (|dη|²_g + |d*_g η|²) √(det g) = ∫_{𝕋ⁿ} (|∇^g η|²_g + Ric_g(η♯, η♯)) √(det g)`. -/
theorem bochner_weitzenbock_oneForm {n : ℕ} (g : SmoothMetric n)
    (eta : Fin n → SmoothPeriodic n) :
    spIntegral (sqrtDetSmooth g * d1NormSqPt g eta) +
      spIntegral (sqrtDetSmooth g * (dStar1Pt g eta * dStar1Pt g eta)) =
    spIntegral (sqrtDetSmooth g * covNormSqPt g eta) +
      spIntegral (sqrtDetSmooth g * ricciQuadPt g eta) := by
  -- Step 1: Expand |dη|²_g = |∇η|²_g - cross
  have hd_split :
      spIntegral (sqrtDetSmooth g * d1NormSqPt g eta) =
      spIntegral (sqrtDetSmooth g * covNormSqPt g eta) -
      spIntegral (sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i a * gInvEntry g j b * covDeriv1 g eta i j * covDeriv1 g eta b a) := by
    rw [← spIntegral_sub]
    congr 1; apply sp_ext; intro x
    simp only [d1NormSqPt, covNormSqPt, sp_mul_apply, sp_smul_apply, sp_sub_apply, sp_sum_apply]
    have hsym_cov : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta j i x * covDeriv1 g eta b a x =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x * covDeriv1 g eta a b x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    have hsym_cross : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta j i x * covDeriv1 g eta a b x =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x * covDeriv1 g eta b a x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    have hstep : ∀ (i j a b : Fin n),
        gInvEntry g i a x * gInvEntry g j b x * (covDeriv1 g eta i j x - covDeriv1 g eta j i x) *
          (covDeriv1 g eta a b x - covDeriv1 g eta b a x) =
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x * covDeriv1 g eta a b x -
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta i j x * covDeriv1 g eta b a x -
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta j i x * covDeriv1 g eta a b x +
        gInvEntry g i a x * gInvEntry g j b x * covDeriv1 g eta j i x * covDeriv1 g eta b a x :=
      fun _ _ _ _ => by ring
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsym_cov, hsym_cross]; ring
  -- Step 2: Integrate |d*_g η|²_g by parts
  have hds_ibp :
      spIntegral (sqrtDetSmooth g * (dStar1Pt g eta * dStar1Pt g eta)) =
      -spIntegral (sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i j * gInvEntry g a b * eta j * covDeriv2 g eta i a b) := by
    let f : SmoothPeriodic n := ∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b * covDeriv1 g eta a b
    have hsq : dStar1Pt g eta * dStar1Pt g eta = f * f := sp_ext fun x => by
      simp only [dStar1Pt, sp_mul_apply, sp_neg_apply]; ring
    rw [hsq]
    have h1 := spIntegral_div_scalar_mul_oneForm g eta f
    rw [h1]
    congr 1; congr 1; apply sp_ext; intro x
    simp only [sp_mul_apply, sp_sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_trace_covDeriv1 g eta i x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  -- Step 3: Combine via Ricci identity & Bochner Ricci contraction
  rw [hd_split, hds_ibp, spIntegral_cross_ibp]
  have hcomm :
      spIntegral (sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i j * gInvEntry g a b * eta j * covDeriv2 g eta b i a) -
      spIntegral (sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i j * gInvEntry g a b * eta j * covDeriv2 g eta i a b) =
      spIntegral (sqrtDetSmooth g * ricciQuadPt g eta) := by
    rw [← spIntegral_sub]
    congr 1; apply sp_ext; intro x
    simp only [ricciQuadPt, sp_sub_apply, sp_mul_apply, sp_sum_apply]
    rw [← mul_sub]; congr 1
    have hswap_ab :
        ∑ i, ∑ j, ∑ a, ∑ b,
          gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta i a b x =
        ∑ i, ∑ j, ∑ a, ∑ b,
          gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta i b a x := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
        rw [show gInvEntry g b a x = gInvEntry g a b x from
          congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g b a)]
    rw [hswap_ab]
    have hcomm_pt :
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta b i a x -
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta i b a x =
        ∑ i : Fin n, ∑ l : Fin n, ricci g i l x *
          (∑ j : Fin n, gInvEntry g i j x * eta j x) *
          (∑ p : Fin n, gInvEntry g l p x * eta p x) := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta b i a x -
            ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              gInvEntry g i j x * gInvEntry g a b x * eta j x * covDeriv2 g eta i b a x
          = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              gInvEntry g i j x * gInvEntry g a b x * eta j x *
                (covDeriv2 g eta b i a x - covDeriv2 g eta i b a x) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = - ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              gInvEntry g i j x * gInvEntry g a b x * riemann g p b i a x * eta p x * eta j x := by
            trans ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                - ∑ p : Fin n,
                  gInvEntry g i j x * gInvEntry g a b x * riemann g p b i a x * eta p x * eta j x
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [ricci_identity_oneForm, mul_neg, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun p _ => by ring
            · simp_rw [Finset.sum_neg_distrib]
        _ = ∑ i : Fin n, ∑ l : Fin n, ricci g i l x *
              (∑ j : Fin n, gInvEntry g i j x * eta j x) *
              (∑ p : Fin n, gInvEntry g l p x * eta p x) := by
            rw [bochner_ricci_contraction g (fun p => eta p x) x, neg_neg]
    exact hcomm_pt
  linarith

/-- Spectral decomposition of the inverse of a positive-definite real symmetric matrix:
`A⁻¹ i a = ∑ r, (ev r)⁻¹ * U i r * U a r` with `ev r > 0` and `U` orthogonal. -/
private theorem gInv_spectral {n : ℕ} (g : SmoothMetric n) (x : Fin n → ℝ) :
    ∃ (ev : Fin n → ℝ) (U : Fin n → Fin n → ℝ),
      (∀ r, 0 < ev r) ∧
      (∀ i j, ∑ r, U i r * U j r = if i = j then 1 else 0) ∧
      (∀ i a, gInvEntry g i a x = ∑ r, (ev r)⁻¹ * U i r * U a r) := by
  have hspec := g.isSpectralBounded x
  have hH : (g.g x).IsHermitian := hspec.2.2.1
  let ev : Fin n → ℝ := hH.eigenvalues
  let Umat : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary.1
  have hev_pos : ∀ r, 0 < ev r := fun r => by
    let v : Fin n → ℝ := fun i => Umat i r
    have hmul : (g.g x).mulVec v = ev r • v := by
      have h := hH.mulVec_eigenvectorBasis r
      simpa [v, Umat, ev, Matrix.IsHermitian.eigenvectorUnitary_apply] using h
    have hv_norm : ∑ i : Fin n, (v i) ^ 2 = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      have hrr : (Umat.transpose * Umat) r r = 1 := by
        have h1 : Matrix.conjTranspose Umat * Umat = 1 := h
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
        simpa [Matrix.one_apply] using congrFun (congrFun h1 r) r
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, v, sq] using hrr
    have hdot : dotProduct v ((g.g x).mulVec v) = ev r := by
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have : dotProduct v v = 1 := by simpa [dotProduct, sq] using hv_norm
      rw [this, mul_one]
    have hlo := hspec.2.2.2.1 v
    rw [hv_norm, mul_one, hdot] at hlo
    exact lt_of_lt_of_le hspec.1 hlo
  have hUU : Umat * Umat.transpose = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    change Umat * Matrix.conjTranspose Umat = 1 at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUtU : Umat.transpose * Umat = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    change Matrix.conjTranspose Umat * Umat = 1 at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hspec_A : g.g x = Umat * Matrix.diagonal ev * Umat.transpose := by
    have h := hH.spectral_theorem
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Umat, ev,
      Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using h
  have hdiag_inv : Matrix.diagonal ev * Matrix.diagonal (fun r => (ev r)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext r s; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hev_pos r).ne'
    · rfl
  have hinv_eq : (g.g x)⁻¹ = Umat * Matrix.diagonal (fun r => (ev r)⁻¹) * Umat.transpose := by
    refine Matrix.inv_eq_right_inv ?_
    calc g.g x * (Umat * Matrix.diagonal (fun r => (ev r)⁻¹) * Umat.transpose)
        = Umat * Matrix.diagonal ev * (Umat.transpose * Umat) *
            Matrix.diagonal (fun r => (ev r)⁻¹) * Umat.transpose := by
          rw [hspec_A]; simp only [Matrix.mul_assoc]
      _ = Umat * (Matrix.diagonal ev * Matrix.diagonal (fun r => (ev r)⁻¹)) * Umat.transpose := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv, Matrix.mul_one, hUU]
  refine ⟨ev, fun i r => Umat i r, hev_pos, ?_, ?_⟩
  · intro i j
    have hij := congrFun (congrFun hUU i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  · intro i a
    change (g.g x)⁻¹ i a = _
    rw [hinv_eq]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_comm]

/-- Pointwise quadratic positivity of a `(0,2)`-tensor contraction with `g⁻¹`. -/
theorem tensor2_gInv_nonneg_and_eq_zero_iff {n : ℕ} (g : SmoothMetric n) (x : Fin n → ℝ)
    (T : Fin n → Fin n → ℝ) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * T i j * T a b) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * T i j * T a b) = 0 ↔
      ∀ i j : Fin n, T i j = 0) := by
  obtain ⟨ev, U, hev_pos, hU_orth, hinv⟩ := gInv_spectral g x
  let S : Fin n → Fin n → ℝ := fun r s => ∑ i : Fin n, ∑ j : Fin n, U i r * U j s * T i j
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        gInvEntry g i a x * gInvEntry g j b x * T i j * T a b) =
      ∑ r : Fin n, ∑ s : Fin n, (ev r)⁻¹ * (ev s)⁻¹ * (S r s) ^ 2 := by
    let F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ := fun i j a b r s =>
      (ev r)⁻¹ * (ev s)⁻¹ * (U i r * U j s * T i j) * (U a r * U b s * T a b)
    have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          gInvEntry g i a x * gInvEntry g j b x * T i j * T a b) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          F i j a b r s := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hinv i a, hinv j b, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by dsimp only [F]; ring
    have hR : (∑ r : Fin n, ∑ s : Fin n, (ev r)⁻¹ * (ev s)⁻¹ * (S r s) ^ 2) =
        ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          F i j a b r s := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [sq]
      dsimp only [S]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by dsimp only [F]; ring
    rw [hL, hR]
    have hswap1 : ∀ (g : Fin n → Fin n → Fin n → Fin n → ℝ),
        ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin n, ∑ s : Fin n, g a b r s =
        ∑ r : Fin n, ∑ s : Fin n, ∑ a : Fin n, ∑ b : Fin n, g a b r s := fun g => by
      calc ∑ a, ∑ b, ∑ r, ∑ s, g a b r s
          = ∑ a, ∑ r, ∑ b, ∑ s, g a b r s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ a, ∑ b, ∑ s, g a b r s := Finset.sum_comm
        _ = ∑ r, ∑ a, ∑ s, ∑ b, g a b r s := Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ s, ∑ a, ∑ b, g a b r s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            F i j a b r s
        = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            F i j a b r s :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            hswap1 (fun a b r s => F i j a b r s)
      _ = ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            F i j a b r s :=
          hswap1 (fun i j r s => ∑ a : Fin n, ∑ b : Fin n, F i j a b r s)
  rw [hsum]
  constructor
  · exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (hev_pos r).le) (inv_nonneg.mpr (hev_pos s).le))
        (sq_nonneg _)
  · constructor
    · intro h0 k l
      have hS0 : ∀ r s : Fin n, S r s = 0 := fun r s => by
        have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
          Finset.sum_nonneg fun s' _ => mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (hev_pos r').le) (inv_nonneg.mpr (hev_pos s').le))
            (sq_nonneg _)).mp h0 r (Finset.mem_univ r)
        have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ => mul_nonneg
          (mul_nonneg (inv_nonneg.mpr (hev_pos r).le) (inv_nonneg.mpr (hev_pos s').le))
          (sq_nonneg _)).mp hr s (Finset.mem_univ s)
        have hpos := mul_pos (inv_pos.mpr (hev_pos r)) (inv_pos.mpr (hev_pos s))
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hs).resolve_left hpos.ne')
      have hrec : ∑ r : Fin n, ∑ s : Fin n, U k r * U l s * S r s = T k l := by
        dsimp only [S]
        simp_rw [Finset.mul_sum]
        calc ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                U k r * U l s * (U i r * U j s * T i j)
            = ∑ r : Fin n, ∑ i : Fin n, ∑ s : Fin n, ∑ j : Fin n,
                U k r * U l s * (U i r * U j s * T i j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ j : Fin n,
                U k r * U l s * (U i r * U j s * T i j) := Finset.sum_comm
          _ = ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n, ∑ s : Fin n,
                U k r * U l s * (U i r * U j s * T i j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
                U k r * U l s * (U i r * U j s * T i j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n,
                (∑ r : Fin n, U k r * U i r) * (∑ s : Fin n, U l s * U j s) * T i j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = T k l := by
              simp_rw [hU_orth]; simp
      rw [← hrec]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by rw [hS0 r s, mul_zero]
    · intro hT
      have hS0 : ∀ r s, S r s = 0 := fun r s => by simp [S, hT]
      simp [hS0]

theorem covNormSqPt_nonneg {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n)
    (x : Fin n → ℝ) : 0 ≤ covNormSqPt g eta x := by
  simp only [covNormSqPt, sp_sum_apply, sp_mul_apply]
  exact (tensor2_gInv_nonneg_and_eq_zero_iff g x (fun i j => covDeriv1 g eta i j x)).1

theorem covNormSqPt_eq_zero_iff {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n)
    (x : Fin n → ℝ) :
    covNormSqPt g eta x = 0 ↔ ∀ i j : Fin n, covDeriv1 g eta i j x = 0 := by
  simp only [covNormSqPt, sp_sum_apply, sp_mul_apply]
  exact (tensor2_gInv_nonneg_and_eq_zero_iff g x (fun i j => covDeriv1 g eta i j x)).2

/-- Bochner vanishing & parallelism corollary: if a smooth 1-form `eta` is closed (`dη = 0`),
coclosed (`d*_g η = 0`), and `Ric_g ≥ 0` pointwise, then `∇^g η ≡ 0` and `Ric_g(η♯, η♯) ≡ 0`. -/
theorem parallel_of_harmonic_ricci_nonneg {n : ℕ} (g : SmoothMetric n)
    (eta : Fin n → SmoothPeriodic n)
    (hclosed : ∀ i j : Fin n, covDeriv1 g eta i j = covDeriv1 g eta j i)
    (hcoclosed : dStar1Pt g eta = 0)
    (hric_nn : ∀ (x : Fin n → ℝ) (v : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ l : Fin n, ricci g i l x * v i * v l) :
    (∀ (i j : Fin n) (x : Fin n → ℝ), covDeriv1 g eta i j x = 0) ∧
    (∀ x : Fin n → ℝ, ricciQuadPt g eta x = 0) := by
  have hd_zero : d1NormSqPt g eta = 0 := sp_ext fun x => by
    simp [d1NormSqPt, hclosed, sp_sum_apply]
  have hbw := bochner_weitzenbock_oneForm g eta
  rw [hd_zero, hcoclosed] at hbw
  have hz1 : sqrtDetSmooth g * 0 = 0 := sp_ext fun x => by simp
  have hz2 : sqrtDetSmooth g * (0 * 0) = 0 := sp_ext fun x => by simp
  have hsp0 : spIntegral (0 : SmoothPeriodic n) = 0 := by
    change ∫ x in unitCube n, (0 : ℝ) = 0; exact integral_zero _ _
  rw [hz1, hz2, hsp0, add_zero] at hbw
  have hsd_pos : ∀ x, 0 < sqrtDetSmooth g x := fun x => Real.sqrt_pos.mpr (g.det_pos x)
  have hcov_nn : ∀ x, 0 ≤ (sqrtDetSmooth g * covNormSqPt g eta) x := fun x =>
    mul_nonneg (hsd_pos x).le (covNormSqPt_nonneg g eta x)
  have hric_pt_nn : ∀ x, 0 ≤ ricciQuadPt g eta x := fun x => by
    simp only [ricciQuadPt, sp_sum_apply, sp_mul_apply]
    exact hric_nn x (fun i => ∑ j : Fin n, gInvEntry g i j x * eta j x)
  have hric_w_nn : ∀ x, 0 ≤ (sqrtDetSmooth g * ricciQuadPt g eta) x := fun x =>
    mul_nonneg (hsd_pos x).le (hric_pt_nn x)
  have hc0 : spIntegral (sqrtDetSmooth g * covNormSqPt g eta) = 0 := by
    linarith [spIntegral_nonneg hcov_nn, spIntegral_nonneg hric_w_nn]
  have hr0 : spIntegral (sqrtDetSmooth g * ricciQuadPt g eta) = 0 := by
    linarith [spIntegral_nonneg hcov_nn, spIntegral_nonneg hric_w_nn]
  constructor
  · intro i j x
    have hx := eq_zero_of_spIntegral_eq_zero hcov_nn hc0 x
    have hcz : covNormSqPt g eta x = 0 :=
      (mul_eq_zero.mp hx).resolve_left (hsd_pos x).ne'
    exact (covNormSqPt_eq_zero_iff g eta x).mp hcz i j
  · intro x
    have hx := eq_zero_of_spIntegral_eq_zero hric_w_nn hr0 x
    exact (mul_eq_zero.mp hx).resolve_left (hsd_pos x).ne'

/-- Closedness of a smooth 1-form in coordinates (`∂_i η_j = ∂_j η_i`) is equivalent to
symmetry of its covariant derivative (`(∇_i η)_j = (∇_j η)_i`) by torsion-freeness. -/
theorem covDeriv1_symm_of_pd_symm {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n)
    (hpd : ∀ i j : Fin n, SmoothPeriodic.partialDeriv n i (eta j) =
      SmoothPeriodic.partialDeriv n j (eta i)) (i j : Fin n) :
    covDeriv1 g eta i j = covDeriv1 g eta j i := by
  simp only [covDeriv1, hpd i j]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  rw [christoffel_symm g k i j]

end BotgeAnalysis2Lean.Frontiers
