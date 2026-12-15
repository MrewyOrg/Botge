/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.Embedding
public import BotgeAnalysisLean.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Folded Gibbs Pushforward, Uniform Period-8 Preservation, and Neumann Poisson Duality

Elevates `def:embedding` (`Embedding.lean`) with probability-measure and heat-kernel duality:
1. **Folded Gibbs probability measure**: defines `foldedGibbsMeasure n a ω xa xb` as the
   pushforward `(ρ^{⊗ N})_* ρ_N` of the Euclidean Gibbs measure `gibbsMeasure n a ω xa xb` under
   the 1-Lipschitz, period-8 triangle-wave fold `reflectField`, proves it is a probability
   measure supported on `[-2, 2]^N` with measure `1`.
2. **Exact Voronoi cell volume preservation**: proves that pushing forward the normalized uniform
   measure on one full reflection period `(−2, 6]` by `reflectField` equals the normalized uniform
   measure on `[-2, 2]`.
3. **1D method-of-images Neumann Poisson duality**: proves via Mathlib's
   `Complex.tsum_exp_neg_quadratic` that summing the free 1D heat kernel over the reflection
   orbit `{y + 8k, 4 - y + 8k : k ∈ ℤ}` equals the Neumann cosine eigenmode expansion on
   `[-2, 2]`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter MeasureTheory Topology

/-! ### Folded Gibbs Pushforward Probability Measure on `[-2, 2]^N` -/

/-- Pushforward of `gibbsMeasure` under coordinatewise triangle-wave folding `reflectField`. -/
noncomputable def foldedGibbsMeasure (n : ℕ) (a ω xa xb : ℝ) : Measure (Fin n → ℝ) :=
  Measure.map (fun φ : Fin n → ℝ => fun j : Fin n => reflectField (φ j))
    (gibbsMeasure n a ω xa xb)

theorem measurable_reflectField_pi (n : ℕ) :
    Measurable (fun φ : Fin n → ℝ => fun j : Fin n => reflectField (φ j)) :=
  measurable_pi_iff.mpr fun j => measurable_reflectField.comp (measurable_pi_apply j)

theorem isProbabilityMeasure_foldedGibbsMeasure (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) :
    IsProbabilityMeasure (foldedGibbsMeasure n a ω xa xb) := by
  have _ : IsProbabilityMeasure (gibbsMeasure n a ω xa xb) :=
    isProbabilityMeasure_gibbsMeasure n ha hω xa xb
  refine ⟨?_⟩
  rw [foldedGibbsMeasure, Measure.map_apply (measurable_reflectField_pi n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem foldedGibbsMeasure_support_cube (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) :
    foldedGibbsMeasure n a ω xa xb {ψ : Fin n → ℝ | ∀ j : Fin n, ψ j ∈ Set.Icc (-2) 2} = 1 := by
  have _ : IsProbabilityMeasure (gibbsMeasure n a ω xa xb) :=
    isProbabilityMeasure_gibbsMeasure n ha hω xa xb
  let S : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (-2 : ℝ) 2
  have hS_eq : {ψ : Fin n → ℝ | ∀ j : Fin n, ψ j ∈ Set.Icc (-2) 2} = S := by
    ext ψ
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, S]
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [hS_eq, foldedGibbsMeasure, Measure.map_apply (measurable_reflectField_pi n) hS_meas]
  have hpre : (fun φ : Fin n → ℝ => fun j : Fin n => reflectField (φ j)) ⁻¹' S = Set.univ := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_univ, Set.mem_pi, iff_true, S]
    intro j _
    exact reflectField_mem_Icc (φ j)
  rw [hpre, measure_univ]

/-! ### Uniform Period-8 Preservation Under `reflectField` -/

private theorem map_reflectField_restrict_Ioc_lo :
    Measure.map reflectField (volume.restrict (Set.Ioc (-2 : ℝ) 2)) =
      volume.restrict (Set.Icc (-2 : ℝ) 2) := by
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (-2 : ℝ) 2)), reflectField x = id x :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      reflectField_of_mem hx.1.le hx.2
  rw [Measure.map_congr hae, Measure.map_id]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

private theorem map_reflectField_restrict_Ioc_hi :
    Measure.map reflectField (volume.restrict (Set.Ioc (2 : ℝ) 6)) =
      volume.restrict (Set.Icc (-2 : ℝ) 2) := by
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (2 : ℝ) 6)), reflectField x = 4 - x :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
      rw [← reflectField_mirror_hi x]
      exact reflectField_of_mem (by linarith [hx.2]) (by linarith [hx.1])
  rw [Measure.map_congr hae]
  have hτ : MeasurePreserving (fun x : ℝ => (4 : ℝ) - x) volume volume :=
    Measure.measurePreserving_sub_left volume 4
  have hpre_eq : (fun x : ℝ => (4 : ℝ) - x) ⁻¹' Set.Ico (-2 : ℝ) 2 = Set.Ioc (2 : ℝ) 6 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmap : Measure.map (fun x : ℝ => (4 : ℝ) - x) (volume.restrict (Set.Ioc (2 : ℝ) 6)) =
      volume.restrict (Set.Ico (-2 : ℝ) 2) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hτ.measurable hs, Measure.restrict_apply (hτ.measurable hs),
      Measure.restrict_apply hs, ← hpre_eq]
    have hset : (fun x : ℝ => (4 : ℝ) - x) ⁻¹' s ∩
          (fun x : ℝ => (4 : ℝ) - x) ⁻¹' Set.Ico (-2 : ℝ) 2 =
        (fun x : ℝ => (4 : ℝ) - x) ⁻¹' (s ∩ Set.Ico (-2 : ℝ) 2) := rfl
    rw [hset, hτ.measure_preimage (hs.inter measurableSet_Ico).nullMeasurableSet]
  rw [hmap]
  exact Measure.restrict_congr_set Ico_ae_eq_Icc

/-- Pushing forward the normalized uniform measure on `(−2, 6]` by `reflectField` gives the
normalized uniform measure on `[-2, 2]`. -/
theorem uniform_period8_map_reflectField :
    Measure.map reflectField ((8 : ENNReal)⁻¹ • volume.restrict (Set.Ioc (-2 : ℝ) 6)) =
      (4 : ENNReal)⁻¹ • volume.restrict (Set.Icc (-2 : ℝ) 2) := by
  have hunion : Set.Ioc (-2 : ℝ) 6 = Set.Ioc (-2 : ℝ) 2 ∪ Set.Ioc (2 : ℝ) 6 := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · intro ⟨hlo, hhi⟩
      by_cases h : x ≤ 2
      · exact Or.inl ⟨hlo, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, hhi⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
      · exact ⟨hlo, hhi.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (-2 : ℝ) < 2).trans hlo, hhi⟩
  have hdisj : Disjoint (Set.Ioc (-2 : ℝ) 2) (Set.Ioc (2 : ℝ) 6) :=
    Set.Ioc_disjoint_Ioc_of_le (le_refl 2)
  have hmap_add : ∀ μ ν : Measure ℝ,
      Measure.map reflectField (μ + ν) =
        Measure.map reflectField μ + Measure.map reflectField ν := fun μ ν => by
    refine Measure.ext fun s hs => ?_
    simp [Measure.map_apply measurable_reflectField hs]
  rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc, Measure.map_smul, hmap_add,
    map_reflectField_restrict_Ioc_lo, map_reflectField_restrict_Ioc_hi, smul_add]
  · have hsum : (8 : ENNReal)⁻¹ • volume.restrict (Set.Icc (-2 : ℝ) 2) +
          (8 : ENNReal)⁻¹ • volume.restrict (Set.Icc (-2 : ℝ) 2) =
        (4 : ENNReal)⁻¹ • volume.restrict (Set.Icc (-2 : ℝ) 2) := by
      rw [← add_smul]
      congr 1
      rw [show (8 : ENNReal)⁻¹ + (8 : ENNReal)⁻¹ = 2 * (8 : ENNReal)⁻¹ by ring]
      rw [show (8 : ENNReal) = 2 * 4 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul]
    exact hsum
  · exact measurable_reflectField.aemeasurable

/-! ### 1D Method-of-Images Neumann Cosine Poisson Duality -/

/-- Free 1D Euclidean heat kernel `(4π t)^(-1/2) exp(-(x - y)^2 / (4t))`. -/
noncomputable def freeHeatKernel (t x y : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t))

private theorem summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_num
        nlinarith
    nlinarith
  let posPart : ℤ → ℝ := fun k => if 0 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0
  let negPart : ℤ → ℝ := fun k => if k < 0 then Real.exp (-c * (k : ℝ) ^ 2) else 0
  have hpos_summ : Summable posPart := by
    rw [← (Function.Injective.summable_iff (f := posPart) Int.ofNat_injective fun k hk => by
      have hneg : k < 0 := by
        by_contra hge
        exact hk ⟨k.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
      simp [posPart, not_le.mpr hneg])]
    have heq : posPart ∘ Int.ofNat = fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2) :=
      funext fun n => by simp [posPart]
    rw [heq]
    exact hnat
  have hneg_nat : Summable (fun n : ℕ => Real.exp (-c * ((Int.negSucc n : ℤ) : ℝ) ^ 2)) := by
    have hinv : (fun n : ℕ => Real.exp (-c * ((Int.negSucc n : ℤ) : ℝ) ^ 2)) =
        fun n => Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      ext n; congr 2; push_cast; ring
    rw [hinv]
    exact hnat.comp_injective (fun a b h => by omega)
  have hneg_summ : Summable negPart := by
    rw [← (Function.Injective.summable_iff (f := negPart)
      (fun a b h => Int.negSucc.inj h) fun k hk => by
        have hge : 0 ≤ k := by
          by_contra hlt
          have hlt0 : k < 0 := lt_of_not_ge hlt
          exact hk ⟨(-k - 1).toNat, by omega⟩
        simp [negPart, not_lt.mpr hge])]
    have hid : (fun n : ℕ => negPart (Int.negSucc n)) =
        fun n => Real.exp (-c * ((Int.negSucc n : ℤ) : ℝ) ^ 2) := by
      ext n
      simp [negPart, Int.negSucc_lt_zero]
    change Summable (fun n : ℕ => negPart (Int.negSucc n))
    rw [hid]
    exact hneg_nat
  have hadd : (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) = fun k => posPart k + negPart k := by
    ext k
    by_cases hk : 0 ≤ k
    · simp [posPart, negPart, hk, not_lt.mpr hk]
    · have hklt : k < 0 := lt_of_not_ge hk
      simp [posPart, negPart, hk, hklt]
  rw [hadd]
  exact hpos_summ.add hneg_summ

private theorem sum_Icc_int_eq (f : ℤ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) =
      f 0 + ∑ n ∈ Finset.range N, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : (Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ)) =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hm1 : ((N : ℤ) + 1) ∉ insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hm2 : (-((N : ℤ) + 1)) ∉ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_insert hm1, Finset.sum_insert hm2, ih, Finset.sum_range_succ]
    ring

private theorem tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + ∑' n : ℕ, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
  have hpos : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    hf.comp_injective (fun a b h => by omega)
  have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf.comp_injective (fun a b h => by omega)
  have hrhs : Tendsto
      (fun N : ℕ => f 0 + ∑ n ∈ Finset.range N, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))))
      atTop (𝓝 (f 0 + ∑' n : ℕ, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))))) :=
    tendsto_const_nhds.add (hpos.add hneg).hasSum.tendsto_sum_nat
  have hcof : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun M hM => ?_⟩
    intro k hk
    have hle : k.natAbs ≤ M := (Finset.le_sup hk).trans hM
    rw [Finset.mem_Icc]
    have habs : (k.natAbs : ℤ) ≤ M := Int.ofNat_le.mpr hle
    constructor <;> omega
  have hlhs : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k)
      atTop (𝓝 (∑' k : ℤ, f k)) :=
    hf.hasSum.comp hcof
  have hlhs' : Tendsto (fun N : ℕ =>
        f 0 + ∑ n ∈ Finset.range N, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))))
      atTop (𝓝 (∑' k : ℤ, f k)) := by
    simpa only [sum_Icc_int_eq] using hlhs
  exact tendsto_nhds_unique hlhs' hrhs

private theorem period8_gaussian_poisson {t : ℝ} (ht : 0 < t) (δ : ℝ) :
    (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        ∑' k : ℤ, Real.exp (-(δ + 8 * (k : ℝ)) ^ 2 / (4 * t)) =
      1 / 8 + (1 / 4) * ∑' n : ℕ,
        Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * δ) := by
  let a : ℂ := ((Real.pi * t / 16 : ℝ) : ℂ)
  let b : ℂ := -I * ((δ / 8 : ℝ) : ℂ)
  have ha : 0 < a.re := by
    simp only [Complex.ofReal_re, a]
    positivity
  have hps := Complex.tsum_exp_neg_quadratic ha b
  have hmode : ∀ n : ℤ,
      (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ)) =
        (((-(((n : ℝ) * Real.pi / 4) ^ 2 * t) : ℝ) : ℂ)) -
          I * (((((n : ℝ) * Real.pi / 4) * δ : ℝ) : ℂ)) := fun n => by
    dsimp [a, b]
    push_cast
    ring
  have hquad_rhs : ∀ m : ℤ,
      (-Real.pi / a * ((m : ℂ) + I * b) ^ 2) =
        ((-(δ + 8 * (m : ℝ)) ^ 2 / (4 * t) : ℝ) : ℂ) := fun m => by
    dsimp [a, b]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hIb : I * (-I * ((δ / 8 : ℝ) : ℂ)) = ((δ / 8 : ℝ) : ℂ) := by
      calc
        I * (-I * ((δ / 8 : ℝ) : ℂ)) = -(I * I) * ((δ / 8 : ℝ) : ℂ) := by ring
        _ = -(-1) * ((δ / 8 : ℝ) : ℂ) := by rw [Complex.I_mul_I]
        _ = ((δ / 8 : ℝ) : ℂ) := by ring
    rw [hIb]
    push_cast
    field_simp [hpi, htC]
    ring
  have hpref : (1 / a ^ (1 / 2 : ℂ)) =
      ((8 * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    dsimp [a]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, ← Complex.ofReal_cpow (by positivity), one_div, ← Complex.ofReal_inv]
    congr 1
    have h1 : (Real.pi * t / 16) ^ (1 / 2 : ℝ) = Real.sqrt (Real.pi * t / 16) := by
      rw [Real.sqrt_eq_rpow]
    have h2 : (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    rw [h1, h2]
    have hsq : Real.sqrt (4 * Real.pi * t) = 8 * Real.sqrt (Real.pi * t / 16) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8), ← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    rw [hsq]
    have hrt_ne : Real.sqrt (Real.pi * t / 16) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hrt_ne]
  have hs_lhs_re : Summable (fun n : ℤ =>
      (cexp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))).re) := by
    have heq : (fun n : ℤ =>
        (cexp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))).re) =
        fun n : ℤ => Real.exp (-(Real.pi ^ 2 * t / 16) * (n : ℝ) ^ 2) *
          Real.cos ((n : ℝ) * Real.pi / 4 * δ) := by
      ext n
      rw [hmode n, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
        show -(I * (((n : ℝ) * Real.pi / 4 * δ : ℝ) : ℂ)) =
          ((-( (n : ℝ) * Real.pi / 4 * δ ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      congr 2
      ring
    rw [heq]
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq
      (by positivity : 0 < Real.pi ^ 2 * t / 16)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hs_lhs : Summable (fun n : ℤ =>
      cexp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq
      (by positivity : 0 < Real.pi ^ 2 * t / 16)) fun n => ?_
    rw [hmode n, sub_eq_add_neg, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, Complex.ofReal_im, mul_zero]
    exact le_of_eq (congrArg Real.exp (by ring))
  have hre_eq := congrArg Complex.re hps
  rw [Complex.re_tsum hs_lhs, hpref] at hre_eq
  have hrhs_re : (↑(8 * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) *
        ∑' m : ℤ, cexp (-Real.pi / a * ((m : ℂ) + I * b) ^ 2)).re =
      8 * ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        ∑' m : ℤ, Real.exp (-(δ + 8 * (m : ℝ)) ^ 2 / (4 * t))) := by
    have hsum_cast : (∑' m : ℤ, cexp (-Real.pi / a * ((m : ℂ) + I * b) ^ 2)) =
        ((∑' m : ℤ, Real.exp (-(δ + 8 * (m : ℝ)) ^ 2 / (4 * t)) : ℝ) : ℂ) := by
      have h1 : ∀ m : ℤ, cexp (-Real.pi / a * ((m : ℂ) + I * b) ^ 2) =
          ((Real.exp (-(δ + 8 * (m : ℝ)) ^ 2 / (4 * t)) : ℝ) : ℂ) := fun m => by
        rw [hquad_rhs m, Complex.ofReal_exp]
      simp_rw [h1]
      exact (Complex.ofReal_tsum _).symm
    rw [hsum_cast, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hrhs_re] at hre_eq
  have hlhs_split := tsum_int_split hs_lhs_re
  have hterm_zero : (cexp (-Real.pi * a * ((0 : ℤ) : ℂ) ^ 2 + 2 * Real.pi * b * (0 : ℤ))).re =
      1 := by
    simp
  have hterm_pair : ∀ n : ℕ,
      (cexp (-Real.pi * a * (((n : ℤ) + 1 : ℤ) : ℂ) ^ 2 +
          2 * Real.pi * b * (((n : ℤ) + 1 : ℤ) : ℂ))).re +
        (cexp (-Real.pi * a * ((-((n : ℤ) + 1) : ℤ) : ℂ) ^ 2 +
          2 * Real.pi * b * ((-((n : ℤ) + 1) : ℤ) : ℂ))).re =
      2 * (Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
        Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * δ)) := by
    intro n
    have hp := hmode ((n : ℤ) + 1)
    have hm := hmode (-((n : ℤ) + 1))
    have hre1 : (cexp (-Real.pi * a * (((n : ℤ) + 1 : ℤ) : ℂ) ^ 2 +
          2 * Real.pi * b * (((n : ℤ) + 1 : ℤ) : ℂ))).re =
        Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * δ) := by
      have hid : (((((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi / 4 : ℝ)) =
          ((n : ℝ) + 1) * Real.pi / 4 := by push_cast; ring
      rw [hp, hid, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
        show -(I * (((((n : ℝ) + 1) * Real.pi / 4) * δ : ℝ) : ℂ)) =
          (((-((((n : ℝ) + 1) * Real.pi / 4) * δ) : ℝ)) : ℂ) * I by push_cast; ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring_nf
    have hre2 : (cexp (-Real.pi * a * ((-((n : ℤ) + 1) : ℤ) : ℂ) ^ 2 +
          2 * Real.pi * b * ((-((n : ℤ) + 1) : ℤ) : ℂ))).re =
        Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * δ) := by
      have hid : ((((-((n : ℤ) + 1) : ℤ) : ℝ) * Real.pi / 4 : ℝ)) =
          -(((n : ℝ) + 1) * Real.pi / 4) := by push_cast; ring
      rw [hm, hid, neg_sq, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
        show -(I * ((-(((n : ℝ) + 1) * Real.pi / 4) * δ : ℝ) : ℂ)) =
          ((((((n : ℝ) + 1) * Real.pi / 4) * δ : ℝ)) : ℂ) * I by push_cast; ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      ring_nf
    rw [hre1, hre2]
    ring
  rw [hterm_zero] at hlhs_split
  have hlhs_pair : (∑' n : ℤ,
        (cexp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))).re) =
      1 + 2 * ∑' n : ℕ, Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
        Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * δ) := by
    rw [hlhs_split, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n => ?_
    exact hterm_pair n
  rw [hlhs_pair] at hre_eq
  linarith

/-- Exact 1D method-of-images Neumann heat kernel Poisson duality on `[-2, 2]`:
summing `freeHeatKernel t x` over the `reflectField` preimage orbit `{y + 8k, 4 - y + 8k}`
equals the Neumann cosine eigenmode expansion on `[-2, 2]`. -/
theorem neumann_wall_poisson_duality {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    (∑' k : ℤ, (freeHeatKernel t x (y + 8 * (k : ℝ)) +
        freeHeatKernel t x (4 - y + 8 * (k : ℝ)))) =
      1 / 4 + (1 / 2) * ∑' n : ℕ,
        Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (x + 2)) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y + 2)) := by
  have hs1_exp : Summable (fun k : ℤ => Real.exp (-((y - x) + 8 * (k : ℝ)) ^ 2 / (4 * t))) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
      ((summable_exp_neg_mul_int_sq (by positivity : 0 < 8 / t)).mul_left
        (Real.exp ((y - x) ^ 2 / (4 * t))))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (4 * (k : ℝ) + (y - x)) ^ 2 := sq_nonneg _
    have hid : -((y - x) + 8 * (k : ℝ)) ^ 2 / (4 * t) -
          ((y - x) ^ 2 / (4 * t) - 8 / t * (k : ℝ) ^ 2) =
        -(4 * (k : ℝ) + (y - x)) ^ 2 / (2 * t) := by
      field_simp [ht.ne']; ring
    have hneg : -(4 * (k : ℝ) + (y - x)) ^ 2 / (2 * t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) (by positivity)
    linarith
  have hs2_exp :
      Summable (fun k : ℤ => Real.exp (-((4 - y - x) + 8 * (k : ℝ)) ^ 2 / (4 * t))) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
      ((summable_exp_neg_mul_int_sq (by positivity : 0 < 8 / t)).mul_left
        (Real.exp ((4 - y - x) ^ 2 / (4 * t))))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (4 * (k : ℝ) + (4 - y - x)) ^ 2 := sq_nonneg _
    have hid : -((4 - y - x) + 8 * (k : ℝ)) ^ 2 / (4 * t) -
          ((4 - y - x) ^ 2 / (4 * t) - 8 / t * (k : ℝ) ^ 2) =
        -(4 * (k : ℝ) + (4 - y - x)) ^ 2 / (2 * t) := by
      field_simp [ht.ne']; ring
    have hneg : -(4 * (k : ℝ) + (4 - y - x)) ^ 2 / (2 * t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) (by positivity)
    linarith
  have hfk1 : (fun k : ℤ => freeHeatKernel t x (y + 8 * (k : ℝ))) =
      fun k : ℤ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((y - x) + 8 * (k : ℝ)) ^ 2 / (4 * t)) := by
    ext k; unfold freeHeatKernel; congr 2; ring
  have hfk2 : (fun k : ℤ => freeHeatKernel t x (4 - y + 8 * (k : ℝ))) =
      fun k : ℤ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((4 - y - x) + 8 * (k : ℝ)) ^ 2 / (4 * t)) := by
    ext k; unfold freeHeatKernel; congr 2; ring
  have hs1 := hs1_exp.mul_left ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))
  have hs2 := hs2_exp.mul_left ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))
  rw [← hfk1] at hs1
  rw [← hfk2] at hs2
  rw [hs1.tsum_add hs2, hfk1, hfk2, tsum_mul_left, tsum_mul_left,
    period8_gaussian_poisson ht (y - x), period8_gaussian_poisson ht (4 - y - x)]
  have hcos_sum_mode : ∀ n : ℕ,
      Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y - x)) +
        Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (4 - y - x)) =
      2 * (Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (x + 2)) *
        Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y + 2))) := by
    intro n
    set α := ((n : ℝ) + 1) * Real.pi / 4
    have h1 : α * (y - x) = α * (y + 2) - α * (x + 2) := by ring
    have h2 : α * (4 - y - x) = ((n : ℝ) + 1) * (2 * Real.pi) - (α * (x + 2) + α * (y + 2)) := by
      dsimp [α]; ring
    rw [h1, Real.cos_sub, h2,
      show ((n : ℝ) + 1) * (2 * Real.pi) = (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) by push_cast; ring,
      Real.cos_nat_mul_two_pi_sub, Real.cos_add]
    ring
  have hmode_sum1 : Summable (fun n : ℕ =>
      Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
        Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y - x))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq
      (by positivity : 0 < Real.pi ^ 2 * t / 16) |>.comp_injective
        (fun a b (h : ((a : ℤ) + 1) = ((b : ℤ) + 1)) => by omega)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) ≤
        Real.exp (-(Real.pi ^ 2 * t / 16) * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith [sq_nonneg ((n : ℝ) + 1), Real.pi_pos, ht]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans hle
  have hmode_sum2 : Summable (fun n : ℕ =>
      Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
        Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (4 - y - x))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq
      (by positivity : 0 < Real.pi ^ 2 * t / 16) |>.comp_injective
        (fun a b (h : ((a : ℤ) + 1) = ((b : ℤ) + 1)) => by omega)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) ≤
        Real.exp (-(Real.pi ^ 2 * t / 16) * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith [sq_nonneg ((n : ℝ) + 1), Real.pi_pos, ht]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans hle
  have hadd_sum :
      (1 / 8 + (1 / 4) * ∑' n : ℕ,
          Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
            Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y - x))) +
        (1 / 8 + (1 / 4) * ∑' n : ℕ,
          Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
            Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (4 - y - x))) =
      1 / 4 + (1 / 4) * ∑' n : ℕ,
        (Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
          (Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y - x)) +
            Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (4 - y - x)))) := by
    set S1 := ∑' n : ℕ,
      Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
        Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y - x))
    set S2 := ∑' n : ℕ,
      Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
        Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (4 - y - x))
    rw [show (1 / 8 + (1 / 4) * S1) + (1 / 8 + (1 / 4) * S2) =
        1 / 4 + (1 / 4) * (S1 + S2) by ring,
      show S1 + S2 = ∑' n : ℕ,
        (Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y - x)) +
        Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (4 - y - x))) from
        (hmode_sum1.tsum_add hmode_sum2).symm]
    congr 2
    refine tsum_congr fun n => by ring
  rw [hadd_sum]
  simp_rw [hcos_sum_mode]
  have hcomb : (∑' n : ℕ,
      Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
        (2 * (Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (x + 2)) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y + 2))))) =
      2 * ∑' n : ℕ,
        Real.exp (-(((n : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (x + 2)) *
          Real.cos ((((n : ℝ) + 1) * Real.pi / 4) * (y + 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by ring
  rw [hcomb]
  ring

/-- Combined Part I folded Gibbs pushforward, period-8 Voronoi preservation, and Neumann Poisson
duality (`def:embedding`). -/
theorem thm_harmonic_wall_poisson (n : ℕ) {a ω t : ℝ} (ha : 0 < a) (hω : 0 < ω) (ht : 0 < t)
    (xa xb x y : ℝ) :
    IsProbabilityMeasure (foldedGibbsMeasure n a ω xa xb) ∧
      foldedGibbsMeasure n a ω xa xb
        {ψ : Fin n → ℝ | ∀ j : Fin n, ψ j ∈ Set.Icc (-2) 2} = 1 ∧
      Measure.map reflectField ((8 : ENNReal)⁻¹ • volume.restrict (Set.Ioc (-2 : ℝ) 6)) =
        (4 : ENNReal)⁻¹ • volume.restrict (Set.Icc (-2 : ℝ) 2) ∧
      (∑' k : ℤ, (freeHeatKernel t x (y + 8 * (k : ℝ)) +
          freeHeatKernel t x (4 - y + 8 * (k : ℝ)))) =
        1 / 4 + (1 / 2) * ∑' m : ℕ,
          Real.exp (-(((m : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
            Real.cos ((((m : ℝ) + 1) * Real.pi / 4) * (x + 2)) *
            Real.cos ((((m : ℝ) + 1) * Real.pi / 4) * (y + 2)) :=
  ⟨isProbabilityMeasure_foldedGibbsMeasure n ha hω xa xb,
    foldedGibbsMeasure_support_cube n ha hω xa xb,
    uniform_period8_map_reflectField,
    neumann_wall_poisson_duality ht x y⟩

end

end BotgeAnalysisLean
