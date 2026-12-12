/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3BesselPositivity
public import BotgeAnalysisLean.SU3MigdalTorus
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Antisymmetric L² Completeness, Exact Parseval, and Boltzmann Expansion

Proves:
1. `S₃`-antisymmetric `L²` Fourier completeness on `UnitAddTorus (Fin 2)` via
   `Mathlib.Analysis.Fourier.AddCircleMulti`.
2. Exact `SU(3)` Parseval equality `su3_parseval_eq`:
   `∑' r : ℕ × ℕ, su3CharCoeff r.1 r.2 β ^ 2 = su3PlaqZ (2 * β)`.
3. Rapid Bars–Creutz coefficient decay `summable_abs_su3CharCoeff_mul_dim` and the globally
   uniform and pointwise convergent Boltzmann character expansion `su3_boltzmann_char_expansion`:
   `exp ((β / 3) * su3CosTrace θ₁ θ₂) = ∑' r : ℕ × ℕ, c_r(β) χ_r(θ₁, θ₂)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-- Normalized Haar measure space on `UnitAddCircle`. -/
noncomputable local instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### `S₃` Automorphisms on `UnitAddTorus (Fin 2)` and Integration Bridge -/

/-- The `S₃` Weyl group action on `UnitAddTorus (Fin 2)` preserving `z₁ z₂ z₃ = 1`. -/
def s3TorusMap (i : Fin 6) (x : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) :=
  match i with
  | 0 => ![x 0, x 1]
  | 1 => ![x 0, -(x 0 + x 1)]
  | 2 => ![x 1, x 0]
  | 3 => ![x 1, -(x 0 + x 1)]
  | 4 => ![-(x 0 + x 1), x 0]
  | 5 => ![-(x 0 + x 1), x 1]

/-- Inverse permutation index in `Fin 6` for `s3TorusMap`. -/
def s3InvIdx : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | 5 => 5

theorem s3TorusMap_left_inv (i : Fin 6) (x : UnitAddTorus (Fin 2)) :
    s3TorusMap (s3InvIdx i) (s3TorusMap i x) = x := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [s3TorusMap, s3InvIdx]

theorem s3TorusMap_right_inv (i : Fin 6) (x : UnitAddTorus (Fin 2)) :
    s3TorusMap i (s3TorusMap (s3InvIdx i) x) = x := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [s3TorusMap, s3InvIdx]

theorem s3TorusMap_add (i : Fin 6) (x y : UnitAddTorus (Fin 2)) :
    s3TorusMap i (x + y) = s3TorusMap i x + s3TorusMap i y := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [s3TorusMap] <;> abel

/-- `S₃` Weyl action as a continuous additive automorphism of `UnitAddTorus (Fin 2)`. -/
def s3TorusAct (i : Fin 6) : UnitAddTorus (Fin 2) ≃+ UnitAddTorus (Fin 2) where
  toFun := s3TorusMap i
  invFun := s3TorusMap (s3InvIdx i)
  left_inv := s3TorusMap_left_inv i
  right_inv := s3TorusMap_right_inv i
  map_add' := s3TorusMap_add i

theorem continuous_s3TorusAct (i : Fin 6) : Continuous (s3TorusAct i) := by
  change Continuous (s3TorusMap i)
  refine continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    · simp only [s3TorusMap]
      fun_prop

/-- `S₃` Weyl action as a homeomorphism of `UnitAddTorus (Fin 2)`. -/
def homeomorphS3TorusAct (i : Fin 6) :
    UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2) where
  toEquiv := (s3TorusAct i).toEquiv
  continuous_toFun := continuous_s3TorusAct i
  continuous_invFun := by
    change Continuous (s3TorusAct (s3InvIdx i))
    exact continuous_s3TorusAct (s3InvIdx i)

theorem measurePreserving_s3TorusAct (i : Fin 6) :
    MeasurePreserving (s3TorusAct i)
      (volume : Measure (UnitAddTorus (Fin 2))) volume := by
  let μ : Measure (UnitAddTorus (Fin 2)) := Measure.map (s3TorusAct i) volume
  have hmeas : Measurable (s3TorusAct i) := (continuous_s3TorusAct i).measurable
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hinv : μ.IsAddLeftInvariant := by
    refine ⟨fun g => ?_⟩
    dsimp only [μ]
    rw [Measure.map_map (continuous_const_add g).measurable hmeas]
    have hcomp : ((fun x : UnitAddTorus (Fin 2) => g + x) ∘ ⇑(s3TorusAct i)) =
        ⇑(s3TorusAct i) ∘ (fun x => (s3TorusAct i).symm g + x) := by
      ext x
      simp [map_add]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_add _).measurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  have hopen : Measure.IsOpenPosMeasure μ := by
    refine ⟨fun U hU hne => ?_⟩
    dsimp only [μ]
    rw [Measure.map_apply hmeas hU.measurableSet]
    exact ((hU.preimage (continuous_s3TorusAct i)).measure_pos volume
      ((s3TorusAct i).surjective.nonempty_preimage.mpr hne)).ne'
  have hhaar : μ.IsAddHaarMeasure := ⟨⟩
  exact ⟨hmeas, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ volume⟩

theorem mFourier_mk_eq_weylWeight (m : Fin 2 → ℤ) (t₀ t₁ : ℝ) :
    UnitAddTorus.mFourier m ![((t₀ : ℝ) : UnitAddCircle), (t₁ : UnitAddCircle)] =
      weylWeight (m 0) (m 1) 0 (2 * Real.pi * t₀) (2 * Real.pi * t₁) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply, weylWeight]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [div_one]
  ring

theorem weylWeight_eq_mFourier (k₁ k₂ : ℤ) (θ₁ θ₂ : ℝ) :
    weylWeight k₁ k₂ 0 θ₁ θ₂ =
      UnitAddTorus.mFourier ![k₁, k₂]
        ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
          ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)] := by
  rw [mFourier_mk_eq_weylWeight]
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_cancel₀ _ hpi.ne', mul_div_cancel₀ _ hpi.ne']

theorem integral_unitAddTorus_eq_double_pi {F : UnitAddTorus (Fin 2) → ℂ}
    (hF : Continuous F) :
    ∫ x : UnitAddTorus (Fin 2), F x =
      ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          F ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
            ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)] := by
  have hpre := UnitAddTorus.integral_preimage F (fun _ : Fin 2 => (-1 / 2 : ℝ))
  have hset : {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
      MeasurableEquiv.finTwoArrow ⁻¹'
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Set.mem_preimage,
      MeasurableEquiv.finTwoArrow_apply, Set.mem_prod]
    norm_num
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hint_prod :
      (∫ x in {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
          F (fun i => x i)) =
        ∫ p : ℝ × ℝ in Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          F ![p.1, p.2] := by
    rw [hset]
    have hmap := hmp.setIntegral_preimage_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding
      (fun p : ℝ × ℝ => F ![p.1, p.2])
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2))
    refine Eq.trans ?_ hmap
    refine setIntegral_congr_fun ?_ fun x _ => ?_
    · exact (measurableSet_Ioc.prod measurableSet_Ioc).preimage
        MeasurableEquiv.finTwoArrow.measurable
    · congr 1
      ext i
      fin_cases i <;> rfl
  have hcont_p : Continuous (fun p : ℝ × ℝ => F ![p.1, p.2]) := by
    refine hF.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst
    · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd
  have hint_on : IntegrableOn (fun p : ℝ × ℝ => F ![p.1, p.2])
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) volume :=
    (hcont_p.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hfub :
      (∫ p : ℝ × ℝ in Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          F ![p.1, p.2]) =
        ∫ t₁ in (-1 / 2 : ℝ)..(1 / 2),
          ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), F ![t₁, t₂] := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_on,
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t₁ _ => ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  have hrescale :
      (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), F ![t₁, t₂]) =
        ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
          ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            F ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
              ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)] := by
    have hinner : ∀ t₁ : ℝ,
        (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), F ![t₁, t₂]) =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ θ₂ in (-Real.pi)..Real.pi,
              F ![t₁, ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)] := by
      intro t₁
      let g : ℝ → ℂ := fun θ₂ => F ![t₁, ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)]
      have hcomp := intervalIntegral.integral_comp_mul_left g h2pi_ne (a := -1 / 2) (b := 1 / 2)
      have ha : (2 * Real.pi) * (-1 / 2 : ℝ) = -Real.pi := by ring
      have hb : (2 * Real.pi) * (1 / 2 : ℝ) = Real.pi := by ring
      rw [ha, hb, real_smul] at hcomp
      have hsub : (fun t₂ : ℝ => F ![t₁, (t₂ : UnitAddCircle)]) =
          fun t₂ : ℝ => g ((2 * Real.pi) * t₂) := by
        ext t₂
        dsimp only [g]
        rw [mul_div_cancel_left₀ _ h2pi_ne]
      rw [hsub, hcomp]
      push_cast
      rfl
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    let G : ℝ → ℂ := fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi,
      F ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
        ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)]
    have hcomp := intervalIntegral.integral_comp_mul_left G h2pi_ne (a := -1 / 2) (b := 1 / 2)
    have ha : (2 * Real.pi) * (-1 / 2 : ℝ) = -Real.pi := by ring
    have hb : (2 * Real.pi) * (1 / 2 : ℝ) = Real.pi := by ring
    rw [ha, hb, real_smul] at hcomp
    have hsub : (fun t₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi,
        F ![(t₁ : UnitAddCircle), ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)]) =
        fun t₁ : ℝ => G ((2 * Real.pi) * t₁) := by
      ext t₁
      dsimp only [G]
      simp_rw [mul_div_cancel_left₀ _ h2pi_ne]
    rw [hsub, hcomp, ← mul_assoc]
    congr 1
    push_cast
    rw [← mul_inv, sq]
  rw [hpre, hint_prod, hfub, hrescale]

/-! ### Frequency Bijection and `S₃`-Antisymmetric `L²` Completeness -/

/-- Frequency `(n₀, n₁) ∈ ℤ²` for the `i`-th `S₃` Weyl term of irrep `(p, q)`. -/
def freqOfIrrep (p q : ℕ) (i : Fin 6) : Fin 2 → ℤ :=
  let t := s3Perm i (irrepShift p q)
  ![t.1 - t.2.2, t.2.1 - t.2.2]

theorem freqOfIrrep_distinct (p q : ℕ) (i : Fin 6) :
    freqOfIrrep p q i 0 ≠ freqOfIrrep p q i 1 ∧
      freqOfIrrep p q i 0 ≠ 0 ∧ freqOfIrrep p q i 1 ≠ 0 := by
  unfold freqOfIrrep irrepShift
  fin_cases i <;> simp [s3Perm] <;> omega

/-- Inverse map from collision-free `ℤ²` frequencies to `((p, q), i)`. -/
def irrepOfFreqFun (n : Fin 2 → ℤ) : (ℕ × ℕ) × Fin 6 :=
  if n 1 > 0 ∧ n 0 > n 1 then (((n 0 - n 1 - 1).toNat, (n 1 - 1).toNat), 0)
  else if n 0 > 0 ∧ 0 > n 1 then (((n 0 - 1).toNat, (-n 1 - 1).toNat), 1)
  else if n 0 > 0 ∧ n 1 > n 0 then (((n 1 - n 0 - 1).toNat, (n 0 - 1).toNat), 2)
  else if 0 > n 0 ∧ n 0 > n 1 then (((-n 0 - 1).toNat, (n 0 - n 1 - 1).toNat), 3)
  else if n 1 > 0 ∧ 0 > n 0 then (((n 1 - 1).toNat, (-n 0 - 1).toNat), 4)
  else (((-n 1 - 1).toNat, (n 1 - n 0 - 1).toNat), 5)

/-- Explicit bijection between `(ℕ × ℕ) × Fin 6` and collision-free `ℤ²` frequencies. -/
def freqOfIrrepEquiv :
    (ℕ × ℕ) × Fin 6 ≃ {n : Fin 2 → ℤ // n 0 ≠ n 1 ∧ n 0 ≠ 0 ∧ n 1 ≠ 0} where
  toFun x := ⟨freqOfIrrep x.1.1 x.1.2 x.2, freqOfIrrep_distinct x.1.1 x.1.2 x.2⟩
  invFun n := irrepOfFreqFun n.1
  left_inv x := by
    rcases x with ⟨⟨p, q⟩, i⟩
    dsimp only
    unfold irrepOfFreqFun freqOfIrrep irrepShift
    fin_cases i <;> simp only [s3Perm, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp only [eq_true (by omega : ((q + 1 : ℕ) : ℤ) - 0 > 0 ∧
          ((p + q + 2 : ℕ) : ℤ) - 0 > ((q + 1 : ℕ) : ℤ) - 0), ite_true]
      ext <;> simp; omega
    · simp only [eq_false (by omega : ¬(0 - ((q + 1 : ℕ) : ℤ) > 0 ∧
          ((p + q + 2 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) >
            0 - ((q + 1 : ℕ) : ℤ))), ite_false,
        eq_true (by omega : ((p + q + 2 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) > 0 ∧
          0 > 0 - ((q + 1 : ℕ) : ℤ)), ite_true]
      ext <;> simp; omega
    · simp only [eq_false (by omega : ¬(((p + q + 2 : ℕ) : ℤ) - 0 > 0 ∧
          ((q + 1 : ℕ) : ℤ) - 0 > ((p + q + 2 : ℕ) : ℤ) - 0)), ite_false,
        eq_false (by omega : ¬(((q + 1 : ℕ) : ℤ) - 0 > 0 ∧
          0 > ((p + q + 2 : ℕ) : ℤ) - 0)),
        eq_true (by omega : ((q + 1 : ℕ) : ℤ) - 0 > 0 ∧
          ((p + q + 2 : ℕ) : ℤ) - 0 > ((q + 1 : ℕ) : ℤ) - 0), ite_true]
      ext <;> simp; omega
    · simp only [eq_false (by omega : ¬(0 - ((p + q + 2 : ℕ) : ℤ) > 0 ∧
          ((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ) >
            0 - ((p + q + 2 : ℕ) : ℤ))), ite_false,
        eq_false (by omega : ¬(((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ) > 0 ∧
          0 > 0 - ((p + q + 2 : ℕ) : ℤ))),
        eq_false (by omega : ¬(((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ) > 0 ∧
          0 - ((p + q + 2 : ℕ) : ℤ) > ((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ))),
        eq_true (by omega : 0 > ((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ) ∧
          ((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ) >
            0 - ((p + q + 2 : ℕ) : ℤ)), ite_true]
      (ext <;> simp); all_goals omega
    · simp only [eq_false (by omega : ¬(((p + q + 2 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) > 0 ∧
          0 - ((q + 1 : ℕ) : ℤ) >
            ((p + q + 2 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ))), ite_false,
        eq_false (by omega : ¬(0 - ((q + 1 : ℕ) : ℤ) > 0 ∧
          0 > ((p + q + 2 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ))),
        eq_false (by omega : ¬(0 - ((q + 1 : ℕ) : ℤ) > 0 ∧
          ((p + q + 2 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) > 0 - ((q + 1 : ℕ) : ℤ))),
        eq_false (by omega : ¬(0 > 0 - ((q + 1 : ℕ) : ℤ) ∧
          0 - ((q + 1 : ℕ) : ℤ) > ((p + q + 2 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ))),
        eq_true (by omega : ((p + q + 2 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) > 0 ∧
          0 > 0 - ((q + 1 : ℕ) : ℤ)), ite_true]
      ext <;> simp; omega
    · simp only [eq_false (by omega : ¬(((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ) > 0 ∧
          0 - ((p + q + 2 : ℕ) : ℤ) >
            ((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ))), ite_false,
        eq_false (by omega : ¬(0 - ((p + q + 2 : ℕ) : ℤ) > 0 ∧
          0 > ((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ))),
        eq_false (by omega : ¬(0 - ((p + q + 2 : ℕ) : ℤ) > 0 ∧
          ((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ) > 0 - ((p + q + 2 : ℕ) : ℤ))),
        eq_false (by omega : ¬(0 > 0 - ((p + q + 2 : ℕ) : ℤ) ∧
          0 - ((p + q + 2 : ℕ) : ℤ) > ((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ))),
        eq_false (by omega : ¬(((q + 1 : ℕ) : ℤ) - ((p + q + 2 : ℕ) : ℤ) > 0 ∧
          0 > 0 - ((p + q + 2 : ℕ) : ℤ)))]
      (ext <;> simp); all_goals omega
  right_inv n := by
    rcases n with ⟨n, hn1, hn2, hn3⟩
    ext j
    dsimp only
    unfold irrepOfFreqFun freqOfIrrep irrepShift
    split_ifs with h0 h1 h2 h3 h4 <;> fin_cases j <;> simp [s3Perm] <;> omega

/-- Pointwise `S₃`-antisymmetry on `UnitAddTorus (Fin 2)`. -/
def IsS3Antisymm (f : UnitAddTorus (Fin 2) → ℂ) : Prop :=
  ∀ (i : Fin 6) (x : UnitAddTorus (Fin 2)), f (s3TorusAct i x) = (s3Sign i : ℂ) * f x

/-- Almost-everywhere `S₃`-antisymmetry in `L²(UnitAddTorus (Fin 2))`. -/
def IsS3AntisymmAE (f : UnitAddTorus (Fin 2) → ℂ) : Prop :=
  ∀ i : Fin 6, ∀ᵐ x : UnitAddTorus (Fin 2) ∂volume,
    f (s3TorusAct i x) = (s3Sign i : ℂ) * f x

theorem IsS3Antisymm.ae {f : UnitAddTorus (Fin 2) → ℂ} (hf : IsS3Antisymm f) :
    IsS3AntisymmAE f :=
  fun i => Filter.Eventually.of_forall (hf i)

private theorem mFourier_comp_s3TorusAct
    (m : Fin 2 → ℤ) (i : Fin 6) (x : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier m (s3TorusAct i x) =
      UnitAddTorus.mFourier (match i with
        | 0 => ![m 0, m 1]
        | 1 => ![m 0 - m 1, -m 1]
        | 2 => ![m 1, m 0]
        | 3 => ![-m 1, m 0 - m 1]
        | 4 => ![m 1 - m 0, -m 0]
        | 5 => ![-m 0, m 1 - m 0]) x := by
  have hx0 : ∃ t₀ : ℝ, (t₀ : UnitAddCircle) = x 0 := QuotientAddGroup.mk_surjective (x 0)
  have hx1 : ∃ t₁ : ℝ, (t₁ : UnitAddCircle) = x 1 := QuotientAddGroup.mk_surjective (x 1)
  rcases hx0 with ⟨t₀, ht₀⟩
  rcases hx1 with ⟨t₁, ht₁⟩
  have hxeq : x = ![((t₀ : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)] := by
    ext j; fin_cases j <;> simp [ht₀, ht₁]
  rw [hxeq]
  change UnitAddTorus.mFourier m
    (s3TorusMap i ![(t₀ : UnitAddCircle), (t₁ : UnitAddCircle)]) = _
  have hadd : ∀ a b : ℝ,
      ((a : UnitAddCircle) + (b : UnitAddCircle)) = (((a + b : ℝ) : UnitAddCircle)) :=
    fun a b => (QuotientAddGroup.mk_add (AddSubgroup.zmultiples (1 : ℝ)) a b).symm
  have hneg : ∀ a : ℝ, (-(a : UnitAddCircle)) = (((-a : ℝ) : UnitAddCircle)) :=
    fun a => (QuotientAddGroup.mk_neg (AddSubgroup.zmultiples (1 : ℝ)) a).symm
  fin_cases i
  · simp only [s3TorusMap]
    congr 1
  · simp only [s3TorusMap, hadd, hneg, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; simp only [div_one]; ring
  · simp only [s3TorusMap, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [s3TorusMap, hadd, hneg, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; simp only [div_one]; ring
  · simp only [s3TorusMap, hadd, hneg, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; simp only [div_one]; ring
  · simp only [s3TorusMap, hadd, hneg, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; simp only [div_one]; ring

private def s3PullFreq (i : Fin 6) (n : Fin 2 → ℤ) : Fin 2 → ℤ :=
  match i with
  | 0 => ![n 0, n 1]
  | 1 => ![n 0 - n 1, -n 1]
  | 2 => ![n 1, n 0]
  | 3 => ![-n 1, n 0 - n 1]
  | 4 => ![n 1 - n 0, -n 0]
  | 5 => ![-n 0, n 1 - n 0]

private theorem mFourierCoeff_s3_swap (f : UnitAddTorus (Fin 2) → ℂ) (hf : IsS3AntisymmAE f)
    (n : Fin 2 → ℤ) (i : Fin 6) :
    UnitAddTorus.mFourierCoeff f n =
      (s3Sign i : ℂ) * UnitAddTorus.mFourierCoeff f (s3PullFreq i n) := by
  unfold UnitAddTorus.mFourierCoeff
  have hmp := (measurePreserving_s3TorusAct i).map_eq
  have hint_eq :
      (∫ x : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-n) (s3TorusAct i x) •
          f (s3TorusAct i x)) =
        ∫ y : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-n) y • f y := by
    have hmap := (homeomorphS3TorusAct i).measurableEmbedding.integral_map
      (μ := (volume : Measure (UnitAddTorus (Fin 2))))
      (fun y : UnitAddTorus (Fin 2) => UnitAddTorus.mFourier (-n) y • f y)
    have hcoe : ⇑(homeomorphS3TorusAct i) = ⇑(s3TorusAct i) := rfl
    rw [hcoe, hmp] at hmap
    exact hmap.symm
  rw [← hint_eq]
  have hinv_ae : ∀ᵐ x : UnitAddTorus (Fin 2) ∂volume,
      UnitAddTorus.mFourier (-n) (s3TorusAct i x) • f (s3TorusAct i x) =
        (s3Sign i : ℂ) * (UnitAddTorus.mFourier (-s3PullFreq i n) x • f x) := by
    filter_upwards [hf i] with x hx
    have hcomp : UnitAddTorus.mFourier (-n) (s3TorusAct i x) =
        UnitAddTorus.mFourier (-s3PullFreq i n) x := by
      refine (mFourier_comp_s3TorusAct (-n) i x).trans ?_
      refine congrArg (fun m => UnitAddTorus.mFourier m x) ?_
      ext j
      fin_cases i <;> fin_cases j <;> simp [s3PullFreq] <;> ring
    rw [hcomp, hx, smul_eq_mul, smul_eq_mul]
    ring
  rw [integral_congr_ae hinv_ae, integral_const_mul]

theorem mFourierCoeff_eq_zero_of_collision
    {f : UnitAddTorus (Fin 2) → ℂ} (hf : IsS3AntisymmAE f)
    {n : Fin 2 → ℤ} (hcol : n 0 = n 1 ∨ n 0 = 0 ∨ n 1 = 0) :
    UnitAddTorus.mFourierCoeff f n = 0 := by
  rcases hcol with h | h | h
  · have hswap := mFourierCoeff_s3_swap f hf n 2
    have hm : s3PullFreq 2 n = n := by
      ext j; fin_cases j <;> simp [s3PullFreq, h]
    rw [hm] at hswap
    simp only [s3Sign, Int.cast_neg, Int.cast_one, neg_one_mul] at hswap
    have h2 : (2 : ℂ) * UnitAddTorus.mFourierCoeff f n = 0 := by
      calc (2 : ℂ) * UnitAddTorus.mFourierCoeff f n
          = UnitAddTorus.mFourierCoeff f n - (-UnitAddTorus.mFourierCoeff f n) := by ring
        _ = 0 := by rw [← hswap, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · have hswap := mFourierCoeff_s3_swap f hf n 5
    have hm : s3PullFreq 5 n = n := by
      ext j; fin_cases j <;> simp [s3PullFreq, h]
    rw [hm] at hswap
    simp only [s3Sign, Int.cast_neg, Int.cast_one, neg_one_mul] at hswap
    have h2 : (2 : ℂ) * UnitAddTorus.mFourierCoeff f n = 0 := by
      calc (2 : ℂ) * UnitAddTorus.mFourierCoeff f n
          = UnitAddTorus.mFourierCoeff f n - (-UnitAddTorus.mFourierCoeff f n) := by ring
        _ = 0 := by rw [← hswap, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · have hswap := mFourierCoeff_s3_swap f hf n 1
    have hm : s3PullFreq 1 n = n := by
      ext j; fin_cases j <;> simp [s3PullFreq, h]
    rw [hm] at hswap
    simp only [s3Sign, Int.cast_neg, Int.cast_one, neg_one_mul] at hswap
    have h2 : (2 : ℂ) * UnitAddTorus.mFourierCoeff f n = 0 := by
      calc (2 : ℂ) * UnitAddTorus.mFourierCoeff f n
          = UnitAddTorus.mFourierCoeff f n - (-UnitAddTorus.mFourierCoeff f n) := by ring
        _ = 0 := by rw [← hswap, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem mFourierCoeff_freqOfIrrep {f : UnitAddTorus (Fin 2) → ℂ} (hf : IsS3AntisymmAE f)
    (p q : ℕ) (i : Fin 6) :
    UnitAddTorus.mFourierCoeff f (freqOfIrrep p q i) =
      (s3Sign i : ℂ) * UnitAddTorus.mFourierCoeff f (freqOfIrrep p q 0) := by
  have hswap := mFourierCoeff_s3_swap f hf (freqOfIrrep p q 0) (s3InvIdx i)
  have hm : s3PullFreq (s3InvIdx i) (freqOfIrrep p q 0) = freqOfIrrep p q i := by
    unfold s3PullFreq freqOfIrrep irrepShift
    fin_cases i <;> ext j <;> fin_cases j <;> simp [s3InvIdx, s3Perm]
  have hsgn_z : s3Sign (s3InvIdx i) = s3Sign i := by
    fin_cases i <;> decide
  have hsgn : (s3Sign (s3InvIdx i) : ℂ) = (s3Sign i : ℂ) := by exact_mod_cast hsgn_z
  have hsq : (s3Sign i : ℂ) * (s3Sign i : ℂ) = 1 := by
    fin_cases i <;> norm_num [s3Sign]
  rw [hm, hsgn] at hswap
  calc UnitAddTorus.mFourierCoeff f (freqOfIrrep p q i)
      = 1 * UnitAddTorus.mFourierCoeff f (freqOfIrrep p q i) := (one_mul _).symm
    _ = ((s3Sign i : ℂ) * (s3Sign i : ℂ)) *
          UnitAddTorus.mFourierCoeff f (freqOfIrrep p q i) := by
          rw [hsq]
    _ = (s3Sign i : ℂ) *
          ((s3Sign i : ℂ) * UnitAddTorus.mFourierCoeff f (freqOfIrrep p q i)) := by
          ring
    _ = (s3Sign i : ℂ) * UnitAddTorus.mFourierCoeff f (freqOfIrrep p q 0) := by
          rw [← hswap]

/-- `S₃`-antisymmetric `L²` basis element representing `altPoly (p + q + 2) (q + 1) 0`. -/
noncomputable def altPolyLp (p q : ℕ) : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
  ∑ i : Fin 6, (s3Sign i : ℂ) • UnitAddTorus.mFourierLp 2 (freqOfIrrep p q i)

private theorem hasSum_fin_split {E : Type*} [NormedAddCommGroup E]
    {α : Type*} {f : α × Fin 6 → E} {a : E} (h : HasSum f a) :
    HasSum (fun r : α => ∑ i : Fin 6, f (r, i)) a := by
  have hsig : HasSum (fun x : Σ _ : α, Fin 6 => f (x.1, x.2)) a :=
    (Equiv.sigmaEquivProd α (Fin 6)).hasSum_iff.mpr h
  have h1 := hsig.sigma (fun _ => hasSum_fintype _)
  simpa [tsum_fintype] using h1

/-- **`S₃`-antisymmetric `L²` Fourier completeness**: any `S₃`-antisymmetric `L²` function on
`T²` expands in `{altPolyLp p q | p, q : ℕ}` in `L²`. -/
theorem hasSum_s3Antisymm_L2 (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (hf : IsS3AntisymmAE f) :
    HasSum (fun r : ℕ × ℕ => UnitAddTorus.mFourierCoeff f (freqOfIrrep r.1 r.2 0) •
      altPolyLp r.1 r.2) f := by
  have hL2 := UnitAddTorus.hasSum_mFourier_series_L2 f
  let S : Set (Fin 2 → ℤ) := {n | n 0 ≠ n 1 ∧ n 0 ≠ 0 ∧ n 1 ≠ 0}
  have hzero : ∀ n : Fin 2 → ℤ, n ∉ S →
      UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n = 0 := by
    intro n hn
    have hcol : n 0 = n 1 ∨ n 0 = 0 ∨ n 1 = 0 := by
      simp only [S, Set.mem_ofPred_eq, not_and_or, ne_eq, not_not] at hn
      tauto
    rw [mFourierCoeff_eq_zero_of_collision hf hcol, zero_smul]
  have hsub : HasSum (fun n : S =>
      UnitAddTorus.mFourierCoeff f n.1 • UnitAddTorus.mFourierLp 2 n.1) f :=
    (hasSum_subtype_iff_of_support_subset (fun n hn => by
      by_contra hns
      exact hn (hzero n hns))).mpr hL2
  have heq : HasSum (fun x : (ℕ × ℕ) × Fin 6 =>
      UnitAddTorus.mFourierCoeff f (freqOfIrrep x.1.1 x.1.2 x.2) •
        UnitAddTorus.mFourierLp 2 (freqOfIrrep x.1.1 x.1.2 x.2)) f :=
    (freqOfIrrepEquiv.hasSum_iff).mpr hsub
  have hsplit := hasSum_fin_split heq
  refine hsplit.congr_fun fun r => ?_
  dsimp only [altPolyLp]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mFourierCoeff_freqOfIrrep hf r.1 r.2 i, smul_smul, mul_comm, ← smul_smul]

/-- General `S₃`-antisymmetric Parseval identity on `T²`. -/
theorem hasSum_sq_s3Antisymm (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (hf : IsS3AntisymmAE f) :
    HasSum (fun r : ℕ × ℕ => ‖UnitAddTorus.mFourierCoeff f (freqOfIrrep r.1 r.2 0)‖ ^ 2)
      ((1 / 6 : ℝ) * ∫ x : UnitAddTorus (Fin 2), ‖f x‖ ^ 2) := by
  have hP := UnitAddTorus.hasSum_sq_mFourierCoeff f
  let S : Set (Fin 2 → ℤ) := {n | n 0 ≠ n 1 ∧ n 0 ≠ 0 ∧ n 1 ≠ 0}
  have hzero : ∀ n : Fin 2 → ℤ, n ∉ S → ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2 = 0 := by
    intro n hn
    have hcol : n 0 = n 1 ∨ n 0 = 0 ∨ n 1 = 0 := by
      simp only [S, Set.mem_ofPred_eq, not_and_or, ne_eq, not_not] at hn
      tauto
    rw [mFourierCoeff_eq_zero_of_collision hf hcol, norm_zero, sq, mul_zero]
  have hsub : HasSum (fun n : S => ‖UnitAddTorus.mFourierCoeff f n.1‖ ^ 2)
      (∫ x : UnitAddTorus (Fin 2), ‖f x‖ ^ 2) :=
    (hasSum_subtype_iff_of_support_subset (fun n hn => by
      by_contra hns
      exact hn (hzero n hns))).mpr hP
  have heq : HasSum (fun x : (ℕ × ℕ) × Fin 6 =>
      ‖UnitAddTorus.mFourierCoeff f (freqOfIrrep x.1.1 x.1.2 x.2)‖ ^ 2)
      (∫ x : UnitAddTorus (Fin 2), ‖f x‖ ^ 2) :=
    (freqOfIrrepEquiv.hasSum_iff).mpr hsub
  have hsplit := hasSum_fin_split heq
  have hterm : ∀ r : ℕ × ℕ,
      6 * ‖UnitAddTorus.mFourierCoeff f (freqOfIrrep r.1 r.2 0)‖ ^ 2 =
        ∑ i : Fin 6, ‖UnitAddTorus.mFourierCoeff f (freqOfIrrep r.1 r.2 i)‖ ^ 2 := by
    intro r
    have hi : ∀ i : Fin 6,
        ‖UnitAddTorus.mFourierCoeff f (freqOfIrrep r.1 r.2 i)‖ ^ 2 =
          ‖UnitAddTorus.mFourierCoeff f (freqOfIrrep r.1 r.2 0)‖ ^ 2 := by
      intro i
      rw [mFourierCoeff_freqOfIrrep hf r.1 r.2 i, norm_mul]
      have hs : ‖(s3Sign i : ℂ)‖ = 1 := by fin_cases i <;> simp [s3Sign]
      rw [hs, one_mul]
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
  have h6 := hsplit.congr_fun hterm
  have hdiv := h6.mul_left (1 / 6 : ℝ)
  refine hdiv.congr_fun fun r => ?_
  ring

/-- Completeness uniqueness: an `S₃`-antisymmetric `L²` function orthogonal to all
`altPolyLp p q` vanishes in `L²`. -/
theorem s3Antisymm_L2_eq_zero_of_ortho
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))) (hf : IsS3AntisymmAE f)
    (hortho : ∀ p q : ℕ, UnitAddTorus.mFourierCoeff f (freqOfIrrep p q 0) = 0) :
    f = 0 := by
  have h := hasSum_s3Antisymm_L2 f hf
  have h0 : (fun r : ℕ × ℕ => UnitAddTorus.mFourierCoeff f (freqOfIrrep r.1 r.2 0) •
      altPolyLp r.1 r.2) = 0 := by
    ext r
    simp [hortho r.1 r.2]
  rw [h0] at h
  exact h.unique hasSum_zero

/-! ### Exact Parseval Equality (`su3_parseval_eq`) -/

/-- `altPoly l.1 l.2.1 l.2.2` as a continuous map on `UnitAddTorus (Fin 2)`. -/
noncomputable def altPolyTorus (l : ℤ × ℤ × ℤ) : C(UnitAddTorus (Fin 2), ℂ) :=
  ∑ i : Fin 6, (s3Sign i : ℂ) •
    UnitAddTorus.mFourier ![(s3Perm i l).1 - (s3Perm i l).2.2,
      (s3Perm i l).2.1 - (s3Perm i l).2.2]

theorem altPolyTorus_apply (l : ℤ × ℤ × ℤ) (θ₁ θ₂ : ℝ) :
    altPolyTorus l ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
        ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
      altPoly l.1 l.2.1 l.2.2 θ₁ θ₂ := by
  unfold altPolyTorus
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mFourier_mk_eq_weylWeight, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm1 : 2 * Real.pi * (θ₁ / (2 * Real.pi)) = θ₁ := mul_div_cancel₀ _ hpi.ne'
  have hm2 : 2 * Real.pi * (θ₂ / (2 * Real.pi)) = θ₂ := mul_div_cancel₀ _ hpi.ne'
  simp_rw [hm1, hm2]
  rw [altPoly_eq_sum_s3]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [sub_eq_add_neg]
  rw [← add_neg_cancel (s3Perm i l).2.2]
  exact weylWeight_shift (s3Perm i l).1 (s3Perm i l).2.1
    (s3Perm i l).2.2 (-(s3Perm i l).2.2) θ₁ θ₂

/-- `su3CosTrace` as a real continuous function on `UnitAddTorus (Fin 2)`. -/
noncomputable def cosTraceTorus : C(UnitAddTorus (Fin 2), ℝ) where
  toFun x := (fourier 1 (x 0) + fourier 1 (x 1) + fourier (-1) (x 0 + x 1)).re
  continuous_toFun := by fun_prop

theorem cosTraceTorus_apply (θ₁ θ₂ : ℝ) :
    cosTraceTorus ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
        ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
      su3CosTrace θ₁ θ₂ := by
  unfold cosTraceTorus su3CosTrace
  simp only [ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← QuotientAddGroup.mk_add, fourier_coe_apply]
  have h1 : 2 * Real.pi * Complex.I * (1 : ℤ) *
      ((θ₁ / (2 * Real.pi) : ℝ) : ℂ) / (1 : ℝ) =
      (θ₁ : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast; field_simp [hpi]
  have h2 : 2 * Real.pi * Complex.I * (1 : ℤ) *
      ((θ₂ / (2 * Real.pi) : ℝ) : ℂ) / (1 : ℝ) =
      (θ₂ : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast; field_simp [hpi]
  have h3 : 2 * Real.pi * Complex.I * (-1 : ℤ) *
      (((θ₁ / (2 * Real.pi) + θ₂ / (2 * Real.pi) : ℝ) : ℂ)) / (1 : ℝ) =
      ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast; field_simp [hpi]
  rw [h1, h2, h3, Complex.add_re, Complex.add_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg]

theorem cosTraceTorus_s3 (i : Fin 6) (x : UnitAddTorus (Fin 2)) :
    cosTraceTorus (s3TorusAct i x) = cosTraceTorus x := by
  change cosTraceTorus (s3TorusMap i x) = cosTraceTorus x
  unfold cosTraceTorus
  simp only [ContinuousMap.coe_mk]
  have hneg : ∀ y : UnitAddCircle, fourier 1 (-y) = fourier (-1) y := fun y => by
    simp only [fourier_apply, one_zsmul, neg_one_zsmul]
  have hneg' : ∀ y : UnitAddCircle, fourier (-1) (-y) = fourier 1 y := fun y => by
    simp only [fourier_apply, neg_one_zsmul, one_zsmul, neg_neg]
  fin_cases i
  · simp [s3TorusMap]
  · simp only [s3TorusMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show x 0 + -(x 0 + x 1) = -x 1 by abel, hneg', hneg]
    simp only [Complex.add_re]
    ring
  · simp only [s3TorusMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_comm (x 1) (x 0)]
    simp only [Complex.add_re]
    ring
  · simp only [s3TorusMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show x 1 + -(x 0 + x 1) = -x 0 by abel, hneg', hneg]
    simp only [Complex.add_re]
    ring
  · simp only [s3TorusMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -(x 0 + x 1) + x 0 = -x 1 by abel, hneg', hneg]
    simp only [Complex.add_re]
    ring
  · simp only [s3TorusMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -(x 0 + x 1) + x 1 = -x 0 by abel, hneg', hneg]
    simp only [Complex.add_re]
    ring

private def s3ComposeIdx : Fin 6 → Fin 6 → Fin 6
  | 0, k => k
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 1 | 2, 5 => 3
  | 3, 0 => 4 | 3, 1 => 2 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 3 | 3, 5 => 1
  | 4, 0 => 3 | 4, 1 => 5 | 4, 2 => 1 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 2
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

private theorem mFourier_s3Perm (l : ℤ × ℤ × ℤ) (i j : Fin 6) (x : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier
        ![(s3Perm j l).1 - (s3Perm j l).2.2, (s3Perm j l).2.1 - (s3Perm j l).2.2]
        (s3TorusAct i x) =
      UnitAddTorus.mFourier
        ![(s3Perm (s3ComposeIdx i j) l).1 - (s3Perm (s3ComposeIdx i j) l).2.2,
          (s3Perm (s3ComposeIdx i j) l).2.1 - (s3Perm (s3ComposeIdx i j) l).2.2] x := by
  refine (mFourier_comp_s3TorusAct _ i x).trans ?_
  refine congrArg (fun m => UnitAddTorus.mFourier m x) ?_
  fin_cases i <;> fin_cases j <;> ext c <;>
    simp only [s3ComposeIdx, s3Perm, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rcases c with ⟨_ | _, hc⟩ <;> simp

private theorem altPolyTorus_s3 (l : ℤ × ℤ × ℤ) (i : Fin 6) (x : UnitAddTorus (Fin 2)) :
    altPolyTorus l (s3TorusAct i x) = (s3Sign i : ℂ) * altPolyTorus l x := by
  unfold altPolyTorus
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  simp_rw [mFourier_s3Perm l i]
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> simp only [s3ComposeIdx, s3Sign, Int.cast_one, Int.cast_neg] <;> ring

/-- `altPoly 2 1 0 * exp((β / 3) * su3CosTrace)` on `UnitAddTorus (Fin 2)`. -/
noncomputable def boltzmannAltTorus (β : ℝ) : C(UnitAddTorus (Fin 2), ℂ) where
  toFun x := altPolyTorus (2, 1, 0) x *
    Complex.exp (((β / 3 * cosTraceTorus x : ℝ) : ℂ))
  continuous_toFun := (altPolyTorus (2, 1, 0)).continuous.mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul cosTraceTorus.continuous)))

theorem boltzmannAltTorus_apply (β θ₁ θ₂ : ℝ) :
    boltzmannAltTorus β ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
        ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
      altPoly 2 1 0 θ₁ θ₂ * Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) := by
  unfold boltzmannAltTorus
  simp only [ContinuousMap.coe_mk, altPolyTorus_apply, cosTraceTorus_apply]

theorem isS3Antisymm_boltzmannAltTorus (β : ℝ) : IsS3Antisymm (boltzmannAltTorus β) := by
  intro i x
  unfold boltzmannAltTorus
  simp only [ContinuousMap.coe_mk, altPolyTorus_s3, cosTraceTorus_s3]
  ring

theorem mFourierCoeff_boltzmannAltTorus (β : ℝ) (p q : ℕ) :
    UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep p q 0) =
      (su3CharCoeff p q β : ℂ) := by
  have hsum_lhs :
      (∑ i : Fin 6, (s3Sign i : ℂ) *
          UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep p q i)) =
        (6 : ℂ) * UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep p q 0) := by
    have hterm : ∀ i : Fin 6,
        (s3Sign i : ℂ) *
            UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep p q i) =
          UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep p q 0) := by
      intro i
      rw [mFourierCoeff_freqOfIrrep (isS3Antisymm_boltzmannAltTorus β).ae p q i, ← mul_assoc]
      have hsq : (s3Sign i : ℂ) * (s3Sign i : ℂ) = 1 := by
        fin_cases i <;> norm_num [s3Sign]
      rw [hsq, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
  have hsum_rhs :
      (∑ i : Fin 6, (s3Sign i : ℂ) *
          UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep p q i)) =
        (6 : ℂ) * (su3CharCoeff p q β : ℂ) := by
    have hcont : ∀ i : Fin 6, Continuous fun x : UnitAddTorus (Fin 2) =>
        (s3Sign i : ℂ) *
          (UnitAddTorus.mFourier (-freqOfIrrep p q i) x * boltzmannAltTorus β x) :=
      fun i => continuous_const.mul ((UnitAddTorus.mFourier _).continuous.mul
        (boltzmannAltTorus β).continuous)
    have hint_sum :
        (∑ i : Fin 6, (s3Sign i : ℂ) *
            UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep p q i)) =
          ∫ x : UnitAddTorus (Fin 2),
            star (altPolyTorus (irrepShift p q) x) * boltzmannAltTorus β x := by
      unfold UnitAddTorus.mFourierCoeff
      simp_rw [smul_eq_mul, ← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ => (hcont i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      unfold altPolyTorus
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, star_sum, star_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : star (s3Sign i : ℂ) = (s3Sign i : ℂ) := by simp
      rw [hs, UnitAddTorus.mFourier_neg]
      simp only [← Complex.star_def]
      change (s3Sign i : ℂ) * (star (UnitAddTorus.mFourier (freqOfIrrep p q i) x) *
          boltzmannAltTorus β x) = _
      rw [show UnitAddTorus.mFourier ![(s3Perm i (irrepShift p q)).1 -
          (s3Perm i (irrepShift p q)).2.2,
          (s3Perm i (irrepShift p q)).2.1 - (s3Perm i (irrepShift p q)).2.2] x =
          UnitAddTorus.mFourier (freqOfIrrep p q i) x from rfl]
      ring
    rw [hint_sum, integral_unitAddTorus_eq_double_pi
      (F := fun x => star (altPolyTorus (irrepShift p q) x) * boltzmannAltTorus β x)
      ((Complex.continuous_conj.comp (altPolyTorus (irrepShift p q)).continuous).mul
        (boltzmannAltTorus β).continuous)]
    have heval : ∀ θ₁ θ₂ : ℝ,
        star (altPolyTorus (irrepShift p q) ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
            ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)]) *
          boltzmannAltTorus β ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
            ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
          (su3VandermondeSq θ₁ θ₂ : ℂ) *
            (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
              star (su3Char p q θ₁ θ₂)) := by
      intro θ₁ θ₂
      rw [altPolyTorus_apply, boltzmannAltTorus_apply,
        ← su3Char_mul_altPoly p q θ₁ θ₂, star_mul, su3VandermondeSq_eq_altPoly]
      ring
    simp_rw [heval]
    have hw := su3Weyl_boltzmann_eq_barsCreutz p q β
    have h6 : (6 : ℂ) * su3WeylIntegral (fun θ₁ θ₂ =>
          Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
            star (su3Char p q θ₁ θ₂)) =
        ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
          ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            (su3VandermondeSq θ₁ θ₂ : ℂ) *
              (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
                star (su3Char p q θ₁ θ₂)) := by
      unfold su3WeylIntegral
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      push_cast
      rw [← mul_assoc]
      congr 1
      field_simp [hpi]
    rw [← h6, hw]
  have h6 : (6 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h6 (hsum_lhs.symm.trans hsum_rhs)

/-- **Exact `SU(3)` Parseval identity (`HasSum`)**: `∑ c_{p,q}(β)² = z₁(2β)`. -/
theorem su3_parseval_hasSum (β : ℝ) :
    HasSum (fun r : ℕ × ℕ => su3CharCoeff r.1 r.2 β ^ 2) (su3PlaqZ (2 * β)) := by
  let f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    (boltzmannAltTorus β).toLp 2 volume ℂ
  have hf_ae : IsS3AntisymmAE f := by
    intro i
    have h1 := (boltzmannAltTorus β).coeFn_toLp (p := 2) volume (𝕜 := ℂ)
    have h2 : (fun x : UnitAddTorus (Fin 2) => f (s3TorusAct i x)) =ᵐ[volume]
        fun x => boltzmannAltTorus β (s3TorusAct i x) :=
      (measurePreserving_s3TorusAct i).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx2, isS3Antisymm_boltzmannAltTorus β i x, hx1]
  have hP := hasSum_sq_s3Antisymm f hf_ae
  have hcoeff : ∀ r : ℕ × ℕ,
      su3CharCoeff r.1 r.2 β ^ 2 =
        ‖UnitAddTorus.mFourierCoeff f (freqOfIrrep r.1 r.2 0)‖ ^ 2 := by
    intro r
    rw [UnitAddTorus.mFourierCoeff_toLp, mFourierCoeff_boltzmannAltTorus,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_int :
      (1 / 6 : ℝ) * ∫ x : UnitAddTorus (Fin 2), ‖f x‖ ^ 2 = su3PlaqZ (2 * β) := by
    have hfn := (boltzmannAltTorus β).coeFn_toLp (p := 2) volume (𝕜 := ℂ)
    have heq_norm : ∫ x : UnitAddTorus (Fin 2), ‖f x‖ ^ 2 =
        ∫ x : UnitAddTorus (Fin 2), ‖boltzmannAltTorus β x‖ ^ 2 :=
      integral_congr_ae (hfn.mono fun x hx => by dsimp only [f]; rw [hx])
    rw [heq_norm]
    have hre_int : ((∫ x : UnitAddTorus (Fin 2), ‖boltzmannAltTorus β x‖ ^ 2 : ℝ) : ℂ) =
        ∫ x : UnitAddTorus (Fin 2), ((‖boltzmannAltTorus β x‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal.symm
    have hcont_c : Continuous fun x : UnitAddTorus (Fin 2) =>
        ((‖boltzmannAltTorus β x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((boltzmannAltTorus β).continuous.norm.pow 2)
    have hweyl := su3Weyl_boltzmann_eq_barsCreutz 0 0 (2 * β)
    simp only [su3Char_zero_zero, star_one, mul_one] at hweyl
    change _ = (su3PlaqZ (2 * β) : ℂ) at hweyl
    have hbox : (∫ x : UnitAddTorus (Fin 2), ((‖boltzmannAltTorus β x‖ ^ 2 : ℝ) : ℂ)) =
        (6 * su3PlaqZ (2 * β) : ℂ) := by
      rw [integral_unitAddTorus_eq_double_pi hcont_c]
      have heval : ∀ θ₁ θ₂ : ℝ,
          ((‖boltzmannAltTorus β ![((θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle),
              ((θ₂ / (2 * Real.pi) : ℝ) : UnitAddCircle)]‖ ^ 2 : ℝ) : ℂ) =
            (su3VandermondeSq θ₁ θ₂ : ℂ) *
              Complex.exp (((2 * β) / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) := by
        intro θ₁ θ₂
        rw [boltzmannAltTorus_apply]
        have hexp_star :
            star (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) =
              Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp only [Complex.conj_ofReal]
        have hns : ((‖altPoly 2 1 0 θ₁ θ₂ *
            Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
            (star (altPoly 2 1 0 θ₁ θ₂) * altPoly 2 1 0 θ₁ θ₂) *
              (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
                Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) := by
          rw [Complex.sq_norm]
          simp only [← Complex.mul_conj, ← Complex.star_def, star_mul, hexp_star]
          ring
        rw [hns, ← su3VandermondeSq_eq_altPoly, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      simp_rw [heval]
      have h6 : (6 : ℂ) * su3WeylIntegral (fun θ₁ θ₂ =>
          Complex.exp (((2 * β) / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) =
          ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
            ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
              (su3VandermondeSq θ₁ θ₂ : ℂ) *
                Complex.exp (((2 * β) / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) := by
        unfold su3WeylIntegral
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
        push_cast
        rw [← mul_assoc]
        congr 1
        field_simp [hpi]
      rw [← h6, hweyl]
    rw [← hre_int] at hbox
    have hre := congrArg Complex.re hbox
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hre
    linarith
  rw [hnorm_int] at hP
  exact hP.congr_fun hcoeff

/-- **Exact `SU(3)` Parseval equality**: `∑' r : ℕ × ℕ, c_r(β)² = z₁(2β)`. -/
theorem su3_parseval_eq (β : ℝ) :
    ∑' r : ℕ × ℕ, su3CharCoeff r.1 r.2 β ^ 2 = su3PlaqZ (2 * β) :=
  (su3_parseval_hasSum β).tsum_eq

/-! ### Rapid Bars–Creutz Decay and Uniform/Pointwise Boltzmann Expansion -/

private theorem nat_add_one_cube_le_eight_pow_two (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 ≤ 8 * (2 : ℝ) ^ n := by
  have hnat : (n + 1) ^ 3 ≤ 8 * 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases le_or_gt n 5 with hn | hn
      · interval_cases n <;> norm_num
      · have h2 : (n + 2) ^ 3 ≤ 2 * (n + 1) ^ 3 := by
          have hdiff : (0 : ℤ) ≤ ((n : ℤ) - 3) * ((n : ℤ) ^ 2 + 3 * (n : ℤ) + 3) + 3 := by
            have h3 : (0 : ℤ) ≤ (n : ℤ) - 3 := by omega
            have hq : (0 : ℤ) ≤ (n : ℤ) ^ 2 + 3 * (n : ℤ) + 3 := by positivity
            nlinarith
          have hid : 2 * ((n : ℤ) + 1) ^ 3 - ((n : ℤ) + 2) ^ 3 =
              ((n : ℤ) - 3) * ((n : ℤ) ^ 2 + 3 * (n : ℤ) + 3) + 3 := by ring
          have hz : ((n + 2 : ℕ) : ℤ) ^ 3 ≤ 2 * ((n + 1 : ℕ) : ℤ) ^ 3 := by
            push_cast; linarith
          exact_mod_cast hz
        calc (n + 2) ^ 3 ≤ 2 * (n + 1) ^ 3 := h2
          _ ≤ 2 * (8 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
          _ = 8 * 2 ^ (n + 1) := by ring
  exact_mod_cast hnat

theorem summable_besselI_mul_cube (x : ℝ) :
    Summable (fun m : ℤ => ((m.natAbs : ℝ) + 1) ^ 3 * |besselI m x|) := by
  have hhalf : ∀ n : ℕ, ((n : ℝ) + 1) ^ 3 * |besselI (n : ℤ) x| ≤
      (8 * Real.exp ((|x| / 2) ^ 2)) * (|x| ^ n / (n.factorial : ℝ)) := by
    intro n
    have hle : |besselI (n : ℤ) x| ≤ besselI (n : ℤ) |x| := by
      rw [besselI_eq_nat, besselI_eq_nat]
      calc |∑' k : ℕ, besselTerm n x k|
          = ‖∑' k : ℕ, besselTerm n x k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖besselTerm n x k‖ :=
          norm_tsum_le_tsum_norm (summable_besselTerm n x).norm
        _ = ∑' k : ℕ, besselTerm n |x| k := tsum_congr fun k => by
            rw [Real.norm_eq_abs, besselTerm_abs_eq]
    have hbd := hle.trans (besselI_le_exp_bound n (abs_nonneg x))
    have hexp : Real.exp ((|x| / 2) ^ 2 / ((n : ℝ) + 1)) ≤ Real.exp ((|x| / 2) ^ 2) :=
      Real.exp_le_exp.mpr (div_le_self (sq_nonneg _) (by linarith))
    have hcube := nat_add_one_cube_le_eight_pow_two n
    have hpow2 : ((n : ℝ) + 1) ^ 3 * ((|x| / 2) ^ n / (n.factorial : ℝ)) ≤
        8 * (|x| ^ n / (n.factorial : ℝ)) := by
      have hfac_pos : 0 ≤ (|x| / 2) ^ n / (n.factorial : ℝ) := by positivity
      calc ((n : ℝ) + 1) ^ 3 * ((|x| / 2) ^ n / (n.factorial : ℝ))
          ≤ (8 * (2 : ℝ) ^ n) * ((|x| / 2) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hcube hfac_pos
        _ = 8 * (((2 : ℝ) * (|x| / 2)) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
        _ = 8 * (|x| ^ n / (n.factorial : ℝ)) := by simp [mul_div_cancel₀]
    calc ((n : ℝ) + 1) ^ 3 * |besselI (n : ℤ) x|
        ≤ ((n : ℝ) + 1) ^ 3 *
            ((|x| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|x| / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
            (by positivity)
      _ = Real.exp ((|x| / 2) ^ 2) *
            (((n : ℝ) + 1) ^ 3 * ((|x| / 2) ^ n / (n.factorial : ℝ))) := by ring
      _ ≤ Real.exp ((|x| / 2) ^ 2) * (8 * (|x| ^ n / (n.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow2 (Real.exp_pos _).le
      _ = (8 * Real.exp ((|x| / 2) ^ 2)) * (|x| ^ n / (n.factorial : ℝ)) := by ring
  have hnat : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 3 * |besselI (n : ℤ) x| :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hhalf
      ((Real.summable_pow_div_factorial |x|).mul_left _)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa [besselI_neg] using hnat

private def bcTriple (i : Fin 6) (x : (ℕ × ℕ) × ℤ) : ℤ × ℤ × ℤ :=
  let t := s3Perm i (irrepShift x.1.1 x.1.2)
  (t.1 - 2 + x.2, t.2.1 - 1 + x.2, t.2.2 + x.2)

private theorem bcTriple_inj (i : Fin 6) : Function.Injective (bcTriple i) := by
  intro ⟨⟨p₁, q₁⟩, k₁⟩ ⟨⟨p₂, q₂⟩, k₂⟩ h
  dsimp only [bcTriple] at h
  have h1 : (s3Perm i (irrepShift p₁ q₁)).1 - 2 + k₁ =
      (s3Perm i (irrepShift p₂ q₂)).1 - 2 + k₂ := congrArg Prod.fst h
  have h2 : (s3Perm i (irrepShift p₁ q₁)).2.1 - 1 + k₁ =
      (s3Perm i (irrepShift p₂ q₂)).2.1 - 1 + k₂ := congrArg (fun z => z.2.1) h
  have h3 : (s3Perm i (irrepShift p₁ q₁)).2.2 + k₁ =
      (s3Perm i (irrepShift p₂ q₂)).2.2 + k₂ := congrArg (fun z => z.2.2) h
  have hk : k₁ = k₂ := by
    have hmin : min ((s3Perm i (irrepShift p₁ q₁)).1 - 2 + k₁ + 2)
        (min ((s3Perm i (irrepShift p₁ q₁)).2.1 - 1 + k₁ + 1)
          ((s3Perm i (irrepShift p₁ q₁)).2.2 + k₁)) =
        min ((s3Perm i (irrepShift p₂ q₂)).1 - 2 + k₂ + 2)
          (min ((s3Perm i (irrepShift p₂ q₂)).2.1 - 1 + k₂ + 1)
            ((s3Perm i (irrepShift p₂ q₂)).2.2 + k₂)) := by
      rw [h1, h2, h3]
    unfold irrepShift at hmin
    fin_cases i <;> simp only [s3Perm] at hmin <;> omega
  subst hk
  have hpq : p₁ = p₂ ∧ q₁ = q₂ := by
    unfold irrepShift at h1 h2 h3
    fin_cases i <;> simp only [s3Perm] at h1 h2 h3 <;> omega
  rcases hpq with ⟨rfl, rfl⟩
  rfl

private theorem irrepDim_le_bcTriple (i : Fin 6) (p q : ℕ) (k : ℤ) :
    let m := bcTriple i ((p, q), k)
    (irrepDim p q : ℝ) ≤
      64 * ((m.1.natAbs : ℝ) + 1) ^ 3 * ((m.2.1.natAbs : ℝ) + 1) ^ 3 *
        ((m.2.2.natAbs : ℝ) + 1) ^ 3 := by
  intro m
  have hpq_le : (p + q + 2 : ℝ) ≤
      2 * ((m.1.natAbs : ℝ) + (m.2.1.natAbs : ℝ) + (m.2.2.natAbs : ℝ) + 2) := by
    have hz : (p + q + 2 : ℤ) ≤
        2 * ((m.1.natAbs : ℤ) + (m.2.1.natAbs : ℤ) + (m.2.2.natAbs : ℤ) + 2) := by
      dsimp [m, bcTriple, irrepShift]
      fin_cases i <;> simp only [s3Perm] <;> omega
    exact_mod_cast hz
  have h1 : (p + 1 : ℝ) ≤ p + q + 2 := by linarith
  have h2 : (q + 1 : ℝ) ≤ p + q + 2 := by linarith
  have hdim_le : (irrepDim p q : ℝ) ≤ (p + q + 2 : ℝ) ^ 3 := by
    have h2m : (2 : ℝ) * (irrepDim p q : ℝ) =
        (p + 1 : ℝ) * (q + 1 : ℝ) * (p + q + 2 : ℝ) := by
      exact_mod_cast two_mul_irrepDim p q
    have h12 : (p + 1 : ℝ) * (q + 1 : ℝ) ≤ (p + q + 2 : ℝ) ^ 2 := by nlinarith
    have hprod : (p + 1 : ℝ) * (q + 1 : ℝ) * (p + q + 2 : ℝ) ≤ (p + q + 2 : ℝ) ^ 3 := by
      calc (p + 1 : ℝ) * (q + 1 : ℝ) * (p + q + 2 : ℝ)
          ≤ (p + q + 2 : ℝ) ^ 2 * (p + q + 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h12 (by positivity)
        _ = (p + q + 2 : ℝ) ^ 3 := by ring
    linarith
  have ha : (0 : ℝ) ≤ (m.1.natAbs : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ (m.2.1.natAbs : ℝ) := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ (m.2.2.natAbs : ℝ) := Nat.cast_nonneg _
  have hsum : (m.1.natAbs : ℝ) + (m.2.1.natAbs : ℝ) + (m.2.2.natAbs : ℝ) + 2 ≤
      2 * ((m.1.natAbs : ℝ) + 1) * ((m.2.1.natAbs : ℝ) + 1) * ((m.2.2.natAbs : ℝ) + 1) := by
    have hab : 0 ≤ (m.1.natAbs : ℝ) * (m.2.1.natAbs : ℝ) := mul_nonneg ha hb
    have hbc : 0 ≤ (m.2.1.natAbs : ℝ) * (m.2.2.natAbs : ℝ) := mul_nonneg hb hc
    have hac : 0 ≤ (m.1.natAbs : ℝ) * (m.2.2.natAbs : ℝ) := mul_nonneg ha hc
    have habc : 0 ≤ (m.1.natAbs : ℝ) * (m.2.1.natAbs : ℝ) * (m.2.2.natAbs : ℝ) :=
      mul_nonneg hab hc
    linarith
  have hcube : (p + q + 2 : ℝ) ^ 3 ≤
      64 * ((m.1.natAbs : ℝ) + 1) ^ 3 * ((m.2.1.natAbs : ℝ) + 1) ^ 3 *
        ((m.2.2.natAbs : ℝ) + 1) ^ 3 := by
    have h4 : (p + q + 2 : ℝ) ≤
        4 * ((m.1.natAbs : ℝ) + 1) * ((m.2.1.natAbs : ℝ) + 1) * ((m.2.2.natAbs : ℝ) + 1) := by
      linarith
    calc (p + q + 2 : ℝ) ^ 3
        ≤ (4 * ((m.1.natAbs : ℝ) + 1) * ((m.2.1.natAbs : ℝ) + 1) *
            ((m.2.2.natAbs : ℝ) + 1)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h4 3
      _ = 64 * ((m.1.natAbs : ℝ) + 1) ^ 3 * ((m.2.1.natAbs : ℝ) + 1) ^ 3 *
            ((m.2.2.natAbs : ℝ) + 1) ^ 3 := by ring
  exact hdim_le.trans hcube

/-- Rapid Bars–Creutz coefficient decay: `∑' r, |c_r(β)| d_r < ∞` for every `β : ℝ`. -/
theorem summable_abs_su3CharCoeff_mul_dim (β : ℝ) :
    Summable (fun r : ℕ × ℕ => |su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ)) := by
  let g : ℤ → ℝ := fun m => ((m.natAbs : ℝ) + 1) ^ 3 * |besselI m (β / 3)|
  have hg : Summable g := summable_besselI_mul_cube (β / 3)
  have hg_nn : ∀ m, 0 ≤ g m := fun m => by positivity
  have hprod3 : Summable fun m : ℤ × ℤ × ℤ => 64 * (g m.1 * g m.2.1 * g m.2.2) := by
    have h23 : Summable fun p : ℤ × ℤ => g p.1 * g p.2 := hg.mul_of_nonneg hg hg_nn hg_nn
    have h123 : Summable fun m : ℤ × ℤ × ℤ => g m.1 * (g m.2.1 * g m.2.2) :=
      hg.mul_of_nonneg h23 hg_nn (fun p => mul_nonneg (hg_nn p.1) (hg_nn p.2))
    exact (h123.congr fun m => by ring).mul_left 64
  have hterm : ∀ i : Fin 6, Summable fun x : (ℕ × ℕ) × ℤ =>
      |besselI (bcTriple i x).1 (β / 3) * besselI (bcTriple i x).2.1 (β / 3) *
          besselI (bcTriple i x).2.2 (β / 3)| *
        (irrepDim x.1.1 x.1.2 : ℝ) := by
    intro i
    have hpull : Summable fun x : (ℕ × ℕ) × ℤ =>
        64 * (g (bcTriple i x).1 * g (bcTriple i x).2.1 * g (bcTriple i x).2.2) :=
      hprod3.comp_injective (bcTriple_inj i)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) hpull
    have hdim := irrepDim_le_bcTriple i x.1.1 x.1.2 x.2
    dsimp only at hdim
    rw [abs_mul, abs_mul]
    calc |besselI (bcTriple i x).1 (β / 3)| * |besselI (bcTriple i x).2.1 (β / 3)| *
          |besselI (bcTriple i x).2.2 (β / 3)| * (irrepDim x.1.1 x.1.2 : ℝ)
        ≤ |besselI (bcTriple i x).1 (β / 3)| * |besselI (bcTriple i x).2.1 (β / 3)| *
            |besselI (bcTriple i x).2.2 (β / 3)| *
            (64 * (((bcTriple i x).1.natAbs : ℝ) + 1) ^ 3 *
              (((bcTriple i x).2.1.natAbs : ℝ) + 1) ^ 3 *
              (((bcTriple i x).2.2.natAbs : ℝ) + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left hdim (by positivity)
      _ = 64 * (g (bcTriple i x).1 * g (bcTriple i x).2.1 * g (bcTriple i x).2.2) := by
          dsimp [g]; ring
  have hbc : Summable fun x : (ℕ × ℕ) × ℤ =>
      |barsCreutzDet x.1.1 x.1.2 (β / 3) x.2| * (irrepDim x.1.1 x.1.2 : ℝ) := by
    have hsum6 : Summable fun x : (ℕ × ℕ) × ℤ =>
        ∑ i : Fin 6, |besselI (bcTriple i x).1 (β / 3) * besselI (bcTriple i x).2.1 (β / 3) *
            besselI (bcTriple i x).2.2 (β / 3)| * (irrepDim x.1.1 x.1.2 : ℝ) :=
      summable_sum fun i _ => hterm i
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) hsum6
    have hle : |barsCreutzDet x.1.1 x.1.2 (β / 3) x.2| ≤
        ∑ i : Fin 6, |besselI (bcTriple i x).1 (β / 3) * besselI (bcTriple i x).2.1 (β / 3) *
          besselI (bcTriple i x).2.2 (β / 3)| := by
      unfold barsCreutzDet
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have hs : |(s3Sign i : ℝ)| = 1 := by fin_cases i <;> simp [s3Sign]
      rw [hs, one_mul]
      rfl
    calc |barsCreutzDet x.1.1 x.1.2 (β / 3) x.2| * (irrepDim x.1.1 x.1.2 : ℝ)
        ≤ (∑ i : Fin 6, |besselI (bcTriple i x).1 (β / 3) *
              besselI (bcTriple i x).2.1 (β / 3) * besselI (bcTriple i x).2.2 (β / 3)|) *
            (irrepDim x.1.1 x.1.2 : ℝ) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ∑ i : Fin 6, |besselI (bcTriple i x).1 (β / 3) *
            besselI (bcTriple i x).2.1 (β / 3) * besselI (bcTriple i x).2.2 (β / 3)| *
            (irrepDim x.1.1 x.1.2 : ℝ) := Finset.sum_mul _ _ _
  have hsig : HasSum (fun s : Σ _ : ℕ × ℕ, ℤ =>
      |barsCreutzDet s.1.1 s.1.2 (β / 3) s.2| * (irrepDim s.1.1 s.1.2 : ℝ))
      (∑' x : (ℕ × ℕ) × ℤ, |barsCreutzDet x.1.1 x.1.2 (β / 3) x.2| *
        (irrepDim x.1.1 x.1.2 : ℝ)) :=
    (Equiv.sigmaEquivProd (ℕ × ℕ) ℤ).hasSum_iff.mpr hbc.hasSum
  have houter : Summable fun r : ℕ × ℕ =>
      ∑' k : ℤ, |barsCreutzDet r.1 r.2 (β / 3) k| * (irrepDim r.1 r.2 : ℝ) :=
    ⟨_, hsig.sigma fun r => (hbc.prod_factor r).hasSum⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) houter
  unfold su3CharCoeff
  have h1 : |∑' k : ℤ, barsCreutzDet r.1 r.2 (β / 3) k| ≤
      ∑' k : ℤ, |barsCreutzDet r.1 r.2 (β / 3) k| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (summable_barsCreutzDet r.1 r.2 (β / 3)).norm
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (irrepDim r.1 r.2))
  simpa [tsum_mul_right] using h2

private theorem summable_mFourierCoeff_boltzmannAltTorus (β : ℝ) :
    Summable (UnitAddTorus.mFourierCoeff (boltzmannAltTorus β)) := by
  let S : Set (Fin 2 → ℤ) := {n | n 0 ≠ n 1 ∧ n 0 ≠ 0 ∧ n 1 ≠ 0}
  have hs_abs : Summable fun r : ℕ × ℕ => |su3CharCoeff r.1 r.2 β| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_)
      (summable_abs_su3CharCoeff_mul_dim β)
    have hd : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
    exact le_mul_of_one_le_right (abs_nonneg _) hd
  have hs_real : Summable fun x : (ℕ × ℕ) × Fin 6 =>
      ‖UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep x.1.1 x.1.2 x.2)‖ := by
    have h6 : Summable fun x : (ℕ × ℕ) × Fin 6 => |su3CharCoeff x.1.1 x.1.2 β| := by
      refine summable_of_sum_le (c := 6 * ∑' r : ℕ × ℕ, |su3CharCoeff r.1 r.2 β|)
        (fun _ => abs_nonneg _) fun G => ?_
      have hsub : G ⊆ G.image Prod.fst ×ˢ (Finset.univ : Finset (Fin 6)) := by
        intro ⟨r, j⟩ hj
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hj, Finset.mem_univ _⟩
      calc ∑ x ∈ G, |su3CharCoeff x.1.1 x.1.2 β|
          ≤ ∑ x ∈ G.image Prod.fst ×ˢ (Finset.univ : Finset (Fin 6)),
              |su3CharCoeff x.1.1 x.1.2 β| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
        _ = (∑ r ∈ G.image Prod.fst, ∑ _j : Fin 6, |su3CharCoeff r.1 r.2 β|) :=
            Finset.sum_product _ _ _
        _ = 6 * ∑ r ∈ G.image Prod.fst, |su3CharCoeff r.1 r.2 β| := by
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            norm_cast
        _ ≤ 6 * ∑' r : ℕ × ℕ, |su3CharCoeff r.1 r.2 β| :=
            mul_le_mul_of_nonneg_left (hs_abs.sum_le_tsum _ fun _ _ => abs_nonneg _) (by norm_num)
    refine h6.congr fun ⟨r, j⟩ => ?_
    rw [mFourierCoeff_freqOfIrrep (isS3Antisymm_boltzmannAltTorus β).ae r.1 r.2 j,
      mFourierCoeff_boltzmannAltTorus, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hs : ‖(s3Sign j : ℂ)‖ = 1 := by fin_cases j <;> simp [s3Sign]
    rw [hs, one_mul]
  have hs_sub : Summable fun n : S => UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) n.1 :=
    (freqOfIrrepEquiv.summable_iff
      (f := fun n : S => UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) n.1)).mp
      hs_real.of_norm
  exact ⟨_, (hasSum_subtype_iff_of_support_subset (fun n hn => by
    by_contra hns
    have hcol : n 0 = n 1 ∨ n 0 = 0 ∨ n 1 = 0 := by
      simp only [S, Set.mem_ofPred_eq, not_and_or, ne_eq, not_not] at hns
      tauto
    exact hn (mFourierCoeff_eq_zero_of_collision
      (isS3Antisymm_boltzmannAltTorus β).ae hcol))).mp hs_sub.hasSum⟩

private theorem altPoly_two_one_zero_ne_zero_iff (θ₁ θ₂ : ℝ) :
    altPoly 2 1 0 θ₁ θ₂ ≠ 0 ↔
      Real.sin ((θ₁ - θ₂) / 2) ≠ 0 ∧ Real.sin ((2 * θ₂ + θ₁) / 2) ≠ 0 ∧
        Real.sin ((2 * θ₁ + θ₂) / 2) ≠ 0 := by
  have hsq : ‖altPoly 2 1 0 θ₁ θ₂‖ ^ 2 = su3VandermondeSq θ₁ θ₂ := by
    have h := congrArg Complex.re (su3VandermondeSq_eq_altPoly θ₁ θ₂)
    rw [Complex.ofReal_re, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
    exact h.symm
  rw [← norm_ne_zero_iff, ne_eq,
    ← sq_eq_zero_iff (a := ‖altPoly 2 1 0 θ₁ θ₂‖), ← ne_eq, hsq]
  unfold su3VandermondeSq
  simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff, not_or]
  tauto

private theorem dense_altPoly_ne_zero :
    Dense {p : ℝ × ℝ | altPoly 2 1 0 p.1 p.2 ≠ 0} := by
  rw [Metric.dense_iff]
  intro ⟨θ₁, θ₂⟩ ε hε
  let δ : ℝ := min (ε / 10) (Real.pi / 20)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h4δ : 4 * (3 * δ) < Real.pi := by
    have hle : δ ≤ Real.pi / 20 := min_le_right _ _
    linarith [Real.pi_pos]
  have hat_most_one : ∀ a c : ℝ, 0 < c → 4 * c < Real.pi →
      ∃ k₀ : Fin 4, ∀ k : Fin 4,
        k ≠ k₀ → Real.sin (a + ((k : ℕ) : ℝ) * c) ≠ 0 := by
    intro a c hc hcpi
    by_cases hex : ∃ k₀ : Fin 4, Real.sin (a + ((k₀ : ℕ) : ℝ) * c) = 0
    · rcases hex with ⟨k₀, hk₀⟩
      refine ⟨k₀, fun k hne hzero => ?_⟩
      rw [Real.sin_eq_zero_iff] at hk₀ hzero
      rcases hk₀ with ⟨m₀, hm₀⟩
      rcases hzero with ⟨m, hm⟩
      have hdiff : ((k : ℕ) : ℝ) * c - ((k₀ : ℕ) : ℝ) * c =
          ((m - m₀ : ℤ) : ℝ) * Real.pi := by
        push_cast; linarith
      have hne_z : m - m₀ ≠ 0 := by
        intro hz
        rw [hz, Int.cast_zero, zero_mul] at hdiff
        have hk_eq : ((k : ℕ) : ℝ) = ((k₀ : ℕ) : ℝ) := by
          have : (((k : ℕ) : ℝ) - ((k₀ : ℕ) : ℝ)) * c = 0 := by linarith
          have hsub0 := (mul_eq_zero.mp this).resolve_right hc.ne'
          linarith
        exact hne (Fin.ext (Nat.cast_injective hk_eq))
      have habs : (1 : ℝ) ≤ (|(m - m₀ : ℤ)| : ℝ) := by
        exact_mod_cast Int.one_le_abs hne_z
      have hbound : |((k : ℕ) : ℝ) - ((k₀ : ℕ) : ℝ)| * c < Real.pi := by
        have hk3 : |((k : ℕ) : ℝ) - ((k₀ : ℕ) : ℝ)| ≤ 3 := by
          have hk_le : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : (k : ℕ) ≤ 3)
          have hk0_le : ((k₀ : ℕ) : ℝ) ≤ 3 :=
            by exact_mod_cast (by omega : (k₀ : ℕ) ≤ 3)
          rw [abs_le]
          constructor <;> linarith [show (0 : ℝ) ≤ (k : ℕ) by positivity,
            show (0 : ℝ) ≤ (k₀ : ℕ) by positivity]
        nlinarith
      have hcon : |((k : ℕ) : ℝ) - ((k₀ : ℕ) : ℝ)| * c =
          (|(m - m₀ : ℤ)| : ℝ) * Real.pi := by
        rw [← abs_of_pos hc, ← abs_mul, sub_mul, hdiff, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    · push Not at hex
      exact ⟨0, fun k _ => hex k⟩
  have h1 := hat_most_one ((θ₂ - θ₁) / 2) (δ / 2) (by positivity) (by linarith)
  have h2 := hat_most_one ((2 * θ₂ + θ₁) / 2) (5 * δ / 2) (by positivity) (by linarith)
  have h3 := hat_most_one ((2 * θ₁ + θ₂) / 2) (2 * δ) (by positivity) (by linarith)
  rcases h1 with ⟨k₁, hk₁⟩
  rcases h2 with ⟨k₂, hk₂⟩
  rcases h3 with ⟨k₃, hk₃⟩
  have hex_k : ∃ k : Fin 4, k ≠ k₁ ∧ k ≠ k₂ ∧ k ≠ k₃ := by
    fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃ <;> decide
  rcases hex_k with ⟨k, hk1, hk2, hk3⟩
  refine ⟨(θ₁ + ((k : ℕ) : ℝ) * δ, θ₂ + 2 * ((k : ℕ) : ℝ) * δ), ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq]
    have hd1 : dist (θ₁ + ((k : ℕ) : ℝ) * δ) θ₁ < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      have hk3' : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : (k : ℕ) ≤ 3)
      have hle : δ ≤ ε / 10 := min_le_left _ _
      nlinarith
    have hd2 : dist (θ₂ + 2 * ((k : ℕ) : ℝ) * δ) θ₂ < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      have hk3' : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : (k : ℕ) ≤ 3)
      have hle : δ ≤ ε / 10 := min_le_left _ _
      nlinarith
    exact max_lt hd1 hd2
  · rw [Set.mem_ofPred_eq, altPoly_two_one_zero_ne_zero_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hs1 := hk₁ k hk1
      have harg : (θ₁ + ((k : ℕ) : ℝ) * δ - (θ₂ + 2 * ((k : ℕ) : ℝ) * δ)) / 2 =
          -((θ₂ - θ₁) / 2 + ((k : ℕ) : ℝ) * (δ / 2)) := by ring
      rw [harg, Real.sin_neg]
      exact neg_ne_zero.mpr hs1
    · have hs2 := hk₂ k hk2
      have harg :
          (2 * (θ₂ + 2 * ((k : ℕ) : ℝ) * δ) + (θ₁ + ((k : ℕ) : ℝ) * δ)) / 2 =
          (2 * θ₂ + θ₁) / 2 + ((k : ℕ) : ℝ) * (5 * δ / 2) := by ring
      rwa [harg]
    · have hs3 := hk₃ k hk3
      have harg :
          (2 * (θ₁ + ((k : ℕ) : ℝ) * δ) + (θ₂ + 2 * ((k : ℕ) : ℝ) * δ)) / 2 =
          (2 * θ₁ + θ₂) / 2 + ((k : ℕ) : ℝ) * (2 * δ) := by ring
      rwa [harg]

/-- **Pointwise and absolute Boltzmann character expansion** on `ℝ × ℝ`:
`exp ((β / 3) * su3CosTrace θ₁ θ₂) = ∑' r : ℕ × ℕ, c_r(β) * χ_r(θ₁, θ₂)`. -/
theorem su3_boltzmann_char_hasSum (β θ₁ θ₂ : ℝ) :
    HasSum (fun r : ℕ × ℕ => (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 θ₁ θ₂)
      (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) := by
  have hs_norm : Summable fun r : ℕ × ℕ =>
      ‖(su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 θ₁ θ₂‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
      (summable_abs_su3CharCoeff_mul_dim β)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_su3Char_le r.1 r.2 θ₁ θ₂) (abs_nonneg _)
  have hs : Summable fun r : ℕ × ℕ =>
      (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 θ₁ θ₂ := hs_norm.of_norm
  suffices heq :
      Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) =
        ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 θ₁ θ₂ by
    rw [heq]
    exact hs.hasSum
  let lhs : ℝ × ℝ → ℂ := fun p => Complex.exp ((β / 3 * su3CosTrace p.1 p.2 : ℝ) : ℂ)
  let rhs : ℝ × ℝ → ℂ := fun p =>
    ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 p.1 p.2
  have hlhs_cont : Continuous lhs :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_su3CosTrace))
  have hrhs_cont : Continuous rhs := by
    refine continuous_tsum (fun r => continuous_const.mul (continuous_su3Char r.1 r.2))
      (summable_abs_su3CharCoeff_mul_dim β) fun r p => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_su3Char_le r.1 r.2 p.1 p.2) (abs_nonneg _)
  have hdense_eq : ∀ p ∈ {p : ℝ × ℝ | altPoly 2 1 0 p.1 p.2 ≠ 0}, lhs p = rhs p := by
    rintro ⟨a, b⟩ hab
    rw [Set.mem_ofPred_eq] at hab
    let x₀ : UnitAddTorus (Fin 2) :=
      ![((a / (2 * Real.pi) : ℝ) : UnitAddCircle), ((b / (2 * Real.pi) : ℝ) : UnitAddCircle)]
    have hfour := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
      (summable_mFourierCoeff_boltzmannAltTorus β) x₀
    let S : Set (Fin 2 → ℤ) := {n | n 0 ≠ n 1 ∧ n 0 ≠ 0 ∧ n 1 ≠ 0}
    have hzero : ∀ n : Fin 2 → ℤ, n ∉ S →
        UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) n •
          UnitAddTorus.mFourier n x₀ = 0 := by
      intro n hn
      have hcol : n 0 = n 1 ∨ n 0 = 0 ∨ n 1 = 0 := by
        simp only [S, Set.mem_ofPred_eq, not_and_or, ne_eq, not_not] at hn
        tauto
      rw [mFourierCoeff_eq_zero_of_collision (isS3Antisymm_boltzmannAltTorus β).ae hcol, zero_smul]
    have hsub : HasSum (fun n : S =>
        UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) n.1 • UnitAddTorus.mFourier n.1 x₀)
        (boltzmannAltTorus β x₀) :=
      (hasSum_subtype_iff_of_support_subset (fun n hn => by
        by_contra hns; exact hn (hzero n hns))).mpr hfour
    have heq_f : HasSum (fun x : (ℕ × ℕ) × Fin 6 =>
        UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep x.1.1 x.1.2 x.2) •
          UnitAddTorus.mFourier (freqOfIrrep x.1.1 x.1.2 x.2) x₀)
        (boltzmannAltTorus β x₀) :=
      (freqOfIrrepEquiv.hasSum_iff).mpr hsub
    have hsplit := hasSum_fin_split heq_f
    have hterm_eq : ∀ r : ℕ × ℕ,
        altPoly 2 1 0 a b * ((su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 a b) =
          ∑ i : Fin 6,
            UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep r.1 r.2 i) •
              UnitAddTorus.mFourier (freqOfIrrep r.1 r.2 i) x₀ := by
      intro r
      have hsum_i :
          (∑ i : Fin 6,
              UnitAddTorus.mFourierCoeff (boltzmannAltTorus β) (freqOfIrrep r.1 r.2 i) •
                UnitAddTorus.mFourier (freqOfIrrep r.1 r.2 i) x₀) =
            (su3CharCoeff r.1 r.2 β : ℂ) * altPolyTorus (irrepShift r.1 r.2) x₀ := by
        unfold altPolyTorus
        simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mFourierCoeff_freqOfIrrep (isS3Antisymm_boltzmannAltTorus β).ae r.1 r.2 i,
          mFourierCoeff_boltzmannAltTorus]
        dsimp [freqOfIrrep]
        ring
      rw [hsum_i]
      have halt : altPolyTorus (irrepShift r.1 r.2) x₀ =
          altPoly (irrepShift r.1 r.2).1 (irrepShift r.1 r.2).2.1 (irrepShift r.1 r.2).2.2 a b :=
        altPolyTorus_apply (irrepShift r.1 r.2) a b
      rw [halt, ← su3Char_mul_altPoly r.1 r.2 a b]
      ring
    have hsum_mul : HasSum (fun r : ℕ × ℕ =>
        altPoly 2 1 0 a b * ((su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 a b))
        (altPoly 2 1 0 a b * lhs (a, b)) := by
      have hboltz : boltzmannAltTorus β x₀ = altPoly 2 1 0 a b * lhs (a, b) :=
        boltzmannAltTorus_apply β a b
      rw [← hboltz]
      exact hsplit.congr_fun hterm_eq
    have hsum_rhs : HasSum (fun r : ℕ × ℕ =>
        altPoly 2 1 0 a b * ((su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 a b))
        (altPoly 2 1 0 a b * rhs (a, b)) := by
      have hs_ab : Summable fun r : ℕ × ℕ =>
          (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 a b := by
        refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
          (summable_abs_su3CharCoeff_mul_dim β)).of_norm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_su3Char_le r.1 r.2 a b) (abs_nonneg _)
      exact hs_ab.hasSum.mul_left _
    exact mul_left_cancel₀ hab (hsum_mul.unique hsum_rhs)
  exact congrFun (hlhs_cont.ext_on dense_altPoly_ne_zero hrhs_cont hdense_eq) (θ₁, θ₂)

/-- Pointwise Boltzmann character expansion on `ℝ²`. -/
theorem su3_boltzmann_char_expansion (β θ₁ θ₂ : ℝ) :
    Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) =
      ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 θ₁ θ₂ :=
  (su3_boltzmann_char_hasSum β θ₁ θ₂).tsum_eq.symm

/-- Globally uniform convergence of the Boltzmann character expansion on `ℝ × ℝ`. -/
theorem su3_boltzmann_char_tendstoUniformly (β : ℝ) :
    TendstoUniformly
      (fun F : Finset (ℕ × ℕ) => fun p : ℝ × ℝ =>
        ∑ r ∈ F, (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 p.1 p.2)
      (fun p : ℝ × ℝ => Complex.exp ((β / 3 * su3CosTrace p.1 p.2 : ℝ) : ℂ))
      Filter.atTop := by
  have hu := tendstoUniformly_tsum (summable_abs_su3CharCoeff_mul_dim β)
    (f := fun r : ℕ × ℕ => fun p : ℝ × ℝ =>
      (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 p.1 p.2)
    fun r p => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_su3Char_le r.1 r.2 p.1 p.2) (abs_nonneg _)
  have heq : (fun p : ℝ × ℝ =>
      ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 p.1 p.2) =
      fun p : ℝ × ℝ => Complex.exp ((β / 3 * su3CosTrace p.1 p.2 : ℝ) : ℂ) := by
    ext p
    exact (su3_boltzmann_char_expansion β p.1 p.2).symm
  rwa [heq] at hu

end

end BotgeAnalysisLean
