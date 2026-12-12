/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3AlcoveFlag
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# `S₃` Weyl Alcove Tiling of `[-π, π]²`

Proves that the open Weyl alcove `su3WeylAlcove` tiles `(-π, π)²` up to measure zero under the
six `GL₂(ℤ)` Weyl-group reflections/rotations modulo `(2π ℤ)²`, yielding
`∫_{-π}^{π} ∫_{-π}^{π} h(θ₁, θ₂) dθ₂ dθ₁ = 6 · ∫_{su3WeylAlcove} h`
for every continuous `2π`-periodic `S₃`-invariant function `h : ℝ × ℝ → E`.
Also exports the general affine-hyperplane null-measure helper `volume_hyperplane_eq_zero`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Matrix MeasureTheory

private instance : Measure.IsAddLeftInvariant (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

private instance : Measure.IsAddRightInvariant (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

private instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := {}

/-! ### Affine Hyperplane Measure Zero -/

/-- Any hyperplane `{x | L x = c}` defined by a nonzero real-linear functional has Haar measure
zero in any finite-dimensional real normed space. -/
theorem volume_hyperplane_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ) : μ {x : E | L x = c} = 0 := by
  by_cases hne : ∃ x₀ : E, L x₀ = c
  · rcases hne with ⟨x₀, hx₀⟩
    have hsub : {x : E | L x = c} = (fun y => y + x₀) '' (LinearMap.ker L : Set E) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
      constructor
      · intro hx; exact ⟨x - x₀, by rw [map_sub, hx, hx₀, sub_self], sub_add_cancel x x₀⟩
      · rintro ⟨y, hy, rfl⟩; rw [map_add, hy, zero_add, hx₀]
    rw [hsub, Set.image_add_right, measure_preimage_add_right]
    apply Measure.addHaar_submodule μ (LinearMap.ker L)
    intro htop
    apply hL
    ext x
    have hx : x ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hx
  · push Not at hne
    have hempty : {x : E | L x = c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hne
    rw [hempty, measure_empty]

/-- Any affine line `a * θ₁ + b * θ₂ = c` with `(a, b) ≠ (0, 0)` has Lebesgue measure zero in
`ℝ × ℝ`. -/
theorem volume_line_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => a * p.1 + b * p.2
      map_add' := fun p q => by simp; ring
      map_smul' := fun r p => by simp; ring }
  have hL : L ≠ 0 := by
    intro h0
    rcases hab with ha | hb
    · have h := congrFun (congrArg DFunLike.coe h0) (1, 0)
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, mul_one, mul_zero,
        add_zero] at h
      exact ha h
    · have h := congrFun (congrArg DFunLike.coe h0) (0, 1)
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, mul_one, mul_zero,
        zero_add] at h
      exact hb h
  exact volume_hyperplane_eq_zero volume L hL c

/-! ### The Six `GL₂(ℤ)` Weyl Permutations and `(2π ℤ)²` Shifts -/

/-- The six `S₃` permutations acting linearly on `(θ₁, θ₂)` via `(θ₁, θ₂, -(θ₁ + θ₂))`. -/
def weylPermLin (i : Fin 6) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  match i with
  | 0 => { toFun := fun p => (p.1, p.2), map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl }
  | 1 => { toFun := fun p => (p.2, p.1), map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl }
  | 2 => { toFun := fun p => (p.1, -(p.1 + p.2)),
           map_add' := fun p q => Prod.ext rfl (by dsimp; ring),
           map_smul' := fun r p => Prod.ext rfl (by dsimp; ring) }
  | 3 => { toFun := fun p => (p.2, -(p.1 + p.2)),
           map_add' := fun p q => Prod.ext rfl (by dsimp; ring),
           map_smul' := fun r p => Prod.ext rfl (by dsimp; ring) }
  | 4 => { toFun := fun p => (-(p.1 + p.2), p.1),
           map_add' := fun p q => Prod.ext (by dsimp; ring) rfl,
           map_smul' := fun r p => Prod.ext (by dsimp; ring) rfl }
  | 5 => { toFun := fun p => (-(p.1 + p.2), p.2),
           map_add' := fun p q => Prod.ext (by dsimp; ring) rfl,
           map_smul' := fun r p => Prod.ext (by dsimp; ring) rfl }

private def prodFin2Equiv : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext k; fin_cases k <;> rfl
  map_add' p q := by ext k; fin_cases k <;> rfl
  map_smul' r p := by ext k; fin_cases k <;> rfl

theorem abs_det_weylPermLin (i : Fin 6) : |LinearMap.det (weylPermLin i)| = 1 := by
  have hconj := LinearMap.det_conj (weylPermLin i) prodFin2Equiv
  have hs0 : prodFin2Equiv.symm (Pi.single 0 1) = (1, 0) := by
    change ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0, (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1) = (1, 0)
    simp
  have hs1 : prodFin2Equiv.symm (Pi.single 1 1) = (0, 1) := by
    change ((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0, (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1) = (0, 1)
    simp
  have hp : ∀ p : ℝ × ℝ, prodFin2Equiv p = ![p.1, p.2] := fun _ => rfl
  rw [← hconj, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, hs0, hs1, hp]
  fin_cases i <;> simp [weylPermLin]

theorem det_weylPermLin_ne_zero (i : Fin 6) : LinearMap.det (weylPermLin i) ≠ 0 := by
  intro h0
  have h := abs_det_weylPermLin i
  rw [h0, abs_zero] at h
  norm_num at h

/-- Affine Weyl-shift map `p ↦ w_i(p) + (2π k₁, 2π k₂)` on `ℝ × ℝ`. -/
noncomputable def weylShift (i : Fin 6) (k₁ k₂ : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  weylPermLin i p + (2 * Real.pi * (k₁ : ℝ), 2 * Real.pi * (k₂ : ℝ))

theorem weylShift_homeomorph (i : Fin 6) (k₁ k₂ : ℤ) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e : ℝ × ℝ → ℝ × ℝ) = weylShift i k₁ k₂ := by
  let le : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ((weylPermLin i).equivOfDetNeZero (det_weylPermLin_ne_zero i)).toContinuousLinearEquiv
  let tr : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    Homeomorph.addRight (2 * Real.pi * (k₁ : ℝ), 2 * Real.pi * (k₂ : ℝ))
  refine ⟨le.toHomeomorph.trans tr, ?_⟩
  ext p <;> rfl

theorem weylShift_measurableEmbedding (i : Fin 6) (k₁ k₂ : ℤ) :
    MeasurableEmbedding (weylShift i k₁ k₂) := by
  rcases weylShift_homeomorph i k₁ k₂ with ⟨e, he⟩
  rw [← he]
  exact e.measurableEmbedding

theorem measurePreserving_weylShift (i : Fin 6) (k₁ k₂ : ℤ) :
    MeasurePreserving (weylShift i k₁ k₂) volume volume := by
  have hlin : MeasurePreserving (weylPermLin i) volume volume := by
    refine ⟨(weylPermLin i).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_weylPermLin_ne_zero i)]
    rw [abs_inv, abs_det_weylPermLin i, inv_one, ENNReal.ofReal_one, one_smul]
  have htr : MeasurePreserving
      (fun q : ℝ × ℝ => q + (2 * Real.pi * (k₁ : ℝ), 2 * Real.pi * (k₂ : ℝ))) volume volume :=
    measurePreserving_add_right volume (2 * Real.pi * (k₁ : ℝ), 2 * Real.pi * (k₂ : ℝ))
  exact htr.comp hlin

/-! ### Invariance Under `weylShift` -/

private theorem h_weylPerm_eq {E : Type*} (h : ℝ × ℝ → E)
    (hswap : ∀ θ₁ θ₂ : ℝ, h (θ₂, θ₁) = h (θ₁, θ₂))
    (hcyc : ∀ θ₁ θ₂ : ℝ, h (θ₂, -(θ₁ + θ₂)) = h (θ₁, θ₂))
    (i : Fin 6) (p : ℝ × ℝ) : h (weylPermLin i p) = h p := by
  rcases p with ⟨a, b⟩
  fin_cases i
  · rfl
  · exact hswap a b
  · calc
      h (a, -(a + b)) = h (-(a + b), a) := (hswap _ _).symm
      _ = h (b, -(a + b)) := by
            have hc := hcyc b (-(a + b))
            have heq : -(b + -(a + b)) = a := by ring
            rwa [heq] at hc
      _ = h (a, b) := hcyc a b
  · exact hcyc a b
  · calc
      h (-(a + b), a) = h (b, -(a + b)) := by
            have hc := hcyc b (-(a + b))
            have heq : -(b + -(a + b)) = a := by ring
            rwa [heq] at hc
      _ = h (a, b) := hcyc a b
  · calc
      h (-(a + b), b) = h (b, -(a + b)) := (hswap _ _).symm
      _ = h (a, b) := hcyc a b

private theorem h_shift_int {E : Type*} (h : ℝ × ℝ → E)
    (hper1 : ∀ θ₁ θ₂ : ℝ, h (θ₁ + 2 * Real.pi, θ₂) = h (θ₁, θ₂))
    (hper2 : ∀ θ₁ θ₂ : ℝ, h (θ₁, θ₂ + 2 * Real.pi) = h (θ₁, θ₂))
    (k₁ k₂ : ℤ) (p : ℝ × ℝ) :
    h (p.1 + 2 * Real.pi * (k₁ : ℝ), p.2 + 2 * Real.pi * (k₂ : ℝ)) = h p := by
  have h1 : ∀ (k : ℤ) (a b : ℝ), h (a + 2 * Real.pi * (k : ℝ), b) = h (a, b) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b
      have heq : a + 2 * Real.pi * ((↑n + 1 : ℤ) : ℝ) =
          (a + 2 * Real.pi * ((n : ℤ) : ℝ)) + 2 * Real.pi := by push_cast; ring
      rw [heq, hper1, ih]
    | pred n ih =>
      intro a b
      have heq : (a + 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 2 * Real.pi =
          a + 2 * Real.pi * ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [← hper1, heq, ih]
  have h2 : ∀ (k : ℤ) (a b : ℝ), h (a, b + 2 * Real.pi * (k : ℝ)) = h (a, b) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b
      have heq : b + 2 * Real.pi * ((↑n + 1 : ℤ) : ℝ) =
          (b + 2 * Real.pi * ((n : ℤ) : ℝ)) + 2 * Real.pi := by push_cast; ring
      rw [heq, hper2, ih]
    | pred n ih =>
      intro a b
      have heq : (b + 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 2 * Real.pi =
          b + 2 * Real.pi * ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [← hper2, heq, ih]
  rw [h1, h2]

theorem h_weylShift_eq {E : Type*} (h : ℝ × ℝ → E)
    (hper1 : ∀ θ₁ θ₂ : ℝ, h (θ₁ + 2 * Real.pi, θ₂) = h (θ₁, θ₂))
    (hper2 : ∀ θ₁ θ₂ : ℝ, h (θ₁, θ₂ + 2 * Real.pi) = h (θ₁, θ₂))
    (hswap : ∀ θ₁ θ₂ : ℝ, h (θ₂, θ₁) = h (θ₁, θ₂))
    (hcyc : ∀ θ₁ θ₂ : ℝ, h (θ₂, -(θ₁ + θ₂)) = h (θ₁, θ₂))
    (i : Fin 6) (k₁ k₂ : ℤ) (p : ℝ × ℝ) : h (weylShift i k₁ k₂ p) = h p := by
  unfold weylShift
  change h ((weylPermLin i p).1 + 2 * Real.pi * (k₁ : ℝ),
      (weylPermLin i p).2 + 2 * Real.pi * (k₂ : ℝ)) = h p
  rw [h_shift_int h hper1 hper2, h_weylPerm_eq h hswap hcyc]

/-! ### Alcove Bounds, Piecewise Partition, and Tiling of `(-π, π)²` -/

/-- Open fundamental square `(-π, π) × (-π, π)`. -/
noncomputable def su3Square : Set (ℝ × ℝ) :=
  Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi

/-- Finite index set `{-1, 0, 1} × {-1, 0, 1}` of `2π`-shifts needed to wrap `w_i(W_open)` into
`(-π, π)²`. -/
def shiftIndexSet : Finset (ℤ × ℤ) :=
  ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)

/-- Subset of `su3WeylAlcove` mapped into `(-π, π)²` by `weylShift i k₁ k₂`. -/
noncomputable def alcovePiece (i : Fin 6) (k₁ k₂ : ℤ) : Set (ℝ × ℝ) :=
  su3WeylAlcove ∩ weylShift i k₁ k₂ ⁻¹' su3Square

/-- Image of `alcovePiece i k₁ k₂` inside `(-π, π)²`. -/
noncomputable def squarePiece (i : Fin 6) (k₁ k₂ : ℤ) : Set (ℝ × ℝ) :=
  weylShift i k₁ k₂ '' alcovePiece i k₁ k₂

private theorem isOpen_su3Square : IsOpen su3Square := isOpen_Ioo.prod isOpen_Ioo

private theorem measurableSet_alcovePiece (i : Fin 6) (k₁ k₂ : ℤ) :
    MeasurableSet (alcovePiece i k₁ k₂) := by
  have hcont : Continuous (weylShift i k₁ k₂) :=
    (weylPermLin i).continuous_of_finiteDimensional.add continuous_const
  exact isOpen_su3WeylAlcove.measurableSet.inter (isOpen_su3Square.preimage hcont).measurableSet

private theorem measurableSet_squarePiece (i : Fin 6) (k₁ k₂ : ℤ) :
    MeasurableSet (squarePiece i k₁ k₂) :=
  (weylShift_measurableEmbedding i k₁ k₂).measurableSet_image.mpr
    (measurableSet_alcovePiece i k₁ k₂)

private theorem alcove_coord_bounds {p : ℝ × ℝ} (hp : p ∈ su3WeylAlcove) :
    -4 * Real.pi / 3 < p.1 ∧ p.1 < 0 ∧
    -2 * Real.pi / 3 < p.2 ∧ p.2 < 2 * Real.pi / 3 ∧
    0 < -(p.1 + p.2) ∧ -(p.1 + p.2) < 4 * Real.pi / 3 := by
  rcases hp with ⟨h1, h2, h3⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem weylPermLin_bounds (i : Fin 6) {p : ℝ × ℝ} (hp : p ∈ su3WeylAlcove) :
    -4 * Real.pi / 3 < (weylPermLin i p).1 ∧ (weylPermLin i p).1 < 4 * Real.pi / 3 ∧
    -4 * Real.pi / 3 < (weylPermLin i p).2 ∧ (weylPermLin i p).2 < 4 * Real.pi / 3 := by
  rcases alcove_coord_bounds hp with ⟨h1l, h1u, h2l, h2u, h3l, h3u⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  fin_cases i <;> simp only [weylPermLin, LinearMap.coe_mk, AddHom.coe_mk] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem exists_shift_into_Ioo {t : ℝ} (htl : -4 * Real.pi / 3 < t)
    (htu : t < 4 * Real.pi / 3) (hne1 : t ≠ -Real.pi) (hne2 : t ≠ Real.pi) :
    ∃ k ∈ ({-1, 0, 1} : Finset ℤ), t + 2 * Real.pi * (k : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h1 : t < -Real.pi
  · refine ⟨1, by decide, ?_⟩
    simp only [Int.cast_one, mul_one, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  · by_cases h2 : t < Real.pi
    · refine ⟨0, by decide, ?_⟩
      simp only [Int.cast_zero, mul_zero, add_zero, Set.mem_Ioo]
      exact ⟨lt_of_le_of_ne (not_lt.mp h1) hne1.symm, h2⟩
    · have hgt : Real.pi < t := lt_of_le_of_ne (not_lt.mp h2) hne2.symm
      refine ⟨-1, by decide, ?_⟩
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩

private theorem int_eq_of_abs_two_pi_lt {k k' : ℤ}
    (h : |(2 * Real.pi * (k : ℝ)) - 2 * Real.pi * (k' : ℝ)| < 2 * Real.pi) : k = k' := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : |((k - k' : ℤ) : ℝ)| < 1 := by
    have hmul : 2 * Real.pi * |((k - k' : ℤ) : ℝ)| < 2 * Real.pi * 1 := by
      calc
        2 * Real.pi * |((k - k' : ℤ) : ℝ)| = |2 * Real.pi * ((k - k' : ℤ) : ℝ)| := by
          rw [abs_mul, abs_of_pos hpi]
        _ = |(2 * Real.pi * (k : ℝ)) - 2 * Real.pi * (k' : ℝ)| := by push_cast; ring_nf
        _ < 2 * Real.pi * 1 := by simpa using h
    exact lt_of_mul_lt_mul_left hmul hpi.le
  have h2 : |k - k'| < 1 := by exact_mod_cast h1
  rcases abs_lt.mp h2 with ⟨h2l, h2u⟩
  omega

private theorem alcovePiece_disjoint (i : Fin 6) {k k' : ℤ × ℤ} (hne : k ≠ k') :
    Disjoint (alcovePiece i k.1 k.2) (alcovePiece i k'.1 k'.2) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  rcases hp.2 with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  rcases hp'.2 with ⟨⟨h1l', h1u'⟩, ⟨h2l', h2u'⟩⟩
  simp only [weylShift, Prod.fst_add, Prod.snd_add] at h1l h1u h2l h2u h1l' h1u' h2l' h2u'
  have hk1 : k.1 = k'.1 := int_eq_of_abs_two_pi_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hk2 : k.2 = k'.2 := int_eq_of_abs_two_pi_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact hne (Prod.ext hk1 hk2)

private theorem alcovePiece_ae_eq_alcove (i : Fin 6) :
    (⋃ k ∈ shiftIndexSet, alcovePiece i k.1 k.2 : Set (ℝ × ℝ)) =ᵐ[volume] su3WeylAlcove := by
  have hsub : (⋃ k ∈ shiftIndexSet, alcovePiece i k.1 k.2) ⊆ su3WeylAlcove :=
    Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
  let bad : Set (ℝ × ℝ) :=
    {p | (weylPermLin i p).1 = -Real.pi} ∪ {p | (weylPermLin i p).1 = Real.pi} ∪
    {p | (weylPermLin i p).2 = -Real.pi} ∪ {p | (weylPermLin i p).2 = Real.pi}
  have hbad0 : volume bad = 0 := by
    have hline : ∀ c : ℝ,
        volume {p : ℝ × ℝ | (weylPermLin i p).1 = c} = 0 ∧
        volume {p : ℝ × ℝ | (weylPermLin i p).2 = c} = 0 := by
      intro c
      fin_cases i <;> simp only [weylPermLin, LinearMap.coe_mk, AddHom.coe_mk]
      · exact ⟨by simpa using volume_line_eq_zero 1 0 c (Or.inl one_ne_zero),
          by simpa using volume_line_eq_zero 0 1 c (Or.inr one_ne_zero)⟩
      · exact ⟨by simpa using volume_line_eq_zero 0 1 c (Or.inr one_ne_zero),
          by simpa using volume_line_eq_zero 1 0 c (Or.inl one_ne_zero)⟩
      · exact ⟨by simpa using volume_line_eq_zero 1 0 c (Or.inl one_ne_zero),
          by
            have h := volume_line_eq_zero (-1) (-1) c (Or.inl (by norm_num))
            convert h using 2; ext p; simp [Set.mem_ofPred_eq]; ring_nf⟩
      · exact ⟨by simpa using volume_line_eq_zero 0 1 c (Or.inr one_ne_zero),
          by
            have h := volume_line_eq_zero (-1) (-1) c (Or.inl (by norm_num))
            convert h using 2; ext p; simp [Set.mem_ofPred_eq]; ring_nf⟩
      · exact ⟨by
            have h := volume_line_eq_zero (-1) (-1) c (Or.inl (by norm_num))
            convert h using 2; ext p; simp [Set.mem_ofPred_eq]; ring_nf,
          by simpa using volume_line_eq_zero 1 0 c (Or.inl one_ne_zero)⟩
      · exact ⟨by
            have h := volume_line_eq_zero (-1) (-1) c (Or.inl (by norm_num))
            convert h using 2; ext p; simp [Set.mem_ofPred_eq]; ring_nf,
          by simpa using volume_line_eq_zero 0 1 c (Or.inr one_ne_zero)⟩
    exact measure_mono_null Set.Subset.rfl
      (measure_union_null (measure_union_null (measure_union_null (hline (-Real.pi)).1
        (hline Real.pi).1) (hline (-Real.pi)).2) (hline Real.pi).2)
  have hdiff : su3WeylAlcove \ (⋃ k ∈ shiftIndexSet, alcovePiece i k.1 k.2) ⊆ bad := by
    intro p ⟨hp, hnot⟩
    by_contra hnbad
    simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or] at hnbad
    rcases hnbad with ⟨⟨⟨h1n, h1p⟩, h2n⟩, h2p⟩
    rcases weylPermLin_bounds i hp with ⟨h1l, h1u, h2l, h2u⟩
    rcases exists_shift_into_Ioo h1l h1u h1n h1p with ⟨k₁, hk₁, hmem1⟩
    rcases exists_shift_into_Ioo h2l h2u h2n h2p with ⟨k₂, hk₂, hmem2⟩
    apply hnot
    refine Set.mem_iUnion₂.mpr ⟨(k₁, k₂), Finset.mem_product.mpr ⟨hk₁, hk₂⟩, hp, ?_⟩
    exact ⟨hmem1, hmem2⟩
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null hdiff hbad0⟩

private def su3PermMat (i : Fin 6) : Matrix (Fin 3) (Fin 3) ℂ :=
  match i with
  | 0 => !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  | 1 => !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  | 2 => !![1, 0, 0; 0, 0, -1; 0, 1, 0]
  | 3 => !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  | 4 => !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  | 5 => !![0, 0, -1; 0, 1, 0; 1, 0, 0]

private def su3Perm (i : Fin 6) : SU3 :=
  ⟨⟨su3PermMat i, by
      rw [Matrix.mem_unitaryGroup_iff]
      fin_cases i <;>
        (ext r c; fin_cases r <;> fin_cases c <;>
          simp [su3PermMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three])⟩,
    by fin_cases i <;> simp [su3PermMat, Matrix.det_fin_three]⟩

private theorem su3Diag_weylShift_conj (i : Fin 6) (k₁ k₂ : ℤ) (p : ℝ × ℝ) :
    su3Perm i * su3Diag p.1 p.2 * (su3Perm i)⁻¹ =
      su3Diag (weylShift i k₁ k₂ p).1 (weylShift i k₁ k₂ p).2 := by
  have hexp_per : ∀ (t : ℝ) (k : ℤ),
      Complex.exp (Complex.I * ((t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) := fun t k => by
    have h : Complex.I * ((t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
        Complex.I * (t : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  apply SU3.ext
  have hdiag_shift :
      (su3Diag (weylShift i k₁ k₂ p).1 (weylShift i k₁ k₂ p).2).mat =
        (su3Diag (weylPermLin i p).1 (weylPermLin i p).2).mat := by
    ext r c
    unfold su3Diag SU3.mat weylShift
    simp only [Prod.fst_add, Prod.snd_add, Matrix.diagonal_apply]
    split_ifs with hrc
    · subst hrc
      fin_cases r
      · simpa using hexp_per (weylPermLin i p).1 k₁
      · simpa using hexp_per (weylPermLin i p).2 k₂
      · have h3 : -Complex.I * (((weylPermLin i p).1 + 2 * Real.pi * (k₁ : ℝ) +
            ((weylPermLin i p).2 + 2 * Real.pi * (k₂ : ℝ)) : ℝ) : ℂ) =
            -Complex.I * (((weylPermLin i p).1 + (weylPermLin i p).2 : ℝ) : ℂ) +
              ((-k₁ - k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        simpa [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
          (by rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] :
            Complex.exp (-Complex.I * (((weylPermLin i p).1 + 2 * Real.pi * (k₁ : ℝ) +
              ((weylPermLin i p).2 + 2 * Real.pi * (k₂ : ℝ)) : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (((weylPermLin i p).1 + (weylPermLin i p).2 : ℝ) : ℂ)))
    · rfl
  rw [hdiag_shift, SU3.mat_mul, SU3.mat_mul, SU3.mat_inv]
  have e0 : Complex.exp (Complex.I * (-(p.2 : ℂ) + -(p.1 : ℂ))) =
      Complex.exp (-(Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)))) := by congr 1; ring
  have e1 : Complex.exp (-(Complex.I * ((p.2 : ℂ) + (p.1 : ℂ)))) =
      Complex.exp (-(Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)))) := by congr 1; ring
  ext r c
  fin_cases i
  · fin_cases r <;> fin_cases c <;>
      simp [su3Perm, su3PermMat, su3Diag, SU3.mat, weylPermLin, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · fin_cases r <;> fin_cases c <;>
      simp [su3Perm, su3PermMat, su3Diag, SU3.mat, weylPermLin, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, e1]
  · fin_cases r <;> fin_cases c <;>
      simp [su3Perm, su3PermMat, su3Diag, SU3.mat, weylPermLin, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, e0]
  · fin_cases r <;> fin_cases c <;>
      simp [su3Perm, su3PermMat, su3Diag, SU3.mat, weylPermLin, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, e0]
  · fin_cases r <;> fin_cases c <;>
      simp [su3Perm, su3PermMat, su3Diag, SU3.mat, weylPermLin, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, e0]
  · fin_cases r <;> fin_cases c <;>
      simp [su3Perm, su3PermMat, su3Diag, SU3.mat, weylPermLin, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, e0]

private theorem squarePiece_disjoint {idx idx' : Fin 6 × (ℤ × ℤ)} (hne : idx ≠ idx') :
    Disjoint (squarePiece idx.1 idx.2.1 idx.2.2) (squarePiece idx'.1 idx'.2.1 idx'.2.2) := by
  rw [Set.disjoint_left]
  rintro q ⟨p, hp, rfl⟩ ⟨p', hp', heq⟩
  have h1 := su3Diag_weylShift_conj idx.1 idx.2.1 idx.2.2 p
  have h2 := su3Diag_weylShift_conj idx'.1 idx'.2.1 idx'.2.2 p'
  have hconj : ((su3Perm idx'.1)⁻¹ * su3Perm idx.1) * su3Diag p.1 p.2 *
      ((su3Perm idx'.1)⁻¹ * su3Perm idx.1)⁻¹ = su3Diag p'.1 p'.2 := by
    have heq' : su3Perm idx.1 * su3Diag p.1 p.2 * (su3Perm idx.1)⁻¹ =
        su3Perm idx'.1 * su3Diag p'.1 p'.2 * (su3Perm idx'.1)⁻¹ := by rw [h1, h2, heq]
    calc
      ((su3Perm idx'.1)⁻¹ * su3Perm idx.1) * su3Diag p.1 p.2 *
          ((su3Perm idx'.1)⁻¹ * su3Perm idx.1)⁻¹
          = (su3Perm idx'.1)⁻¹ * (su3Perm idx.1 * su3Diag p.1 p.2 * (su3Perm idx.1)⁻¹) *
              su3Perm idx'.1 := by group
      _ = (su3Perm idx'.1)⁻¹ * (su3Perm idx'.1 * su3Diag p'.1 p'.2 * (su3Perm idx'.1)⁻¹) *
            su3Perm idx'.1 := by rw [heq']
      _ = su3Diag p'.1 p'.2 := by group
  have hpp' : p = p' := su3WeylAlcove_eq_of_conj hp.1 hp'.1 hconj
  subst hpp'
  -- Now weylShift idx.1 idx.2.1 idx.2.2 p = weylShift idx'.1 idx'.2.1 idx'.2.2 p with p ∈ alcove.
  have h12 : ∀ a b : ℝ, 0 < b - a → b - a < 2 * Real.pi →
      ∀ k : ℤ, b - a ≠ 2 * Real.pi * (k : ℝ) := fun a b hpos hlt k hk => by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
    have hk2 : k < 1 := by exact_mod_cast hk_lt
    omega
  rcases hp.1 with ⟨hab, hbc, hca⟩
  have hnot_ab : ∀ k : ℤ, p.2 - p.1 ≠ 2 * Real.pi * (k : ℝ) :=
    h12 p.1 p.2 (by linarith) (by linarith)
  have hnot_bc : ∀ k : ℤ, -(p.1 + p.2) - p.2 ≠ 2 * Real.pi * (k : ℝ) :=
    h12 p.2 (-(p.1 + p.2)) (by linarith) (by linarith)
  have hnot_ac : ∀ k : ℤ, -(p.1 + p.2) - p.1 ≠ 2 * Real.pi * (k : ℝ) :=
    h12 p.1 (-(p.1 + p.2)) (by linarith) (by linarith)
  have hfst : (weylPermLin idx.1 p).1 - (weylPermLin idx'.1 p).1 =
      2 * Real.pi * ((idx'.2.1 - idx.2.1 : ℤ) : ℝ) := by
    have h := congrArg Prod.fst heq
    simp only [weylShift, Prod.fst_add] at h
    push_cast; linarith
  have hsnd : (weylPermLin idx.1 p).2 - (weylPermLin idx'.1 p).2 =
      2 * Real.pi * ((idx'.2.2 - idx.2.2 : ℤ) : ℝ) := by
    have h := congrArg Prod.snd heq
    simp only [weylShift, Prod.snd_add] at h
    push_cast; linarith
  have hi : idx.1 = idx'.1 := by
    rcases idx with ⟨i1, k1, k2⟩
    rcases idx' with ⟨i2, k1', k2'⟩
    dsimp only at hfst hsnd ⊢
    push_cast at hfst hsnd
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [weylPermLin, LinearMap.coe_mk, AddHom.coe_mk] at hfst hsnd
    all_goals first
      | rfl
      | exact False.elim (hnot_ab (k1' - k1) (by push_cast; linarith))
      | exact False.elim (hnot_ab (k1 - k1') (by push_cast; linarith))
      | exact False.elim (hnot_ab (k2' - k2) (by push_cast; linarith))
      | exact False.elim (hnot_ab (k2 - k2') (by push_cast; linarith))
      | exact False.elim (hnot_bc (k1' - k1) (by push_cast; linarith))
      | exact False.elim (hnot_bc (k1 - k1') (by push_cast; linarith))
      | exact False.elim (hnot_bc (k2' - k2) (by push_cast; linarith))
      | exact False.elim (hnot_bc (k2 - k2') (by push_cast; linarith))
      | exact False.elim (hnot_ac (k1' - k1) (by push_cast; linarith))
      | exact False.elim (hnot_ac (k1 - k1') (by push_cast; linarith))
      | exact False.elim (hnot_ac (k2' - k2) (by push_cast; linarith))
      | exact False.elim (hnot_ac (k2 - k2') (by push_cast; linarith))
  rw [hi] at hfst hsnd
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hk1 : idx.2.1 = idx'.2.1 := by
    have h0 : ((idx'.2.1 - idx.2.1 : ℤ) : ℝ) = 0 := by nlinarith [Real.pi_pos]
    have h0' : idx'.2.1 - idx.2.1 = 0 := by exact_mod_cast h0
    omega
  have hk2 : idx.2.2 = idx'.2.2 := by
    have h0 : ((idx'.2.2 - idx.2.2 : ℤ) : ℝ) = 0 := by nlinarith [Real.pi_pos]
    have h0' : idx'.2.2 - idx.2.2 = 0 := by exact_mod_cast h0
    omega
  exact hne (Prod.ext hi (Prod.ext hk1 hk2))

/-- Every triple `(r₁, r₂, r₃)` in `(-π, π]` with pairwise distinct entries and sum `2π m`
(`m ∈ {-1, 0, 1}`) is congruent mod `2π` (up to permutation) to `(p.1, p.2, -(p.1 + p.2))` for some
`p ∈ su3WeylAlcove`. -/
private theorem exists_alcove_of_distinct_triple {r₁ r₂ r₃ : ℝ} {m : ℤ}
    (hr1 : -Real.pi < r₁ ∧ r₁ ≤ Real.pi) (hr2 : -Real.pi < r₂ ∧ r₂ ≤ Real.pi)
    (hr3 : -Real.pi < r₃ ∧ r₃ ≤ Real.pi)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hsum : r₁ + r₂ + r₃ = 2 * Real.pi * (m : ℝ)) (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    ∃ (p : ℝ × ℝ) (i : Fin 6) (k₁ k₂ : ℤ),
      p ∈ su3WeylAlcove ∧
      (weylPermLin i p).1 + 2 * Real.pi * (k₁ : ℝ) = r₁ ∧
      (weylPermLin i p).2 + 2 * Real.pi * (k₂ : ℝ) = r₂ := by
  -- Helper: given an ordered triple a < b < c in (-π, π] with sum 2π m, build p ∈ alcove.
  have hord : ∀ (a b c : ℝ),
      -Real.pi < a → a < b → b < c → c ≤ Real.pi →
      a + b + c = 2 * Real.pi * (m : ℝ) →
      ∃ (p : ℝ × ℝ), p ∈ su3WeylAlcove ∧
        ((p.1 = a ∧ p.2 = b ∧ -(p.1 + p.2) = c) ∨
         (p.1 = c - 2 * Real.pi ∧ p.2 = a ∧ -(p.1 + p.2) = b) ∨
         (p.1 = b ∧ p.2 = c ∧ -(p.1 + p.2) = a + 2 * Real.pi)) := by
    intro a b c ha hab hbc hc hsum'
    rcases hm with rfl | rfl | rfl
    · refine ⟨(b, c), ⟨hbc, by push_cast at hsum'; linarith, by push_cast at hsum'; linarith⟩,
        Or.inr (Or.inr ⟨rfl, rfl, by push_cast at hsum'; linarith⟩)⟩
    · refine ⟨(a, b), ⟨hab, by push_cast at hsum'; linarith, by push_cast at hsum'; linarith⟩,
        Or.inl ⟨rfl, rfl, by push_cast at hsum'; linarith⟩⟩
    · refine ⟨(c - 2 * Real.pi, a),
        ⟨by linarith, by push_cast at hsum'; linarith, by push_cast at hsum'; linarith⟩,
        Or.inr (Or.inl ⟨rfl, rfl, by push_cast at hsum'; linarith⟩)⟩
  -- For any bijection (a, b, c) of (r₁, r₂, r₃) with a < b < c, pick the matching i : Fin 6.
  have hmatch : ∀ (a b c : ℝ),
      -Real.pi < a → a < b → b < c → c ≤ Real.pi →
      a + b + c = 2 * Real.pi * (m : ℝ) →
      (r₁ = a ∨ r₁ = b ∨ r₁ = c) → (r₂ = a ∨ r₂ = b ∨ r₂ = c) →
      ∃ (p : ℝ × ℝ) (i : Fin 6) (k₁ k₂ : ℤ),
        p ∈ su3WeylAlcove ∧
        (weylPermLin i p).1 + 2 * Real.pi * (k₁ : ℝ) = r₁ ∧
        (weylPermLin i p).2 + 2 * Real.pi * (k₂ : ℝ) = r₂ := by
    intro a b c ha hab hbc hc hsum' hr1_in hr2_in
    rcases hord a b c ha hab hbc hc hsum' with ⟨p, hp, hcases⟩
    have hslot : ∀ r : ℝ, (r = a ∨ r = b ∨ r = c) →
        (∃ k : ℤ, p.1 + 2 * Real.pi * (k : ℝ) = r) ∨
        (∃ k : ℤ, p.2 + 2 * Real.pi * (k : ℝ) = r) ∨
        (∃ k : ℤ, -(p.1 + p.2) + 2 * Real.pi * (k : ℝ) = r) := by
      intro r hr
      rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        rcases hr with rfl | rfl | rfl
      · exact Or.inl ⟨0, by simp [h1]⟩
      · exact Or.inr (Or.inl ⟨0, by simp [h2]⟩)
      · exact Or.inr (Or.inr ⟨0, by simp [h3]⟩)
      · exact Or.inr (Or.inl ⟨0, by simp [h2]⟩)
      · exact Or.inr (Or.inr ⟨0, by simp [h3]⟩)
      · exact Or.inl ⟨1, by simp [h1]⟩
      · exact Or.inr (Or.inr ⟨-1, by simp [h3]⟩)
      · exact Or.inl ⟨0, by simp [h1]⟩
      · exact Or.inr (Or.inl ⟨0, by simp [h2]⟩)
    -- Two distinct entries in (-π, π] cannot map to the same slot of p.
    have hno_same : ∀ (t : ℝ) (k₁ k₂ : ℤ),
        t + 2 * Real.pi * (k₁ : ℝ) = r₁ → t + 2 * Real.pi * (k₂ : ℝ) = r₂ → False := by
      intro t k₁ k₂ h₁ h₂
      have hk : k₁ = k₂ := int_eq_of_abs_two_pi_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
      subst hk; exact h12 (by linarith)
    rcases hslot r₁ hr1_in with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩ <;>
      rcases hslot r₂ hr2_in with ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
    · exact False.elim (hno_same p.1 k₁ k₂ hk₁ hk₂)
    · exact ⟨p, 0, k₁, k₂, hp, hk₁, hk₂⟩
    · exact ⟨p, 2, k₁, k₂, hp, hk₁, hk₂⟩
    · exact ⟨p, 1, k₁, k₂, hp, hk₁, hk₂⟩
    · exact False.elim (hno_same p.2 k₁ k₂ hk₁ hk₂)
    · exact ⟨p, 3, k₁, k₂, hp, hk₁, hk₂⟩
    · exact ⟨p, 4, k₁, k₂, hp, hk₁, hk₂⟩
    · exact ⟨p, 5, k₁, k₂, hp, hk₁, hk₂⟩
    · exact False.elim (hno_same (-(p.1 + p.2)) k₁ k₂ hk₁ hk₂)
  -- Case split on the 6 strict orderings of r₁, r₂, r₃.
  rcases lt_or_gt_of_ne h12 with h12' | h12' <;>
    rcases lt_or_gt_of_ne h13 with h13' | h13' <;>
    rcases lt_or_gt_of_ne h23 with h23' | h23'
  · exact hmatch r₁ r₂ r₃ hr1.1 h12' h23' hr3.2 hsum (Or.inl rfl) (Or.inr (Or.inl rfl))
  · exact hmatch r₁ r₃ r₂ hr1.1 h13' h23' hr2.2 (by linarith) (Or.inl rfl) (Or.inr (Or.inr rfl))
  · exact False.elim (by linarith)
  · exact hmatch r₃ r₁ r₂ hr3.1 h13' h12' hr2.2 (by linarith) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl))
  · exact hmatch r₂ r₁ r₃ hr2.1 h12' h13' hr3.2 (by linarith) (Or.inr (Or.inl rfl)) (Or.inl rfl)
  · exact False.elim (by linarith)
  · exact hmatch r₂ r₃ r₁ hr2.1 h23' h13' hr1.2 (by linarith) (Or.inr (Or.inr rfl)) (Or.inl rfl)
  · exact hmatch r₃ r₂ r₁ hr3.1 h23' h12' hr1.2 (by linarith) (Or.inr (Or.inr rfl))
      (Or.inr (Or.inl rfl))

private theorem squarePiece_ae_eq_square :
    (⋃ idx ∈ (Finset.univ : Finset (Fin 6)) ×ˢ shiftIndexSet,
      squarePiece idx.1 idx.2.1 idx.2.2 : Set (ℝ × ℝ)) =ᵐ[volume] su3Square := by
  have hsub : (⋃ idx ∈ (Finset.univ : Finset (Fin 6)) ×ˢ shiftIndexSet,
      squarePiece idx.1 idx.2.1 idx.2.2) ⊆ su3Square :=
    Set.iUnion₂_subset fun idx _ => by
      rintro q ⟨p, hp, rfl⟩
      exact hp.2
  let bad : Set (ℝ × ℝ) :=
    {q | q.1 - q.2 = 0} ∪
    {q | 2 * q.1 + q.2 = -2 * Real.pi} ∪ {q | 2 * q.1 + q.2 = 0} ∪
    {q | 2 * q.1 + q.2 = 2 * Real.pi} ∪
    {q | q.1 + 2 * q.2 = -2 * Real.pi} ∪ {q | q.1 + 2 * q.2 = 0} ∪
    {q | q.1 + 2 * q.2 = 2 * Real.pi}
  have hbad0 : volume bad = 0 := by
    have l0 : volume {q : ℝ × ℝ | q.1 - q.2 = 0} = 0 := by
      have h := volume_line_eq_zero 1 (-1) 0 (Or.inl one_ne_zero)
      convert h using 2; ext q; simp [Set.mem_ofPred_eq]; ring_nf
    have l1 : ∀ c : ℝ, volume {q : ℝ × ℝ | 2 * q.1 + q.2 = c} = 0 := fun c => by
      have h := volume_line_eq_zero 2 1 c (Or.inr one_ne_zero)
      convert h using 2; ext q; simp [Set.mem_ofPred_eq]
    have l2 : ∀ c : ℝ, volume {q : ℝ × ℝ | q.1 + 2 * q.2 = c} = 0 := fun c => by
      have h := volume_line_eq_zero 1 2 c (Or.inl one_ne_zero)
      convert h using 2; ext q; simp [Set.mem_ofPred_eq]
    exact measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (measure_union_null l0 (l1 (-2 * Real.pi))) (l1 0)) (l1 (2 * Real.pi)))
      (l2 (-2 * Real.pi))) (l2 0)) (l2 (2 * Real.pi))
  have hdiff : su3Square \ (⋃ idx ∈ (Finset.univ : Finset (Fin 6)) ×ˢ shiftIndexSet,
      squarePiece idx.1 idx.2.1 idx.2.2) ⊆ bad := by
    intro q ⟨hq, hnot⟩
    by_contra hnbad
    simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or] at hnbad
    rcases hnbad with ⟨⟨⟨⟨⟨⟨hn12, ha1⟩, ha2⟩, ha3⟩, hb1⟩, hb2⟩, hb3⟩
    rcases hq with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    -- Wrap θ₃ = -(q.1 + q.2) into (-π, π] by adding 2π m with m ∈ {-1, 0, 1}.
    have hwrap : ∃ (r₃ : ℝ) (m : ℤ),
        -Real.pi < r₃ ∧ r₃ ≤ Real.pi ∧ r₃ = -(q.1 + q.2) + 2 * Real.pi * (m : ℝ) ∧
        (m = -1 ∨ m = 0 ∨ m = 1) := by
      by_cases hle : -(q.1 + q.2) ≤ -Real.pi
      · exact ⟨-(q.1 + q.2) + 2 * Real.pi, 1, by linarith, by linarith, by simp,
          Or.inr (Or.inr rfl)⟩
      · by_cases hle2 : -(q.1 + q.2) ≤ Real.pi
        · exact ⟨-(q.1 + q.2), 0, not_le.mp hle, hle2, by simp, Or.inr (Or.inl rfl)⟩
        · exact ⟨-(q.1 + q.2) - 2 * Real.pi, -1, by linarith, by linarith, by simp; ring,
            Or.inl rfl⟩
    rcases hwrap with ⟨r₃, m, hr3l, hr3u, hr3eq, hm⟩
    have h12 : q.1 ≠ q.2 := fun h => hn12 (by linarith)
    have h13 : q.1 ≠ r₃ := by
      intro h
      rcases hm with rfl | rfl | rfl
      · exact ha1 (by simp at hr3eq; linarith)
      · exact ha2 (by simp at hr3eq; linarith)
      · exact ha3 (by simp at hr3eq; linarith)
    have h23 : q.2 ≠ r₃ := by
      intro h
      rcases hm with rfl | rfl | rfl
      · exact hb1 (by simp at hr3eq; linarith)
      · exact hb2 (by simp at hr3eq; linarith)
      · exact hb3 (by simp at hr3eq; linarith)
    rcases exists_alcove_of_distinct_triple ⟨h1l, h1u.le⟩ ⟨h2l, h2u.le⟩ ⟨hr3l, hr3u⟩
      h12 h13 h23 (by linarith) hm with ⟨p, i, k₁, k₂, hp, hk1, hk2⟩
    rcases weylPermLin_bounds i hp with ⟨w1l, w1u, w2l, w2u⟩
    have hk1_mem : k₁ ∈ ({-1, 0, 1} : Finset ℤ) := by
      have hlo : (-2 : ℝ) < (k₁ : ℝ) := by nlinarith
      have hhi : (k₁ : ℝ) < 2 := by nlinarith
      have hlo' : (-2 : ℤ) < k₁ := by exact_mod_cast hlo
      have hhi' : k₁ < 2 := by exact_mod_cast hhi
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hk2_mem : k₂ ∈ ({-1, 0, 1} : Finset ℤ) := by
      have hlo : (-2 : ℝ) < (k₂ : ℝ) := by nlinarith
      have hhi : (k₂ : ℝ) < 2 := by nlinarith
      have hlo' : (-2 : ℤ) < k₂ := by exact_mod_cast hlo
      have hhi' : k₂ < 2 := by exact_mod_cast hhi
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hshift_eq : weylShift i k₁ k₂ p = q := Prod.ext hk1 hk2
    apply hnot
    refine Set.mem_iUnion₂.mpr ⟨(i, (k₁, k₂)),
      Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_product.mpr ⟨hk1_mem, hk2_mem⟩⟩,
      ⟨p, ⟨hp, ?_⟩, hshift_eq⟩⟩
    change weylShift i k₁ k₂ p ∈ su3Square
    rw [hshift_eq]
    exact ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null hdiff hbad0⟩

/-! ### Main `S₃` Alcove Integration Theorem -/

/-- For any continuous `2π`-periodic `S₃`-invariant function `h : ℝ × ℝ → E`, the iterated
integral over `[-π, π]²` equals `6` times the integral over the open Weyl alcove `su3WeylAlcove`. -/
theorem integral_square_eq_six_mul_alcove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ × ℝ → E) (hcont : Continuous h)
    (hper1 : ∀ θ₁ θ₂ : ℝ, h (θ₁ + 2 * Real.pi, θ₂) = h (θ₁, θ₂))
    (hper2 : ∀ θ₁ θ₂ : ℝ, h (θ₁, θ₂ + 2 * Real.pi) = h (θ₁, θ₂))
    (hswap : ∀ θ₁ θ₂ : ℝ, h (θ₂, θ₁) = h (θ₁, θ₂))
    (hcyc : ∀ θ₁ θ₂ : ℝ, h (θ₂, -(θ₁ + θ₂)) = h (θ₁, θ₂)) :
    ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, h (θ₁, θ₂) =
      (6 : ℝ) • ∫ p in su3WeylAlcove, h p := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_sq : IntegrableOn h su3Square volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hint_alc : IntegrableOn h su3WeylAlcove volume := by
    have hsub : su3WeylAlcove ⊆
        Set.Icc (-4 * Real.pi / 3) 0 ×ˢ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
      fun p hp => by
        rcases alcove_coord_bounds hp with ⟨h1l, h1u, h2l, h2u, _, _⟩
        exact ⟨⟨h1l.le, h1u.le⟩, ⟨h2l.le, h2u.le⟩⟩
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  -- Step 1: Connect iterated interval integral to `∫ p in su3Square, h p`.
  have hiter_eq :
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, h (θ₁, θ₂) =
        ∫ p in su3Square, h p := by
    have hprod_meas : (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) = volume.restrict su3Square := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
    rw [← hprod_meas, MeasureTheory.integral_prod h (hprod_meas.symm ▸ hint_sq)]
    simp_rw [intervalIntegral.integral_of_le hpi, ← restrict_Ioo_eq_restrict_Ioc]
  rw [hiter_eq]
  -- Step 2: Split `su3Square` into the 54 disjoint pieces `squarePiece i k₁ k₂`.
  let allIdx : Finset (Fin 6 × (ℤ × ℤ)) := (Finset.univ : Finset (Fin 6)) ×ˢ shiftIndexSet
  have hsq_sum : ∫ p in su3Square, h p =
      ∑ idx ∈ allIdx, ∫ p in squarePiece idx.1 idx.2.1 idx.2.2, h p := by
    rw [← setIntegral_congr_set squarePiece_ae_eq_square]
    exact integral_biUnion_finset allIdx
      (fun idx _ => measurableSet_squarePiece idx.1 idx.2.1 idx.2.2)
      (fun idx _ idx' _ hne => squarePiece_disjoint hne)
      (fun idx _ => hint_sq.mono_set (by rintro q ⟨p, hp, rfl⟩; exact hp.2))
  -- Step 3: Change variables on each piece via `measurePreserving_weylShift`.
  have hpiece_eq : ∀ (i : Fin 6) (k₁ k₂ : ℤ),
      ∫ q in squarePiece i k₁ k₂, h q = ∫ p in alcovePiece i k₁ k₂, h p := by
    intro i k₁ k₂
    unfold squarePiece
    have hmp := (measurePreserving_weylShift i k₁ k₂).setIntegral_image_emb
      (weylShift_measurableEmbedding i k₁ k₂) h (alcovePiece i k₁ k₂)
    rw [hmp]
    refine setIntegral_congr_fun (measurableSet_alcovePiece i k₁ k₂) fun p _ => ?_
    exact h_weylShift_eq h hper1 hper2 hswap hcyc i k₁ k₂ p
  -- Step 4: Reassemble the 9 pieces for each `i : Fin 6` into `su3WeylAlcove`.
  have halc_sum : ∀ i : Fin 6,
      ∑ k ∈ shiftIndexSet, ∫ p in alcovePiece i k.1 k.2, h p =
        ∫ p in su3WeylAlcove, h p := by
    intro i
    rw [← setIntegral_congr_set (alcovePiece_ae_eq_alcove i)]
    exact (integral_biUnion_finset shiftIndexSet
      (fun k _ => measurableSet_alcovePiece i k.1 k.2)
      (fun k _ k' _ hne => alcovePiece_disjoint i hne)
      (fun k _ => hint_alc.mono_set Set.inter_subset_left)).symm
  rw [hsq_sum, Finset.sum_product]
  simp_rw [hpiece_eq, halc_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

/-- Conjugation-invariant functions evaluated on `su3Diag θ₁ θ₂` are `(2π)`-periodic in each angle
and invariant under the `S₃` generators `(θ₁, θ₂) ↦ (θ₂, θ₁)` and `(θ₁, θ₂) ↦ (θ₂, -(θ₁ + θ₂))`. -/
theorem su3Diag_conj_periodic_s3 (f : SU3 → ℂ) (hconj : ∀ Q U : SU3, f (Q * U * Q⁻¹) = f U) :
    (∀ θ₁ θ₂, f (su3Diag (θ₁ + 2 * Real.pi) θ₂) = f (su3Diag θ₁ θ₂)) ∧
    (∀ θ₁ θ₂, f (su3Diag θ₁ (θ₂ + 2 * Real.pi)) = f (su3Diag θ₁ θ₂)) ∧
    (∀ θ₁ θ₂, f (su3Diag θ₂ θ₁) = f (su3Diag θ₁ θ₂)) ∧
    (∀ θ₁ θ₂, f (su3Diag θ₂ (-(θ₁ + θ₂))) = f (su3Diag θ₁ θ₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ₁ θ₂
    have h := su3Diag_weylShift_conj 0 1 0 (θ₁, θ₂)
    have hs : weylShift 0 1 0 (θ₁, θ₂) = (θ₁ + 2 * Real.pi, θ₂) := by
      simp [weylShift, weylPermLin]
    rw [hs] at h; rw [← h, hconj]
  · intro θ₁ θ₂
    have h := su3Diag_weylShift_conj 0 0 1 (θ₁, θ₂)
    have hs : weylShift 0 0 1 (θ₁, θ₂) = (θ₁, θ₂ + 2 * Real.pi) := by
      simp [weylShift, weylPermLin]
    rw [hs] at h; rw [← h, hconj]
  · intro θ₁ θ₂
    have h := su3Diag_weylShift_conj 1 0 0 (θ₁, θ₂)
    have hs : weylShift 1 0 0 (θ₁, θ₂) = (θ₂, θ₁) := by
      simp [weylShift, weylPermLin]
    rw [hs] at h; rw [← h, hconj]
  · intro θ₁ θ₂
    have h := su3Diag_weylShift_conj 3 0 0 (θ₁, θ₂)
    have hs : weylShift 3 0 0 (θ₁, θ₂) = (θ₂, -(θ₁ + θ₂)) := by
      simp [weylShift, weylPermLin]
    rw [hs] at h; rw [← h, hconj]

end

end BotgeAnalysisLean
