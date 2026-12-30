/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Magnetic.MagneticLaplacian

/-!
# Landau Levels, Factorized Magnetic Hamiltonian, and Lowest-Landau-Level Degeneracy

Formalizes the exact 2D constant-magnetic-field Schrödinger operator `H_B = Π₀² + Π₁²` (`B > 0`):

* `landauGauge` and `symmGauge`: both have constant field `B`, connected by the exact gauge
  transformation `gaugeShift (symmGauge B) (landauToSymmPhase B) = landauGauge B`.
* `landauLower` and `landauRaise`: ladder operators `a_B = (2B)^{-1/2}(Π₀ + i Π₁)` and
  `a_B† = (2B)^{-1/2}(Π₀ - i Π₁)` obeying `[a_B, a_B†] f = f`.
* `landauHam_factorization`: `H_B f = 2B a_B† a_B f + B f` and `[H_B, a_B†] f = 2B a_B† f`.
* `magneticEnergy_ge_landau_gap`: spectral gap `B ∫ ‖f‖² ≤ magneticEnergy (symmGauge B) f` for
  every Schwartz state `f ∈ 𝓢(ℝ², ℂ)`.
* `lllState` and `landauState`: exact eigenfunctions `H_B ψ_{B,k,m} = (2k+1)B ψ_{B,k,m}` for all
  `k, m ∈ ℕ`, with `lllState B m ∈ L²(ℝ²)`, strictly positive norm, and exact pairwise
  orthogonality proved via planar rotation invariance (`rot2`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators SchwartzMap LineDeriv
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

namespace BotgeQuantum3Lean.Magnetic

/-- 2D Landau gauge vector potential `A_L(x₀, x₁) = (0, B x₀)`. -/
def landauGauge (B : ℝ) (x : Rn 2) : Rn 2 :=
  WithLp.toLp 2 ![0, B * x 0]

/-- 2D symmetric gauge vector potential `A_S(x₀, x₁) = (-B x₁ / 2, B x₀ / 2)`. -/
def symmGauge (B : ℝ) (x : Rn 2) : Rn 2 :=
  WithLp.toLp 2 ![-(B / 2) * x 1, (B / 2) * x 0]

/-- Gauge phase `φ(x₀, x₁) = (B / 2) x₀ x₁` taking `symmGauge B` to `landauGauge B`. -/
def landauToSymmPhase (B : ℝ) (x : Rn 2) : ℝ :=
  (B / 2) * x 0 * x 1

/-- Landau lowering operator `a_B f = (2B)^{-1/2} (Π₀^A f + i Π₁^A f)`. -/
def landauLower (A : Rn 2 → Rn 2) (B : ℝ) (f : Rn 2 → ℂ) (x : Rn 2) : ℂ :=
  ((Real.sqrt (2 * B))⁻¹ : ℂ) * (magneticMom A 0 f x + Complex.I * magneticMom A 1 f x)

/-- Landau raising operator `a_B† f = (2B)^{-1/2} (Π₀^A f - i Π₁^A f)`. -/
def landauRaise (A : Rn 2 → Rn 2) (B : ℝ) (f : Rn 2 → ℂ) (x : Rn 2) : ℂ :=
  ((Real.sqrt (2 * B))⁻¹ : ℂ) * (magneticMom A 0 f x - Complex.I * magneticMom A 1 f x)

/-- 2D magnetic Hamiltonian `H_A f = (Π₀^A)² f + (Π₁^A)² f`. -/
def landauHam (A : Rn 2 → Rn 2) (f : Rn 2 → ℂ) (x : Rn 2) : ℂ :=
  magneticMom A 0 (magneticMom A 0 f) x + magneticMom A 1 (magneticMom A 1 f) x

/-- Lowest-Landau-level (LLL) eigenstate
`ψ_{B,m}(x) = (x₀ + i x₁)^m exp(-(B/4)(x₀² + x₁²))` in symmetric gauge. -/
def lllState (B : ℝ) (m : ℕ) (x : Rn 2) : ℂ :=
  ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m *
    Complex.exp (-((B / 4 : ℝ) : ℂ) * (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : ℂ))

/-- Excited Landau-level states `ψ_{B,k,m} = (a_B†)^k ψ_{B,m}` in symmetric gauge. -/
def landauState (B : ℝ) (k m : ℕ) : Rn 2 → ℂ :=
  (landauRaise (symmGauge B) B)^[k] (lllState B m)

/-- Planar rotation by angle `θ` on `Rn 2`. -/
def rot2 (θ : ℝ) : Rn 2 ≃ₗᵢ[ℝ] Rn 2 where
  toFun x := WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1]
  invFun x := WithLp.toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1,
    -Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by
    ext j; fin_cases j <;> simp <;> ring
  map_smul' r x := by
    ext j; fin_cases j <;> simp <;> ring
  left_inv x := by
    ext j
    fin_cases j
    · change Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
        Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 0
      linear_combination x 0 * Real.cos_sq_add_sin_sq θ
    · change -Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
        Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 1
      linear_combination x 1 * Real.cos_sq_add_sin_sq θ
  right_inv x := by
    ext j
    fin_cases j
    · change Real.cos θ * (Real.cos θ * x 0 + Real.sin θ * x 1) -
        Real.sin θ * (-Real.sin θ * x 0 + Real.cos θ * x 1) = x 0
      linear_combination x 0 * Real.cos_sq_add_sin_sq θ
    · change Real.sin θ * (Real.cos θ * x 0 + Real.sin θ * x 1) +
        Real.cos θ * (-Real.sin θ * x 0 + Real.cos θ * x 1) = x 1
      linear_combination x 1 * Real.cos_sq_add_sin_sq θ
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
          (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2
      linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * Real.cos_sq_add_sin_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Landau gauge has constant magnetic field `B` everywhere on `ℝ²`. -/
theorem magneticField_landauGauge (B : ℝ) (x : Rn 2) :
    magneticField (landauGauge B) 0 1 x = B := by
  have h1 : fderiv ℝ (fun y : Rn 2 => landauGauge B y 1) x (stdBasisVec 2 0) = B := by
    have hd := (hasFDerivAt_rnCoord (0 : Fin 2) x).const_mul B
    have heq : (fun y : Rn 2 => landauGauge B y 1) = fun y => B * y 0 := by
      ext y; simp [landauGauge]
    rw [heq, hd.fderiv]; simp [stdBasisVec]
  have h0 : fderiv ℝ (fun y : Rn 2 => landauGauge B y 0) x (stdBasisVec 2 1) = 0 := by
    have heq : (fun y : Rn 2 => landauGauge B y 0) = fun _ => (0 : ℝ) := by
      ext y; simp [landauGauge]
    rw [heq]; simp
  unfold magneticField; rw [h1, h0, sub_zero]

/-- Symmetric gauge has constant magnetic field `B` everywhere on `ℝ²`. -/
theorem magneticField_symmGauge (B : ℝ) (x : Rn 2) :
    magneticField (symmGauge B) 0 1 x = B := by
  have h1 : fderiv ℝ (fun y : Rn 2 => symmGauge B y 1) x (stdBasisVec 2 0) = B / 2 := by
    have hd := (hasFDerivAt_rnCoord (0 : Fin 2) x).const_mul (B / 2)
    have heq : (fun y : Rn 2 => symmGauge B y 1) = fun y => (B / 2) * y 0 := by
      ext y; simp [symmGauge]
    rw [heq, hd.fderiv]; simp [stdBasisVec]
  have h0 : fderiv ℝ (fun y : Rn 2 => symmGauge B y 0) x (stdBasisVec 2 1) = -(B / 2) := by
    have hd := (hasFDerivAt_rnCoord (1 : Fin 2) x).const_mul (-(B / 2))
    have heq : (fun y : Rn 2 => symmGauge B y 0) = fun y => -(B / 2) * y 1 := by
      ext y; simp [symmGauge]
    rw [heq, hd.fderiv]; simp [stdBasisVec]
  unfold magneticField; rw [h1, h0]; ring

/-- Explicit linear-combination form of `symmGauge B`. -/
private theorem symmGauge_eq_sum (B : ℝ) :
    symmGauge B = fun x : Rn 2 =>
      (-(B / 2) * x 1) • stdBasisVec 2 0 + ((B / 2) * x 0) • stdBasisVec 2 1 := by
  ext x j
  fin_cases j <;> simp [symmGauge, stdBasisVec]

/-- Symmetric gauge is differentiable everywhere. -/
theorem differentiable_symmGauge (B : ℝ) : Differentiable ℝ (symmGauge B) := by
  rw [symmGauge_eq_sum]
  intro x
  exact (((hasFDerivAt_rnCoord (1 : Fin 2) x).const_mul (-(B / 2))).differentiableAt.smul_const
    (stdBasisVec 2 0)).add
    (((hasFDerivAt_rnCoord (0 : Fin 2) x).const_mul (B / 2)).differentiableAt.smul_const
      (stdBasisVec 2 1))

/-- Symmetric gauge is smooth (`C^∞`) everywhere. -/
theorem contDiff_symmGauge (B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (symmGauge B) := by
  rw [symmGauge_eq_sum]
  exact ((contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ).contDiff).smul contDiff_const).add
    ((contDiff_const.mul
      (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ).contDiff).smul contDiff_const)

/-- Exact gauge equivalence between symmetric gauge and Landau gauge. -/
theorem gaugeShift_symmGauge_eq_landauGauge (B : ℝ) :
    gaugeShift (symmGauge B) (landauToSymmPhase B) = landauGauge B := by
  ext x j
  have hd : HasFDerivAt (landauToSymmPhase B)
      ((B / 2 * x 1) • (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
        (B / 2 * x 0) • (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ)) x := by
    have h0 := (hasFDerivAt_rnCoord (0 : Fin 2) x).const_mul (B / 2)
    have h1 := hasFDerivAt_rnCoord (1 : Fin 2) x
    have hm := h0.mul h1
    refine hm.congr_fderiv ?_
    ext v; simp; ring
  fin_cases j
  · simp [gaugeShift, symmGauge, landauGauge, hd.fderiv, stdBasisVec]
  · simp only [gaugeShift, symmGauge, landauGauge, PiLp.add_apply, PiLp.toLp_apply,
      Fin.isValue, hd.fderiv, add_apply, smul_apply, smul_eq_mul]
    change (B / 2) * x 0 +
      (B / 2 * x 1 * stdBasisVec 2 1 0 + B / 2 * x 0 * stdBasisVec 2 1 1) = B * x 0
    have hs0 : stdBasisVec 2 1 0 = 0 := by simp [stdBasisVec]
    have hs1 : stdBasisVec 2 1 1 = 1 := by simp [stdBasisVec]
    rw [hs0, hs1]; ring

/-- Linearity of `magneticMom` under `c • f`. -/
private theorem magneticMom_const_mul {n : ℕ} (A : Rn n → Rn n) (j : Fin n) (c : ℂ)
    (f : Rn n → ℂ) (x : Rn n) (hf : DifferentiableAt ℝ f x) :
    magneticMom A j (fun y => c * f y) x = c * magneticMom A j f x := by
  unfold magneticMom
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul]; ring

/-- Linearity of `magneticMom` under addition. -/
private theorem magneticMom_add {n : ℕ} (A : Rn n → Rn n) (j : Fin n)
    (f g : Rn n → ℂ) (x : Rn n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    magneticMom A j (fun y => f y + g y) x = magneticMom A j f x + magneticMom A j g x := by
  unfold magneticMom
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [h.fderiv]; simp only [add_apply]; ring

/-- Combined linearity of `magneticMom` under `y ↦ c₁ * (f y + c₂ * g y)`. -/
private theorem magneticMom_lin {n : ℕ} (A : Rn n → Rn n) (j : Fin n) (c₁ c₂ : ℂ)
    (f g : Rn n → ℂ) (x : Rn n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    magneticMom A j (fun y => c₁ * (f y + c₂ * g y)) x =
      c₁ * (magneticMom A j f x + c₂ * magneticMom A j g x) := by
  rw [magneticMom_const_mul A j c₁ (fun y => f y + c₂ * g y) x (hf.add (hg.const_mul c₂)),
    magneticMom_add A j f (fun y => c₂ * g y) x hf (hg.const_mul c₂),
    magneticMom_const_mul A j c₂ g x hg]

/-- Differentiability of `magneticMom A j f` at `x` when `A` is differentiable and `f` is `C²`. -/
private theorem differentiableAt_magneticMom {n : ℕ} {A : Rn n → Rn n} {f : Rn n → ℂ}
    {x : Rn n} (j : Fin n) (hA : DifferentiableAt ℝ A x) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (magneticMom A j f) x := by
  have h1 : DifferentiableAt ℝ (fun y => -Complex.I * fderiv ℝ f y (stdBasisVec n j)) x :=
    (((ContinuousLinearMap.apply ℝ ℂ (stdBasisVec n j)).hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt)
      |>.differentiableAt).const_mul (-Complex.I)
  have h2 : DifferentiableAt ℝ (fun y => (A y j : ℂ) * f y) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((EuclideanSpace.proj j : Rn n →L[ℝ] ℝ).hasFDerivAt.comp x hA.hasFDerivAt))
      |>.differentiableAt.mul (hf.differentiableAt (by norm_num))
  exact h1.sub h2

/-- Smoothness preservation: `magneticMom (symmGauge B) j` maps `C^∞` functions to `C^∞`. -/
theorem contDiff_magneticMom_symmGauge (B : ℝ) (j : Fin 2) {f : Rn 2 → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (magneticMom (symmGauge B) j f) := by
  unfold magneticMom
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => -Complex.I * fderiv ℝ f y (stdBasisVec 2 j)) :=
    contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ (stdBasisVec 2 j)).contDiff.comp
      (hf.fderiv_right (by simp)))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y => (symmGauge B y j : ℂ) * f y) := by
    refine (Complex.ofRealCLM.contDiff.comp ?_).mul hf
    fin_cases j
    · exact contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ).contDiff
  exact h1.sub h2

/-- Smoothness preservation for `landauRaise (symmGauge B) B`. -/
theorem contDiff_landauRaise_symmGauge (B : ℝ) {f : Rn 2 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (landauRaise (symmGauge B) B f) := by
  unfold landauRaise
  exact contDiff_const.mul ((contDiff_magneticMom_symmGauge B 0 hf).sub
    (contDiff_const.mul (contDiff_magneticMom_symmGauge B 1 hf)))

/-- Exact Landau ladder commutator `[a_B, a_B†] f = f` for any gauge with field `B > 0`. -/
theorem landau_ladder_comm (A : Rn 2 → Rn 2) {B : ℝ} (hB : 0 < B)
    (f : Rn 2 → ℂ) (x : Rn 2) (hA : DifferentiableAt ℝ A x)
    (hfield : magneticField A 0 1 x = B) (hf : ContDiffAt ℝ 2 f x) :
    landauLower A B (landauRaise A B f) x - landauRaise A B (landauLower A B f) x = f x := by
  have hd0 := differentiableAt_magneticMom 0 hA hf
  have hd1 := differentiableAt_magneticMom 1 hA hf
  have hLR : landauLower A B (landauRaise A B f) x =
      ((2 * B : ℝ)⁻¹ : ℂ) * (magneticMom A 0 (magneticMom A 0 f) x +
        magneticMom A 1 (magneticMom A 1 f) x -
        Complex.I * (magneticMom A 0 (magneticMom A 1 f) x -
          magneticMom A 1 (magneticMom A 0 f) x)) := by
    have hr_fn : landauRaise A B f = fun y =>
        (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
          (magneticMom A 0 f y + (-Complex.I) * magneticMom A 1 f y) := by
      ext y; unfold landauRaise; push_cast; ring
    unfold landauLower
    rw [hr_fn,
      magneticMom_lin A 0 _ (-Complex.I) _ _ x hd0 hd1,
      magneticMom_lin A 1 _ (-Complex.I) _ _ x hd0 hd1]
    have hsq : (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) =
        (((2 * B)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [← Complex.ofReal_inv (Real.sqrt (2 * B))]
    calc (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
              (magneticMom A 0 (magneticMom A 0 f) x +
                (-Complex.I) * magneticMom A 0 (magneticMom A 1 f) x) +
            Complex.I * ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
              (magneticMom A 1 (magneticMom A 0 f) x +
                (-Complex.I) * magneticMom A 1 (magneticMom A 1 f) x)))
        = ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ)) *
            (magneticMom A 0 (magneticMom A 0 f) x +
              (-Complex.I) * magneticMom A 0 (magneticMom A 1 f) x +
              Complex.I * magneticMom A 1 (magneticMom A 0 f) x +
              (-(Complex.I * Complex.I)) * magneticMom A 1 (magneticMom A 1 f) x) := by ring
      _ = _ := by rw [hsq, hII]; push_cast; ring
  have hRL : landauRaise A B (landauLower A B f) x =
      ((2 * B : ℝ)⁻¹ : ℂ) * (magneticMom A 0 (magneticMom A 0 f) x +
        magneticMom A 1 (magneticMom A 1 f) x +
        Complex.I * (magneticMom A 0 (magneticMom A 1 f) x -
          magneticMom A 1 (magneticMom A 0 f) x)) := by
    have hl_fn : landauLower A B f = fun y =>
        (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
          (magneticMom A 0 f y + Complex.I * magneticMom A 1 f y) := by
      ext y; unfold landauLower; push_cast; rfl
    unfold landauRaise
    rw [hl_fn,
      magneticMom_lin A 0 _ Complex.I _ _ x hd0 hd1,
      magneticMom_lin A 1 _ Complex.I _ _ x hd0 hd1]
    have hsq : (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) =
        (((2 * B)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [← Complex.ofReal_inv (Real.sqrt (2 * B))]
    calc (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
              (magneticMom A 0 (magneticMom A 0 f) x +
                Complex.I * magneticMom A 0 (magneticMom A 1 f) x) -
            Complex.I * ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
              (magneticMom A 1 (magneticMom A 0 f) x +
                Complex.I * magneticMom A 1 (magneticMom A 1 f) x)))
        = ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ)) *
            (magneticMom A 0 (magneticMom A 0 f) x +
              Complex.I * magneticMom A 0 (magneticMom A 1 f) x -
              Complex.I * magneticMom A 1 (magneticMom A 0 f) x +
              (-(Complex.I * Complex.I)) * magneticMom A 1 (magneticMom A 1 f) x) := by ring
      _ = _ := by rw [hsq, hII]; push_cast; ring
  rw [hLR, hRL, magneticMom_commutator A 0 1 f x hA hf, hfield]
  have h2B : (2 * B : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * B : ℝ) ≠ 0)
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc ((2 * B : ℝ)⁻¹ : ℂ) * _ - ((2 * B : ℝ)⁻¹ : ℂ) * _
      = ((2 * B : ℂ)⁻¹) * (-2 * (Complex.I * Complex.I) * (B : ℂ) * f x) := by push_cast; ring
    _ = ((2 * B : ℂ)⁻¹) * (2 * (B : ℂ)) * f x := by rw [hII]; ring
    _ = f x := by rw [inv_mul_cancel₀ h2B, one_mul]

/-- Exact Landau Hamiltonian factorization `H_A f = 2 B a_B† a_B f + B f`. -/
theorem landauHam_factorization (A : Rn 2 → Rn 2) {B : ℝ} (hB : 0 < B)
    (f : Rn 2 → ℂ) (x : Rn 2) (hA : DifferentiableAt ℝ A x)
    (hfield : magneticField A 0 1 x = B) (hf : ContDiffAt ℝ 2 f x) :
    landauHam A f x =
      ((2 * B : ℝ) : ℂ) * landauRaise A B (landauLower A B f) x + (B : ℂ) * f x := by
  have hd0 := differentiableAt_magneticMom 0 hA hf
  have hd1 := differentiableAt_magneticMom 1 hA hf
  have hRL : landauRaise A B (landauLower A B f) x =
      ((2 * B : ℝ)⁻¹ : ℂ) * (landauHam A f x +
        Complex.I * (magneticMom A 0 (magneticMom A 1 f) x -
          magneticMom A 1 (magneticMom A 0 f) x)) := by
    have hl_fn : landauLower A B f = fun y =>
        (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
          (magneticMom A 0 f y + Complex.I * magneticMom A 1 f y) := by
      ext y; unfold landauLower; push_cast; rfl
    unfold landauRaise landauHam
    rw [hl_fn,
      magneticMom_lin A 0 _ Complex.I _ _ x hd0 hd1,
      magneticMom_lin A 1 _ Complex.I _ _ x hd0 hd1]
    have hsq : (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) =
        (((2 * B)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [← Complex.ofReal_inv (Real.sqrt (2 * B))]
    calc (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
              (magneticMom A 0 (magneticMom A 0 f) x +
                Complex.I * magneticMom A 0 (magneticMom A 1 f) x) -
            Complex.I * ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) *
              (magneticMom A 1 (magneticMom A 0 f) x +
                Complex.I * magneticMom A 1 (magneticMom A 1 f) x)))
        = ((((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * B))⁻¹ : ℝ) : ℂ)) *
            (magneticMom A 0 (magneticMom A 0 f) x +
              Complex.I * magneticMom A 0 (magneticMom A 1 f) x -
              Complex.I * magneticMom A 1 (magneticMom A 0 f) x +
              (-(Complex.I * Complex.I)) * magneticMom A 1 (magneticMom A 1 f) x) := by ring
      _ = _ := by rw [hsq, hII]; push_cast; ring
  rw [hRL, magneticMom_commutator A 0 1 f x hA hf, hfield]
  have hcancel : ((2 * B : ℝ) : ℂ) * ((2 * B : ℝ)⁻¹ : ℂ) = 1 := by
    rw [show ((2 * B : ℝ)⁻¹ : ℂ) = ((2 * B : ℝ) : ℂ)⁻¹ by push_cast; rfl]
    exact mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * B : ℝ) ≠ 0))
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [← mul_assoc, hcancel, one_mul]
  calc landauHam A f x
      = landauHam A f x + (Complex.I * Complex.I + 1) * (B : ℂ) * f x := by rw [hII]; ring
    _ = _ := by ring

/-- Raising commutation relation `[H_B, a_B†] f = 2 B a_B† f` in symmetric gauge. -/
theorem landauHam_comm_raise {B : ℝ} (hB : 0 < B) {f : Rn 2 → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Rn 2) :
    landauHam (symmGauge B) (landauRaise (symmGauge B) B f) x =
      landauRaise (symmGauge B) B (landauHam (symmGauge B) f) x +
        ((2 * B : ℝ) : ℂ) * landauRaise (symmGauge B) B f x := by
  have hraise_sm : ContDiff ℝ (⊤ : ℕ∞) (landauRaise (symmGauge B) B f) :=
    contDiff_landauRaise_symmGauge B hf
  have hfact1 := landauHam_factorization (symmGauge B) hB (landauRaise (symmGauge B) B f) x
    (differentiable_symmGauge B x) (magneticField_symmGauge B x)
    ((hraise_sm.of_le (by simp)).contDiffAt)
  have hcomm_fn : landauLower (symmGauge B) B (landauRaise (symmGauge B) B f) =
      fun y => landauRaise (symmGauge B) B (landauLower (symmGauge B) B f) y + f y := by
    ext y
    have := landau_ladder_comm (symmGauge B) hB f y
      (differentiable_symmGauge B y) (magneticField_symmGauge B y) (hf.contDiffAt.of_le (by simp))
    exact sub_eq_iff_eq_add.mp this |>.trans (add_comm _ _)
  have hfact_fn : landauHam (symmGauge B) f =
      fun y => ((2 * B : ℝ) : ℂ) * landauRaise (symmGauge B) B (landauLower (symmGauge B) B f) y +
        (B : ℂ) * f y := by
    ext y
    exact landauHam_factorization (symmGauge B) hB f y
      (differentiable_symmGauge B y) (magneticField_symmGauge B y) (hf.contDiffAt.of_le (by simp))
  have hlow_sm : ContDiff ℝ (⊤ : ℕ∞) (landauLower (symmGauge B) B f) := by
    unfold landauLower
    exact contDiff_const.mul ((contDiff_magneticMom_symmGauge B 0 hf).add
      (contDiff_const.mul (contDiff_magneticMom_symmGauge B 1 hf)))
  have hRL_sm : ContDiff ℝ (⊤ : ℕ∞)
      (landauRaise (symmGauge B) B (landauLower (symmGauge B) B f)) :=
    contDiff_landauRaise_symmGauge B hlow_sm
  have hraise_lin : ∀ (c₁ c₂ : ℂ) (g₁ g₂ : Rn 2 → ℂ),
      DifferentiableAt ℝ g₁ x → DifferentiableAt ℝ g₂ x →
      landauRaise (symmGauge B) B (fun y => c₁ * g₁ y + c₂ * g₂ y) x =
        c₁ * landauRaise (symmGauge B) B g₁ x + c₂ * landauRaise (symmGauge B) B g₂ x := by
    intro c₁ c₂ g₁ g₂ hg₁ hg₂
    unfold landauRaise
    rw [magneticMom_add _ 0 _ _ x (hg₁.const_mul _) (hg₂.const_mul _),
      magneticMom_add _ 1 _ _ x (hg₁.const_mul _) (hg₂.const_mul _),
      magneticMom_const_mul _ 0 _ _ x hg₁, magneticMom_const_mul _ 0 _ _ x hg₂,
      magneticMom_const_mul _ 1 _ _ x hg₁, magneticMom_const_mul _ 1 _ _ x hg₂]
    ring
  rw [hfact1, hcomm_fn, hfact_fn]
  have hL := hraise_lin 1 1 _ f (hRL_sm.differentiable (by simp) x) (hf.differentiable (by simp) x)
  have hR := hraise_lin ((2 * B : ℝ) : ℂ) (B : ℂ) _ f
    (hRL_sm.differentiable (by simp) x) (hf.differentiable (by simp) x)
  simp only [one_mul] at hL
  rw [hL, hR]
  ring

/-- The lowest-Landau-level state `lllState B m` is smooth (`C^∞`). -/
theorem contDiff_lllState (B : ℝ) (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lllState B m) := by
  unfold lllState
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn 2 => (x 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ).contDiff
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn 2 => (x 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ).contDiff
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn 2 => ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m) :=
    (hx0.add (contDiff_const.mul hx1)).pow m
  have hg : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Rn 2 => Complex.exp (-((B / 4 : ℝ) : ℂ) * (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (((EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ).contDiff.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ).contDiff.pow 2))))
  exact hp.mul hg

/-- Every excited Landau state `landauState B k m` is smooth (`C^∞`). -/
theorem contDiff_landauState (B : ℝ) (k m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (landauState B k m) := by
  unfold landauState
  induction k with
  | zero => exact contDiff_lllState B m
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_landauRaise_symmGauge B ih

/-- Every lowest-Landau-level state is annihilated by the lowering operator `a_B`. -/
theorem landauLower_lllState {B : ℝ} (_hB : 0 < B) (m : ℕ) (x : Rn 2) :
    landauLower (symmGauge B) B (lllState B m) x = 0 := by
  set z : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  set g : ℂ := Complex.exp (-((B / 4 : ℝ) : ℂ) * (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : ℂ))
  have hz_d : HasFDerivAt (fun y : Rn 2 => (y 0 : ℂ) + Complex.I * (y 1 : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
        Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_rnCoord 0 x)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_rnCoord 1 x)).const_mul Complex.I)
  have hpow_d : HasFDerivAt (fun y : Rn 2 => ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ m)
      (((m : ℂ) * z ^ (m - 1)) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
          Complex.I •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ)))) x := by
    have h := hz_d.pow m
    refine h.congr_fderiv ?_
    ext v; simp [smul_eq_mul, z]
  have harg_d : HasFDerivAt
      (fun y : Rn 2 => -((B / 4 : ℝ) : ℂ) * (((y 0) ^ 2 + (y 1) ^ 2 : ℝ) : ℂ))
      (((-((B / 4 : ℝ) : ℂ)) •
        (Complex.ofRealCLM.comp ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
          (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ))))) x := by
    have hr := ((hasFDerivAt_rnCoord (0 : Fin 2) x).pow 2).add
      ((hasFDerivAt_rnCoord (1 : Fin 2) x).pow 2)
    have hr' : HasFDerivAt (fun y : Rn 2 => (y 0) ^ 2 + (y 1) ^ 2)
        ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
          (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ)) x := by
      convert hr using 1
      ext v; simp [pow_one]
    have hc := Complex.ofRealCLM.hasFDerivAt.comp x hr'
    have hm := hc.const_mul (-((B / 4 : ℝ) : ℂ))
    refine hm.congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hg_d := (Complex.hasDerivAt_exp _).comp_hasFDerivAt x harg_d
  have hf_d := hpow_d.mul hg_d
  have hd0 : fderiv ℝ (lllState B m) x (stdBasisVec 2 0) =
      (m : ℂ) * z ^ (m - 1) * g + z ^ m * (g * (-(B / 2 : ℂ) * (x 0 : ℂ))) := by
    have hfun : lllState B m = (fun y : Rn 2 => ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ m) *
        (Complex.exp ∘ fun y : Rn 2 =>
          -((B / 4 : ℝ) : ℂ) * (((y 0) ^ 2 + (y 1) ^ 2 : ℝ) : ℂ)) := rfl
    have hp00 : (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) (stdBasisVec 2 0) = 1 := by
      change (stdBasisVec 2 0) 0 = 1; simp [stdBasisVec]
    have hp10 : (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ) (stdBasisVec 2 0) = 0 := by
      change (stdBasisVec 2 0) 1 = 0; simp [stdBasisVec]
    rw [hfun, hf_d.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      hp00, hp10, smul_eq_mul, Complex.ofRealCLM_apply]
    dsimp only [z, g]; push_cast; ring
  have hd1 : fderiv ℝ (lllState B m) x (stdBasisVec 2 1) =
      Complex.I * ((m : ℂ) * z ^ (m - 1) * g) + z ^ m * (g * (-(B / 2 : ℂ) * (x 1 : ℂ))) := by
    have hfun : lllState B m = (fun y : Rn 2 => ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ m) *
        (Complex.exp ∘ fun y : Rn 2 =>
          -((B / 4 : ℝ) : ℂ) * (((y 0) ^ 2 + (y 1) ^ 2 : ℝ) : ℂ)) := rfl
    have hp01 : (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) (stdBasisVec 2 1) = 0 := by
      change (stdBasisVec 2 1) 0 = 0; simp [stdBasisVec]
    have hp11 : (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ) (stdBasisVec 2 1) = 1 := by
      change (stdBasisVec 2 1) 1 = 1; simp [stdBasisVec]
    rw [hfun, hf_d.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      hp01, hp11, smul_eq_mul, Complex.ofRealCLM_apply]
    dsimp only [z, g]; push_cast; ring
  unfold landauLower magneticMom
  rw [hd0, hd1]
  have hval : lllState B m x = z ^ m * g := rfl
  rw [hval]
  simp only [symmGauge, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hzero : (-Complex.I * ((m : ℂ) * z ^ (m - 1) * g + z ^ m * (g * (-(B / 2 : ℂ) * (x 0 : ℂ))))
        - ((-(B / 2) * x 1 : ℝ) : ℂ) * (z ^ m * g)) +
      Complex.I * (-Complex.I * (Complex.I * ((m : ℂ) * z ^ (m - 1) * g) +
          z ^ m * (g * (-(B / 2 : ℂ) * (x 1 : ℂ))))
        - (((B / 2) * x 0 : ℝ) : ℂ) * (z ^ m * g)) = 0 := by
    push_cast
    calc _ = (-Complex.I - Complex.I * Complex.I * Complex.I) * ((m : ℂ) * z ^ (m - 1) * g) +
            (Complex.I * Complex.I + 1) * ((B / 2 : ℂ) * (x 1 : ℂ) * (z ^ m * g)) := by ring
      _ = 0 := by rw [hII]; ring
  rw [hzero, mul_zero]

/-- Exact Landau-level eigenvalue equation `H_B ψ_{B,k,m} = (2k + 1) B ψ_{B,k,m}` for all
`k, m ∈ ℕ` and `B > 0`. -/
theorem landauHam_landauState {B : ℝ} (hB : 0 < B) (k m : ℕ) (x : Rn 2) :
    landauHam (symmGauge B) (landauState B k m) x =
      ((((2 * k + 1 : ℕ) : ℝ) * B : ℝ) : ℂ) * landauState B k m x := by
  induction k generalizing x with
  | zero =>
    change landauHam (symmGauge B) (lllState B m) x = _
    rw [landauHam_factorization (symmGauge B) hB (lllState B m) x
      (differentiable_symmGauge B x) (magneticField_symmGauge B x)
      ((contDiff_lllState B m).contDiffAt.of_le (by simp))]
    have hlow : landauLower (symmGauge B) B (lllState B m) = fun _ => 0 :=
      funext fun y => landauLower_lllState hB m y
    rw [hlow]
    simp [landauRaise, magneticMom, landauState]
  | succ k ih =>
    have hsucc : landauState B (k + 1) m = landauRaise (symmGauge B) B (landauState B k m) := by
      unfold landauState; exact Function.iterate_succ_apply' _ k _
    rw [hsucc, landauHam_comm_raise hB (contDiff_landauState B k m) x]
    have hfn : landauHam (symmGauge B) (landauState B k m) =
        fun y => ((((2 * k + 1 : ℕ) : ℝ) * B : ℝ) : ℂ) * landauState B k m y :=
      funext ih
    rw [hfn]
    have hrm : landauRaise (symmGauge B) B
        (fun y => ((((2 * k + 1 : ℕ) : ℝ) * B : ℝ) : ℂ) * landauState B k m y) x =
        ((((2 * k + 1 : ℕ) : ℝ) * B : ℝ) : ℂ) *
          landauRaise (symmGauge B) B (landauState B k m) x := by
      unfold landauRaise
      rw [magneticMom_const_mul _ 0 _ _ x ((contDiff_landauState B k m).differentiable (by simp) x),
        magneticMom_const_mul _ 1 _ _ x ((contDiff_landauState B k m).differentiable (by simp) x)]
      ring
    rw [hrm]
    push_cast
    ring

/-- **Exact spectral gap of the 2D Landau Hamiltonian** on Schwartz states:
`magneticEnergy (symmGauge B) f = 2 B ∫ ‖a_B f‖² + B ∫ ‖f‖² ≥ B ∫ ‖f‖²`. -/
theorem magneticEnergy_ge_landau_gap {B : ℝ} (hB : 0 < B) (f : 𝓢(Rn 2, ℂ)) :
    B * ∫ x : Rn 2, ‖f x‖ ^ 2 ≤ magneticEnergy (symmGauge B) f := by
  -- Integration by parts on Schwartz functions: `⟨Π₀ f, Π₁ f⟩ - ⟨Π₁ f, Π₀ f⟩ = i B ∫ ‖f‖²`.
  let pi0 : Rn 2 → ℂ := magneticMom (symmGauge B) 0 f
  let pi1 : Rn 2 → ℂ := magneticMom (symmGauge B) 1 f
  have hlow_eq : ∀ x : Rn 2,
      2 * B * ‖landauLower (symmGauge B) B f x‖ ^ 2 =
        ‖pi0 x‖ ^ 2 + ‖pi1 x‖ ^ 2 - 2 * (starRingEnd ℂ (pi0 x) * pi1 x).im := fun x => by
    unfold landauLower
    rw [norm_mul, show ‖((Real.sqrt (2 * B))⁻¹ : ℂ)‖ = (Real.sqrt (2 * B))⁻¹ by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)],
      mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    have hc : 2 * B * ((2 * B)⁻¹ * ‖pi0 x + Complex.I * pi1 x‖ ^ 2) =
        ‖pi0 x + Complex.I * pi1 x‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * B : ℝ) ≠ 0), one_mul]
    rw [hc, @norm_add_sq_real ℂ _ _ (pi0 x) (Complex.I * pi1 x),
      norm_mul, Complex.norm_I, one_mul]
    have hre : ⟪pi0 x, Complex.I * pi1 x⟫_ℝ = -(starRingEnd ℂ (pi0 x) * pi1 x).im := by
      change (⟪pi0 x, Complex.I * pi1 x⟫_ℂ).re = _
      rw [RCLike.inner_apply, show Complex.I * pi1 x * starRingEnd ℂ (pi0 x) =
        Complex.I * (starRingEnd ℂ (pi0 x) * pi1 x) by ring, Complex.mul_re, Complex.I_re,
        Complex.I_im]
      ring
    linarith
  have hpi_sm : ∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (magneticMom (symmGauge B) j f) := fun j =>
    contDiff_magneticMom_symmGauge B j (f.smooth ⊤)
  -- Express `∫ -2 Im(conj(pi0 f) pi1 f)` by expanding `pi_j = -i ∂_j - A_j` via 1D Schwartz IBP.
  have hA_tg : ∀ j : Fin 2, Function.HasTemperateGrowth (fun x : Rn 2 => (symmGauge B x j : ℂ)) :=
    fun j => by
      have hlin : Function.HasTemperateGrowth (symmGauge B · j) := by
        fin_cases j
        · exact (-(B / 2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ))
            |>.hasTemperateGrowth
        · exact ((B / 2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ))
            |>.hasTemperateGrowth
      exact Complex.ofRealCLM.hasTemperateGrowth.comp hlin
  let pis : Fin 2 → 𝓢(Rn 2, ℂ) := fun j =>
    (-Complex.I) • (∂_{stdBasisVec 2 j} f) -
      SchwartzMap.smulLeftCLM ℂ (fun x => (symmGauge B x j : ℂ)) f
  have hpis_eq : ∀ (j : Fin 2) (x : Rn 2), pis j x = magneticMom (symmGauge B) j f x :=
    fun j x => by
    simp only [pis, magneticMom, sub_apply, smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply (hA_tg j), SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hint_pis_sq : ∀ j : Fin 2,
      Integrable (fun x : Rn 2 => ‖magneticMom (symmGauge B) j f x‖ ^ 2) volume := fun j => by
    have hmem := (pis j).memLp 2 volume
    have h1 : Integrable (fun x : Rn 2 => ‖pis j x‖ ^ 2) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
    exact h1.congr (Eventually.of_forall fun x => by dsimp only; rw [hpis_eq j x])
  have hint_f_sq : Integrable (fun x : Rn 2 => ‖f x‖ ^ 2) volume := by
    have hmem := f.memLp 2 volume
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
  have hint_cross : Integrable (fun x : Rn 2 =>
      (starRingEnd ℂ (pi0 x) * pi1 x).im) volume := by
    have hdom : Integrable (fun x : Rn 2 => (‖pi0 x‖ ^ 2 + ‖pi1 x‖ ^ 2) / 2) volume :=
      ((hint_pis_sq 0).add (hint_pis_sq 1)).div_const 2
    have hmeas : AEStronglyMeasurable (fun x : Rn 2 => (starRingEnd ℂ (pi0 x) * pi1 x).im) volume :=
      (Complex.continuous_im.comp ((Complex.continuous_conj.comp
        ((hpi_sm 0).continuous)).mul ((hpi_sm 1).continuous))).aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    calc |(starRingEnd ℂ (pi0 x) * pi1 x).im|
        ≤ ‖starRingEnd ℂ (pi0 x) * pi1 x‖ := Complex.abs_im_le_norm _
      _ = ‖pi0 x‖ * ‖pi1 x‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ (‖pi0 x‖ ^ 2 + ‖pi1 x‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖pi0 x‖ - ‖pi1 x‖)]
  -- Symmetry of `pi_j` on Schwartz functions: `∫ conj(g) pi_j h = ∫ conj(pi_j g) h`.
  have hsym_pi : ∀ (j : Fin 2) (g h : 𝓢(Rn 2, ℂ)),
      ∫ x : Rn 2, starRingEnd ℂ (g x) * magneticMom (symmGauge B) j h x =
        ∫ x : Rn 2, starRingEnd ℂ (magneticMom (symmGauge B) j g x) * h x := by
    intro j g h
    let g' := SchwartzMap.smulLeftCLM ℂ (fun x => (symmGauge B x j : ℂ)) g
    let h' := SchwartzMap.smulLeftCLM ℂ (fun x => (symmGauge B x j : ℂ)) h
    have hL_split : (fun x : Rn 2 => starRingEnd ℂ (g x) * magneticMom (symmGauge B) j h x) =
        fun x => (-Complex.I) * (starRingEnd ℂ (g x) * (∂_{stdBasisVec 2 j} h) x) -
          starRingEnd ℂ (g x) * h' x := by
      ext x
      simp only [magneticMom, h', SchwartzMap.smulLeftCLM_apply_apply (hA_tg j),
        SchwartzMap.lineDerivOp_apply_eq_fderiv]
      ring
    have hR_split : (fun x : Rn 2 => starRingEnd ℂ (magneticMom (symmGauge B) j g x) * h x) =
        fun x => Complex.I * (starRingEnd ℂ ((∂_{stdBasisVec 2 j} g) x) * h x) -
          starRingEnd ℂ (g' x) * h x := by
      ext x
      simp only [magneticMom, g', SchwartzMap.smulLeftCLM_apply_apply (hA_tg j),
        SchwartzMap.lineDerivOp_apply_eq_fderiv, map_sub, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, smul_eq_mul]
      ring
    have hibp : ∫ x : Rn 2, starRingEnd ℂ (g x) * (∂_{stdBasisVec 2 j} h) x =
        -(∫ x : Rn 2, starRingEnd ℂ ((∂_{stdBasisVec 2 j} g) x) * h x) := by
      let cg : 𝓢(Rn 2, ℂ) :=
        SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap g
      have h0 := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
        (μ := volume) cg h (stdBasisVec 2 j)
      have hcg_deriv : ∀ x : Rn 2,
          (∂_{stdBasisVec 2 j} cg) x = starRingEnd ℂ ((∂_{stdBasisVec 2 j} g) x) := fun x => by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hd : HasFDerivAt (cg : Rn 2 → ℂ)
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (g : Rn 2 → ℂ) x)) x :=
          Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x g.differentiableAt.hasFDerivAt
        rw [hd.fderiv]; rfl
      have h0' := h0
      simp only [cg, SchwartzMap.postcompCLM_apply, hcg_deriv] at h0'
      exact h0'
    have hmem_conj : ∀ (u : 𝓢(Rn 2, ℂ)), MemLp (fun x : Rn 2 => starRingEnd ℂ (u x)) 2 volume :=
      fun u => (u.memLp 2 volume).mono
        (Complex.continuous_conj.comp u.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => by simp)
    rw [hL_split, hR_split]
    have hiA : Integrable (fun x : Rn 2 =>
        (-Complex.I) * (starRingEnd ℂ (g x) * (∂_{stdBasisVec 2 j} h) x)) volume :=
      ((hmem_conj g).integrable_mul ((∂_{stdBasisVec 2 j} h).memLp 2 volume)).const_mul _
    have hiB : Integrable (fun x : Rn 2 => starRingEnd ℂ (g x) * h' x) volume :=
      (hmem_conj g).integrable_mul (h'.memLp 2 volume)
    have hiC : Integrable (fun x : Rn 2 =>
        Complex.I * (starRingEnd ℂ ((∂_{stdBasisVec 2 j} g) x) * h x)) volume :=
      ((hmem_conj (∂_{stdBasisVec 2 j} g)).integrable_mul (h.memLp 2 volume)).const_mul _
    have hiD : Integrable (fun x : Rn 2 => starRingEnd ℂ (g' x) * h x) volume :=
      (hmem_conj g').integrable_mul (h.memLp 2 volume)
    rw [integral_sub hiA hiB, integral_sub hiC hiD, integral_const_mul, integral_const_mul, hibp]
    have hpot : (∫ x : Rn 2, starRingEnd ℂ (g x) * h' x) =
        ∫ x : Rn 2, starRingEnd ℂ (g' x) * h x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [g', h', SchwartzMap.smulLeftCLM_apply_apply (hA_tg j), smul_eq_mul,
        map_mul, Complex.conj_ofReal]
      ring
    rw [hpot]; ring
  have hmem_conj_s : ∀ (u : 𝓢(Rn 2, ℂ)), MemLp (fun x : Rn 2 => starRingEnd ℂ (u x)) 2 volume :=
    fun u => (u.memLp 2 volume).mono
      (Complex.continuous_conj.comp u.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  have hcomm_int :
      ∫ x : Rn 2, starRingEnd ℂ (pi0 x) * pi1 x - starRingEnd ℂ (pi1 x) * pi0 x =
        Complex.I * (B : ℂ) * ∫ x : Rn 2, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hi01 : Integrable (fun x : Rn 2 => starRingEnd ℂ (pi0 x) * pi1 x) volume :=
      ((hmem_conj_s (pis 0)).integrable_mul ((pis 1).memLp 2 volume)).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; rw [hpis_eq 0 x, hpis_eq 1 x])
    have hi10 : Integrable (fun x : Rn 2 => starRingEnd ℂ (pi1 x) * pi0 x) volume :=
      ((hmem_conj_s (pis 1)).integrable_mul ((pis 0).memLp 2 volume)).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; rw [hpis_eq 1 x, hpis_eq 0 x])
    have h1 := (hsym_pi 0 f (pis 1)).symm
    have h2 := (hsym_pi 1 f (pis 0)).symm
    have hpis1_fn : (pis 1 : Rn 2 → ℂ) = pi1 := funext (hpis_eq 1)
    have hpis0_fn : (pis 0 : Rn 2 → ℂ) = pi0 := funext (hpis_eq 0)
    have h1' : (∫ a : Rn 2, starRingEnd ℂ (pi0 a) * pi1 a) =
        ∫ x : Rn 2, starRingEnd ℂ (f x) * magneticMom (symmGauge B) 0 (pis 1) x := by
      simpa only [pi0, hpis1_fn] using h1
    have h2' : (∫ a : Rn 2, starRingEnd ℂ (pi1 a) * pi0 a) =
        ∫ x : Rn 2, starRingEnd ℂ (f x) * magneticMom (symmGauge B) 1 (pis 0) x := by
      simpa only [pi1, hpis0_fn] using h2
    rw [integral_sub hi01 hi10, h1', h2']
    let piOp : Fin 2 → 𝓢(Rn 2, ℂ) → 𝓢(Rn 2, ℂ) := fun j u =>
      (-Complex.I) • (∂_{stdBasisVec 2 j} u) -
        SchwartzMap.smulLeftCLM ℂ (fun x => (symmGauge B x j : ℂ)) u
    have hpiOp_eq : ∀ (j : Fin 2) (u : 𝓢(Rn 2, ℂ)) (x : Rn 2),
        piOp j u x = magneticMom (symmGauge B) j u x := fun j u x => by
      simp only [piOp, magneticMom, sub_apply, smul_apply, smul_eq_mul,
        SchwartzMap.smulLeftCLM_apply_apply (hA_tg j), SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hi_a : Integrable (fun x : Rn 2 =>
        starRingEnd ℂ (f x) * magneticMom (symmGauge B) 0 (pis 1) x) volume :=
      ((hmem_conj_s f).integrable_mul ((piOp 0 (pis 1)).memLp 2 volume)).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; rw [hpiOp_eq 0 (pis 1) x])
    have hi_b : Integrable (fun x : Rn 2 =>
        starRingEnd ℂ (f x) * magneticMom (symmGauge B) 1 (pis 0) x) volume :=
      ((hmem_conj_s f).integrable_mul ((piOp 1 (pis 0)).memLp 2 volume)).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; rw [hpiOp_eq 1 (pis 0) x])
    rw [← integral_sub hi_a hi_b, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← mul_sub, hpis1_fn, hpis0_fn,
      magneticMom_commutator (symmGauge B) 0 1 f x (differentiable_symmGauge B x)
        ((f.smooth ⊤).of_le (by simp) |>.contDiffAt),
      magneticField_symmGauge B x]
    have hfc : starRingEnd ℂ (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc starRingEnd ℂ (f x) * (Complex.I * (B : ℂ) * f x)
        = Complex.I * (B : ℂ) * (starRingEnd ℂ (f x) * f x) := by ring
      _ = Complex.I * (B : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by rw [hfc]
  have him_val : 2 * ∫ x : Rn 2, (starRingEnd ℂ (pi0 x) * pi1 x).im =
      B * ∫ x : Rn 2, ‖f x‖ ^ 2 := by
    have him := congrArg Complex.im hcomm_int
    have hi01 : Integrable (fun x : Rn 2 => starRingEnd ℂ (pi0 x) * pi1 x) volume :=
      ((hmem_conj_s (pis 0)).integrable_mul ((pis 1).memLp 2 volume)).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; rw [hpis_eq 0 x, hpis_eq 1 x])
    have hi10 : Integrable (fun x : Rn 2 => starRingEnd ℂ (pi1 x) * pi0 x) volume :=
      ((hmem_conj_s (pis 1)).integrable_mul ((pis 0).memLp 2 volume)).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; rw [hpis_eq 1 x, hpis_eq 0 x])
    have hcomm_im : (∫ x : Rn 2, starRingEnd ℂ (pi0 x) * pi1 x - starRingEnd ℂ (pi1 x) * pi0 x).im =
        ∫ x : Rn 2, (starRingEnd ℂ (pi0 x) * pi1 x - starRingEnd ℂ (pi1 x) * pi0 x).im :=
      (Complex.imCLM.integral_comp_comm (hi01.sub hi10)).symm
    rw [hcomm_im] at him
    have hL : ∫ x : Rn 2, (starRingEnd ℂ (pi0 x) * pi1 x - starRingEnd ℂ (pi1 x) * pi0 x).im =
        2 * ∫ x : Rn 2, (starRingEnd ℂ (pi0 x) * pi1 x).im := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hconj : starRingEnd ℂ (pi1 x) * pi0 x =
          starRingEnd ℂ (starRingEnd ℂ (pi0 x) * pi1 x) := by
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [Complex.sub_im, hconj, Complex.conj_im]; ring
    have hR : (Complex.I * (B : ℂ) * ∫ x : Rn 2, ((‖f x‖ ^ 2 : ℝ) : ℂ)).im =
        B * ∫ x : Rn 2, ‖f x‖ ^ 2 := by
      have hcast : (∫ x : Rn 2, ((‖f x‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ x : Rn 2, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
        change (∫ x : Rn 2, Complex.ofRealCLM (‖f x‖ ^ 2)) = Complex.ofRealCLM _
        exact Complex.ofRealCLM.integral_comp_comm hint_f_sq
      rw [hcast, mul_assoc, ← Complex.ofReal_mul]; simp
    linarith
  have hnonneg : 0 ≤ ∫ x : Rn 2, 2 * B * ‖landauLower (symmGauge B) B f x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  have hsum_eq : ∫ x : Rn 2, 2 * B * ‖landauLower (symmGauge B) B f x‖ ^ 2 =
      magneticEnergy (symmGauge B) f - 2 * ∫ x : Rn 2, (starRingEnd ℂ (pi0 x) * pi1 x).im := by
    have heq := integral_congr_ae (μ := volume) (Eventually.of_forall hlow_eq)
    have hi_sum : Integrable (fun x : Rn 2 => ‖pi0 x‖ ^ 2 + ‖pi1 x‖ ^ 2) volume :=
      (hint_pis_sq 0).add (hint_pis_sq 1)
    rw [heq, integral_sub hi_sum (hint_cross.const_mul 2), integral_const_mul]
    congr 1
    unfold magneticEnergy
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Fin.sum_univ_two]
  linarith

/-- Every lowest-Landau-level state lies in `L²(ℝ²)` for `B > 0`. -/
theorem lllState_memLp {B : ℝ} (hB : 0 < B) (m : ℕ) : MemLp (lllState B m) 2 volume := by
  have hcont : Continuous (lllState B m) := (contDiff_lllState B m).continuous
  -- Use `u = (B / 8) * ‖x‖²` directly with `m!` (no fractional powers needed).
  obtain ⟨C, hC_nn, hC_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Rn 2,
      ‖lllState B m x‖ ≤ C * Real.exp (-(B / 8) * ‖x‖ ^ 2) := by
    refine ⟨((8 / B) ^ m * (m.factorial : ℝ)) + 1, by positivity, fun x => ?_⟩
    have hnorm : ‖lllState B m x‖ = ‖x‖ ^ m * Real.exp (-(B / 4) * ‖x‖ ^ 2) := by
      unfold lllState
      have hz : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ = ‖x‖ := by
        have hsq : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
          ring
        nlinarith [norm_nonneg ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)), norm_nonneg x]
      have hre : (-((B / 4 : ℝ) : ℂ) * (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : ℂ)).re =
          -(B / 4) * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [norm_mul, norm_pow, hz, Complex.norm_exp, hre]
    rw [hnorm, show -(B / 4) * ‖x‖ ^ 2 = -(B / 8) * ‖x‖ ^ 2 + (-(B / 8) * ‖x‖ ^ 2) by ring,
      Real.exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases h1 : ‖x‖ ≤ 1
    · have : ‖x‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
      calc ‖x‖ ^ m * Real.exp (-(B / 8) * ‖x‖ ^ 2)
          ≤ 1 * 1 := mul_le_mul this
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖]))
            (Real.exp_pos _).le zero_le_one
        _ ≤ _ := by linarith [show (0 : ℝ) ≤ (8 / B) ^ m * (m.factorial : ℝ) by positivity]
    · push Not at h1
      have hsq_ge : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      have hu_nn : 0 ≤ (B / 8) * ‖x‖ ^ 2 := by positivity
      have ht := Real.pow_div_factorial_le_exp ((B / 8) * ‖x‖ ^ 2) hu_nn m
      rw [div_le_iff₀ (by positivity)] at ht
      have hpow : ‖x‖ ^ m ≤ ((8 / B) ^ m * (m.factorial : ℝ)) * Real.exp ((B / 8) * ‖x‖ ^ 2) := by
        calc ‖x‖ ^ m ≤ (‖x‖ ^ 2) ^ m := pow_le_pow_left₀ (norm_nonneg _) hsq_ge m
          _ = (8 / B) ^ m * ((B / 8) * ‖x‖ ^ 2) ^ m := by
              rw [← mul_pow]; congr 1; field_simp [hB.ne']
          _ ≤ (8 / B) ^ m * (Real.exp ((B / 8) * ‖x‖ ^ 2) * (m.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left ht (by positivity)
          _ = ((8 / B) ^ m * (m.factorial : ℝ)) * Real.exp ((B / 8) * ‖x‖ ^ 2) := by ring
      calc ‖x‖ ^ m * Real.exp (-(B / 8) * ‖x‖ ^ 2)
          ≤ ((8 / B) ^ m * (m.factorial : ℝ)) * Real.exp ((B / 8) * ‖x‖ ^ 2) *
              Real.exp (-(B / 8) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (8 / B) ^ m * (m.factorial : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, show (B / 8) * ‖x‖ ^ 2 + -(B / 8) * ‖x‖ ^ 2 = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ _ := by linarith
  have hgauss_mem : MemLp (fun x : Rn 2 => C * Real.exp (-(B / 8) * ‖x‖ ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
    · have hgc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := Rn 2) (b := ((B / 4 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 (0 : Rn 2)
      have hint : Integrable (fun x : Rn 2 => Real.exp (-(B / 4) * ‖x‖ ^ 2)) volume :=
        hgc.norm.congr (Eventually.of_forall fun x => by
          dsimp only
          rw [Complex.norm_exp]; congr 1
          simp only [zero_mul, add_zero]
          rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
            Complex.ofReal_re])
      exact (hint.const_mul (C ^ 2)).congr (Eventually.of_forall fun x => by
        dsimp only; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
  exact hgauss_mem.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => hC_bd x)

/-- Every lowest-Landau-level state has strictly positive `L²` norm squared. -/
theorem lllState_integral_norm_sq_pos {B : ℝ} (hB : 0 < B) (m : ℕ) :
    0 < ∫ x : Rn 2, ‖lllState B m x‖ ^ 2 := by
  have hint : Integrable (fun x : Rn 2 => ‖lllState B m x‖ ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (lllState_memLp hB m).integrable_norm_pow (by norm_num)
  have hcont : Continuous (fun x : Rn 2 => ‖lllState B m x‖ ^ 2) :=
    ((contDiff_lllState B m).continuous.norm).pow 2
  have hx0 : 0 < ‖lllState B m (stdBasisVec 2 0)‖ ^ 2 := by
    have hval : lllState B m (stdBasisVec 2 0) = Complex.exp (-((B / 4 : ℝ) : ℂ)) := by
      simp [lllState, stdBasisVec]
    rw [hval, Complex.norm_exp]; positivity
  have hopen : IsOpen {x : Rn 2 | 0 < ‖lllState B m x‖ ^ 2} :=
    isOpen_lt continuous_const hcont
  have hmem : stdBasisVec 2 0 ∈ {x : Rn 2 | 0 < ‖lllState B m x‖ ^ 2} := hx0
  have hpos_m : 0 < volume {x : Rn 2 | 0 < ‖lllState B m x‖ ^ 2} :=
    hopen.measure_pos volume ⟨stdBasisVec 2 0, hmem⟩
  exact (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint).mpr
    (by
      have hsub : {x : Rn 2 | 0 < ‖lllState B m x‖ ^ 2} ⊆
          Function.support (fun x : Rn 2 => ‖lllState B m x‖ ^ 2) := fun x hx => ne_of_gt hx
      exact lt_of_lt_of_le hpos_m (measure_mono hsub))

/-- Exact pairwise orthogonality of distinct lowest-Landau-level states (`m ≠ m'`), proved via
planar rotation invariance of Lebesgue measure (zero polar-coordinate boilerplate). -/
theorem lllState_orthogonal {B : ℝ} (_hB : 0 < B) {m m' : ℕ} (hne : m ≠ m') :
    ∫ x : Rn 2, star (lllState B m x) * lllState B m' x = 0 := by
  have hdiff_ne : ((m' : ℝ) - (m : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  set θ : ℝ := Real.pi / ((m' : ℝ) - (m : ℝ))
  have hrot_z : ∀ x : Rn 2,
      ((rot2 θ x 0 : ℂ) + Complex.I * (rot2 θ x 1 : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) := fun x => by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    change (((Real.cos θ * x 0 - Real.sin θ * x 1 : ℝ) : ℂ) +
        Complex.I * ((Real.sin θ * x 0 + Real.cos θ * x 1 : ℝ) : ℂ)) = _
    push_cast
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc _ = (Complex.cos (θ : ℂ)) * (x 0 : ℂ) + Complex.I * (Complex.sin (θ : ℂ)) * (x 0 : ℂ) +
            Complex.I * (Complex.cos (θ : ℂ)) * (x 1 : ℂ) +
            (Complex.I * Complex.I) * (Complex.sin (θ : ℂ)) * (x 1 : ℂ) := by rw [hII]; ring
      _ = _ := by ring
  have hrot_r2 : ∀ x : Rn 2,
      (rot2 θ x 0) ^ 2 + (rot2 θ x 1) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := fun x => by
    change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2
    linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * Real.cos_sq_add_sin_sq θ
  have hrot_lll : ∀ (k : ℕ) (x : Rn 2),
      lllState B k (rot2 θ x) =
        Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ)) * lllState B k x := fun k x => by
    unfold lllState
    rw [hrot_z x, hrot_r2 x, mul_pow, ← Complex.exp_nat_mul, mul_assoc]
    congr 2; push_cast; ring
  have hmp : MeasurePreserving (rot2 θ) volume volume :=
    (rot2 θ).measurePreserving
  have heq_I : ∫ x : Rn 2, star (lllState B m x) * lllState B m' x =
      -(∫ x : Rn 2, star (lllState B m x) * lllState B m' x) := by
    have h1 := (rot2 θ).measurePreserving.integral_comp
      (rot2 θ).toHomeomorph.measurableEmbedding
      (fun x : Rn 2 => star (lllState B m x) * lllState B m' x)
    conv_lhs => rw [← h1]
    have h2 : (fun x : Rn 2 => star (lllState B m (rot2 θ x)) * lllState B m' (rot2 θ x)) =
        fun x : Rn 2 => -(star (lllState B m x) * lllState B m' x) := by
      ext x
      rw [hrot_lll m x, hrot_lll m' x, star_mul, Complex.star_def, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * ((m : ℝ) * θ : ℝ)) =
          -(Complex.I * ((m : ℝ) * θ : ℝ)) := by
        simp [map_mul, Complex.conj_I]
      rw [hconj]
      have hexp : Complex.exp (Complex.I * ((m' : ℝ) * θ : ℝ)) *
            Complex.exp (-(Complex.I * ((m : ℝ) * θ : ℝ))) = -1 := by
        rw [← Complex.exp_add, show Complex.I * ((m' : ℝ) * θ : ℝ) +
          -(Complex.I * ((m : ℝ) * θ : ℝ)) =
          ((Real.pi : ℝ) : ℂ) * Complex.I by
            have hθ : ((m' : ℝ) - (m : ℝ)) * θ = Real.pi := by
              dsimp only [θ]; exact mul_div_cancel₀ Real.pi hdiff_ne
            calc Complex.I * ((m' : ℝ) * θ : ℝ) + -(Complex.I * ((m : ℝ) * θ : ℝ))
                = ((((m' : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
              _ = ((Real.pi : ℝ) : ℂ) * Complex.I := by rw [hθ]]
        exact Complex.exp_pi_mul_I
      calc star (lllState B m x) * Complex.exp (-(Complex.I * ((m : ℝ) * θ : ℝ))) *
            (Complex.exp (Complex.I * ((m' : ℝ) * θ : ℝ)) * lllState B m' x)
          = (Complex.exp (Complex.I * ((m' : ℝ) * θ : ℝ)) *
              Complex.exp (-(Complex.I * ((m : ℝ) * θ : ℝ)))) *
            (star (lllState B m x) * lllState B m' x) := by ring
        _ = -(star (lllState B m x) * lllState B m' x) := by rw [hexp]; ring
    rw [h2, integral_neg]
  have h2I : (2 : ℂ) * ∫ x : Rn 2, star (lllState B m x) * lllState B m' x = 0 := by
    linear_combination heq_I
  exact (mul_eq_zero.mp h2I).resolve_left (by norm_num)

end BotgeQuantum3Lean.Magnetic
