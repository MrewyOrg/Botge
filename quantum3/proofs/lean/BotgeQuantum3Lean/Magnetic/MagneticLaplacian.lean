/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Dynamics.HardyHydrogen
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Magnetic Momentum, Curvature, Gauge Covariance, and the Aharonov–Bohm Solenoid

Establishes the analytic core of magnetic Schrödinger operators on `ℝⁿ`:

* `magneticMom`: covariant momentum `Π_j^A f(x) = -i ∂_j f(x) - A_j(x) f(x)`.
* `magneticField`: antisymmetric magnetic curvature tensor `B_{jk} = ∂_j A_k - ∂_k A_j`.
* `magneticEnergy`: quadratic-form kinetic energy `∫ ∑_j ‖Π_j^A f(x)‖² dx`.
* `magneticMom_gauge_covariant` and `magneticEnergy_gauge_invariant`: exact `U(1)` gauge
  covariance `Π_j^{A + ∇φ}(e^{iφ} f) = e^{iφ} Π_j^A f` and energy invariance.
* `magneticField_gauge_invariant`: invariance of `B_{jk}` under `C²` gauge shifts.
* `magneticMom_commutator`: `[Π_j^A, Π_k^A] f = i B_{jk} f` on `C²` states.
* `magneticEnergy_zero_eq_laplacian`: agreement with `⟨f, (-Δ) f⟩.re` at `A = 0`.
* `aharonov_bohm_flat` and `aharonov_bohm_circulation`: explicit 2D solenoid vector potential
  with vanishing exterior field `B = 0` on `ℝ² \ {0}` and exact loop circulation `Φ`, contrasted
  with `exact_gauge_circulation_zero` for pure gauges `A = ∇φ`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators SchwartzMap LineDeriv
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

namespace BotgeQuantum3Lean.Magnetic

/-- Covariant magnetic momentum operator `Π_j^A f(x) = -i ∂_j f(x) - A_j(x) f(x)`. -/
def magneticMom {n : ℕ} (A : Rn n → Rn n) (j : Fin n) (f : Rn n → ℂ) (x : Rn n) : ℂ :=
  -Complex.I * fderiv ℝ f x (stdBasisVec n j) - (A x j : ℂ) * f x

/-- Antisymmetric magnetic field tensor `B_{jk}(x) = ∂_j A_k(x) - ∂_k A_j(x)`. -/
def magneticField {n : ℕ} (A : Rn n → Rn n) (j k : Fin n) (x : Rn n) : ℝ :=
  fderiv ℝ (fun y => A y k) x (stdBasisVec n j) -
    fderiv ℝ (fun y => A y j) x (stdBasisVec n k)

/-- Magnetic kinetic energy quadratic form `∫ ∑_j ‖Π_j^A f(x)‖² dx`. -/
def magneticEnergy {n : ℕ} (A : Rn n → Rn n) (f : Rn n → ℂ) : ℝ :=
  ∫ x : Rn n, ∑ j : Fin n, ‖magneticMom A j f x‖ ^ 2

/-- Local `U(1)` gauge transformation `(G_φ f)(x) = e^{i φ(x)} f(x)`. -/
def gaugeTransform {n : ℕ} (φ : Rn n → ℝ) (f : Rn n → ℂ) (x : Rn n) : ℂ :=
  Complex.exp (Complex.I * (φ x : ℂ)) * f x

/-- Gauge-shifted magnetic vector potential `(A + ∇φ)(x)`. -/
def gaugeShift {n : ℕ} (A : Rn n → Rn n) (φ : Rn n → ℝ) (x : Rn n) : Rn n :=
  A x + WithLp.toLp 2 (fun j => fderiv ℝ φ x (stdBasisVec n j))

/-- The 2D Aharonov–Bohm solenoid potential `A_Φ(x) = (Φ / (2π r²)) (-x₁, x₀)`. -/
def abPotential (Φ : ℝ) (x : Rn 2) : Rn 2 :=
  let r2 := (x 0) ^ 2 + (x 1) ^ 2
  WithLp.toLp 2 ![-(Φ / (2 * Real.pi)) * (x 1 / r2), (Φ / (2 * Real.pi)) * (x 0 / r2)]

/-- Circular loop `γ_R(θ) = R (cos θ, sin θ)` around the Aharonov–Bohm solenoid. -/
def abCircle (R : ℝ) (θ : ℝ) : Rn 2 :=
  WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ]

/-- Tangent velocity `γ_R'(θ) = R (-sin θ, cos θ)` of `abCircle R`. -/
def abCircleDeriv (R : ℝ) (θ : ℝ) : Rn 2 :=
  WithLp.toLp 2 ![-R * Real.sin θ, R * Real.cos θ]

/-- Antisymmetry `B_{jk}(x) = -B_{kj}(x)` of the magnetic field tensor. -/
theorem magneticField_skew {n : ℕ} (A : Rn n → Rn n) (j k : Fin n) (x : Rn n) :
    magneticField A j k x = -magneticField A k j x := by
  unfold magneticField; ring

/-- Diagonal vanishing `B_{jj}(x) = 0` of the magnetic field tensor. -/
@[simp]
theorem magneticField_self {n : ℕ} (A : Rn n → Rn n) (j : Fin n) (x : Rn n) :
    magneticField A j j x = 0 := by
  unfold magneticField; ring

/-- Coordinate projection `y ↦ y k` on `Rn n` is a continuous linear map. -/
theorem hasFDerivAt_rnCoord {n : ℕ} (k : Fin n) (x : Rn n) :
    HasFDerivAt (fun y : Rn n => y k) (EuclideanSpace.proj k : Rn n →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj k : Rn n →L[ℝ] ℝ).hasFDerivAt

/-- Chain rule for the `k`-th component of a differentiable vector field `A : Rn n → Rn n`. -/
theorem fderiv_vec_coord {n : ℕ} {A : Rn n → Rn n} {x : Rn n} (k : Fin n) (e : Rn n)
    (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y => A y k) x e = fderiv ℝ A x e k := by
  have hd : HasFDerivAt (fun y => A y k)
      ((EuclideanSpace.proj k : Rn n →L[ℝ] ℝ).comp (fderiv ℝ A x)) x :=
    (EuclideanSpace.proj k : Rn n →L[ℝ] ℝ).hasFDerivAt.comp x hA.hasFDerivAt
  rw [hd.fderiv]; rfl

/-- Exact symmetry of mixed directional derivatives for a `C²` real function on `Rn n`. -/
theorem mixed_fderiv_symm_real {n : ℕ} {φ : Rn n → ℝ} {x : Rn n}
    (hφ : ContDiffAt ℝ 2 φ x) (u v : Rn n) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x u = fderiv ℝ (fun y => fderiv ℝ φ y u) x v := by
  have hd1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym := (hφ.isSymmSndFDerivAt (by norm_num)).eq u v
  have hL : fderiv ℝ (fun y => fderiv ℝ φ y v) x u = fderiv ℝ (fderiv ℝ φ) x u v := by
    have hcomp : HasFDerivAt (fun y => fderiv ℝ φ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd1.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  have hR : fderiv ℝ (fun y => fderiv ℝ φ y u) x v = fderiv ℝ (fderiv ℝ φ) x v u := by
    have hcomp : HasFDerivAt (fun y => fderiv ℝ φ y u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hd1.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  rw [hL, hR, hsym]

/-- Exact symmetry of mixed directional derivatives for a `C²` complex function on `Rn n`. -/
theorem mixed_fderiv_symm_complex {n : ℕ} {f : Rn n → ℂ} {x : Rn n}
    (hf : ContDiffAt ℝ 2 f x) (u v : Rn n) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fun y => fderiv ℝ f y u) x v := by
  have hd1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym := (hf.isSymmSndFDerivAt (by norm_num)).eq u v
  have hL : fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hd1.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  have hR : fderiv ℝ (fun y => fderiv ℝ f y u) x v = fderiv ℝ (fderiv ℝ f) x v u := by
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y u)
        ((ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp x hd1.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  rw [hL, hR, hsym]

/-- Pointwise `U(1)` gauge covariance of the magnetic momentum operator:
`Π_j^{A + ∇φ}(e^{i φ} f)(x) = e^{i φ(x)} Π_j^A f(x)`. -/
theorem magneticMom_gauge_covariant {n : ℕ} (A : Rn n → Rn n) (φ : Rn n → ℝ)
    (j : Fin n) (f : Rn n → ℂ) (x : Rn n)
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    magneticMom (gaugeShift A φ) j (gaugeTransform φ f) x =
      Complex.exp (Complex.I * (φ x : ℂ)) * magneticMom A j f x := by
  have hφc : HasFDerivAt (fun y => Complex.I * (φ y : ℂ))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
        (fderiv ℝ φ x)) x := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt
    have h2 := h1.const_mul Complex.I
    refine h2.congr_fderiv ?_
    ext v; simp [mul_comm]
  have hexp : HasFDerivAt (fun y => Complex.exp (Complex.I * (φ y : ℂ)))
      (Complex.exp (Complex.I * (φ x : ℂ)) •
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
          (fderiv ℝ φ x))) x := by
    have h := (Complex.hasDerivAt_exp (Complex.I * (φ x : ℂ))).comp_hasFDerivAt x hφc
    refine h.congr_fderiv ?_
    ext v; simp
  have hprod : HasFDerivAt (gaugeTransform φ f)
      (Complex.exp (Complex.I * (φ x : ℂ)) • fderiv ℝ f x +
        f x • (Complex.exp (Complex.I * (φ x : ℂ)) •
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
            (fderiv ℝ φ x)))) x := by
    have h := hexp.mul hf.hasFDerivAt
    refine h.congr_fderiv ?_
    ext v; simp [mul_comm]
  unfold magneticMom gaugeShift
  change -Complex.I * fderiv ℝ (gaugeTransform φ f) x (stdBasisVec n j) -
      (((A x j + fderiv ℝ φ x (stdBasisVec n j) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (φ x : ℂ)) * f x)) = _
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_add]
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc -Complex.I * (Complex.exp (Complex.I * (φ x : ℂ)) * fderiv ℝ f x (stdBasisVec n j) +
          f x * (Complex.exp (Complex.I * (φ x : ℂ)) *
            ((fderiv ℝ φ x (stdBasisVec n j) : ℂ) * Complex.I))) -
        ((A x j : ℂ) + (fderiv ℝ φ x (stdBasisVec n j) : ℂ)) *
          (Complex.exp (Complex.I * (φ x : ℂ)) * f x)
      = Complex.exp (Complex.I * (φ x : ℂ)) *
          (-Complex.I * fderiv ℝ f x (stdBasisVec n j) - (A x j : ℂ) * f x +
            (-(Complex.I * Complex.I) - 1) * (fderiv ℝ φ x (stdBasisVec n j) : ℂ) * f x) := by
          ring
    _ = Complex.exp (Complex.I * (φ x : ℂ)) *
          (-Complex.I * fderiv ℝ f x (stdBasisVec n j) - (A x j : ℂ) * f x) := by
          rw [hII]; ring

/-- Pointwise gauge invariance of `‖Π_j^A f(x)‖`. -/
theorem norm_magneticMom_gauge_invariant {n : ℕ} (A : Rn n → Rn n) (φ : Rn n → ℝ)
    (j : Fin n) (f : Rn n → ℂ) (x : Rn n)
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    ‖magneticMom (gaugeShift A φ) j (gaugeTransform φ f) x‖ = ‖magneticMom A j f x‖ := by
  rw [magneticMom_gauge_covariant A φ j f x hφ hf, norm_mul, Complex.norm_exp,
    show (Complex.I * (φ x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]

/-- Global gauge invariance of the magnetic kinetic energy quadratic form. -/
theorem magneticEnergy_gauge_invariant {n : ℕ} (A : Rn n → Rn n) (φ : Rn n → ℝ)
    (f : Rn n → ℂ) (hφ : Differentiable ℝ φ) (hf : Differentiable ℝ f) :
    magneticEnergy (gaugeShift A φ) (gaugeTransform φ f) = magneticEnergy A f := by
  unfold magneticEnergy
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_magneticMom_gauge_invariant A φ j f x (hφ x) (hf x)]

/-- Gauge invariance of the magnetic field tensor `B_{jk}` under any `C²` gauge shift. -/
theorem magneticField_gauge_invariant {n : ℕ} (A : Rn n → Rn n) (φ : Rn n → ℝ)
    (j k : Fin n) (x : Rn n)
    (hA : DifferentiableAt ℝ A x) (hφ : ContDiffAt ℝ 2 φ x) :
    magneticField (gaugeShift A φ) j k x = magneticField A j k x := by
  have hφ_d : ∀ l : Fin n, DifferentiableAt ℝ (fun y => fderiv ℝ φ y (stdBasisVec n l)) x :=
    fun l =>
      ((ContinuousLinearMap.apply ℝ ℝ (stdBasisVec n l)).hasFDerivAt.comp x
        ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt)
        |>.differentiableAt
  have hA_d : ∀ l : Fin n, DifferentiableAt ℝ (fun y => A y l) x := fun l =>
    ((EuclideanSpace.proj l : Rn n →L[ℝ] ℝ).hasFDerivAt.comp x hA.hasFDerivAt).differentiableAt
  have hcoord : ∀ l m : Fin n,
      fderiv ℝ (fun y => gaugeShift A φ y m) x (stdBasisVec n l) =
        fderiv ℝ (fun y => A y m) x (stdBasisVec n l) +
          fderiv ℝ (fun y => fderiv ℝ φ y (stdBasisVec n m)) x (stdBasisVec n l) := fun l m => by
    have heq : (fun y => gaugeShift A φ y m) =
        (fun y => A y m) + (fun y => fderiv ℝ φ y (stdBasisVec n m)) := by
      ext y; simp [gaugeShift]
    rw [heq, fderiv_add (hA_d m) (hφ_d m)]; rfl
  unfold magneticField
  rw [hcoord j k, hcoord k j,
    mixed_fderiv_symm_real hφ (stdBasisVec n j) (stdBasisVec n k)]
  ring

/-- Canonical magnetic momentum commutator `[Π_j^A, Π_k^A] f = i B_{jk} f` on `C²` states. -/
theorem magneticMom_commutator {n : ℕ} (A : Rn n → Rn n) (j k : Fin n) (f : Rn n → ℂ) (x : Rn n)
    (hA : DifferentiableAt ℝ A x) (hf : ContDiffAt ℝ 2 f x) :
    magneticMom A j (magneticMom A k f) x - magneticMom A k (magneticMom A j f) x =
      Complex.I * (magneticField A j k x : ℂ) * f x := by
  have hfd : ∀ l : Fin n, DifferentiableAt ℝ (fun y => fderiv ℝ f y (stdBasisVec n l)) x :=
    fun l =>
      ((ContinuousLinearMap.apply ℝ ℂ (stdBasisVec n l)).hasFDerivAt.comp x
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt)
        |>.differentiableAt
  have hAd : ∀ l : Fin n, DifferentiableAt ℝ (fun y => (A y l : ℂ)) x := fun l =>
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((EuclideanSpace.proj l : Rn n →L[ℝ] ℝ).hasFDerivAt.comp x hA.hasFDerivAt))
      |>.differentiableAt
  have hAdR : ∀ l : Fin n, DifferentiableAt ℝ (fun y => A y l) x := fun l =>
    ((EuclideanSpace.proj l : Rn n →L[ℝ] ℝ).hasFDerivAt.comp x hA.hasFDerivAt).differentiableAt
  have hfd_A : ∀ l m : Fin n,
      fderiv ℝ (fun y => (A y m : ℂ)) x (stdBasisVec n l) =
        (fderiv ℝ (fun y => A y m) x (stdBasisVec n l) : ℂ) := fun l m => by
    have hd : HasFDerivAt (fun y => (A y m : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y => A y m) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hAdR m).hasFDerivAt
    rw [hd.fderiv]; rfl
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hexpand : ∀ l m : Fin n,
      magneticMom A l (magneticMom A m f) x =
        -(fderiv ℝ (fun y => fderiv ℝ f y (stdBasisVec n m)) x (stdBasisVec n l)) +
        Complex.I * (fderiv ℝ (fun y => A y m) x (stdBasisVec n l) : ℂ) * f x +
        Complex.I * (A x m : ℂ) * fderiv ℝ f x (stdBasisVec n l) +
        Complex.I * (A x l : ℂ) * fderiv ℝ f x (stdBasisVec n m) +
        (A x l : ℂ) * (A x m : ℂ) * f x := fun l m => by
    have h1 : fderiv ℝ (fun y => -Complex.I * fderiv ℝ f y (stdBasisVec n m)) x
        (stdBasisVec n l) =
        -Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (stdBasisVec n m)) x (stdBasisVec n l) := by
      have hd := (hfd m).hasFDerivAt.const_mul (-Complex.I)
      rw [hd.fderiv]; rfl
    have h2 : fderiv ℝ (fun y => (A y m : ℂ) * f y) x (stdBasisVec n l) =
        (fderiv ℝ (fun y => A y m) x (stdBasisVec n l) : ℂ) * f x +
          (A x m : ℂ) * fderiv ℝ f x (stdBasisVec n l) := by
      have hd : HasFDerivAt (fun y => (A y m : ℂ) * f y)
          ((A x m : ℂ) • fderiv ℝ f x + f x • fderiv ℝ (fun y => (A y m : ℂ)) x) x :=
        (hAd m).hasFDerivAt.mul hf1.hasFDerivAt
      rw [hd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hfd_A l m]
      ring
    have h3 : fderiv ℝ (magneticMom A m f) x (stdBasisVec n l) =
        -Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (stdBasisVec n m)) x (stdBasisVec n l) -
        ((fderiv ℝ (fun y => A y m) x (stdBasisVec n l) : ℂ) * f x +
          (A x m : ℂ) * fderiv ℝ f x (stdBasisVec n l)) := by
      have hsub : HasFDerivAt (magneticMom A m f)
          (fderiv ℝ (fun y => -Complex.I * fderiv ℝ f y (stdBasisVec n m)) x -
            fderiv ℝ (fun y => (A y m : ℂ) * f y) x) x :=
        ((hfd m).const_mul (-Complex.I)).hasFDerivAt.sub ((hAd m).mul hf1).hasFDerivAt
      rw [hsub.fderiv]
      change fderiv ℝ (fun y => -Complex.I * fderiv ℝ f y (stdBasisVec n m)) x (stdBasisVec n l) -
        fderiv ℝ (fun y => (A y m : ℂ) * f y) x (stdBasisVec n l) = _
      rw [h1, h2]
    unfold magneticMom
    rw [show fderiv ℝ (fun y => -Complex.I * fderiv ℝ f y (stdBasisVec n m) -
        (A y m : ℂ) * f y) x (stdBasisVec n l) =
      fderiv ℝ (magneticMom A m f) x (stdBasisVec n l) from rfl, h3]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc -Complex.I * (-Complex.I *
              fderiv ℝ (fun y => fderiv ℝ f y (stdBasisVec n m)) x (stdBasisVec n l) -
            ((fderiv ℝ (fun y => A y m) x (stdBasisVec n l) : ℂ) * f x +
              (A x m : ℂ) * fderiv ℝ f x (stdBasisVec n l))) -
          (A x l : ℂ) * (-Complex.I * fderiv ℝ f x (stdBasisVec n m) - (A x m : ℂ) * f x)
        = (Complex.I * Complex.I) *
            fderiv ℝ (fun y => fderiv ℝ f y (stdBasisVec n m)) x (stdBasisVec n l) +
          Complex.I * (fderiv ℝ (fun y => A y m) x (stdBasisVec n l) : ℂ) * f x +
          Complex.I * (A x m : ℂ) * fderiv ℝ f x (stdBasisVec n l) +
          Complex.I * (A x l : ℂ) * fderiv ℝ f x (stdBasisVec n m) +
          (A x l : ℂ) * (A x m : ℂ) * f x := by ring
      _ = _ := by rw [hII]; ring
  rw [hexpand j k, hexpand k j,
    mixed_fderiv_symm_complex hf (stdBasisVec n j) (stdBasisVec n k)]
  unfold magneticField
  push_cast
  ring

/-- At zero vector potential `A = 0`, the magnetic kinetic energy agrees with the free
Laplacian quadratic form `Re⟨f, (-Δ) f⟩` for every Schwartz state `f`. -/
theorem magneticEnergy_zero_eq_laplacian {n : ℕ} (f : 𝓢(Rn n, ℂ)) :
    magneticEnergy (fun _ => 0) f =
      (⟪f.toLp 2 volume,
        freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re := by
  rw [← sum_lineDeriv_norm_sq_eq_laplacian_re n f]
  unfold magneticEnergy
  have hint : ∀ j : Fin n,
      Integrable (fun x : Rn n => ‖(∂_{stdBasisVec n j} f) x‖ ^ 2) volume := fun j => by
    have hmem := (∂_{stdBasisVec n j} f).memLp 2 volume
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
  rw [← integral_finsetSum Finset.univ (fun j _ => hint j)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [magneticMom, PiLp.zero_apply, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul,
    norm_neg, Complex.norm_I, one_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- The 2D Aharonov–Bohm solenoid potential is curl-free (`B = 0`) everywhere on `ℝ² \ {0}`. -/
theorem aharonov_bohm_flat (Φ : ℝ) (x : Rn 2) (hx : x ≠ 0) :
    magneticField (abPotential Φ) 0 1 x = 0 := by
  have hr2 : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by
    intro h0
    apply hx
    ext j
    fin_cases j
    · change x 0 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · change x 1 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hp0 := (hasFDerivAt_rnCoord (0 : Fin 2) x)
  have hp1 := (hasFDerivAt_rnCoord (1 : Fin 2) x)
  have hr2d : HasFDerivAt (fun y : Rn 2 => (y 0) ^ 2 + (y 1) ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
        (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ)) x := by
    have h0 := hp0.pow 2
    have h1 := hp1.pow 2
    have hadd := HasFDerivAt.add h0 h1
    refine hadd.congr_fderiv ?_
    ext v; simp [pow_one]
  have hinv_r2 : HasFDerivAt (fun y : Rn 2 => ((y 0) ^ 2 + (y 1) ^ 2)⁻¹)
      ((-(((x 0) ^ 2 + (x 1) ^ 2) ^ 2)⁻¹) •
        ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
          (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ))) x := by
    have h := (hasDerivAt_inv hr2).comp_hasFDerivAt x hr2d
    refine h.congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hA1 : fderiv ℝ (fun y : Rn 2 => abPotential Φ y 1) x (stdBasisVec 2 0) =
      (Φ / (2 * Real.pi)) * (((x 1) ^ 2 - (x 0) ^ 2) / ((x 0) ^ 2 + (x 1) ^ 2) ^ 2) := by
    have hd : HasFDerivAt
        (fun y : Rn 2 => (Φ / (2 * Real.pi)) * (y 0 * ((y 0) ^ 2 + (y 1) ^ 2)⁻¹)) _ x :=
      (hp0.mul hinv_r2).const_mul (Φ / (2 * Real.pi))
    have heq : (fun y : Rn 2 => abPotential Φ y 1) =
        fun y : Rn 2 => (Φ / (2 * Real.pi)) * (y 0 * ((y 0) ^ 2 + (y 1) ^ 2)⁻¹) := by
      ext y; simp [abPotential, div_eq_mul_inv]
    rw [heq, hd.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul]
    change (Φ / (2 * Real.pi)) *
      (x 0 * (-(((x 0) ^ 2 + (x 1) ^ 2) ^ 2)⁻¹ *
        (2 * x 0 * stdBasisVec 2 0 0 + 2 * x 1 * stdBasisVec 2 0 1)) +
        ((x 0) ^ 2 + (x 1) ^ 2)⁻¹ * stdBasisVec 2 0 0) = _
    have hs0 : stdBasisVec 2 0 0 = 1 := by simp [stdBasisVec]
    have hs1 : stdBasisVec 2 0 1 = 0 := by simp [stdBasisVec]
    rw [hs0, hs1]; field_simp [hr2]; ring
  have hA0 : fderiv ℝ (fun y : Rn 2 => abPotential Φ y 0) x (stdBasisVec 2 1) =
      (Φ / (2 * Real.pi)) * (((x 1) ^ 2 - (x 0) ^ 2) / ((x 0) ^ 2 + (x 1) ^ 2) ^ 2) := by
    have hd : HasFDerivAt
        (fun y : Rn 2 => -(Φ / (2 * Real.pi)) * (y 1 * ((y 0) ^ 2 + (y 1) ^ 2)⁻¹)) _ x :=
      (hp1.mul hinv_r2).const_mul (-(Φ / (2 * Real.pi)))
    have heq : (fun y : Rn 2 => abPotential Φ y 0) =
        fun y : Rn 2 => -(Φ / (2 * Real.pi)) * (y 1 * ((y 0) ^ 2 + (y 1) ^ 2)⁻¹) := by
      ext y; simp [abPotential, div_eq_mul_inv]
    rw [heq, hd.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul]
    change -(Φ / (2 * Real.pi)) *
      (x 1 * (-(((x 0) ^ 2 + (x 1) ^ 2) ^ 2)⁻¹ *
        (2 * x 0 * stdBasisVec 2 1 0 + 2 * x 1 * stdBasisVec 2 1 1)) +
        ((x 0) ^ 2 + (x 1) ^ 2)⁻¹ * stdBasisVec 2 1 1) = _
    have hs0 : stdBasisVec 2 1 0 = 0 := by simp [stdBasisVec]
    have hs1 : stdBasisVec 2 1 1 = 1 := by simp [stdBasisVec]
    rw [hs0, hs1]; field_simp [hr2]; ring
  unfold magneticField
  rw [hA1, hA0, sub_self]

/-- Exact Aharonov–Bohm circulation `∮_{γ_R} A_Φ · dγ = Φ` for every radius `R > 0`. -/
theorem aharonov_bohm_circulation (Φ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪abPotential Φ (abCircle R θ), abCircleDeriv R θ⟫_ℝ = Φ := by
  have hint : (fun θ : ℝ => ⟪abPotential Φ (abCircle R θ), abCircleDeriv R θ⟫_ℝ) =
      fun _ => Φ / (2 * Real.pi) := by
    ext θ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [abPotential, abCircle, abCircleDeriv, PiLp.toLp_apply, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    have htrig : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
      calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
          = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = R ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = R ^ 2 := mul_one _
    rw [htrig]
    have hR2 : R ^ 2 ≠ 0 := by positivity
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hR2, hpi]
    rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_pos.ne']

/-- Pure-gauge vector potentials `A = ∇φ` always have zero circulation around any closed `C¹`
loop `γ : ℝ → Rn n` with `γ(b) = γ(a)`. -/
theorem exact_gauge_circulation_zero {n : ℕ} (φ : Rn n → ℝ) (γ γ' : ℝ → Rn n) {a b : ℝ}
    (hφ : Differentiable ℝ φ)
    (hγ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn (fun t => fderiv ℝ φ (γ t) (γ' t)) (Set.uIcc a b))
    (hclosed : γ b = γ a) :
    ∫ t in a..b, fderiv ℝ φ (γ t) (γ' t) = 0 := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ t) (γ' t)) t := fun t ht =>
    (hφ (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hγ'_cont.intervalIntegrable,
    hclosed, sub_self]

end BotgeQuantum3Lean.Magnetic
