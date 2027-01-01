/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import BotgeAnalysis2Lean.Core.Complexification

/-!
# Perturbed Hodge–Dirac Operators and AKM Bisectorial Resolvents (Part V, Frontier 5.4a)

For complex Hilbert spaces `H₀, H₁`, a closed densely defined operator `T : H₀ →ₗ.[ℂ] H₁`, and a
bounded uniformly accretive operator `B : H₁ →L[ℂ] H₁` (`κ ‖v‖² ≤ Re ⟪v, B v⟫_ℂ`, `‖B‖ ≤ M`),
this module develops the Axelsson–Keith–McIntosh (AKM) first-order framework for the perturbed
Hodge–Dirac operator `Π_B = [[0, T† B], [T, 0]]`:

* `AKMData H₀ H₁`: bundled data `(T, B, κ, M)` with dual `AKMData.adjoint` replacing `B` by `B*`.
* `akm_B_invertible`: uniform accretivity yields `B : H₁ ≃L[ℂ] H₁` with `‖B⁻¹‖ ≤ κ⁻¹`.
* `akm_hodge_splitting`: exact topological Hodge splittings
  `H₀ = ker(T) ⊕ cl(R(T† B))` (orthogonal, since `B` is invertible) and
  `H₁ = ker(T† B) ⊕ cl(R(T))` (bounded projection `P`, `‖P‖ ≤ M / κ`).
* Sectorial Lax–Milgram resolvents on `H₀`:
  - `secRes0`: `(I + z T† B T)⁻¹ : H₀ →L[ℂ] H₀` on every sector `c ‖z‖ ≤ Re(z) κ - |Im(z)| M`.
  - `P0 t := (I + t² T† B T)⁻¹`, `Q0 t := t T P0 t`, `P0Div t := t P0 t T†`,
    `Q1 t := P0Div t ∘ B`, `P1 t := I - Q0 t ∘ Q1 t`, and `psi0 t := P0 t ∘ (I - P0 t)`.
* `bisectorialRes t`: exact bounded inverse `(I - i t Π_B)⁻¹ = [[P0 t, i Q1 t], [i Q0 t, P1 t]]`
  on `WithLp 2 (H₀ × H₁)` with uniform operator-norm bound independent of `t : ℝ`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace
open Filter Topology Submodule BotgeAnalysis2Lean.Core

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: AKM operator data and uniform invertibility of `B` -/

/-- Abstract AKM perturbed Hodge–Dirac data: a closed densely defined operator `T : H₀ →ₗ.[ℂ] H₁`
and a bounded uniformly accretive coefficient `B : H₁ →L[ℂ] H₁`. -/
structure AKMData (H₀ H₁ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] where
  /-- Closed densely defined first-order operator `T : H₀ →ₗ.[ℂ] H₁`. -/
  T : H₀ →ₗ.[ℂ] H₁
  /-- Density of `dom(T)` in `H₀`. -/
  hT_dense : Dense (T.domain : Set H₀)
  /-- Closedness of `T`. -/
  hT_closed : T.IsClosed
  /-- Bounded multiplier / coefficient operator `B : H₁ →L[ℂ] H₁`. -/
  B : H₁ →L[ℂ] H₁
  /-- Accretivity constant `κ > 0`. -/
  κ : ℝ
  /-- Operator-norm bound `M ≥ κ`. -/
  M : ℝ
  /-- Strict positivity of `κ`. -/
  hκ : 0 < κ
  /-- Ordering `κ ≤ M`. -/
  hM : κ ≤ M
  /-- Uniform accretivity `κ ‖v‖² ≤ Re ⟪v, B v⟫_ℂ`. -/
  hacc : ∀ v : H₁, κ * ‖v‖ ^ 2 ≤ (⟪v, B v⟫_ℂ).re
  /-- Uniform operator-norm bound `‖B‖ ≤ M`. -/
  hB_norm : ‖B‖ ≤ M

namespace AKMData

variable {H₀ H₁ : Type*}
variable [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable (D : AKMData H₀ H₁)

/-- `M` is strictly positive. -/
theorem hM_pos : 0 < D.M := lt_of_lt_of_le D.hκ D.hM

/-- Dual AKM data `(T, B*, κ, M)` with the same accretivity and norm constants. -/
def adjoint : AKMData H₀ H₁ where
  T := D.T
  hT_dense := D.hT_dense
  hT_closed := D.hT_closed
  B := D.B.adjoint
  κ := D.κ
  M := D.M
  hκ := D.hκ
  hM := D.hM
  hacc := fun v => by
    have h := D.hacc v
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]
    exact h
  hB_norm := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact D.hB_norm

/-- Real scalar multiplication on a complex vector space agrees with casting to `ℂ`. -/
private theorem rsmul_eq_csmul {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (r : ℝ) (x : X) : r • x = (r : ℂ) • x :=
  (algebraMap_smul ℂ r x).symm

/-- Real part of `⟪x, x⟫_ℂ` equals `‖x‖ ^ 2`. -/
private theorem re_inner_self_eq_norm_sq {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] (x : X) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- Upgrade a `ℝ`-linear map `f : H₀ →L[ℝ] H₁` satisfying `f (I • x) = I • f x` to `H₀ →L[ℂ] H₁`. -/
def clmOfReal {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (f : X →L[ℝ] Y) (hI : ∀ x : X, f (Complex.I • x) = Complex.I • f x) : X →L[ℂ] Y :=
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun z x => by
      have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      rw [hz, add_smul, mul_smul, f.map_add,
        ← rsmul_eq_csmul z.re x, ← rsmul_eq_csmul z.im (Complex.I • x),
        f.map_smul, f.map_smul, hI x]
      change z.re • f x + z.im • (Complex.I • f x) =
        ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • f x
      rw [add_smul, mul_smul, rsmul_eq_csmul z.re (f x), rsmul_eq_csmul z.im (Complex.I • f x)]
    cont := f.continuous }

/-- Real-bilinear helper `x, y ↦ Re ⟪y, B x⟫_ℂ` on `RealView H₁`. -/
private def accBilin (D : AKMData H₀ H₁) : RealView H₁ →L[ℝ] RealView H₁ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x =>
        { toFun := fun y => (⟪y.val, D.B x.val⟫_ℂ).re
          map_add' := fun y₁ y₂ => by
            change (⟪y₁.val + y₂.val, D.B x.val⟫_ℂ).re = _
            rw [inner_add_left, Complex.add_re]
          map_smul' := fun r y => by
            change (⟪(r : ℂ) • y.val, D.B x.val⟫_ℂ).re = r * (⟪y.val, D.B x.val⟫_ℂ).re
            rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul] }
      map_add' := fun x₁ x₂ => by
        ext y
        change (⟪y.val, D.B (x₁.val + x₂.val)⟫_ℂ).re =
          (⟪y.val, D.B x₁.val⟫_ℂ).re + (⟪y.val, D.B x₂.val⟫_ℂ).re
        rw [map_add, inner_add_right, Complex.add_re]
      map_smul' := fun r x => by
        ext y
        change (⟪y.val, D.B ((r : ℂ) • x.val)⟫_ℂ).re = r * (⟪y.val, D.B x.val⟫_ℂ).re
        rw [map_smul, inner_smul_right, Complex.re_ofReal_mul] }
    D.M
    (fun x y => by
      calc |(⟪y.val, D.B x.val⟫_ℂ).re|
          ≤ ‖y.val‖ * ‖D.B x.val‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖y.val‖ * (D.M * ‖x.val‖) := mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm D.B x.val).trans
              (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg _))) (norm_nonneg _)
        _ = D.M * ‖x‖ * ‖y‖ := by simp [RealView.norm_val]; ring)

/-- Uniform accretivity implies `B` is invertible on `H₁` with `‖B⁻¹‖ ≤ κ⁻¹`. -/
theorem akm_B_invertible :
    ∃ Binv : H₁ →L[ℂ] H₁, Binv.comp D.B = ContinuousLinearMap.id ℂ H₁ ∧
      D.B.comp Binv = ContinuousLinearMap.id ℂ H₁ ∧ ‖Binv‖ ≤ D.κ⁻¹ := by
  let b := accBilin D
  have hcoerc : IsCoercive b := ⟨D.κ, D.hκ, fun x => by
    change D.κ * ‖x‖ * ‖x‖ ≤ (⟪x.val, D.B x.val⟫_ℂ).re
    rw [mul_assoc, ← sq, RealView.norm_val]; exact D.hacc x.val⟩
  let e : RealView H₁ ≃L[ℝ] RealView H₁ := hcoerc.continuousLinearEquivOfBilin
  have he_eq : ∀ x : RealView H₁, (e x).val = D.B x.val := fun x => by
    apply ext_inner_left ℂ; intro y
    have hre : ∀ z : H₁, (⟪z, (e x).val⟫_ℂ).re = (⟪z, D.B x.val⟫_ℂ).re := fun z => by
      have h := hcoerc.continuousLinearEquivOfBilin_apply x ⟨z⟩
      change (⟪(e x).val, z⟫_ℂ).re = (⟪z, D.B x.val⟫_ℂ).re at h
      exact (inner_re_symm (𝕜 := ℂ) z (e x).val).trans h
    have him : (⟪y, (e x).val⟫_ℂ).im = (⟪y, D.B x.val⟫_ℂ).im := by
      have h := hre (Complex.I • y)
      rw [inner_smul_left, inner_smul_left, Complex.conj_I] at h
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        zero_mul, neg_zero, zero_sub] at h
      linarith
    exact Complex.ext (hre y) him
  have hfR_bound : ∀ y : H₁, ‖(e.symm ⟨y⟩).val‖ ≤ D.κ⁻¹ * ‖y‖ := fun y => by
    set x := (e.symm ⟨y⟩).val
    have hBx : D.B x = y := by rw [← he_eq (e.symm ⟨y⟩), e.apply_symm_apply]
    have hlo : D.κ * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
      calc D.κ * ‖x‖ ^ 2 ≤ (⟪x, D.B x⟫_ℂ).re := D.hacc x
        _ = (⟪x, y⟫_ℂ).re := by rw [hBx]
        _ ≤ ‖x‖ * ‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    by_cases hx : ‖x‖ = 0
    · rw [hx]; exact mul_nonneg (inv_nonneg.mpr D.hκ.le) (norm_nonneg y)
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      exact (le_inv_mul_iff₀ D.hκ).mpr (by nlinarith)
  let fR : H₁ →L[ℝ] H₁ :=
    LinearMap.mkContinuous
      { toFun := fun y => (e.symm ⟨y⟩).val
        map_add' := fun y₁ y₂ => congrArg RealView.val (e.symm.map_add ⟨y₁⟩ ⟨y₂⟩)
        map_smul' := fun r y =>
          (congrArg RealView.val (e.symm.map_smul r ⟨y⟩)).trans (rsmul_eq_csmul r _).symm }
      D.κ⁻¹ hfR_bound
  have hfI : ∀ y : H₁, fR (Complex.I • y) = Complex.I • fR y := fun y => by
    have h1 : D.B (fR (Complex.I • y)) = Complex.I • y := by
      change D.B (e.symm ⟨Complex.I • y⟩).val = _; rw [← he_eq, e.apply_symm_apply]
    have h2 : D.B (Complex.I • fR y) = Complex.I • y := by
      rw [map_smul]; congr 1; change D.B (e.symm ⟨y⟩).val = y; rw [← he_eq, e.apply_symm_apply]
    have hsub : D.B (fR (Complex.I • y) - Complex.I • fR y) = 0 := by
      rw [map_sub, h1, h2, sub_self]
    have h0 : ‖fR (Complex.I • y) - Complex.I • fR y‖ ^ 2 ≤ 0 := by
      have h := D.hacc (fR (Complex.I • y) - Complex.I • fR y)
      rw [hsub, inner_zero_right, Complex.zero_re] at h; nlinarith [D.hκ]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [norm_nonneg (fR (Complex.I • y) - Complex.I • fR y)]))
  refine ⟨clmOfReal fR hfI, ?_, ?_,
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr D.hκ.le) hfR_bound⟩
  · ext x
    have heq : (⟨D.B x⟩ : RealView H₁) = e ⟨x⟩ := RealView.ext (he_eq ⟨x⟩).symm
    change (e.symm ⟨D.B x⟩).val = x; rw [heq, e.symm_apply_apply]
  · ext y; change D.B (e.symm ⟨y⟩).val = y; rw [← he_eq, e.apply_symm_apply]

/-! ### Part 2: Complete graph space of `T` -/

/-- Domain `dom(T)` with the complete real graph inner product
`Re ⟪u, v⟫_ℂ + Re ⟪T u, T v⟫_ℂ`. -/
@[ext]
structure GraphDom where
  /-- Underlying vector in `H₀`. -/
  val : H₀
  /-- Membership proof `val ∈ dom(T)`. -/
  mem : val ∈ D.T.domain

namespace GraphDom

variable {D}

instance : Zero D.GraphDom := ⟨⟨0, D.T.domain.zero_mem⟩⟩
instance : Add D.GraphDom := ⟨fun u v => ⟨u.val + v.val, D.T.domain.add_mem u.mem v.mem⟩⟩
instance : Neg D.GraphDom := ⟨fun u => ⟨-u.val, D.T.domain.neg_mem u.mem⟩⟩
instance : Sub D.GraphDom := ⟨fun u v => ⟨u.val - v.val, D.T.domain.sub_mem u.mem v.mem⟩⟩
instance : SMul ℝ D.GraphDom := ⟨fun r u => ⟨r • u.val, by
  rw [rsmul_eq_csmul r u.val]; exact D.T.domain.smul_mem (r : ℂ) u.mem⟩⟩
instance : SMul ℂ D.GraphDom := ⟨fun z u => ⟨z • u.val, D.T.domain.smul_mem z u.mem⟩⟩

/-- Image `T u ∈ H₁`. -/
def apply (u : D.GraphDom) : H₁ := D.T ⟨u.val, u.mem⟩

@[simp] theorem apply_zero : (0 : D.GraphDom).apply = 0 := by
  change D.T ⟨0, D.T.domain.zero_mem⟩ = 0; exact map_zero D.T.toFun
@[simp] theorem apply_add (u v : D.GraphDom) : (u + v).apply = u.apply + v.apply :=
  D.T.toFun.map_add ⟨u.val, u.mem⟩ ⟨v.val, v.mem⟩
@[simp] theorem apply_neg (u : D.GraphDom) : (-u).apply = -u.apply :=
  D.T.toFun.map_neg ⟨u.val, u.mem⟩
@[simp] theorem apply_sub (u v : D.GraphDom) : (u - v).apply = u.apply - v.apply :=
  D.T.toFun.map_sub ⟨u.val, u.mem⟩ ⟨v.val, v.mem⟩
@[simp] theorem apply_smul_complex (z : ℂ) (u : D.GraphDom) : (z • u).apply = z • u.apply :=
  D.T.toFun.map_smul z ⟨u.val, u.mem⟩
@[simp] theorem apply_smul_real (r : ℝ) (u : D.GraphDom) : (r • u).apply = r • u.apply := by
  have : r • u = (r : ℂ) • u := GraphDom.ext (rsmul_eq_csmul r u.val)
  rw [this, apply_smul_complex, rsmul_eq_csmul]

instance : AddCommGroup D.GraphDom where
  nsmul k u := ⟨k • u.val, by
    rw [← Nat.cast_smul_eq_nsmul ℂ k u.val]; exact D.T.domain.smul_mem (k : ℂ) u.mem⟩
  zsmul k u := ⟨k • u.val, by
    rw [← Int.cast_smul_eq_zsmul ℂ k u.val]; exact D.T.domain.smul_mem (k : ℂ) u.mem⟩
  add_assoc _ _ _ := GraphDom.ext (add_assoc _ _ _)
  zero_add _ := GraphDom.ext (zero_add _)
  add_zero _ := GraphDom.ext (add_zero _)
  add_comm _ _ := GraphDom.ext (add_comm _ _)
  neg_add_cancel _ := GraphDom.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := GraphDom.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := GraphDom.ext (zero_nsmul _)
  nsmul_succ _ _ := GraphDom.ext (succ_nsmul _ _)
  zsmul_zero' _ := GraphDom.ext (zero_zsmul _)
  zsmul_succ' k a := GraphDom.ext (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := GraphDom.ext (SubNegMonoid.zsmul_neg' k a.val)

instance : Module ℝ D.GraphDom where
  one_smul _ := GraphDom.ext (one_smul ℝ _)
  mul_smul _ _ _ := GraphDom.ext (mul_smul _ _ _)
  smul_zero _ := GraphDom.ext (smul_zero _)
  smul_add _ _ _ := GraphDom.ext (smul_add _ _ _)
  add_smul _ _ _ := GraphDom.ext (add_smul _ _ _)
  zero_smul _ := GraphDom.ext (zero_smul ℝ _)

/-- Additive embedding `u ↦ (u, T u)` into `WithLp 2 (H₀ × H₁)`. -/
def toLpAddHom (D : AKMData H₀ H₁) : D.GraphDom →+ WithLp 2 (H₀ × H₁) where
  toFun u := WithLp.toLp 2 (u.val, u.apply)
  map_zero' := WithLp.ofLp_injective 2 (Prod.ext rfl apply_zero)
  map_add' u v := WithLp.ofLp_injective 2 (Prod.ext rfl (apply_add u v))

theorem toLpAddHom_injective : Function.Injective (toLpAddHom D) := fun _ _ h =>
  GraphDom.ext (congrArg Prod.fst (congrArg WithLp.ofLp h))

instance : NormedAddCommGroup D.GraphDom :=
  NormedAddCommGroup.induced D.GraphDom (WithLp 2 (H₀ × H₁))
    (toLpAddHom D) (toLpAddHom_injective)

theorem norm_sq_eq (u : D.GraphDom) : ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.apply‖ ^ 2 := by
  change ‖toLpAddHom D u‖ ^ 2 = _; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

instance : NormedSpace ℝ D.GraphDom where
  norm_smul_le r u := by
    have h1 : ‖r • u‖ ^ 2 = (‖r‖ * ‖u‖) ^ 2 := by
      rw [norm_sq_eq, mul_pow, norm_sq_eq, apply_smul_real,
        show (r • u).val = r • u.val from rfl, norm_smul, norm_smul]; ring
    exact le_of_sq_le_sq h1.le (mul_nonneg (norm_nonneg r) (norm_nonneg u))

instance : Inner ℝ D.GraphDom where
  inner u v := (⟪u.val, v.val⟫_ℂ).re + (⟪u.apply, v.apply⟫_ℂ).re

instance : InnerProductSpace ℝ D.GraphDom where
  norm_sq_eq_re_inner u := by
    change ‖u‖ ^ 2 = (⟪u.val, u.val⟫_ℂ).re + (⟪u.apply, u.apply⟫_ℂ).re
    rw [norm_sq_eq, re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq]
  conj_inner_symm u v := by
    change (⟪v.val, u.val⟫_ℂ).re + (⟪v.apply, u.apply⟫_ℂ).re =
      (⟪u.val, v.val⟫_ℂ).re + (⟪u.apply, v.apply⟫_ℂ).re
    have h1 : (⟪v.val, u.val⟫_ℂ).re = (⟪u.val, v.val⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    have h2 : (⟪v.apply, u.apply⟫_ℂ).re = (⟪u.apply, v.apply⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [h1, h2]
  add_left u v w := by
    change (⟪u.val + v.val, w.val⟫_ℂ).re + (⟪(u + v).apply, w.apply⟫_ℂ).re =
      ((⟪u.val, w.val⟫_ℂ).re + (⟪u.apply, w.apply⟫_ℂ).re) +
      ((⟪v.val, w.val⟫_ℂ).re + (⟪v.apply, w.apply⟫_ℂ).re)
    rw [apply_add, inner_add_left, inner_add_left, Complex.add_re, Complex.add_re]; ring
  smul_left u v r := by
    change (⟪r • u.val, v.val⟫_ℂ).re + (⟪(r • u).apply, v.apply⟫_ℂ).re =
      r * ((⟪u.val, v.val⟫_ℂ).re + (⟪u.apply, v.apply⟫_ℂ).re)
    rw [apply_smul_real, rsmul_eq_csmul r u.val, rsmul_eq_csmul r u.apply,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring

theorem norm_val_le (u : D.GraphDom) : ‖u.val‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq]; nlinarith [sq_nonneg ‖u.apply‖]) (norm_nonneg u)

theorem norm_apply_le (u : D.GraphDom) : ‖u.apply‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq]; nlinarith [sq_nonneg ‖u.val‖]) (norm_nonneg u)

/-- Completeness of `GraphDom` follows directly from closedness of `T`. -/
instance : CompleteSpace D.GraphDom := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc0 : CauchySeq (fun k => (u k).val) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (f := GraphDom.val) fun a b => by
      have : a.val - b.val = (a - b).val := rfl
      rw [dist_eq_norm, dist_eq_norm, this, NNReal.coe_one, one_mul]
      exact norm_val_le (a - b)).uniformContinuous.comp_cauchySeq hu
  have hc1 : CauchySeq (fun k => (u k).apply) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (f := GraphDom.apply) fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← apply_sub, NNReal.coe_one, one_mul]
      exact norm_apply_le (a - b)).uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc0
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc1
  have hmem_graph : (x, y) ∈ D.T.graph :=
    D.hT_closed.mem_of_tendsto (hx.prodMk_nhds hy)
      (Filter.Eventually.of_forall fun k =>
        (LinearPMap.mem_graph_iff D.T).mpr ⟨⟨(u k).val, (u k).mem⟩, rfl, rfl⟩)
  rw [LinearPMap.mem_graph_iff] at hmem_graph
  obtain ⟨⟨z, hz⟩, hzx, hzy⟩ := hmem_graph
  have hxd : x ∈ D.T.domain := (show z = x from hzx) ▸ hz
  have hTx : D.T ⟨x, hxd⟩ = y := by
    have : (⟨x, hxd⟩ : D.T.domain) = ⟨z, hz⟩ := Subtype.ext hzx.symm
    rw [this]; exact hzy
  refine ⟨⟨x, hxd⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsq : Tendsto (fun k => ‖(u k).val - x‖ ^ 2 + ‖(u k).apply - y‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hx).pow 2).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hy).pow 2)
  have hsqrt : Tendsto (fun k => Real.sqrt (‖(u k).val - x‖ ^ 2 + ‖(u k).apply - y‖ ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
  refine hsqrt.congr fun k => ?_
  rw [show ‖u k - ⟨x, hxd⟩‖ = Real.sqrt (‖u k - ⟨x, hxd⟩‖ ^ 2) from
    (Real.sqrt_sq (norm_nonneg _)).symm, norm_sq_eq]
  have happ : (u k - ⟨x, hxd⟩).apply = (u k).apply - y := by
    rw [apply_sub]; change (u k).apply - D.T ⟨x, hxd⟩ = (u k).apply - y; rw [hTx]
  rw [happ]; rfl

end GraphDom

/-! ### Part 3: Sectorial Lax–Milgram resolvents on `H₀` and `H₁` -/

/-- Shared real-bilinear form `u, w ↦ Re (⟪w, u⟫_ℂ + z ⟪T w, B T u⟫_ℂ)` on `GraphDom`. -/
private def secForm (D : AKMData H₀ H₁) (z : ℂ) :
    D.GraphDom →L[ℝ] D.GraphDom →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun w => (⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ).re
          map_add' := fun w₁ w₂ => by
            change (⟪w₁.val + w₂.val, u.val⟫_ℂ +
              z * ⟪(w₁ + w₂).apply, D.B u.apply⟫_ℂ).re =
              (⟪w₁.val, u.val⟫_ℂ + z * ⟪w₁.apply, D.B u.apply⟫_ℂ).re +
              (⟪w₂.val, u.val⟫_ℂ + z * ⟪w₂.apply, D.B u.apply⟫_ℂ).re
            rw [GraphDom.apply_add, inner_add_left, inner_add_left, mul_add]
            simp only [Complex.add_re]; ring
          map_smul' := fun r w => by
            change (⟪r • w.val, u.val⟫_ℂ + z * ⟪(r • w).apply, D.B u.apply⟫_ℂ).re =
              r * (⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ).re
            rw [GraphDom.apply_smul_real, rsmul_eq_csmul r w.val, rsmul_eq_csmul r w.apply,
              inner_smul_left, inner_smul_left, Complex.conj_ofReal,
              show (r : ℂ) * ⟪w.val, u.val⟫_ℂ + z * ((r : ℂ) * ⟪w.apply, D.B u.apply⟫_ℂ) =
                (r : ℂ) * (⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ) by ring,
              Complex.re_ofReal_mul] }
      map_add' := fun u₁ u₂ => by
        ext w
        change (⟪w.val, u₁.val + u₂.val⟫_ℂ +
          z * ⟪w.apply, D.B (u₁ + u₂).apply⟫_ℂ).re =
          (⟪w.val, u₁.val⟫_ℂ + z * ⟪w.apply, D.B u₁.apply⟫_ℂ).re +
          (⟪w.val, u₂.val⟫_ℂ + z * ⟪w.apply, D.B u₂.apply⟫_ℂ).re
        rw [GraphDom.apply_add, map_add, inner_add_right, inner_add_right, mul_add]
        simp only [Complex.add_re]; ring
      map_smul' := fun r u => by
        ext w
        change (⟪w.val, r • u.val⟫_ℂ + z * ⟪w.apply, D.B (r • u).apply⟫_ℂ).re =
          r * (⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ).re
        rw [GraphDom.apply_smul_real, rsmul_eq_csmul r u.val, rsmul_eq_csmul r u.apply,
          map_smul, inner_smul_right, inner_smul_right,
          show (r : ℂ) * ⟪w.val, u.val⟫_ℂ + z * ((r : ℂ) * ⟪w.apply, D.B u.apply⟫_ℂ) =
            (r : ℂ) * (⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ) by ring,
          Complex.re_ofReal_mul] }
    (1 + ‖z‖ * D.M)
    (fun u w => by
      calc |(⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ).re|
          ≤ ‖⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖⟪w.val, u.val⟫_ℂ‖ + ‖z * ⟪w.apply, D.B u.apply⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖w.val‖ * ‖u.val‖ + ‖z‖ * (‖w.apply‖ * (D.M * ‖u.apply‖)) := by
            refine add_le_add (norm_inner_le_norm _ _) ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm D.B _).trans
                  (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg _)))
                (norm_nonneg _))) (norm_nonneg _)
        _ ≤ ‖w‖ * ‖u‖ + ‖z‖ * (‖w‖ * (D.M * ‖u‖)) := add_le_add
            (mul_le_mul (GraphDom.norm_val_le w) (GraphDom.norm_val_le u)
              (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (GraphDom.norm_apply_le w)
                (mul_le_mul_of_nonneg_left (GraphDom.norm_apply_le u) D.hM_pos.le)
                (mul_nonneg D.hM_pos.le (norm_nonneg _)) (norm_nonneg _))
              (norm_nonneg _))
        _ = (1 + ‖z‖ * D.M) * ‖u‖ * ‖w‖ := by ring)

/-- Generic Lax–Milgram solver for `(I + z T† B T) u = φ` on `GraphDom`. -/
private theorem exists_unique_secForm (z : ℂ) (hz0 : z ≠ 0) {cs : ℝ} (hcs : 0 < cs)
    (hsec : cs * ‖z‖ ≤ z.re * D.κ - |z.im| * D.M)
    (φ : D.GraphDom →L[ℝ] ℝ) (ψ : D.GraphDom → ℂ)
    (hre_ψ : ∀ w, (ψ w).re = φ w)
    (hI_ψ : ∀ w, ψ (Complex.I • w) = -Complex.I * ψ w) :
    ∃! u : D.GraphDom, ∀ w : D.GraphDom,
      ⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ = ψ w := by
  have hz_re_nn : 0 ≤ z.re := by
    have : 0 ≤ |z.im| * D.M := mul_nonneg (abs_nonneg _) D.hM_pos.le
    have : 0 ≤ cs * ‖z‖ := mul_nonneg hcs.le (norm_nonneg z)
    nlinarith [D.hκ]
  have hcoerc_lb : ∀ u : D.GraphDom,
      ‖u.val‖ ^ 2 + cs * ‖z‖ * ‖u.apply‖ ^ 2 ≤ secForm D z u u := fun u => by
    change _ ≤ (⟪u.val, u.val⟫_ℂ + z * ⟪u.apply, D.B u.apply⟫_ℂ).re
    rw [Complex.add_re, Complex.mul_re, re_inner_self_eq_norm_sq]
    have hre_acc := D.hacc u.apply
    have him_bd : |(⟪u.apply, D.B u.apply⟫_ℂ).im| ≤ D.M * ‖u.apply‖ ^ 2 := by
      calc |(⟪u.apply, D.B u.apply⟫_ℂ).im|
          ≤ ‖u.apply‖ * ‖D.B u.apply‖ := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖u.apply‖ * (D.M * ‖u.apply‖) := mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm D.B _).trans
              (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg _))) (norm_nonneg _)
        _ = D.M * ‖u.apply‖ ^ 2 := by ring
    have hsub : z.im * (⟪u.apply, D.B u.apply⟫_ℂ).im ≤ |z.im| * (D.M * ‖u.apply‖ ^ 2) := by
      calc z.im * (⟪u.apply, D.B u.apply⟫_ℂ).im
          ≤ |z.im * (⟪u.apply, D.B u.apply⟫_ℂ).im| := le_abs_self _
        _ = |z.im| * |(⟪u.apply, D.B u.apply⟫_ℂ).im| := abs_mul _ _
        _ ≤ |z.im| * (D.M * ‖u.apply‖ ^ 2) := mul_le_mul_of_nonneg_left him_bd (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hre_acc hz_re_nn,
      mul_le_mul_of_nonneg_right hsec (sq_nonneg ‖u.apply‖)]
  let c0 : ℝ := min 1 (cs * ‖z‖)
  have hcoerc : IsCoercive (secForm D z) :=
    ⟨c0, lt_min zero_lt_one (mul_pos hcs (norm_pos_iff.mpr hz0)), fun u => by
      rw [mul_assoc, ← sq, GraphDom.norm_sq_eq]
      nlinarith [hcoerc_lb u, min_le_left 1 (cs * ‖z‖), min_le_right 1 (cs * ‖z‖),
        sq_nonneg ‖u.val‖, sq_nonneg ‖u.apply‖]⟩
  let u := hcoerc.continuousLinearEquivOfBilin.symm
    ((InnerProductSpace.toDual ℝ D.GraphDom).symm φ)
  have hre : ∀ w, (⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ).re = (ψ w).re := fun w => by
    have h1 := hcoerc.continuousLinearEquivOfBilin_apply u w
    rw [hcoerc.continuousLinearEquivOfBilin.apply_symm_apply] at h1
    exact (h1.symm.trans (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := D.GraphDom))).trans
      (hre_ψ w).symm
  have heq : ∀ w, ⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ = ψ w := fun w => by
    refine Complex.ext (hre w) ?_
    have h := hre (Complex.I • w)
    rw [show (Complex.I • w).val = Complex.I • w.val from rfl,
      show (Complex.I • w).apply = Complex.I • w.apply from GraphDom.apply_smul_complex _ _,
      inner_smul_left, inner_smul_left, Complex.conj_I, hI_ψ w] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, zero_mul, neg_zero, zero_sub,
      Complex.add_im, Complex.mul_im] at h ⊢
    linarith
  refine ⟨u, heq, fun v hv => ?_⟩
  have h0 : secForm D z (v - u) (v - u) = 0 := by
    have hdiff : ⟪(v - u).val, (v - u).val⟫_ℂ +
        z * ⟪(v - u).apply, D.B (v - u).apply⟫_ℂ = 0 := by
      have ha := hv (v - u); have hb := heq (v - u)
      have hv_a : (v - u).apply = v.apply - u.apply := GraphDom.apply_sub v u
      change ⟪(v - u).val, v.val - u.val⟫_ℂ + z * ⟪(v - u).apply, D.B (v - u).apply⟫_ℂ = 0
      rw [hv_a, map_sub, inner_sub_right, inner_sub_right, mul_sub]
      rw [hv_a] at ha hb
      linear_combination ha - hb
    change (⟪(v - u).val, (v - u).val⟫_ℂ + z * ⟪(v - u).apply, D.B (v - u).apply⟫_ℂ).re = 0
    rw [hdiff, Complex.zero_re]
  have hnn : 0 ≤ cs * ‖z‖ * ‖(v - u).apply‖ ^ 2 :=
    mul_nonneg (mul_nonneg hcs.le (norm_nonneg z)) (sq_nonneg _)
  have hv0 : ‖(v - u).val‖ = 0 := by nlinarith [hcoerc_lb (v - u), norm_nonneg (v - u).val]
  exact sub_eq_zero.mp (GraphDom.ext (norm_eq_zero.mp hv0))

/-- Lax–Milgram solver for `(I + z T† B T) u = f` on any sector
`c_s * ‖z‖ ≤ z.re * κ - |z.im| * M` with `c_s > 0` and `z ≠ 0`. -/
theorem exists_unique_secRes0 (z : ℂ) (hz0 : z ≠ 0) {cs : ℝ} (hcs : 0 < cs)
    (hsec : cs * ‖z‖ ≤ z.re * D.κ - |z.im| * D.M) (f : H₀) :
    ∃! u : D.GraphDom, ∀ w : D.GraphDom,
      ⟪w.val, u.val⟫_ℂ + z * ⟪w.apply, D.B u.apply⟫_ℂ = ⟪w.val, f⟫_ℂ :=
  D.exists_unique_secForm z hz0 hcs hsec
    (LinearMap.mkContinuous
      { toFun := fun w => (⟪w.val, f⟫_ℂ).re
        map_add' := fun w₁ w₂ => by
          change (⟪w₁.val + w₂.val, f⟫_ℂ).re = _; rw [inner_add_left, Complex.add_re]
        map_smul' := fun r w => by
          change (⟪r • w.val, f⟫_ℂ).re = r * (⟪w.val, f⟫_ℂ).re
          rw [rsmul_eq_csmul r w.val, inner_smul_left, Complex.conj_ofReal,
            Complex.re_ofReal_mul] }
      ‖f‖
      (fun w => by
        calc |(⟪w.val, f⟫_ℂ).re|
            ≤ ‖w.val‖ * ‖f‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖w‖ * ‖f‖ := mul_le_mul_of_nonneg_right (GraphDom.norm_val_le w) (norm_nonneg _)
          _ = ‖f‖ * ‖w‖ := mul_comm _ _))
    (fun w => ⟪w.val, f⟫_ℂ)
    (fun _ => rfl)
    (fun w => by
      change ⟪Complex.I • w.val, f⟫_ℂ = -Complex.I * ⟪w.val, f⟫_ℂ
      rw [inner_smul_left, Complex.conj_I])

/-- Helper: real-axis Lax–Milgram solver for `(I + t² T† B T) u = f` (`t : ℝ`, `t ≠ 0`). -/
theorem exists_unique_P0_dom {t : ℝ} (ht : t ≠ 0) (f : H₀) :
    ∃! u : D.GraphDom, ∀ w : D.GraphDom,
      ⟪w.val, u.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B u.apply⟫_ℂ = ⟪w.val, f⟫_ℂ := by
  have hz : D.κ * ‖(t ^ 2 : ℂ)‖ ≤ (t ^ 2 : ℂ).re * D.κ - |(t ^ 2 : ℂ).im| * D.M := by
    rw [show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t), Complex.ofReal_re,
      Complex.ofReal_im, abs_zero, zero_mul, sub_zero, mul_comm]
  exact D.exists_unique_secRes0 (t ^ 2 : ℂ)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)) D.hκ hz f

/-- Raw solution `P0Dom t f ∈ dom(T)` of `(I + t² T† B T) u = f` (with `P0Dom 0 f = 0`). -/
def P0Dom (t : ℝ) (f : H₀) : D.GraphDom :=
  if ht : t ≠ 0 then Classical.choose (D.exists_unique_P0_dom ht f) else ⟨0, D.T.domain.zero_mem⟩

theorem P0Dom_spec {t : ℝ} (ht : t ≠ 0) (f : H₀) (w : D.GraphDom) :
    ⟪w.val, (D.P0Dom t f).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪w.apply, D.B (D.P0Dom t f).apply⟫_ℂ = ⟪w.val, f⟫_ℂ := by
  simp only [P0Dom, dite_eq_left ht]
  exact (Classical.choose_spec (D.exists_unique_P0_dom ht f)).1 w

theorem P0Dom_unique {t : ℝ} (ht : t ≠ 0) (f : H₀) {u : D.GraphDom}
    (hu : ∀ w : D.GraphDom,
      ⟪w.val, u.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B u.apply⟫_ℂ = ⟪w.val, f⟫_ℂ) :
    u = D.P0Dom t f := by
  simp only [P0Dom, dite_eq_left ht]
  exact (Classical.choose_spec (D.exists_unique_P0_dom ht f)).2 u hu

theorem P0Dom_add {t : ℝ} (ht : t ≠ 0) (f g : H₀) :
    D.P0Dom t (f + g) = D.P0Dom t f + D.P0Dom t g :=
  (D.P0Dom_unique ht (f + g) (u := D.P0Dom t f + D.P0Dom t g) fun w => by
    change ⟪w.val, (D.P0Dom t f).val + (D.P0Dom t g).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪w.apply, D.B (D.P0Dom t f + D.P0Dom t g).apply⟫_ℂ = ⟪w.val, f + g⟫_ℂ
    rw [GraphDom.apply_add, map_add, inner_add_right, inner_add_right, inner_add_right, mul_add]
    linear_combination D.P0Dom_spec ht f w + D.P0Dom_spec ht g w).symm

theorem P0Dom_rsmul {t : ℝ} (ht : t ≠ 0) (r : ℝ) (f : H₀) :
    D.P0Dom t (r • f) = r • D.P0Dom t f :=
  (D.P0Dom_unique ht (r • f) (u := r • D.P0Dom t f) fun w => by
    change ⟪w.val, r • (D.P0Dom t f).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪w.apply, D.B (r • D.P0Dom t f).apply⟫_ℂ = ⟪w.val, r • f⟫_ℂ
    rw [GraphDom.apply_smul_real, rsmul_eq_csmul r _, rsmul_eq_csmul r _, rsmul_eq_csmul r f,
      map_smul, inner_smul_right, inner_smul_right, inner_smul_right]
    linear_combination (r : ℂ) * D.P0Dom_spec ht f w).symm

theorem P0Dom_I_smul {t : ℝ} (ht : t ≠ 0) (f : H₀) :
    D.P0Dom t (Complex.I • f) = Complex.I • D.P0Dom t f :=
  (D.P0Dom_unique ht (Complex.I • f) (u := Complex.I • D.P0Dom t f) fun w => by
    change ⟪w.val, Complex.I • (D.P0Dom t f).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪w.apply, D.B (Complex.I • D.P0Dom t f).apply⟫_ℂ = ⟪w.val, Complex.I • f⟫_ℂ
    rw [GraphDom.apply_smul_complex, map_smul, inner_smul_right, inner_smul_right,
      inner_smul_right]
    linear_combination Complex.I * D.P0Dom_spec ht f w).symm

/-- Energy estimate for `P0Dom t f`: `‖u‖² + κ t² ‖T u‖² ≤ ‖u‖ ‖f‖`. -/
theorem P0Dom_energy {t : ℝ} (ht : t ≠ 0) (f : H₀) :
    ‖(D.P0Dom t f).val‖ ^ 2 + D.κ * t ^ 2 * ‖(D.P0Dom t f).apply‖ ^ 2 ≤
      ‖(D.P0Dom t f).val‖ * ‖f‖ := by
  set u := D.P0Dom t f
  have h := congrArg Complex.re (D.P0Dom_spec ht f u)
  rw [Complex.add_re, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at h
  have h2 : D.κ * ‖u.apply‖ ^ 2 ≤ (⟪u.apply, D.B u.apply⟫_ℂ).re := D.hacc u.apply
  have h3 : (⟪u.val, f⟫_ℂ).re ≤ ‖u.val‖ * ‖f‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  nlinarith [sq_nonneg t]

private theorem P0Dom_val_le {t : ℝ} (ht : t ≠ 0) (f : H₀) : ‖(D.P0Dom t f).val‖ ≤ ‖f‖ := by
  have h := D.P0Dom_energy ht f
  have hn : 0 ≤ D.κ * t ^ 2 * ‖(D.P0Dom t f).apply‖ ^ 2 :=
    mul_nonneg (mul_nonneg D.hκ.le (sq_nonneg t)) (sq_nonneg _)
  by_cases hu : ‖(D.P0Dom t f).val‖ = 0
  · rw [hu]; exact norm_nonneg f
  · have hpos : 0 < ‖(D.P0Dom t f).val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    nlinarith

/-- Sectorial resolvent `P_t^0 = (I + t² T† B T)⁻¹ : H₀ →L[ℂ] H₀` (with `P_0^0 = I`). -/
def P0 (t : ℝ) : H₀ →L[ℂ] H₀ :=
  if ht : t ≠ 0 then
    clmOfReal
      (LinearMap.mkContinuous
        { toFun := fun f => (D.P0Dom t f).val
          map_add' := fun f g => congrArg GraphDom.val (D.P0Dom_add ht f g)
          map_smul' := fun r f => congrArg GraphDom.val (D.P0Dom_rsmul ht r f) }
        1 (fun f => by
          change ‖(D.P0Dom t f).val‖ ≤ 1 * ‖f‖; rw [one_mul]; exact D.P0Dom_val_le ht f))
      (fun f => congrArg GraphDom.val (D.P0Dom_I_smul ht f))
  else ContinuousLinearMap.id ℂ H₀

/-- Evaluation of `P0 t f` in terms of `P0Dom t f`. -/
theorem P0_apply {t : ℝ} (ht : t ≠ 0) (f : H₀) : D.P0 t f = (D.P0Dom t f).val := by
  simp only [P0, dite_eq_left ht]; rfl

/-- Operator-norm bound `‖P_t^0‖ ≤ 1` for all `t : ℝ`. -/
theorem norm_P0_le (t : ℝ) : ‖D.P0 t‖ ≤ 1 := by
  by_cases ht : t ≠ 0
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [D.P0_apply ht f, one_mul]; exact D.P0Dom_val_le ht f
  · simp only [P0, dite_eq_right ht]; exact ContinuousLinearMap.norm_id_le

theorem Q0_bound {t : ℝ} (ht : t ≠ 0) (f : H₀) :
    ‖t • (D.P0Dom t f).apply‖ ≤ (Real.sqrt D.κ)⁻¹ * ‖f‖ := by
  have h := D.P0Dom_energy ht f
  have hu := D.P0Dom_val_le ht f
  have hq : D.κ * ‖t • (D.P0Dom t f).apply‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg ‖(D.P0Dom t f).val‖, mul_le_mul_of_nonneg_right hu (norm_nonneg f)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
  rw [mul_pow, inv_pow, Real.sq_sqrt D.hκ.le]
  exact (le_inv_mul_iff₀ D.hκ).mpr hq

/-- Scaled gradient operator `Q_t^0 = t T (I + t² T† B T)⁻¹ : H₀ →L[ℂ] H₁` (with `Q_0^0 = 0`). -/
def Q0 (t : ℝ) : H₀ →L[ℂ] H₁ :=
  if ht : t ≠ 0 then
    clmOfReal
      (LinearMap.mkContinuous
        { toFun := fun f => t • (D.P0Dom t f).apply
          map_add' := fun f g => by rw [D.P0Dom_add ht f g, GraphDom.apply_add, smul_add]
          map_smul' := fun r f => by
            rw [D.P0Dom_rsmul ht r f, GraphDom.apply_smul_real, smul_comm t r]; rfl }
        (Real.sqrt D.κ)⁻¹ (D.Q0_bound ht))
      (fun f => by
        change t • (D.P0Dom t (Complex.I • f)).apply = Complex.I • (t • (D.P0Dom t f).apply)
        rw [D.P0Dom_I_smul ht f, GraphDom.apply_smul_complex,
          rsmul_eq_csmul t _, rsmul_eq_csmul t _, smul_comm])
  else 0

/-- Evaluation of `Q0 t f` in terms of `P0Dom t f`. -/
theorem Q0_apply {t : ℝ} (ht : t ≠ 0) (f : H₀) : D.Q0 t f = t • (D.P0Dom t f).apply := by
  simp only [Q0, dite_eq_left ht]; rfl

/-- Operator-norm bound `‖Q_t^0‖ ≤ (√κ)⁻¹` for all `t : ℝ`. -/
theorem norm_Q0_le (t : ℝ) : ‖D.Q0 t‖ ≤ (Real.sqrt D.κ)⁻¹ := by
  by_cases ht : t ≠ 0
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun f => ?_
    rw [D.Q0_apply ht f]; exact D.Q0_bound ht f
  · simp only [Q0, dite_eq_right ht, norm_zero]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Existence and uniqueness for `t (I + t² T† B T)⁻¹ T† v`. -/
theorem exists_unique_P0Div_dom {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    ∃! u : D.GraphDom, ∀ w : D.GraphDom,
      ⟪w.val, u.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B u.apply⟫_ℂ = (t : ℂ) * ⟪w.apply, v⟫_ℂ := by
  have hz : D.κ * ‖(t ^ 2 : ℂ)‖ ≤ (t ^ 2 : ℂ).re * D.κ - |(t ^ 2 : ℂ).im| * D.M := by
    rw [show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t), Complex.ofReal_re,
      Complex.ofReal_im, abs_zero, zero_mul, sub_zero, mul_comm]
  exact D.exists_unique_secForm (t ^ 2 : ℂ) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)) D.hκ hz
    (LinearMap.mkContinuous
      { toFun := fun w => ((t : ℂ) * ⟪w.apply, v⟫_ℂ).re
        map_add' := fun w₁ w₂ => by
          rw [GraphDom.apply_add, inner_add_left, mul_add, Complex.add_re]
        map_smul' := fun r w => by
          change ((t : ℂ) * ⟪(r • w).apply, v⟫_ℂ).re = r * ((t : ℂ) * ⟪w.apply, v⟫_ℂ).re
          rw [GraphDom.apply_smul_real, rsmul_eq_csmul r w.apply, inner_smul_left,
            Complex.conj_ofReal,
            show (t : ℂ) * ((r : ℂ) * ⟪w.apply, v⟫_ℂ) = (r : ℂ) * ((t : ℂ) * ⟪w.apply, v⟫_ℂ)
              by ring, Complex.re_ofReal_mul] }
      (|t| * ‖v‖)
      (fun w => by
        calc |((t : ℂ) * ⟪w.apply, v⟫_ℂ).re|
            ≤ ‖(t : ℂ) * ⟪w.apply, v⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ = |t| * ‖⟪w.apply, v⟫_ℂ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |t| * (‖w.apply‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg t)
          _ ≤ |t| * (‖w‖ * ‖v‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (GraphDom.norm_apply_le w) (norm_nonneg v))
              (abs_nonneg t)
          _ = |t| * ‖v‖ * ‖w‖ := by ring))
    (fun w => (t : ℂ) * ⟪w.apply, v⟫_ℂ)
    (fun _ => rfl)
    (fun w => by
      rw [GraphDom.apply_smul_complex, inner_smul_left, Complex.conj_I]; ring)

/-- Raw solution `P0DivDom t v ∈ dom(T)` of `(I + t² T† B T) u = t T† v`. -/
def P0DivDom (t : ℝ) (v : H₁) : D.GraphDom :=
  if ht : t ≠ 0 then Classical.choose (D.exists_unique_P0Div_dom ht v)
  else ⟨0, D.T.domain.zero_mem⟩

theorem P0DivDom_spec {t : ℝ} (ht : t ≠ 0) (v : H₁) (w : D.GraphDom) :
    ⟪w.val, (D.P0DivDom t v).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪w.apply, D.B (D.P0DivDom t v).apply⟫_ℂ = (t : ℂ) * ⟪w.apply, v⟫_ℂ := by
  simp only [P0DivDom, dite_eq_left ht]
  exact (Classical.choose_spec (D.exists_unique_P0Div_dom ht v)).1 w

theorem P0DivDom_unique {t : ℝ} (ht : t ≠ 0) (v : H₁) {u : D.GraphDom}
    (hu : ∀ w : D.GraphDom,
      ⟪w.val, u.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B u.apply⟫_ℂ = (t : ℂ) * ⟪w.apply, v⟫_ℂ) :
    u = D.P0DivDom t v := by
  simp only [P0DivDom, dite_eq_left ht]
  exact (Classical.choose_spec (D.exists_unique_P0Div_dom ht v)).2 u hu

theorem P0DivDom_add {t : ℝ} (ht : t ≠ 0) (v₁ v₂ : H₁) :
    D.P0DivDom t (v₁ + v₂) = D.P0DivDom t v₁ + D.P0DivDom t v₂ :=
  (D.P0DivDom_unique ht (v₁ + v₂) (u := D.P0DivDom t v₁ + D.P0DivDom t v₂) fun w => by
    change ⟪w.val, (D.P0DivDom t v₁).val + (D.P0DivDom t v₂).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪w.apply, D.B (D.P0DivDom t v₁ + D.P0DivDom t v₂).apply⟫_ℂ =
      (t : ℂ) * ⟪w.apply, v₁ + v₂⟫_ℂ
    rw [GraphDom.apply_add, map_add, inner_add_right, inner_add_right, inner_add_right,
      mul_add, mul_add]
    linear_combination D.P0DivDom_spec ht v₁ w + D.P0DivDom_spec ht v₂ w).symm

theorem P0DivDom_rsmul {t : ℝ} (ht : t ≠ 0) (r : ℝ) (v : H₁) :
    D.P0DivDom t (r • v) = r • D.P0DivDom t v :=
  (D.P0DivDom_unique ht (r • v) (u := r • D.P0DivDom t v) fun w => by
    change ⟪w.val, r • (D.P0DivDom t v).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪w.apply, D.B (r • D.P0DivDom t v).apply⟫_ℂ = (t : ℂ) * ⟪w.apply, r • v⟫_ℂ
    rw [GraphDom.apply_smul_real, rsmul_eq_csmul r _, rsmul_eq_csmul r _, rsmul_eq_csmul r v,
      map_smul, inner_smul_right, inner_smul_right, inner_smul_right]
    linear_combination (r : ℂ) * D.P0DivDom_spec ht v w).symm

theorem P0DivDom_I_smul {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.P0DivDom t (Complex.I • v) = Complex.I • D.P0DivDom t v :=
  (D.P0DivDom_unique ht (Complex.I • v) (u := Complex.I • D.P0DivDom t v) fun w => by
    change ⟪w.val, Complex.I • (D.P0DivDom t v).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪w.apply, D.B (Complex.I • D.P0DivDom t v).apply⟫_ℂ =
      (t : ℂ) * ⟪w.apply, Complex.I • v⟫_ℂ
    rw [GraphDom.apply_smul_complex, map_smul, inner_smul_right, inner_smul_right,
      inner_smul_right]
    linear_combination Complex.I * D.P0DivDom_spec ht v w).symm

private theorem P0DivDom_energy {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    ‖(D.P0DivDom t v).val‖ ^ 2 + D.κ * t ^ 2 * ‖(D.P0DivDom t v).apply‖ ^ 2 ≤
      |t| * ‖(D.P0DivDom t v).apply‖ * ‖v‖ := by
  set u := D.P0DivDom t v
  have h := congrArg Complex.re (D.P0DivDom_spec ht v u)
  rw [Complex.add_re, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at h
  have h2 : D.κ * ‖u.apply‖ ^ 2 ≤ (⟪u.apply, D.B u.apply⟫_ℂ).re := D.hacc u.apply
  have h3 : t * (⟪u.apply, v⟫_ℂ).re ≤ |t| * ‖u.apply‖ * ‖v‖ := by
    calc t * (⟪u.apply, v⟫_ℂ).re
        ≤ |t| * |(⟪u.apply, v⟫_ℂ).re| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |t| * (‖u.apply‖ * ‖v‖) := mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (abs_nonneg t)
      _ = |t| * ‖u.apply‖ * ‖v‖ := by ring
  nlinarith [sq_nonneg t]

theorem P0Div_bound {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    ‖(D.P0DivDom t v).val‖ ≤ (2 * Real.sqrt D.κ)⁻¹ * ‖v‖ := by
  set u := D.P0DivDom t v
  have he := D.P0DivDom_energy ht v
  have hsne : Real.sqrt D.κ ≠ 0 := (Real.sqrt_pos.mpr D.hκ).ne'
  have hsq : ‖u.val‖ ^ 2 ≤ ‖v‖ ^ 2 / (4 * D.κ) := by
    have h0 : 0 ≤ (Real.sqrt D.κ * |t| * ‖u.apply‖ - ‖v‖ / (2 * Real.sqrt D.κ)) ^ 2 :=
      sq_nonneg _
    have hdiff : (Real.sqrt D.κ * |t| * ‖u.apply‖ - ‖v‖ / (2 * Real.sqrt D.κ)) ^ 2 =
        D.κ * t ^ 2 * ‖u.apply‖ ^ 2 - |t| * ‖u.apply‖ * ‖v‖ + ‖v‖ ^ 2 / (4 * D.κ) := by
      have h1 : (Real.sqrt D.κ * |t| * ‖u.apply‖) ^ 2 = D.κ * t ^ 2 * ‖u.apply‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt D.hκ.le, sq_abs]
      have h2 : (‖v‖ / (2 * Real.sqrt D.κ)) ^ 2 = ‖v‖ ^ 2 / (4 * D.κ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt D.hκ.le]; ring
      have h3 : 2 * (Real.sqrt D.κ * |t| * ‖u.apply‖) * (‖v‖ / (2 * Real.sqrt D.κ)) =
          |t| * ‖u.apply‖ * ‖v‖ := by field_simp [hsne]
      linarith [sub_sq (Real.sqrt D.κ * |t| * ‖u.apply‖) (‖v‖ / (2 * Real.sqrt D.κ))]
    linarith
  refine le_of_sq_le_sq ?_
    (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (norm_nonneg _))
  rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt D.hκ.le]
  have h4 : ‖v‖ ^ 2 / (4 * D.κ) = ((2 : ℝ) ^ 2 * D.κ)⁻¹ * ‖v‖ ^ 2 := by ring
  linarith

/-- Bounded operator `P0Div t = t (I + t² T† B T)⁻¹ T† : H₁ →L[ℂ] H₀` (with `P0Div 0 = 0`). -/
def P0Div (t : ℝ) : H₁ →L[ℂ] H₀ :=
  if ht : t ≠ 0 then
    clmOfReal
      (LinearMap.mkContinuous
        { toFun := fun v => (D.P0DivDom t v).val
          map_add' := fun v₁ v₂ => congrArg GraphDom.val (D.P0DivDom_add ht v₁ v₂)
          map_smul' := fun r v => congrArg GraphDom.val (D.P0DivDom_rsmul ht r v) }
        (2 * Real.sqrt D.κ)⁻¹ (D.P0Div_bound ht))
      (fun v => congrArg GraphDom.val (D.P0DivDom_I_smul ht v))
  else 0

private theorem P0Div_apply {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.P0Div t v = (D.P0DivDom t v).val := by
  simp only [P0Div, dite_eq_left ht]; rfl

/-- Adjoint duality: `(P0Div t).adjoint = (D.adjoint).Q0 t`. -/
theorem P0Div_adjoint_eq (t : ℝ) : (D.P0Div t).adjoint = D.adjoint.Q0 t := by
  by_cases ht : t ≠ 0
  · ext f; apply ext_inner_left ℂ; intro v
    rw [ContinuousLinearMap.adjoint_inner_right, D.P0Div_apply ht v, D.adjoint.Q0_apply ht f]
    set u := D.P0DivDom t v
    set z := D.adjoint.P0Dom t f
    have h1 := D.P0DivDom_spec ht v ⟨z.val, z.mem⟩
    have h2 := D.adjoint.P0Dom_spec ht f ⟨u.val, u.mem⟩
    have h2c := congrArg (starRingEnd ℂ) h2
    simp only [map_add, map_mul, inner_conj_symm,
      show starRingEnd ℂ (t ^ 2 : ℂ) = (t ^ 2 : ℂ) by
        rw [show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]] at h2c
    have hB : ⟪D.adjoint.B z.apply, u.apply⟫_ℂ = ⟪z.apply, D.B u.apply⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left D.B u.apply z.apply
    change ⟪z.val, u.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪z.apply, D.B u.apply⟫_ℂ =
      (t : ℂ) * ⟪z.apply, v⟫_ℂ at h1
    change ⟪z.val, u.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪D.adjoint.B z.apply, u.apply⟫_ℂ = ⟪f, u.val⟫_ℂ at h2c
    rw [hB] at h2c
    have hsub := h1.symm.trans h2c
    have hc := congrArg (starRingEnd ℂ) hsub
    simp only [map_mul, Complex.conj_ofReal, inner_conj_symm] at hc
    rw [rsmul_eq_csmul t _, inner_smul_right]
    exact hc.symm
  · push Not at ht; subst ht; simp [P0Div, Q0]

theorem TP0Div_bound {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    ‖t • (D.P0DivDom t v).apply‖ ≤ D.κ⁻¹ * ‖v‖ := by
  have he := D.P0DivDom_energy ht v
  have hq : D.κ * ‖t • (D.P0DivDom t v).apply‖ ^ 2 ≤ ‖t • (D.P0DivDom t v).apply‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg ‖(D.P0DivDom t v).val‖]
  by_cases ha : ‖t • (D.P0DivDom t v).apply‖ = 0
  · rw [ha]; exact mul_nonneg (inv_nonneg.mpr D.hκ.le) (norm_nonneg v)
  · have hpos : 0 < ‖t • (D.P0DivDom t v).apply‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
    exact (le_inv_mul_iff₀ D.hκ).mpr (by nlinarith)

/-- Operator `t T (P0Div t) = t² T (I + t² T† B T)⁻¹ T† : H₁ →L[ℂ] H₁`. -/
def TP0Div (t : ℝ) : H₁ →L[ℂ] H₁ :=
  if ht : t ≠ 0 then
    clmOfReal
      (LinearMap.mkContinuous
        { toFun := fun v => t • (D.P0DivDom t v).apply
          map_add' := fun v₁ v₂ => by rw [D.P0DivDom_add ht v₁ v₂, GraphDom.apply_add, smul_add]
          map_smul' := fun r v => by
            rw [D.P0DivDom_rsmul ht r v, GraphDom.apply_smul_real, smul_comm t r]; rfl }
        D.κ⁻¹ (D.TP0Div_bound ht))
      (fun v => by
        change t • (D.P0DivDom t (Complex.I • v)).apply =
          Complex.I • (t • (D.P0DivDom t v).apply)
        rw [D.P0DivDom_I_smul ht v, GraphDom.apply_smul_complex,
          rsmul_eq_csmul t _, rsmul_eq_csmul t _, smul_comm])
  else 0

private theorem TP0Div_apply {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.TP0Div t v = t • (D.P0DivDom t v).apply := by
  simp only [TP0Div, dite_eq_left ht]; rfl

/-- Operator-norm bound `‖t² T (I + t² T† B T)⁻¹ T†‖ ≤ κ⁻¹`. -/
theorem norm_TP0Div_le (t : ℝ) : ‖D.TP0Div t‖ ≤ D.κ⁻¹ := by
  by_cases ht : t ≠ 0
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr D.hκ.le) fun v => ?_
    rw [D.TP0Div_apply ht v]; exact D.TP0Div_bound ht v
  · simp only [TP0Div, dite_eq_right ht, norm_zero]; exact inv_nonneg.mpr D.hκ.le

/-- Sectorial resolvent on `H₁`: `P_t^1 = (I + t² T T† B)⁻¹ = I - t² T (I + t² T† B T)⁻¹ T† B`. -/
def P1 (t : ℝ) : H₁ →L[ℂ] H₁ :=
  ContinuousLinearMap.id ℂ H₁ - (D.TP0Div t).comp D.B

/-- Scaled divergence operator `Q_t^1 = t (I + t² T† B T)⁻¹ T† B : H₁ →L[ℂ] H₀`. -/
def Q1 (t : ℝ) : H₁ →L[ℂ] H₀ :=
  (D.P0Div t).comp D.B

/-- Uniform bound on `P1 t`: `‖P_t^1‖ ≤ 1 + M / κ`. -/
theorem norm_P1_le (t : ℝ) : ‖D.P1 t‖ ≤ 1 + D.M / D.κ := by
  calc ‖ContinuousLinearMap.id ℂ H₁ - (D.TP0Div t).comp D.B‖
      ≤ ‖ContinuousLinearMap.id ℂ H₁‖ + ‖(D.TP0Div t).comp D.B‖ := norm_sub_le _ _
    _ ≤ 1 + ‖D.TP0Div t‖ * ‖D.B‖ := add_le_add ContinuousLinearMap.norm_id_le
        (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 + D.κ⁻¹ * D.M := add_le_add le_rfl
        (mul_le_mul (D.norm_TP0Div_le t) D.hB_norm (norm_nonneg _) (inv_nonneg.mpr D.hκ.le))
    _ = 1 + D.M / D.κ := by ring

/-- Uniform bound on `Q1 t`: `‖Q_t^1‖ ≤ M / (2 √κ)`. -/
theorem norm_Q1_le (t : ℝ) : ‖D.Q1 t‖ ≤ D.M / (2 * Real.sqrt D.κ) := by
  have hc : 0 ≤ (2 * Real.sqrt D.κ)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hP : ‖D.P0Div t‖ ≤ (2 * Real.sqrt D.κ)⁻¹ := by
    by_cases ht : t ≠ 0
    · refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
      rw [D.P0Div_apply ht v]; exact D.P0Div_bound ht v
    · simp only [P0Div, dite_eq_right ht, norm_zero]; exact hc
  calc ‖(D.P0Div t).comp D.B‖
      ≤ ‖D.P0Div t‖ * ‖D.B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * Real.sqrt D.κ)⁻¹ * D.M := mul_le_mul hP D.hB_norm (norm_nonneg _) hc
    _ = D.M / (2 * Real.sqrt D.κ) := by ring

/-- McIntosh test function `ψ(t² L₀) = P_t^0 (I - P_t^0) = t² L₀ (I + t² L₀)⁻²`. -/
def psi0 (t : ℝ) : H₀ →L[ℂ] H₀ :=
  (D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 t)

/-- Key algebraic identity: `ψ(t² L₀) = t² (I + t² L₀)⁻¹ T† B T (I + t² L₀)⁻¹ = Q1 t ∘ Q0 t`. -/
theorem psi0_eq_Q1_comp_Q0 (t : ℝ) : D.psi0 t = (D.Q1 t).comp (D.Q0 t) := by
  by_cases ht : t ≠ 0
  · ext f
    have hspec : ∀ w : D.GraphDom,
        ⟪w.val, f - D.P0 t f⟫_ℂ = (t ^ 2 : ℂ) * ⟪w.apply, D.B (D.P0Dom t f).apply⟫_ℂ := fun w => by
      have h := D.P0Dom_spec ht f w
      rw [D.P0_apply ht f, inner_sub_right]
      linear_combination -h
    have hdom_eq : D.P0Dom t (f - D.P0 t f) = D.P0DivDom t (D.B (D.Q0 t f)) := by
      refine D.P0DivDom_unique ht (D.B (D.Q0 t f)) (u := D.P0Dom t (f - D.P0 t f)) fun w => ?_
      rw [D.P0Dom_spec ht (f - D.P0 t f) w, hspec w, D.Q0_apply ht f,
        rsmul_eq_csmul t _, map_smul, inner_smul_right]; ring
    change D.P0 t (f - D.P0 t f) = D.P0Div t (D.B (D.Q0 t f))
    rw [D.P0_apply ht, D.P0Div_apply ht, hdom_eq]
  · push Not at ht; subst ht; simp [psi0, Q1, Q0, P0, P0Div]

/-- Uniform bound on `psi0 t`: `‖ψ(t² L₀)‖ ≤ 2`. -/
theorem norm_psi0_le (t : ℝ) : ‖D.psi0 t‖ ≤ 2 := by
  calc ‖(D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 t)‖
      ≤ ‖D.P0 t‖ * ‖ContinuousLinearMap.id ℂ H₀ - D.P0 t‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 + 1) := mul_le_mul (D.norm_P0_le t)
        ((norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (D.norm_P0_le t)))
        (norm_nonneg _) zero_le_one
    _ = 2 := by norm_num

/-! ### Part 4: Bisectorial resolvent `(I - i t Π_B)⁻¹` on `H₀ × H₁` -/

/-- Exact AKM bisectorial resolvent `(I - i t Π_B)⁻¹ = [[P_t^0, i Q_t^1], [i Q_t^0, P_t^1]]`
on `WithLp 2 (H₀ × H₁)`. -/
def bisectorialRes (t : ℝ) : WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (D.P0 t p.fst + Complex.I • D.Q1 t p.snd,
        Complex.I • D.Q0 t p.fst + D.P1 t p.snd)
      map_add' := fun p q => WithLp.ofLp_injective 2 (Prod.ext
        (by change D.P0 t (p.fst + q.fst) + Complex.I • D.Q1 t (p.snd + q.snd) =
              (D.P0 t p.fst + Complex.I • D.Q1 t p.snd) +
              (D.P0 t q.fst + Complex.I • D.Q1 t q.snd)
            rw [map_add, map_add, smul_add]; abel)
        (by change Complex.I • D.Q0 t (p.fst + q.fst) + D.P1 t (p.snd + q.snd) =
              (Complex.I • D.Q0 t p.fst + D.P1 t p.snd) +
              (Complex.I • D.Q0 t q.fst + D.P1 t q.snd)
            rw [map_add, map_add, smul_add]; abel))
      map_smul' := fun z p => WithLp.ofLp_injective 2 (Prod.ext
        (by change D.P0 t (z • p.fst) + Complex.I • D.Q1 t (z • p.snd) =
              z • (D.P0 t p.fst + Complex.I • D.Q1 t p.snd)
            rw [map_smul, map_smul, smul_add, smul_comm Complex.I z])
        (by change Complex.I • D.Q0 t (z • p.fst) + D.P1 t (z • p.snd) =
              z • (Complex.I • D.Q0 t p.fst + D.P1 t p.snd)
            rw [map_smul, map_smul, smul_add, smul_comm Complex.I z])) }
    (2 + 2 * D.M / D.κ + D.M / Real.sqrt D.κ + (Real.sqrt D.κ)⁻¹)
    (fun p => by
      have hpos_MK : 0 ≤ D.M / D.κ := div_nonneg D.hM_pos.le D.hκ.le
      have hpos_Ms : 0 ≤ D.M / Real.sqrt D.κ := div_nonneg D.hM_pos.le (Real.sqrt_nonneg _)
      have hpos_Ms2 : 0 ≤ D.M / (2 * Real.sqrt D.κ) :=
        div_nonneg D.hM_pos.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      have hpos_si : 0 ≤ (Real.sqrt D.κ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have h2MK : 2 * D.M / D.κ = 2 * (D.M / D.κ) := by ring
      have hC_nn : 0 ≤ 2 + 2 * D.M / D.κ + D.M / Real.sqrt D.κ + (Real.sqrt D.κ)⁻¹ := by linarith
      have hfst : ‖p.fst‖ ≤ ‖p‖ :=
        le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖p.snd‖])
          (norm_nonneg p)
      have hsnd : ‖p.snd‖ ≤ ‖p‖ :=
        le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖p.fst‖])
          (norm_nonneg p)
      have h1 : ‖D.P0 t p.fst + Complex.I • D.Q1 t p.snd‖ ≤
          (1 + D.M / (2 * Real.sqrt D.κ)) * ‖p‖ := by
        calc _ ≤ ‖D.P0 t p.fst‖ + ‖D.Q1 t p.snd‖ := by
                have := norm_add_le (D.P0 t p.fst) (Complex.I • D.Q1 t p.snd)
                rwa [norm_smul, Complex.norm_I, one_mul] at this
          _ ≤ 1 * ‖p.fst‖ + (D.M / (2 * Real.sqrt D.κ)) * ‖p.snd‖ := add_le_add
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (D.norm_P0_le t) (norm_nonneg _)))
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (D.norm_Q1_le t) (norm_nonneg _)))
          _ ≤ 1 * ‖p‖ + (D.M / (2 * Real.sqrt D.κ)) * ‖p‖ :=
              add_le_add (by linarith) (mul_le_mul_of_nonneg_left hsnd hpos_Ms2)
          _ = _ := by ring
      have h2 : ‖Complex.I • D.Q0 t p.fst + D.P1 t p.snd‖ ≤
          ((Real.sqrt D.κ)⁻¹ + (1 + D.M / D.κ)) * ‖p‖ := by
        calc _ ≤ ‖D.Q0 t p.fst‖ + ‖D.P1 t p.snd‖ := by
                have := norm_add_le (Complex.I • D.Q0 t p.fst) (D.P1 t p.snd)
                rwa [norm_smul, Complex.norm_I, one_mul] at this
          _ ≤ (Real.sqrt D.κ)⁻¹ * ‖p.fst‖ + (1 + D.M / D.κ) * ‖p.snd‖ := add_le_add
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (D.norm_Q0_le t) (norm_nonneg _)))
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (D.norm_P1_le t) (norm_nonneg _)))
          _ ≤ (Real.sqrt D.κ)⁻¹ * ‖p‖ + (1 + D.M / D.κ) * ‖p‖ := add_le_add
              (mul_le_mul_of_nonneg_left hfst hpos_si)
              (mul_le_mul_of_nonneg_left hsnd (by linarith))
          _ = _ := by ring
      refine le_of_sq_le_sq ?_ (mul_nonneg hC_nn (norm_nonneg p))
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hsq : ‖D.P0 t p.fst + Complex.I • D.Q1 t p.snd‖ ^ 2 +
          ‖Complex.I • D.Q0 t p.fst + D.P1 t p.snd‖ ^ 2 ≤
          (‖D.P0 t p.fst + Complex.I • D.Q1 t p.snd‖ +
            ‖Complex.I • D.Q0 t p.fst + D.P1 t p.snd‖) ^ 2 := by
        nlinarith [norm_nonneg (D.P0 t p.fst + Complex.I • D.Q1 t p.snd),
          norm_nonneg (Complex.I • D.Q0 t p.fst + D.P1 t p.snd)]
      have hsum : ‖D.P0 t p.fst + Complex.I • D.Q1 t p.snd‖ +
          ‖Complex.I • D.Q0 t p.fst + D.P1 t p.snd‖ ≤
          (2 + 2 * D.M / D.κ + D.M / Real.sqrt D.κ + (Real.sqrt D.κ)⁻¹) * ‖p‖ := by
        have hhalf : D.M / (2 * Real.sqrt D.κ) = (D.M / Real.sqrt D.κ) / 2 := by ring
        nlinarith [norm_nonneg p]
      exact hsq.trans (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum 2))

/-- Uniform-in-`t` operator-norm bound for the AKM bisectorial resolvent `(I - i t Π_B)⁻¹`. -/
theorem norm_bisectorialRes_le (t : ℝ) :
    ‖D.bisectorialRes t‖ ≤ 2 + 2 * D.M / D.κ + D.M / Real.sqrt D.κ + (Real.sqrt D.κ)⁻¹ := by
  have hpos_MK : 0 ≤ D.M / D.κ := div_nonneg D.hM_pos.le D.hκ.le
  have hpos_Ms : 0 ≤ D.M / Real.sqrt D.κ := div_nonneg D.hM_pos.le (Real.sqrt_nonneg _)
  have hpos_si : 0 ≤ (Real.sqrt D.κ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h2MK : 2 * D.M / D.κ = 2 * (D.M / D.κ) := by ring
  exact LinearMap.mkContinuous_norm_le _ (by linarith) _

/-- Exact left-inverse identity: for any `(u, v)` with `u ∈ dom(T)` and `B v ∈ dom(T†)`,
`bisectorialRes t (u - i t T† B v, v - i t T u) = (u, v)`. -/
theorem bisectorialRes_left_inv (t : ℝ) (u : D.GraphDom) (v : H₁) (w : H₀)
    (hBv : ∀ z : D.GraphDom, ⟪z.apply, D.B v⟫_ℂ = ⟪z.val, w⟫_ℂ) :
    D.bisectorialRes t (WithLp.toLp 2 (u.val - (t : ℂ) • Complex.I • w,
      v - (t : ℂ) • Complex.I • u.apply)) = WithLp.toLp 2 (u.val, v) := by
  by_cases ht : t = 0
  · subst ht; simp [bisectorialRes, P0, Q0, Q1, P1, P0Div, TP0Div]
  · set f₀ := u.val - (t : ℂ) • Complex.I • w
    set f₁ := v - (t : ℂ) • Complex.I • u.apply
    have hdom : D.P0Dom t f₀ + Complex.I • D.P0DivDom t (D.B f₁) = u := by
      let err := D.P0Dom t f₀ + Complex.I • D.P0DivDom t (D.B f₁) - u
      have hzero : ∀ z : D.GraphDom,
          ⟪z.val, err.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪z.apply, D.B err.apply⟫_ℂ = 0 := fun z => by
        have ha := D.P0Dom_spec ht f₀ z
        have hb := D.P0DivDom_spec ht (D.B f₁) z
        have hc := hBv z
        have herr_v : err.val = (D.P0Dom t f₀).val +
            Complex.I • (D.P0DivDom t (D.B f₁)).val - u.val := rfl
        have herr_a : err.apply = (D.P0Dom t f₀).apply +
            Complex.I • (D.P0DivDom t (D.B f₁)).apply - u.apply := by
          change (D.P0Dom t f₀ + Complex.I • D.P0DivDom t (D.B f₁) - u).apply = _
          rw [GraphDom.apply_sub, GraphDom.apply_add, GraphDom.apply_smul_complex]
        have hB_lin : D.B ((D.P0Dom t f₀).apply +
            Complex.I • (D.P0DivDom t (D.B f₁)).apply - u.apply) =
            D.B (D.P0Dom t f₀).apply + Complex.I • D.B (D.P0DivDom t (D.B f₁)).apply -
            D.B u.apply := by rw [map_sub, map_add, map_smul]
        rw [herr_v, herr_a, hB_lin,
          inner_sub_right, inner_add_right, inner_smul_right,
          inner_sub_right, inner_add_right, inner_smul_right]
        have hf0 : ⟪z.val, f₀⟫_ℂ = ⟪z.val, u.val⟫_ℂ - (t : ℂ) * Complex.I * ⟪z.val, w⟫_ℂ := by
          rw [show f₀ = u.val - (t : ℂ) • Complex.I • w from rfl,
            inner_sub_right, inner_smul_right, inner_smul_right]; ring
        have hf1 : ⟪z.apply, D.B f₁⟫_ℂ =
            ⟪z.val, w⟫_ℂ - (t : ℂ) * Complex.I * ⟪z.apply, D.B u.apply⟫_ℂ := by
          rw [show f₁ = v - (t : ℂ) • Complex.I • u.apply from rfl,
            map_sub, map_smul, map_smul, inner_sub_right, inner_smul_right, inner_smul_right, hc]
          ring
        rw [hf0] at ha; rw [hf1] at hb
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination ha + Complex.I * hb - (t : ℂ) ^ 2 * ⟪z.apply, D.B u.apply⟫_ℂ * hI2
      have hre := congrArg Complex.re (hzero err)
      rw [Complex.zero_re, Complex.add_re,
        show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
      have hacc := D.hacc err.apply
      have hnn : 0 ≤ D.κ * t ^ 2 * ‖err.apply‖ ^ 2 :=
        mul_nonneg (mul_nonneg D.hκ.le (sq_nonneg t)) (sq_nonneg _)
      exact sub_eq_zero.mp (GraphDom.ext (norm_eq_zero.mp (by
        nlinarith [sq_nonneg t, norm_nonneg err.val])))
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change D.P0 t f₀ + Complex.I • D.P0Div t (D.B f₁) = u.val
      rw [D.P0_apply ht, D.P0Div_apply ht]; exact congrArg GraphDom.val hdom
    · have happ := congrArg GraphDom.apply hdom
      rw [GraphDom.apply_add, GraphDom.apply_smul_complex] at happ
      change Complex.I • D.Q0 t f₀ + (f₁ - D.TP0Div t (D.B f₁)) = v
      rw [D.Q0_apply ht, D.TP0Div_apply ht, rsmul_eq_csmul t _, rsmul_eq_csmul t _]
      calc Complex.I • (t : ℂ) • (D.P0Dom t f₀).apply +
              ((v - (t : ℂ) • Complex.I • u.apply) - (t : ℂ) • (D.P0DivDom t (D.B f₁)).apply)
          = v + (t : ℂ) • Complex.I • ((D.P0Dom t f₀).apply +
              Complex.I • (D.P0DivDom t (D.B f₁)).apply - u.apply) := by
              rw [smul_sub, smul_add, smul_sub, smul_add, smul_smul Complex.I Complex.I,
                Complex.I_mul_I, smul_smul (t : ℂ) (-1 : ℂ), mul_neg_one, neg_smul,
                smul_comm Complex.I (t : ℂ)]
              abel
        _ = v + (t : ℂ) • Complex.I • (u.apply - u.apply) := by rw [happ]
        _ = v := by simp

/-! ### Part 5: Hodge splittings `H₀ = N(T) ⊕ cl(R(T† B))` and `H₁ = N(T† B) ⊕ cl(R(T))` -/

/-- Closed kernel submodule `N(T) ⊆ H₀`. -/
def kerT : Submodule ℂ H₀ := (LinearMap.ker D.T.toFun).map D.T.domain.subtype

/-- Closure of the range `cl(R(T)) ⊆ H₁`. -/
def clRangeT : Submodule ℂ H₁ := (LinearMap.range D.T.toFun).topologicalClosure

/-- Kernel of `T† B` in `H₁`: `v ∈ ker(T† B) ↔ ∀ u : GraphDom, ⟪T u, B v⟫_ℂ = 0`. -/
def kerTstarB : Submodule ℂ H₁ where
  carrier := {v | ∀ u : D.GraphDom, ⟪u.apply, D.B v⟫_ℂ = 0}
  add_mem' ha hb u := by rw [map_add, inner_add_right, ha u, hb u, add_zero]
  zero_mem' u := by simp
  smul_mem' z v hv u := by rw [map_smul, inner_smul_right, hv u, mul_zero]

/-- Closure of `R(T† B)` in `H₀`. -/
def clRangeTstarB : Submodule ℂ H₀ :=
  ({ carrier := {w | ∃ v : H₁, ∀ u : D.GraphDom, ⟪u.apply, D.B v⟫_ℂ = ⟪u.val, w⟫_ℂ}
     add_mem' := fun ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ =>
       ⟨v₁ + v₂, fun u => by rw [map_add, inner_add_right, inner_add_right, h₁ u, h₂ u]⟩
     zero_mem' := ⟨0, fun u => by simp⟩
     smul_mem' := fun z _ ⟨v, hv⟩ =>
       ⟨z • v, fun u => by rw [map_smul, inner_smul_right, inner_smul_right, hv u]⟩ } :
    Submodule ℂ H₀).topologicalClosure

/-- **Topological Hodge Splitting (AKM)**:
1. `H₀ = ker(T) ⊕ cl(R(T† B))` (orthogonal complement, because `B` is invertible);
2. `H₁ = ker(T† B) ⊕ cl(R(T))` as a topological direct sum with bounded projection `P`
   satisfying `‖P‖ ≤ M / κ` (reducing to the orthogonal projection when `B = I`). -/
theorem akm_hodge_splitting :
    (Disjoint D.kerT D.clRangeTstarB ∧ D.kerT ⊔ D.clRangeTstarB = ⊤) ∧
    (Disjoint D.kerTstarB D.clRangeT ∧ D.kerTstarB ⊔ D.clRangeT = ⊤ ∧
      ∃ P : H₁ →L[ℂ] H₁, (∀ v, P v ∈ D.clRangeT) ∧ (∀ v, v - P v ∈ D.kerTstarB) ∧
        (∀ v ∈ D.clRangeT, P v = v) ∧ ‖P‖ ≤ D.M / D.κ) := by
  have hker_closed : IsClosed (D.kerT : Set H₀) := by
    have hpre : (D.kerT : Set H₀) = {x | (x, (0 : H₁)) ∈ D.T.graph} := by
      ext x; simp only [kerT, Set.mem_ofPred_eq, LinearPMap.mem_graph_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, rfl, hu⟩
      · rintro ⟨u, rfl, hu⟩; exact ⟨u, hu, rfl⟩
    rw [hpre]; exact D.hT_closed.preimage (continuous_id.prodMk continuous_const)
  have horth_eq : D.clRangeTstarB = D.kerTᗮ := by
    have hsub : D.clRangeTstarB ≤ D.kerTᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      rintro w ⟨v, hv⟩ u ⟨⟨u0, hu0⟩, hT0, rfl⟩
      have h := hv ⟨u0, hu0⟩
      change ⟪D.T.toFun ⟨u0, hu0⟩, D.B v⟫_ℂ = ⟪u0, w⟫_ℂ at h
      rw [hT0, inner_zero_left] at h
      exact h.symm
    refine le_antisymm hsub ?_
    let R : Submodule ℂ H₀ :=
      { carrier := {w | ∃ v : H₁, ∀ u : D.GraphDom, ⟪u.apply, D.B v⟫_ℂ = ⟪u.val, w⟫_ℂ}
        add_mem' := fun ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ =>
          ⟨v₁ + v₂, fun u => by rw [map_add, inner_add_right, inner_add_right, h₁ u, h₂ u]⟩
        zero_mem' := ⟨0, fun u => by simp⟩
        smul_mem' := fun z _ ⟨v, hv⟩ =>
          ⟨z • v, fun u => by rw [map_smul, inner_smul_right, inner_smul_right, hv u]⟩ }
    have hR_orth : Rᗮ ≤ D.kerT := by
      intro x hx
      have hP0_eq : ∀ {t : ℝ}, t ≠ 0 → D.P0 t x = x := fun {t} ht => by
        have hmem_R : x - D.P0 t x ∈ R := ⟨(t ^ 2 : ℂ) • (D.P0Dom t x).apply, fun u => by
          rw [map_smul, inner_smul_right, inner_sub_right, D.P0_apply ht x]
          linear_combination D.P0Dom_spec ht x u⟩
        have h0 : ⟪x - D.P0 t x, x⟫_ℂ = 0 := hx _ hmem_R
        have h0r : (⟪(D.P0Dom t x).val, x⟫_ℂ).re = ‖x‖ ^ 2 := by
          have := congrArg Complex.re h0
          rw [inner_sub_left, D.P0_apply ht x, Complex.sub_re, Complex.zero_re,
            re_inner_self_eq_norm_sq x] at this; linarith
        have hE := congrArg Complex.re (D.P0Dom_spec ht x (D.P0Dom t x))
        rw [Complex.add_re, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hE
        have hnorm_sub : ‖x - (D.P0Dom t x).val‖ ^ 2 =
            ‖x‖ ^ 2 - 2 * (⟪(D.P0Dom t x).val, x⟫_ℂ).re + ‖(D.P0Dom t x).val‖ ^ 2 := by
          rw [← re_inner_self_eq_norm_sq (x - (D.P0Dom t x).val),
            inner_sub_left, inner_sub_right, inner_sub_right,
            Complex.sub_re, Complex.sub_re, Complex.sub_re,
            re_inner_self_eq_norm_sq x, re_inner_self_eq_norm_sq (D.P0Dom t x).val]
          have hsym : (⟪x, (D.P0Dom t x).val⟫_ℂ).re = (⟪(D.P0Dom t x).val, x⟫_ℂ).re :=
            inner_re_symm (𝕜 := ℂ) _ _
          linarith
        have h2 := D.hacc (D.P0Dom t x).apply
        have hnn : 0 ≤ D.κ * t ^ 2 * ‖(D.P0Dom t x).apply‖ ^ 2 :=
          mul_nonneg (mul_nonneg D.hκ.le (sq_nonneg t)) (sq_nonneg _)
        have hval0 : ‖x - (D.P0Dom t x).val‖ = 0 := by
          nlinarith [sq_nonneg t, norm_nonneg (x - (D.P0Dom t x).val)]
        rw [D.P0_apply ht x]; exact (sub_eq_zero.mp (norm_eq_zero.mp hval0)).symm
      have hx_dom : x ∈ D.T.domain := by
        rw [← hP0_eq one_ne_zero, D.P0_apply one_ne_zero]; exact (D.P0Dom 1 x).mem
      refine ⟨⟨x, hx_dom⟩, ?_, rfl⟩
      have h1 : (D.P0Dom 1 x).val = x := by rw [← D.P0_apply one_ne_zero, hP0_eq one_ne_zero]
      have hE := congrArg Complex.re (D.P0Dom_spec one_ne_zero x (D.P0Dom 1 x))
      rw [h1, Complex.add_re, show ((1 : ℝ) ^ 2 : ℂ) = (1 : ℂ) by norm_num, one_mul] at hE
      have hacc := D.hacc (D.P0Dom 1 x).apply
      have hle0 : (⟪(D.P0Dom 1 x).apply, D.B (D.P0Dom 1 x).apply⟫_ℂ).re = 0 := by linarith
      have happ : (D.P0Dom 1 x).apply = 0 := by
        by_contra hne
        have hpos : 0 < ‖(D.P0Dom 1 x).apply‖ := norm_pos_iff.mpr hne
        have h1 : D.κ * ‖(D.P0Dom 1 x).apply‖ ^ 2 ≤ 0 := hle0 ▸ hacc
        exact not_lt_of_ge h1 (mul_pos D.hκ (sq_pos_of_pos hpos))
      have hsub_eq : (⟨x, hx_dom⟩ : D.T.domain) = ⟨(D.P0Dom 1 x).val, (D.P0Dom 1 x).mem⟩ :=
        Subtype.ext h1.symm
      change D.T ⟨x, hx_dom⟩ = 0; rw [hsub_eq]; exact happ
    have : CompleteSpace R.topologicalClosure :=
      (Submodule.isClosed_topologicalClosure R).completeSpace_coe
    have hcl_orth : Rᗮᗮ = R.topologicalClosure := by
      have hor : Rᗮ = R.topologicalClosureᗮ := by
        refine le_antisymm ?_ (Submodule.orthogonal_le (Submodule.le_topologicalClosure R))
        intro y hy
        have hsub' : R.topologicalClosure ≤ (Submodule.span ℂ {y})ᗮ :=
          Submodule.topologicalClosure_minimal _ (fun z hz w hw => by
            rw [Submodule.mem_span_singleton] at hw
            obtain ⟨c, rfl⟩ := hw
            rw [inner_smul_left, ← inner_conj_symm y z, hy z hz, map_zero, mul_zero])
            (Submodule.isClosed_orthogonal _)
        intro z hz
        have := hsub' hz y (Submodule.subset_span (Set.mem_singleton y))
        rw [← inner_conj_symm, this, map_zero]
      rw [hor, Submodule.orthogonal_orthogonal]
    rw [show D.clRangeTstarB = R.topologicalClosure from rfl, ← hcl_orth]
    exact Submodule.orthogonal_le hR_orth
  have hpart1 : Disjoint D.kerT D.clRangeTstarB ∧ D.kerT ⊔ D.clRangeTstarB = ⊤ := by
    rw [horth_eq]
    have : CompleteSpace D.kerT := hker_closed.completeSpace_coe
    exact ⟨D.kerT.orthogonal_disjoint, D.kerT.sup_orthogonal_of_hasOrthogonalProjection⟩
  let K := D.clRangeT
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let bK : RealView K →L[ℝ] RealView K →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun x =>
          { toFun := fun y => (⟪y.val.1, D.B x.val.1⟫_ℂ).re
            map_add' := fun y₁ y₂ => by
              change (⟪y₁.val.1 + y₂.val.1, D.B x.val.1⟫_ℂ).re = _
              rw [inner_add_left, Complex.add_re]
            map_smul' := fun r y => by
              change (⟪(r : ℂ) • y.val.1, D.B x.val.1⟫_ℂ).re = r * (⟪y.val.1, D.B x.val.1⟫_ℂ).re
              rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul] }
        map_add' := fun x₁ x₂ => by
          ext y
          change (⟪y.val.1, D.B (x₁.val.1 + x₂.val.1)⟫_ℂ).re =
            (⟪y.val.1, D.B x₁.val.1⟫_ℂ).re + (⟪y.val.1, D.B x₂.val.1⟫_ℂ).re
          rw [map_add, inner_add_right, Complex.add_re]
        map_smul' := fun r x => by
          ext y
          change (⟪y.val.1, D.B ((r : ℂ) • x.val.1)⟫_ℂ).re = r * (⟪y.val.1, D.B x.val.1⟫_ℂ).re
          rw [map_smul, inner_smul_right, Complex.re_ofReal_mul] }
      D.M
      (fun x y => by
        calc |(⟪y.val.1, D.B x.val.1⟫_ℂ).re|
            ≤ ‖y.val.1‖ * ‖D.B x.val.1‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖y.val.1‖ * (D.M * ‖x.val.1‖) := mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm D.B _).trans
                (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg _))) (norm_nonneg _)
          _ = D.M * ‖x‖ * ‖y‖ := by simp [RealView.norm_val]; ring)
  have hcoercK : IsCoercive bK := ⟨D.κ, D.hκ, fun x => by
    change D.κ * ‖x‖ * ‖x‖ ≤ (⟪x.val.1, D.B x.val.1⟫_ℂ).re
    rw [mul_assoc, ← sq, RealView.norm_val]; exact D.hacc x.val.1⟩
  let φK : H₁ → RealView K →L[ℝ] ℝ := fun v =>
    LinearMap.mkContinuous
      { toFun := fun y => (⟪y.val.1, D.B v⟫_ℂ).re
        map_add' := fun y₁ y₂ => by
          change (⟪y₁.val.1 + y₂.val.1, D.B v⟫_ℂ).re = _
          rw [inner_add_left, Complex.add_re]
        map_smul' := fun r y => by
          change (⟪(r : ℂ) • y.val.1, D.B v⟫_ℂ).re = r * (⟪y.val.1, D.B v⟫_ℂ).re
          rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul] }
      (D.M * ‖v‖)
      (fun y => by
        calc |(⟪y.val.1, D.B v⟫_ℂ).re|
            ≤ ‖y.val.1‖ * ‖D.B v‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖y‖ * (D.M * ‖v‖) := mul_le_mul (by simp [RealView.norm_val])
              ((ContinuousLinearMap.le_opNorm D.B v).trans
                (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg v)))
              (norm_nonneg _) (norm_nonneg _)
          _ = D.M * ‖v‖ * ‖y‖ := by ring)
  let solveK : H₁ → K := fun v =>
    (hcoercK.continuousLinearEquivOfBilin.symm
      ((InnerProductSpace.toDual ℝ (RealView K)).symm (φK v))).val
  have hsolveK_eq : ∀ (v : H₁) (y : K), ⟪y.1, D.B (solveK v).1⟫_ℂ = ⟪y.1, D.B v⟫_ℂ := fun v y => by
    have hre : ∀ z : K, (⟪z.1, D.B (solveK v).1⟫_ℂ).re = (⟪z.1, D.B v⟫_ℂ).re := fun z => by
      have h := hcoercK.continuousLinearEquivOfBilin_apply
        (hcoercK.continuousLinearEquivOfBilin.symm
          ((InnerProductSpace.toDual ℝ (RealView K)).symm (φK v))) ⟨z⟩
      rw [hcoercK.continuousLinearEquivOfBilin.apply_symm_apply] at h
      have h2 : ⟪(InnerProductSpace.toDual ℝ (RealView K)).symm (φK v),
          (⟨z⟩ : RealView K)⟫_ℝ = φK v ⟨z⟩ :=
        InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := RealView K)
      exact h.symm.trans h2
    refine Complex.ext (hre y) ?_
    have h := hre (Complex.I • y)
    rw [show (Complex.I • y).1 = Complex.I • y.1 from rfl, inner_smul_left, inner_smul_left,
      Complex.conj_I] at h
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, neg_zero, zero_sub] at h
    linarith
  have hsolveK_uniq : ∀ (v : H₁) {x : K},
      (∀ y : K, ⟪y.1, D.B x.1⟫_ℂ = ⟪y.1, D.B v⟫_ℂ) → x = solveK v := fun v {x} hx => by
    have h0 : (⟪(x - solveK v).1, D.B (x - solveK v).1⟫_ℂ).re = 0 := by
      have hx' := hx (x - solveK v); have hs' := hsolveK_eq v (x - solveK v)
      rw [show (x - solveK v).1 = x.1 - (solveK v).1 from rfl, map_sub, inner_sub_right]
      change (⟪(x - solveK v).1, D.B x.1⟫_ℂ - ⟪(x - solveK v).1, D.B (solveK v).1⟫_ℂ).re = 0
      rw [hx', hs', sub_self, Complex.zero_re]
    have hacc := D.hacc (x - solveK v).1
    have hle0 : D.κ * ‖(x - solveK v).1‖ ^ 2 ≤ 0 := h0 ▸ hacc
    have hz : (x - solveK v).1 = 0 := by
      by_contra hne
      exact not_lt_of_ge hle0 (mul_pos D.hκ (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    exact sub_eq_zero.mp (Subtype.ext hz)
  have hsolveK_norm : ∀ v : H₁, ‖(solveK v).1‖ ≤ (D.M / D.κ) * ‖v‖ := fun v => by
    have hacc := D.hacc (solveK v).1
    rw [hsolveK_eq v (solveK v)] at hacc
    have hhi : (⟪(solveK v).1, D.B v⟫_ℂ).re ≤ D.M * ‖(solveK v).1‖ * ‖v‖ := by
      calc _ ≤ ‖(solveK v).1‖ * ‖D.B v‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖(solveK v).1‖ * (D.M * ‖v‖) := mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm D.B v).trans
              (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg v))) (norm_nonneg _)
        _ = D.M * ‖(solveK v).1‖ * ‖v‖ := by ring
    by_cases h0 : ‖(solveK v).1‖ = 0
    · rw [h0]; exact mul_nonneg (div_nonneg D.hM_pos.le D.hκ.le) (norm_nonneg v)
    · have hpos : 0 < ‖(solveK v).1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [div_mul_eq_mul_div, le_div_iff₀ D.hκ]; nlinarith
  let PR : H₁ →L[ℝ] H₁ :=
    LinearMap.mkContinuous
      { toFun := fun v => (solveK v).1
        map_add' := fun v₁ v₂ => congrArg Subtype.val
          (hsolveK_uniq (v₁ + v₂) (x := solveK v₁ + solveK v₂) fun y => by
            change ⟪y.1, D.B ((solveK v₁).1 + (solveK v₂).1)⟫_ℂ = _
            rw [map_add, map_add, inner_add_right, inner_add_right,
              hsolveK_eq v₁ y, hsolveK_eq v₂ y]).symm
        map_smul' := fun r v => congrArg Subtype.val
          (hsolveK_uniq (r • v) (x := r • solveK v) fun y => by
            change ⟪y.1, D.B (r • (solveK v).1)⟫_ℂ = ⟪y.1, D.B (r • v)⟫_ℂ
            rw [rsmul_eq_csmul r _, rsmul_eq_csmul r v,
              map_smul, map_smul, inner_smul_right, inner_smul_right, hsolveK_eq v y]).symm }
      (D.M / D.κ) hsolveK_norm
  let P : H₁ →L[ℂ] H₁ := clmOfReal PR (fun v => congrArg Subtype.val
    (hsolveK_uniq (Complex.I • v) (x := Complex.I • solveK v) fun y => by
      change ⟪y.1, D.B (Complex.I • (solveK v).1)⟫_ℂ = ⟪y.1, D.B (Complex.I • v)⟫_ℂ
      rw [map_smul, map_smul, inner_smul_right, inner_smul_right, hsolveK_eq v y]).symm)
  have hP_mem : ∀ v : H₁, P v ∈ D.clRangeT := fun v => (solveK v).2
  have hP_ker : ∀ v : H₁, v - P v ∈ D.kerTstarB := fun v u => by
    have hu : u.apply ∈ K := Submodule.le_topologicalClosure _ ⟨⟨u.val, u.mem⟩, rfl⟩
    rw [map_sub, inner_sub_right]
    change ⟪u.apply, D.B v⟫_ℂ - ⟪u.apply, D.B (solveK v).1⟫_ℂ = 0
    rw [hsolveK_eq v ⟨u.apply, hu⟩, sub_self]
  have hP_id : ∀ v ∈ D.clRangeT, P v = v := fun v hv =>
    congrArg Subtype.val (hsolveK_uniq v (x := ⟨v, hv⟩) fun _ => rfl).symm
  have hdisj2 : Disjoint D.kerTstarB D.clRangeT := by
    rw [Submodule.disjoint_def]; intro v hv1 hv2
    let S : Submodule ℂ H₁ :=
      { carrier := {y : H₁ | ⟪y, D.B v⟫_ℂ = 0}
        add_mem' := fun ha hb => by
          change ⟪_ + _, D.B v⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero]
        zero_mem' := by change ⟪(0 : H₁), D.B v⟫_ℂ = 0; rw [inner_zero_left]
        smul_mem' := fun z y hy => by
          change ⟪z • y, D.B v⟫_ℂ = 0; rw [inner_smul_left, hy, mul_zero] }
    have hker_cl : D.clRangeT ≤ S := by
      have hcl : IsClosed (S : Set H₁) :=
        isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
          continuous_const
      refine Submodule.topologicalClosure_minimal _ ?_ hcl
      rintro _ ⟨⟨u0, hu0⟩, rfl⟩; exact hv1 ⟨u0, hu0⟩
    have h0 : ⟪v, D.B v⟫_ℂ = 0 := hker_cl hv2
    have hacc := D.hacc v; rw [h0, Complex.zero_re] at hacc
    by_contra hne
    exact not_lt_of_ge hacc (mul_pos D.hκ (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  have hsup2 : D.kerTstarB ⊔ D.clRangeT = ⊤ :=
    eq_top_iff.mpr fun v _ => by
      rw [show v = (v - P v) + P v by abel]
      exact Submodule.add_mem_sup (hP_ker v) (hP_mem v)
  exact ⟨hpart1, hdisj2, hsup2, P, hP_mem, hP_ker, hP_id,
    ContinuousLinearMap.opNorm_le_bound P (div_nonneg D.hM_pos.le D.hκ.le) hsolveK_norm⟩

end AKMData

end BotgeAnalysis2Lean.Frontiers
