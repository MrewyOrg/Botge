/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.SmoothMetric
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Levi-Civita connection, curvature tensors, and algebraic symmetries on `(𝕋ⁿ, g)`

For any smooth uniformly elliptic `ℤⁿ`-periodic Riemannian metric `g : SmoothMetric n`, this
module constructs the classical differential geometry directly in `SmoothPeriodic n`:

* `gEntry`, `gInvEntry`, `detSmooth`, `sqrtDetSmooth`: smooth periodic metric components,
  determinant, and volume density `√(det g)`.
* `christoffel`: Levi-Civita Christoffel symbols `Γ^k_{ij}`.
* `christoffel_symm` (torsion-freeness), `partialDeriv_gEntry` & `partialDeriv_gInvEntry`
  (metric compatibility), and `partialDeriv_sqrtDetSmooth` (Voss–Weyl identity).
* `covDeriv1`: covariant derivative `(∇^g_i ω)_j = ∂_i ω_j - ∑_k Γ^k_{ij} ω_k` on 1-forms,
  and `covDeriv2`: full second covariant derivative `(∇²_{i,j} ω)_k` on 1-forms.
* `riemann`, `rmnLow`, `ricci`, `scalarCurvature`: curvature tensors with verified sign
  convention `Ric_{jk} = ∑_i R^i_{ijk}` (`Ric = +g` on the unit sphere), Ricci identity
  `(∇²_{i,j} - ∇²_{j,i}) ω_k = - ∑_p R^p_{ijk} ω_p`, all algebraic symmetries of `R_{lkij}`,
  and the exact Bochner contraction `∑_{a,b} g^{ab} R_{labi} = -Ric_{li}`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff
open BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: Smooth periodic algebra helpers and metric components -/

private theorem contDiff_finset_sum_lc {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (∞ : ℕ∞ω) (f i)) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem sp_ext {n : ℕ} {a b : SmoothPeriodic n} (h : ∀ x, a x = b x) : a = b := by
  cases a; cases b; congr 1; exact funext h

theorem sp_add_apply {n : ℕ} (a b : SmoothPeriodic n) (x : Fin n → ℝ) :
    (a + b) x = a x + b x := rfl

theorem sp_sub_apply {n : ℕ} (a b : SmoothPeriodic n) (x : Fin n → ℝ) :
    (a - b) x = a x - b x := rfl

theorem sp_mul_apply {n : ℕ} (a b : SmoothPeriodic n) (x : Fin n → ℝ) :
    (a * b) x = a x * b x := rfl

theorem sp_neg_apply {n : ℕ} (a : SmoothPeriodic n) (x : Fin n → ℝ) :
    (-a) x = -a x := rfl

theorem sp_smul_apply {n : ℕ} (c : ℝ) (a : SmoothPeriodic n) (x : Fin n → ℝ) :
    (c • a) x = c * a x := rfl

theorem sp_zero_apply {n : ℕ} (x : Fin n → ℝ) : (0 : SmoothPeriodic n) x = 0 := rfl

theorem sp_one_apply {n : ℕ} (x : Fin n → ℝ) : (1 : SmoothPeriodic n) x = 1 := rfl

/-- Constant smooth periodic function `x ↦ c`. -/
def spConst (n : ℕ) (c : ℝ) : SmoothPeriodic n where
  toFun _ := c
  smooth := contDiff_const
  periodic _ _ := rfl

theorem sp_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SmoothPeriodic n)
    (x : Fin n → ℝ) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Smooth periodic metric entry `g_{ij}`. -/
def gEntry {n : ℕ} (g : SmoothMetric n) (i j : Fin n) : SmoothPeriodic n where
  toFun x := g.g x i j
  smooth := g.smooth i j
  periodic x k := congrArg (fun M => M i j) (g.entry_eq_periodic x k)

/-- Smooth periodic inverse metric entry `g^{ij}`. -/
def gInvEntry {n : ℕ} (g : SmoothMetric n) (i j : Fin n) : SmoothPeriodic n where
  toFun x := (g.g x)⁻¹ i j
  smooth := g.inv_entry_smooth i j
  periodic x k := congrArg (fun M => M⁻¹ i j) (g.entry_eq_periodic x k)

/-- Smooth periodic metric determinant `det g`. -/
def detSmooth {n : ℕ} (g : SmoothMetric n) : SmoothPeriodic n where
  toFun x := (g.g x).det
  smooth := g.det_smooth
  periodic x k := congrArg Matrix.det (g.entry_eq_periodic x k)

/-- Smooth periodic Riemannian volume density `√(det g)`. -/
def sqrtDetSmooth {n : ℕ} (g : SmoothMetric n) : SmoothPeriodic n where
  toFun x := Real.sqrt (g.g x).det
  smooth := g.sqrt_det_smooth
  periodic x k := congrArg (fun M => Real.sqrt M.det) (g.entry_eq_periodic x k)

/-- Smooth periodic reciprocal volume density `(√(det g))⁻¹`. -/
def invSqrtDetSmooth {n : ℕ} (g : SmoothMetric n) : SmoothPeriodic n where
  toFun x := (Real.sqrt (g.g x).det)⁻¹
  smooth := g.inv_sqrt_det_smooth
  periodic x k := congrArg (fun M => (Real.sqrt M.det)⁻¹) (g.entry_eq_periodic x k)

theorem gEntry_symm {n : ℕ} (g : SmoothMetric n) (i j : Fin n) :
    gEntry g i j = gEntry g j i :=
  sp_ext fun x => by
    change g.g x i j = g.g x j i
    exact congrFun (congrFun (g.symm x) j) i

theorem gInvEntry_symm {n : ℕ} (g : SmoothMetric n) (i j : Fin n) :
    gInvEntry g i j = gInvEntry g j i :=
  sp_ext fun x => by
    change (g.g x)⁻¹ i j = (g.g x)⁻¹ j i
    have hinv_symm : (g.g x)⁻¹.transpose = (g.g x)⁻¹ := by
      have hgt : (g.g x).transpose = g.g x := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (g.symm x).eq
      rw [Matrix.transpose_nonsing_inv, hgt]
    exact congrFun (congrFun hinv_symm j) i

theorem gInv_mul_g {n : ℕ} (g : SmoothMetric n) (i j : Fin n) (x : Fin n → ℝ) :
    ∑ k : Fin n, gInvEntry g i k x * gEntry g k j x = if i = j then 1 else 0 := by
  have hunit : IsUnit (g.g x).det := isUnit_iff_ne_zero.mpr (g.det_pos x).ne'
  have hm := congrFun (congrFun (Matrix.nonsing_inv_mul (g.g x) hunit) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply, gInvEntry, gEntry] using hm

theorem g_mul_gInv {n : ℕ} (g : SmoothMetric n) (i j : Fin n) (x : Fin n → ℝ) :
    ∑ k : Fin n, gEntry g i k x * gInvEntry g k j x = if i = j then 1 else 0 := by
  have hunit : IsUnit (g.g x).det := isUnit_iff_ne_zero.mpr (g.det_pos x).ne'
  have hm := congrFun (congrFun (Matrix.mul_nonsing_inv (g.g x) hunit) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply, gInvEntry, gEntry] using hm

theorem gInv_posDef {n : ℕ} (g : SmoothMetric n) (x : Fin n → ℝ) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * v i * v j := by
  let w : Fin n → ℝ := fun k => ∑ i : Fin n, gInvEntry g k i x * v i
  have hgw : ∀ j : Fin n, ∑ k : Fin n, gEntry g j k x * w k = v j := fun j => by
    dsimp only [w]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i : Fin n, ∑ k : Fin n, gEntry g j k x * (gInvEntry g k i x * v i)
        = ∑ i : Fin n, (∑ k : Fin n, gEntry g j k x * gInvEntry g k i x) * v i :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; simp_rw [mul_assoc]
      _ = ∑ i : Fin n, (if j = i then (1 : ℝ) else 0) * v i :=
          Finset.sum_congr rfl fun i _ => by rw [g_mul_gInv]
      _ = v j := by simp
  have heq : ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * v i * v j =
      ∑ k : Fin n, ∑ l : Fin n, gEntry g k l x * w k * w l := by
    calc ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * v i * v j
        = ∑ j : Fin n, (∑ i : Fin n, gInvEntry g j i x * v i) * v j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by
              rw [show gInvEntry g i j x = gInvEntry g j i x from
                congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g i j)]
      _ = ∑ j : Fin n, w j * (∑ l : Fin n, gEntry g j l x * w l) :=
          Finset.sum_congr rfl fun j _ => by rw [hgw j]
      _ = ∑ j : Fin n, ∑ l : Fin n, gEntry g j l x * w j * w l :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [heq]
  have hb := (g.isSpectralBounded x).2.2.2.1 w
  have hdot : ∑ k : Fin n, w k ^ 2 ≥ 0 := Finset.sum_nonneg fun k _ => sq_nonneg (w k)
  have hquad : ∑ k : Fin n, ∑ l : Fin n, gEntry g k l x * w k * w l =
      ∑ k : Fin n, ∑ l : Fin n, w k * g.g x k l * w l :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      change g.g x k l * w k * w l = _; ring
  rw [hquad]
  exact le_trans (mul_nonneg g.hc₀.le hdot) (by
    simpa [Matrix.mulVec, dotProduct, sq, mul_assoc, Finset.mul_sum] using hb)

theorem gInv_posDef_strict {n : ℕ} (g : SmoothMetric n) (x : Fin n → ℝ) (v : Fin n → ℝ)
    (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * v i * v j := by
  let w : Fin n → ℝ := fun k => ∑ i : Fin n, gInvEntry g k i x * v i
  have hgw : ∀ j : Fin n, ∑ k : Fin n, gEntry g j k x * w k = v j := fun j => by
    dsimp only [w]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i : Fin n, ∑ k : Fin n, gEntry g j k x * (gInvEntry g k i x * v i)
        = ∑ i : Fin n, (∑ k : Fin n, gEntry g j k x * gInvEntry g k i x) * v i :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; simp_rw [mul_assoc]
      _ = ∑ i : Fin n, (if j = i then (1 : ℝ) else 0) * v i :=
          Finset.sum_congr rfl fun i _ => by rw [g_mul_gInv]
      _ = v j := by simp
  have hw_ne : w ≠ 0 := fun hw0 => hv (funext fun j => by rw [← hgw j, hw0]; simp)
  have heq : ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * v i * v j =
      ∑ k : Fin n, ∑ l : Fin n, w k * g.g x k l * w l := by
    calc ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * v i * v j
        = ∑ j : Fin n, w j * (∑ l : Fin n, gEntry g j l x * w l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hgw j]
          change ∑ i : Fin n, gInvEntry g i j x * v i * v j =
            (∑ i : Fin n, gInvEntry g j i x * v i) * v j
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by
            rw [show gInvEntry g i j x = gInvEntry g j i x from
              congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g i j)]
      _ = ∑ k : Fin n, ∑ l : Fin n, w k * g.g x k l * w l :=
          Finset.sum_congr rfl fun k _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by
              change w k * (g.g x k l * w l) = _; ring
  rw [heq]
  have ⟨k₀, hk₀⟩ : ∃ k₀, w k₀ ≠ 0 := Function.ne_iff.mp hw_ne
  have hdot_pos : 0 < ∑ k : Fin n, w k ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
      (Finset.single_le_sum (fun k _ => sq_nonneg (w k)) (Finset.mem_univ k₀))
  have hb := (g.isSpectralBounded x).2.2.2.1 w
  exact lt_of_lt_of_le (mul_pos g.hc₀ hdot_pos) (by
    simpa [Matrix.mulVec, dotProduct, sq, mul_assoc, Finset.mul_sum] using hb)

/-! ### Part 2: Partial derivative rules on `SmoothPeriodic n` -/

theorem sp_pd_apply {n : ℕ} (j : Fin n) (a : SmoothPeriodic n) (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n j a x = fderiv ℝ a.toFun x (Pi.single j (1 : ℝ)) := rfl

theorem sp_pd_add {n : ℕ} (j : Fin n) (a b : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (a + b) =
      SmoothPeriodic.partialDeriv n j a + SmoothPeriodic.partialDeriv n j b :=
  sp_ext fun x => by
    change fderiv ℝ (a.toFun + b.toFun) x _ = _
    rw [((a.smooth.differentiable (by simp) x).hasFDerivAt.add
      (b.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl

theorem sp_pd_sub {n : ℕ} (j : Fin n) (a b : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (a - b) =
      SmoothPeriodic.partialDeriv n j a - SmoothPeriodic.partialDeriv n j b :=
  sp_ext fun x => by
    change fderiv ℝ (a.toFun - b.toFun) x _ = _
    rw [((a.smooth.differentiable (by simp) x).hasFDerivAt.sub
      (b.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl

theorem sp_pd_neg {n : ℕ} (j : Fin n) (a : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (-a) = -SmoothPeriodic.partialDeriv n j a :=
  sp_ext fun x => by
    change fderiv ℝ (-a.toFun) x _ = _
    rw [((a.smooth.differentiable (by simp) x).hasFDerivAt.neg).fderiv]; rfl

theorem sp_pd_smul {n : ℕ} (j : Fin n) (c : ℝ) (a : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (c • a) = c • SmoothPeriodic.partialDeriv n j a :=
  sp_ext fun x => by
    change fderiv ℝ (c • a.toFun) x _ = _
    rw [((a.smooth.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv]; rfl

theorem sp_pd_mul {n : ℕ} (j : Fin n) (a b : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (a * b) =
      SmoothPeriodic.partialDeriv n j a * b + a * SmoothPeriodic.partialDeriv n j b :=
  sp_ext fun x => by
    change fderiv ℝ (a.toFun * b.toFun) x (Pi.single j 1) = _
    have ha : HasFDerivAt a.toFun (fderiv ℝ a.toFun x) x :=
      (a.smooth.differentiable (by simp) x).hasFDerivAt
    have hb : HasFDerivAt b.toFun (fderiv ℝ b.toFun x) x :=
      (b.smooth.differentiable (by simp) x).hasFDerivAt
    rw [(ha.mul hb).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, sp_add_apply, sp_mul_apply, sp_pd_apply]
    ring

theorem sp_pd_sum {n : ℕ} {ι : Type*} (j : Fin n) (s : Finset ι) (f : ι → SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (∑ i ∈ s, f i) =
      ∑ i ∈ s, SmoothPeriodic.partialDeriv n j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact sp_ext fun x => by
      change fderiv ℝ (fun _ : Fin n → ℝ => (0 : ℝ)) x _ = 0
      simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sp_pd_add, ih]

theorem sp_pd_comm {n : ℕ} (i j : Fin n) (a : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n i (SmoothPeriodic.partialDeriv n j a) =
      SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n i a) := by
  apply sp_ext; intro x
  have hsym := ContDiffAt.isSymmSndFDerivAt (x := x) (n := (2 : ℕ∞ω))
    (a.smooth.of_le (by simp)).contDiffAt (by norm_num)
  have h1 : fderiv ℝ (fun y => fderiv ℝ a.toFun y (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ a.toFun) x (Pi.single i 1) (Pi.single j 1) := by
    have hd : HasFDerivAt (fderiv ℝ a.toFun) (fderiv ℝ (fderiv ℝ a.toFun) x) x :=
      ((a.smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
    have hev := (hd.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)).fderiv
    rw [hev]; simp
  have h2 : fderiv ℝ (fun y => fderiv ℝ a.toFun y (Pi.single i 1)) x (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ a.toFun) x (Pi.single j 1) (Pi.single i 1) := by
    have hd : HasFDerivAt (fderiv ℝ a.toFun) (fderiv ℝ (fderiv ℝ a.toFun) x) x :=
      ((a.smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
    have hev := (hd.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)).fderiv
    rw [hev]; simp
  change fderiv ℝ (fun y => fderiv ℝ a.toFun y (Pi.single j 1)) x (Pi.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ a.toFun y (Pi.single i 1)) x (Pi.single j 1)
  rw [h1, h2]
  exact hsym.eq (Pi.single i 1) (Pi.single j 1)

theorem sp_pd_const {n : ℕ} (j : Fin n) (c : ℝ) :
    SmoothPeriodic.partialDeriv n j (spConst n c) = 0 :=
  sp_ext fun x => by
    change fderiv ℝ (fun _ : Fin n → ℝ => c) x _ = 0
    simp

theorem sp_pd_inv {n : ℕ} (j : Fin n) (a : SmoothPeriodic n) (hpos : ∀ x, a x ≠ 0) :
    let aInv : SmoothPeriodic n :=
      { toFun := fun x => (a x)⁻¹
        smooth := contDiff_iff_contDiffAt.mpr fun x =>
          (a.smooth.contDiffAt).inv (hpos x)
        periodic := fun x k => congrArg Inv.inv (a.periodic x k) }
    SmoothPeriodic.partialDeriv n j aInv = -(aInv * aInv * SmoothPeriodic.partialDeriv n j a) := by
  intro aInv
  have h1 : a * aInv = spConst n 1 := sp_ext fun x => mul_inv_cancel₀ (hpos x)
  have hd := congrArg (SmoothPeriodic.partialDeriv n j) h1
  rw [sp_pd_mul, sp_pd_const] at hd
  apply sp_ext; intro x
  have hx := congrArg (fun f : SmoothPeriodic n => f x) hd
  simp only [sp_add_apply, sp_mul_apply, sp_zero_apply, sp_neg_apply] at hx ⊢
  have hax := hpos x
  have : aInv x * (SmoothPeriodic.partialDeriv n j a x * aInv x +
      a x * SmoothPeriodic.partialDeriv n j aInv x) = 0 := by rw [hx, mul_zero]
  have hcancel : aInv x * a x = 1 := inv_mul_cancel₀ hax
  linear_combination this - SmoothPeriodic.partialDeriv n j aInv x * hcancel

theorem sp_pd_sqrt {n : ℕ} (j : Fin n) (a : SmoothPeriodic n) (hpos : ∀ x, 0 < a x)
    (x : Fin n → ℝ) :
    let aSqrt : SmoothPeriodic n :=
      { toFun := fun y => Real.sqrt (a y)
        smooth := contDiff_iff_contDiffAt.mpr fun y =>
          (a.smooth.contDiffAt).sqrt (hpos y).ne'
        periodic := fun y k => congrArg Real.sqrt (a.periodic y k) }
    SmoothPeriodic.partialDeriv n j aSqrt x =
      (2 * aSqrt x)⁻¹ * SmoothPeriodic.partialDeriv n j a x := by
  intro aSqrt
  have hsq : aSqrt * aSqrt = a := sp_ext fun y => Real.mul_self_sqrt (hpos y).le
  have hd := congrArg (fun f : SmoothPeriodic n => (SmoothPeriodic.partialDeriv n j f) x) hsq
  rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply] at hd
  have hne : aSqrt x ≠ 0 := (Real.sqrt_pos.mpr (hpos x)).ne'
  have h2ne : 2 * aSqrt x ≠ 0 := mul_ne_zero two_ne_zero hne
  field_simp [h2ne]
  linarith

private theorem hasFDerivAt_finset_prod {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    HasFDerivAt (fun y => ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • fderiv ℝ (f i) x) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) x
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := (hf a (Finset.mem_insert_self a s)).hasFDerivAt
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert hfa.mul hfs using 1
    ext v
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, Finset.erase_insert ha]
    rw [Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (f := fun j => f j x) (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- Jacobi's formula for the partial derivative of the metric determinant:
`∂_m (det g) = (det g) * ∑ j k, g^{jk} ∂_m g_{jk}`. -/
theorem partialDeriv_detSmooth {n : ℕ} (g : SmoothMetric n) (m : Fin n) (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n m (detSmooth g) x =
      detSmooth g x * ∑ j : Fin n, ∑ k : Fin n,
        gInvEntry g j k x * SmoothPeriodic.partialDeriv n m (gEntry g j k) x := by
  have hdet_eq : (detSmooth g).toFun =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ a : Fin n, g.g y a (σ a) :=
    funext fun y => by
      change (g.g y).det = _
      rw [← Matrix.det_transpose, Matrix.det_apply']
      rfl
  have hderiv : fderiv ℝ (detSmooth g).toFun x (Pi.single m 1) =
      ∑ a : Fin n, ∑ b : Fin n,
        (g.g x).adjugate b a * fderiv ℝ (fun y => g.g y a b) x (Pi.single m 1) := by
    rw [hdet_eq]
    have hsum : HasFDerivAt
        (fun y => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ a : Fin n, g.g y a (σ a))
        (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤˣ) : ℝ) •
            ∑ a : Fin n, (∏ c ∈ Finset.univ.erase a, g.g x c (σ c)) •
              fderiv ℝ (fun y => g.g y a (σ a)) x) x := by
      refine HasFDerivAt.fun_sum fun σ _ => ?_
      exact ((hasFDerivAt_finset_prod (s := Finset.univ) (f := fun a y => g.g y a (σ a)) x
        fun a _ => (g.smooth a (σ a)).differentiable (by simp) x).const_smul
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ))
    rw [hsum.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h_inner : ∀ σ : Equiv.Perm (Fin n),
        (∏ c ∈ Finset.univ.erase a, g.g x c (σ c)) *
          fderiv ℝ (fun y => g.g y a (σ a)) x (Pi.single m 1) =
        ∑ b : Fin n,
          (∏ c ∈ Finset.univ.erase a, g.g x c (σ c)) *
            (if σ a = b then fderiv ℝ (fun y => g.g y a b) x (Pi.single m 1) else 0) :=
      fun σ => by simp
    simp_rw [h_inner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hadj : (g.g x).adjugate b a =
        ∑ σ : Equiv.Perm (Fin n),
          if σ a = b then
            ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ c ∈ Finset.univ.erase a, g.g x c (σ c)
          else 0 := by
      rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      change ((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
          ((g.g x).updateRow a (Pi.single b 1) a (σ a) *
            ∏ c ∈ Finset.univ.erase a, (g.g x).updateRow a (Pi.single b 1) c (σ c)) = _
      by_cases hσa : σ a = b
      · rw [ite_eq_left hσa, Matrix.updateRow_self, hσa, Pi.single_eq_same, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun c hc => ?_
        rw [Matrix.updateRow_ne (Finset.mem_erase.mp hc).1]
      · rw [ite_eq_right hσa, Matrix.updateRow_self, Pi.single_eq_of_ne hσa, zero_mul, mul_zero]
    rw [hadj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  change fderiv ℝ (detSmooth g).toFun x (Pi.single m 1) = _
  rw [hderiv]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hinv_eq : (g.g x)⁻¹ a b = (g.g x).det⁻¹ * (g.g x).adjugate a b := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have hdet_ne : (g.g x).det ≠ 0 := (g.det_pos x).ne'
  have hadj_symm : (g.g x).adjugate b a = (g.g x).adjugate a b := by
    have hgt : (g.g x).transpose = g.g x := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (g.symm x).eq
    have h : (g.g x).adjugate.transpose = (g.g x).adjugate := by
      rw [Matrix.adjugate_transpose, hgt]
    exact congrFun (congrFun h a) b
  change (g.g x).adjugate b a * fderiv ℝ (fun y => g.g y a b) x (Pi.single m 1) =
    (g.g x).det * ((g.g x)⁻¹ a b * fderiv ℝ (fun y => g.g y a b) x (Pi.single m 1))
  rw [hadj_symm, hinv_eq]
  field_simp [hdet_ne]

/-! ### Part 3: Christoffel symbols, metric compatibility, and Voss–Weyl identity -/

/-- Levi-Civita Christoffel symbol
`Γ^k_{ij} = (1/2) ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
def christoffel {n : ℕ} (g : SmoothMetric n) (k i j : Fin n) : SmoothPeriodic n :=
  (1 / 2 : ℝ) • ∑ l : Fin n, gInvEntry g k l *
    (SmoothPeriodic.partialDeriv n i (gEntry g j l) +
     SmoothPeriodic.partialDeriv n j (gEntry g i l) -
     SmoothPeriodic.partialDeriv n l (gEntry g i j))

/-- Torsion-freeness of the Levi-Civita connection: `Γ^k_{ij} = Γ^k_{ji}`. -/
theorem christoffel_symm {n : ℕ} (g : SmoothMetric n) (k i j : Fin n) :
    christoffel g k i j = christoffel g k j i := by
  apply sp_ext; intro x
  simp only [christoffel, sp_smul_apply, sp_sum_apply, sp_mul_apply, sp_sub_apply, sp_add_apply]
  congr 1; refine Finset.sum_congr rfl fun l _ => ?_
  rw [gEntry_symm g i j]; ring

/-- Lowered Christoffel symbol `∑_l g_{kl} Γ^l_{ij} = (1/2)(∂_i g_{jk} + ∂_j g_{ik} - ∂_k g_{ij})`.
-/
theorem g_mul_christoffel {n : ℕ} (g : SmoothMetric n) (k i j : Fin n) (x : Fin n → ℝ) :
    ∑ l : Fin n, gEntry g k l x * christoffel g l i j x =
      (1 / 2 : ℝ) * (SmoothPeriodic.partialDeriv n i (gEntry g j k) x +
                     SmoothPeriodic.partialDeriv n j (gEntry g i k) x -
                     SmoothPeriodic.partialDeriv n k (gEntry g i j) x) := by
  simp only [christoffel, sp_smul_apply, sp_sum_apply, sp_mul_apply, sp_sub_apply, sp_add_apply]
  have hpull : ∑ l : Fin n, gEntry g k l x *
      ((1 / 2 : ℝ) * ∑ r : Fin n, gInvEntry g l r x *
        (SmoothPeriodic.partialDeriv n i (gEntry g j r) x +
         SmoothPeriodic.partialDeriv n j (gEntry g i r) x -
         SmoothPeriodic.partialDeriv n r (gEntry g i j) x)) =
      (1 / 2 : ℝ) * ∑ r : Fin n, (∑ l : Fin n, gEntry g k l x * gInvEntry g l r x) *
        (SmoothPeriodic.partialDeriv n i (gEntry g j r) x +
         SmoothPeriodic.partialDeriv n j (gEntry g i r) x -
         SmoothPeriodic.partialDeriv n r (gEntry g i j) x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hpull]
  congr 1
  simp_rw [g_mul_gInv, ite_mul, one_mul, zero_mul]
  simp

/-- Metric compatibility (lower indices):
`∂_k g_{ij} = ∑_l (Γ^l_{ki} g_{lj} + Γ^l_{kj} g_{il})`. -/
theorem partialDeriv_gEntry {n : ℕ} (g : SmoothMetric n) (k i j : Fin n) (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n k (gEntry g i j) x =
      ∑ l : Fin n, (christoffel g l k i x * gEntry g l j x +
                    christoffel g l k j x * gEntry g i l x) := by
  have h1 := g_mul_christoffel g j k i x
  have h2 := g_mul_christoffel g i k j x
  rw [Finset.sum_add_distrib]
  have s1 : ∑ l : Fin n, christoffel g l k i x * gEntry g l j x =
      ∑ l : Fin n, gEntry g j l x * christoffel g l k i x :=
    Finset.sum_congr rfl fun l _ => by
      rw [show gEntry g l j x = gEntry g j l x from
        congrArg (fun f : SmoothPeriodic n => f x) (gEntry_symm g l j)]
      ring
  have s2 : ∑ l : Fin n, christoffel g l k j x * gEntry g i l x =
      ∑ l : Fin n, gEntry g i l x * christoffel g l k j x :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [s1, s2, h1, h2, gEntry_symm g k i, gEntry_symm g j i, gEntry_symm g k j]
  ring

/-- Metric compatibility (upper indices):
`∂_k g^{ij} = - ∑_l (Γ^i_{kl} g^{lj} + Γ^j_{kl} g^{il})`. -/
theorem partialDeriv_gInvEntry {n : ℕ} (g : SmoothMetric n) (k i j : Fin n) (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n k (gInvEntry g i j) x =
      - ∑ l : Fin n, (christoffel g i k l x * gInvEntry g l j x +
                      christoffel g j k l x * gInvEntry g i l x) := by
  have hprod : ∀ a : Fin n,
      SmoothPeriodic.partialDeriv n k
        (∑ p : Fin n, gInvEntry g i p * gEntry g p a) x = 0 := fun a => by
    have heq : (∑ p : Fin n, gInvEntry g i p * gEntry g p a) =
        spConst n (if i = a then 1 else 0) :=
      sp_ext fun y => by rw [sp_sum_apply]; exact gInv_mul_g g i a y
    rw [heq, sp_pd_const, sp_zero_apply]
  have hrel : ∀ a : Fin n,
      ∑ p : Fin n, SmoothPeriodic.partialDeriv n k (gInvEntry g i p) x * gEntry g p a x =
      - ∑ p : Fin n, gInvEntry g i p x * SmoothPeriodic.partialDeriv n k (gEntry g p a) x :=
    fun a => by
      have hp := hprod a
      rw [sp_pd_sum, sp_sum_apply] at hp
      simp_rw [sp_pd_mul, sp_add_apply, sp_mul_apply, Finset.sum_add_distrib] at hp
      linarith
  have h1 : SmoothPeriodic.partialDeriv n k (gInvEntry g i j) x =
      ∑ a : Fin n, (∑ p : Fin n,
        SmoothPeriodic.partialDeriv n k (gInvEntry g i p) x * gEntry g p a x) *
        gInvEntry g a j x := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc SmoothPeriodic.partialDeriv n k (gInvEntry g i j) x
        = ∑ p : Fin n, SmoothPeriodic.partialDeriv n k (gInvEntry g i p) x *
            (if p = j then 1 else 0) := by simp
      _ = ∑ p : Fin n, SmoothPeriodic.partialDeriv n k (gInvEntry g i p) x *
            ∑ a : Fin n, gEntry g p a x * gInvEntry g a j x :=
          Finset.sum_congr rfl fun p _ => by rw [g_mul_gInv]
      _ = ∑ p : Fin n, ∑ a : Fin n,
            SmoothPeriodic.partialDeriv n k (gInvEntry g i p) x * gEntry g p a x *
              gInvEntry g a j x :=
          Finset.sum_congr rfl fun p _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1]
  simp_rw [hrel, neg_mul, Finset.sum_neg_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  have hterm1 :
      ∑ a : Fin n, ∑ p : Fin n, ∑ l : Fin n,
        gInvEntry g i p x * (christoffel g l k a x * gEntry g p l x) * gInvEntry g a j x =
      ∑ a : Fin n, christoffel g i k a x * gInvEntry g a j x :=
    calc ∑ a : Fin n, ∑ p : Fin n, ∑ l : Fin n,
            gInvEntry g i p x * (christoffel g l k a x * gEntry g p l x) * gInvEntry g a j x
        = ∑ a : Fin n, ∑ l : Fin n,
            (∑ p : Fin n, gInvEntry g i p x * gEntry g p l x) *
              christoffel g l k a x * gInvEntry g a j x :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => by
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ a : Fin n, christoffel g i k a x * gInvEntry g a j x := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [gInv_mul_g, ite_mul, one_mul, zero_mul]
          simp
  have hterm2 :
      ∑ a : Fin n, ∑ p : Fin n, ∑ l : Fin n,
        gInvEntry g i p x * (christoffel g l k p x * gEntry g l a x) * gInvEntry g a j x =
      ∑ p : Fin n, christoffel g j k p x * gInvEntry g i p x := by
    rw [Finset.sum_comm]
    have ht1 : ∀ p : Fin n,
        ∑ a : Fin n, ∑ l : Fin n,
          gInvEntry g i p x * (christoffel g l k p x * gEntry g l a x) * gInvEntry g a j x =
        ∑ l : Fin n, gInvEntry g i p x * christoffel g l k p x *
          (∑ a : Fin n, gEntry g l a x * gInvEntry g a j x) := fun p => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    exact Finset.sum_congr rfl fun p _ => by
      rw [ht1 p]; simp_rw [g_mul_gInv, mul_ite, mul_one, mul_zero]; simp [mul_comm]
  calc ∑ a : Fin n, ∑ p : Fin n,
          gInvEntry g i p x * SmoothPeriodic.partialDeriv n k (gEntry g p a) x * gInvEntry g a j x
      = ∑ a : Fin n, ∑ p : Fin n,
          gInvEntry g i p x *
            (∑ l : Fin n, (christoffel g l k p x * gEntry g l a x +
                           christoffel g l k a x * gEntry g p l x)) * gInvEntry g a j x := by
        simp_rw [partialDeriv_gEntry]
    _ = (∑ a : Fin n, ∑ p : Fin n, ∑ l : Fin n,
          gInvEntry g i p x * (christoffel g l k p x * gEntry g l a x) * gInvEntry g a j x) +
        (∑ a : Fin n, ∑ p : Fin n, ∑ l : Fin n,
          gInvEntry g i p x * (christoffel g l k a x * gEntry g p l x) * gInvEntry g a j x) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
    _ = (∑ p : Fin n, christoffel g j k p x * gInvEntry g i p x) +
        (∑ a : Fin n, christoffel g i k a x * gInvEntry g a j x) := by
        rw [hterm2, hterm1]
    _ = ∑ l : Fin n, (christoffel g i k l x * gInvEntry g l j x +
                      christoffel g j k l x * gInvEntry g i l x) := by
        rw [add_comm, Finset.sum_add_distrib]

/-- **Voss–Weyl identity**: `∂_i (√det g) = √(det g) * ∑_k Γ^k_{ik}`. -/
theorem partialDeriv_sqrtDetSmooth {n : ℕ} (g : SmoothMetric n) (i : Fin n) (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n i (sqrtDetSmooth g) x =
      sqrtDetSmooth g x * ∑ k : Fin n, christoffel g k i k x := by
  have htrace : ∑ k : Fin n, christoffel g k i k x =
      (1 / 2 : ℝ) * ∑ k : Fin n, ∑ l : Fin n,
        gInvEntry g k l x * SmoothPeriodic.partialDeriv n i (gEntry g k l) x := by
    simp only [christoffel, sp_smul_apply, sp_sum_apply, sp_mul_apply, sp_sub_apply, sp_add_apply]
    rw [← Finset.mul_sum]
    congr 1
    have hanti : ∑ k : Fin n, ∑ l : Fin n, gInvEntry g k l x *
        (SmoothPeriodic.partialDeriv n k (gEntry g i l) x -
         SmoothPeriodic.partialDeriv n l (gEntry g i k) x) = 0 := by
      have hswap : ∑ k : Fin n, ∑ l : Fin n,
          gInvEntry g k l x * SmoothPeriodic.partialDeriv n l (gEntry g i k) x =
          ∑ k : Fin n, ∑ l : Fin n,
          gInvEntry g k l x * SmoothPeriodic.partialDeriv n k (gEntry g i l) x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          rw [show gInvEntry g l k x = gInvEntry g k l x from
            congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g l k)]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
    calc ∑ k : Fin n, ∑ l : Fin n, gInvEntry g k l x *
            (SmoothPeriodic.partialDeriv n i (gEntry g k l) x +
             SmoothPeriodic.partialDeriv n k (gEntry g i l) x -
             SmoothPeriodic.partialDeriv n l (gEntry g i k) x)
        = (∑ k : Fin n, ∑ l : Fin n,
            gInvEntry g k l x * SmoothPeriodic.partialDeriv n i (gEntry g k l) x) +
          (∑ k : Fin n, ∑ l : Fin n, gInvEntry g k l x *
            (SmoothPeriodic.partialDeriv n k (gEntry g i l) x -
             SmoothPeriodic.partialDeriv n l (gEntry g i k) x)) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k : Fin n, ∑ l : Fin n,
            gInvEntry g k l x * SmoothPeriodic.partialDeriv n i (gEntry g k l) x := by
          rw [hanti, add_zero]
  have hsq : SmoothPeriodic.partialDeriv n i (sqrtDetSmooth g) x =
      (2 * sqrtDetSmooth g x)⁻¹ * SmoothPeriodic.partialDeriv n i (detSmooth g) x :=
    sp_pd_sqrt i (detSmooth g) g.det_pos x
  rw [hsq, partialDeriv_detSmooth, htrace]
  have hsd_pos : 0 < sqrtDetSmooth g x := Real.sqrt_pos.mpr (g.det_pos x)
  have hdet_eq : detSmooth g x = sqrtDetSmooth g x * sqrtDetSmooth g x :=
    (Real.mul_self_sqrt (g.det_pos x).le).symm
  rw [hdet_eq]
  field_simp [hsd_pos.ne']

/-! ### Part 4: Covariant derivatives, curvature tensors, and algebraic symmetries -/

/-- Covariant derivative of a smooth 1-form `eta`:
`(∇^g_i eta)_j = ∂_i eta_j - ∑_k Γ^k_{ij} eta_k`. -/
def covDeriv1 {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n)
    (i j : Fin n) : SmoothPeriodic n :=
  SmoothPeriodic.partialDeriv n i (eta j) - ∑ k : Fin n, christoffel g k i j * eta k

/-- Second covariant derivative of a smooth 1-form `eta`:
`(∇²_{i,j} eta)_k = ∂_i (∇_j eta)_k - ∑_p Γ^p_{ij} (∇_p eta)_k - ∑_p Γ^p_{ik} (∇_j eta)_p`. -/
def covDeriv2 {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n)
    (i j k : Fin n) : SmoothPeriodic n :=
  SmoothPeriodic.partialDeriv n i (covDeriv1 g eta j k) -
    ∑ p : Fin n, christoffel g p i j * covDeriv1 g eta p k -
    ∑ p : Fin n, christoffel g p i k * covDeriv1 g eta j p

/-- Riemann curvature tensor:
`R^l_{ijk} = ∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + ∑_p (Γ^l_{ip} Γ^p_{jk} - Γ^l_{jp} Γ^p_{ik})`. -/
def riemann {n : ℕ} (g : SmoothMetric n) (l i j k : Fin n) : SmoothPeriodic n :=
  SmoothPeriodic.partialDeriv n i (christoffel g l j k) -
    SmoothPeriodic.partialDeriv n j (christoffel g l i k) +
    ∑ p : Fin n, (christoffel g l i p * christoffel g p j k -
                  christoffel g l j p * christoffel g p i k)

/-- Lowered Riemann curvature tensor `R_{lkij} = ∑_p g_{lp} R^p_{ijk}`.
Skew in `(l, k)` and in `(i, j)`, symmetric under pair swap `(l, k) ↔ (i, j)`. -/
def rmnLow {n : ℕ} (g : SmoothMetric n) (l k i j : Fin n) : SmoothPeriodic n :=
  ∑ p : Fin n, gEntry g l p * riemann g p i j k

/-- Ricci curvature tensor `Ric_{jk} = ∑_i R^i_{ijk}` (`Ric = +g` on the unit sphere). -/
def ricci {n : ℕ} (g : SmoothMetric n) (j k : Fin n) : SmoothPeriodic n :=
  ∑ i : Fin n, riemann g i i j k

/-- Scalar curvature `R_g = ∑_{j,k} g^{jk} Ric_{jk}`. -/
def scalarCurvature {n : ℕ} (g : SmoothMetric n) : SmoothPeriodic n :=
  ∑ j : Fin n, ∑ k : Fin n, gInvEntry g j k * ricci g j k

/-- **Ricci identity on 1-forms**:
`(∇²_{i,j} ω)_k - (∇²_{j,i} ω)_k = - ∑_p R^p_{ijk} ω_p`. -/
theorem ricci_identity_oneForm {n : ℕ} (g : SmoothMetric n) (eta : Fin n → SmoothPeriodic n)
    (i j k : Fin n) (x : Fin n → ℝ) :
    covDeriv2 g eta i j k x - covDeriv2 g eta j i k x =
      - ∑ p : Fin n, riemann g p i j k x * eta p x := by
  simp only [covDeriv2, covDeriv1, riemann, sp_sub_apply, sp_add_apply, sp_sum_apply, sp_mul_apply,
    sp_pd_sub, sp_pd_sum, sp_pd_mul]
  have hcomm : SmoothPeriodic.partialDeriv n i (SmoothPeriodic.partialDeriv n j (eta k)) x =
      SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n i (eta k)) x :=
    congrArg (fun f : SmoothPeriodic n => f x) (sp_pd_comm i j (eta k))
  have hΓsym : ∀ p : Fin n, christoffel g p i j x = christoffel g p j i x := fun p =>
    congrArg (fun f : SmoothPeriodic n => f x) (christoffel_symm g p i j)
  have hquad1 : ∑ p : Fin n, christoffel g p i k x * ∑ q : Fin n, christoffel g q j p x * eta q x =
      ∑ q : Fin n, ∑ p : Fin n, christoffel g q j p x * christoffel g p i k x * eta q x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  have hquad2 : ∑ p : Fin n, christoffel g p j k x * ∑ q : Fin n, christoffel g q i p x * eta q x =
      ∑ q : Fin n, ∑ p : Fin n, christoffel g q i p x * christoffel g p j k x * eta q x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  have hrhs : ∑ p : Fin n,
      (SmoothPeriodic.partialDeriv n i (christoffel g p j k) x -
       SmoothPeriodic.partialDeriv n j (christoffel g p i k) x +
       ((∑ q : Fin n, christoffel g p i q x * christoffel g q j k x) -
        (∑ q : Fin n, christoffel g p j q x * christoffel g q i k x))) * eta p x =
      (∑ p : Fin n, SmoothPeriodic.partialDeriv n i (christoffel g p j k) x * eta p x) -
      (∑ p : Fin n, SmoothPeriodic.partialDeriv n j (christoffel g p i k) x * eta p x) +
      (∑ q : Fin n, ∑ p : Fin n, christoffel g q i p x * christoffel g p j k x * eta q x) -
      (∑ q : Fin n, ∑ p : Fin n, christoffel g q j p x * christoffel g p i k x * eta q x) := by
    have h1 : ∀ p : Fin n,
        (SmoothPeriodic.partialDeriv n i (christoffel g p j k) x -
         SmoothPeriodic.partialDeriv n j (christoffel g p i k) x +
         ((∑ q : Fin n, christoffel g p i q x * christoffel g q j k x) -
          (∑ q : Fin n, christoffel g p j q x * christoffel g q i k x))) * eta p x =
        SmoothPeriodic.partialDeriv n i (christoffel g p j k) x * eta p x -
        SmoothPeriodic.partialDeriv n j (christoffel g p i k) x * eta p x +
        ((∑ q : Fin n, christoffel g p i q x * christoffel g q j k x * eta p x) -
         (∑ q : Fin n, christoffel g p j q x * christoffel g q i k x * eta p x)) := fun p => by
      rw [add_mul, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hlin1 : ∑ p : Fin n, christoffel g p i j x * SmoothPeriodic.partialDeriv n p (eta k) x -
      ∑ p : Fin n, christoffel g p i j x * ∑ q : Fin n, christoffel g q p k x * eta q x =
      ∑ p : Fin n, christoffel g p j i x * SmoothPeriodic.partialDeriv n p (eta k) x -
      ∑ p : Fin n, christoffel g p j i x * ∑ q : Fin n, christoffel g q p k x * eta q x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hΓsym p]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcomm, hquad1, hquad2, hrhs]
  linarith [hlin1]

theorem riemann_skew_ij {n : ℕ} (g : SmoothMetric n) (l i j k : Fin n) :
    riemann g l i j k = -riemann g l j i k := by
  apply sp_ext; intro x
  simp only [riemann, sp_neg_apply, sp_add_apply, sp_sub_apply, sp_sum_apply, sp_mul_apply]
  have hs : -∑ p : Fin n, (christoffel g l j p x * christoffel g p i k x -
      christoffel g l i p x * christoffel g p j k x) =
      ∑ p : Fin n, (christoffel g l i p x * christoffel g p j k x -
        christoffel g l j p x * christoffel g p i k x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith

theorem rmnLow_skew_ij {n : ℕ} (g : SmoothMetric n) (l k i j : Fin n) :
    rmnLow g l k i j = -rmnLow g l k j i := by
  apply sp_ext; intro x
  simp only [rmnLow, sp_neg_apply, sp_sum_apply, sp_mul_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [riemann_skew_ij g p i j k, sp_neg_apply]; ring

/-- First algebraic Bianchi identity: `R^l_{ijk} + R^l_{jki} + R^l_{kij} = 0`. -/
theorem riemann_bianchi1 {n : ℕ} (g : SmoothMetric n) (l i j k : Fin n) :
    riemann g l i j k + riemann g l j k i + riemann g l k i j = 0 := by
  apply sp_ext; intro x
  simp only [riemann, sp_add_apply, sp_sub_apply, sp_sum_apply, sp_mul_apply, sp_zero_apply]
  have h1 : christoffel g l j k = christoffel g l k j := christoffel_symm g l j k
  have h2 : christoffel g l k i = christoffel g l i k := christoffel_symm g l k i
  have h3 : christoffel g l i j = christoffel g l j i := christoffel_symm g l i j
  have hsum : (∑ p : Fin n, (christoffel g l i p x * christoffel g p j k x -
                  christoffel g l j p x * christoffel g p i k x)) +
      (∑ p : Fin n, (christoffel g l j p x * christoffel g p k i x -
                  christoffel g l k p x * christoffel g p j i x)) +
      (∑ p : Fin n, (christoffel g l k p x * christoffel g p i j x -
                  christoffel g l i p x * christoffel g p k j x)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [christoffel_symm g p j k, christoffel_symm g p i k, christoffel_symm g p j i]
    ring
  rw [h1, h2, h3]
  linarith

theorem rmnLow_bianchi1 {n : ℕ} (g : SmoothMetric n) (l k i j : Fin n) :
    rmnLow g l k i j + rmnLow g l i j k + rmnLow g l j k i = 0 := by
  apply sp_ext; intro x
  simp only [rmnLow, sp_add_apply, sp_sum_apply, sp_mul_apply, sp_zero_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hb := congrArg (fun f : SmoothPeriodic n => f x) (riemann_bianchi1 g p i j k)
  simp only [sp_add_apply, sp_zero_apply] at hb
  have : gEntry g l p x * (riemann g p i j k x + riemann g p j k i x + riemann g p k i j x) =
      0 := by rw [hb, mul_zero]
  linarith

/-- Skew-symmetry in the first pair: `R_{lkij} = -R_{klij}` (from `[∇_i, ∇_j] g_{lk} = 0`). -/
theorem rmnLow_skew_lk {n : ℕ} (g : SmoothMetric n) (l k i j : Fin n) :
    rmnLow g l k i j = -rmnLow g k l i j := by
  apply sp_ext; intro x
  have hdiff : SmoothPeriodic.partialDeriv n i
      (SmoothPeriodic.partialDeriv n j (gEntry g l k)) x -
      SmoothPeriodic.partialDeriv n j
      (SmoothPeriodic.partialDeriv n i (gEntry g l k)) x = 0 := by
    rw [sp_pd_comm i j (gEntry g l k), sub_self]
  have expand_d : ∀ (a b : Fin n),
      SmoothPeriodic.partialDeriv n a (SmoothPeriodic.partialDeriv n b (gEntry g l k)) x =
      ∑ p : Fin n, (SmoothPeriodic.partialDeriv n a (christoffel g p b l) x * gEntry g p k x +
        christoffel g p b l x * SmoothPeriodic.partialDeriv n a (gEntry g p k) x +
        SmoothPeriodic.partialDeriv n a (christoffel g p b k) x * gEntry g l p x +
        christoffel g p b k x * SmoothPeriodic.partialDeriv n a (gEntry g l p) x) := fun a b => by
    have he : SmoothPeriodic.partialDeriv n b (gEntry g l k) =
        ∑ p : Fin n, (christoffel g p b l * gEntry g p k +
                      christoffel g p b k * gEntry g l p) :=
      sp_ext fun y => by rw [sp_sum_apply]; exact partialDeriv_gEntry g b l k y
    rw [he, sp_pd_sum, sp_sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [sp_pd_add, sp_pd_mul, sp_add_apply, sp_mul_apply]
    ring
  rw [expand_d i j, expand_d j i] at hdiff
  have hcross : ∀ (a b : Fin n),
      ∑ p : Fin n, (christoffel g p b l x * SmoothPeriodic.partialDeriv n a (gEntry g p k) x +
        christoffel g p b k x * SmoothPeriodic.partialDeriv n a (gEntry g l p) x) =
      ∑ p : Fin n, ∑ q : Fin n,
        (christoffel g p b l x * christoffel g q a p x * gEntry g q k x +
         christoffel g p b l x * christoffel g q a k x * gEntry g p q x +
         christoffel g p b k x * christoffel g q a l x * gEntry g q p x +
         christoffel g p b k x * christoffel g q a p x * gEntry g l q x) := fun a b => by
    simp_rw [partialDeriv_gEntry, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hsym_mid : ∀ (a b : Fin n),
      ∑ p : Fin n, ∑ q : Fin n,
        (christoffel g p b l x * christoffel g q a k x * gEntry g p q x +
         christoffel g p b k x * christoffel g q a l x * gEntry g q p x) =
      ∑ p : Fin n, ∑ q : Fin n,
        (christoffel g p a l x * christoffel g q b k x * gEntry g p q x +
         christoffel g p a k x * christoffel g q b l x * gEntry g q p x) := fun a b => by
    simp_rw [Finset.sum_add_distrib]
    have s1 : ∑ p : Fin n, ∑ q : Fin n,
          christoffel g p b l x * christoffel g q a k x * gEntry g p q x =
        ∑ p : Fin n, ∑ q : Fin n,
          christoffel g p a k x * christoffel g q b l x * gEntry g q p x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have s2 : ∑ p : Fin n, ∑ q : Fin n,
          christoffel g p b k x * christoffel g q a l x * gEntry g q p x =
        ∑ p : Fin n, ∑ q : Fin n,
          christoffel g p a l x * christoffel g q b k x * gEntry g p q x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [s1, s2, add_comm]
  have hsum_eq : rmnLow g l k i j x + rmnLow g k l i j x =
      SmoothPeriodic.partialDeriv n i (SmoothPeriodic.partialDeriv n j (gEntry g l k)) x -
      SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n i (gEntry g l k)) x := by
    rw [expand_d i j, expand_d j i]
    have split_d : ∀ (a b : Fin n),
        ∑ p : Fin n, (SmoothPeriodic.partialDeriv n a (christoffel g p b l) x * gEntry g p k x +
          christoffel g p b l x * SmoothPeriodic.partialDeriv n a (gEntry g p k) x +
          SmoothPeriodic.partialDeriv n a (christoffel g p b k) x * gEntry g l p x +
          christoffel g p b k x * SmoothPeriodic.partialDeriv n a (gEntry g l p) x) =
        (∑ p : Fin n, SmoothPeriodic.partialDeriv n a (christoffel g p b l) x * gEntry g p k x) +
        (∑ p : Fin n, SmoothPeriodic.partialDeriv n a (christoffel g p b k) x * gEntry g l p x) +
        (∑ p : Fin n, (christoffel g p b l x * SmoothPeriodic.partialDeriv n a (gEntry g p k) x +
          christoffel g p b k x * SmoothPeriodic.partialDeriv n a (gEntry g l p) x)) :=
      fun a b => by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    rw [split_d i j, split_d j i, hcross i j, hcross j i]
    have hsplit_c : ∀ (a b : Fin n),
        ∑ p : Fin n, ∑ q : Fin n,
          (christoffel g p b l x * christoffel g q a p x * gEntry g q k x +
           christoffel g p b l x * christoffel g q a k x * gEntry g p q x +
           christoffel g p b k x * christoffel g q a l x * gEntry g q p x +
           christoffel g p b k x * christoffel g q a p x * gEntry g l q x) =
        (∑ q : Fin n, gEntry g k q x *
          ∑ p : Fin n, christoffel g q a p x * christoffel g p b l x) +
        (∑ q : Fin n, gEntry g l q x *
          ∑ p : Fin n, christoffel g q a p x * christoffel g p b k x) +
        (∑ p : Fin n, ∑ q : Fin n,
          (christoffel g p b l x * christoffel g q a k x * gEntry g p q x +
           christoffel g p b k x * christoffel g q a l x * gEntry g q p x)) := fun a b => by
      have ha : ∀ p q,
          christoffel g p b l x * christoffel g q a p x * gEntry g q k x +
          christoffel g p b l x * christoffel g q a k x * gEntry g p q x +
          christoffel g p b k x * christoffel g q a l x * gEntry g q p x +
          christoffel g p b k x * christoffel g q a p x * gEntry g l q x =
          (gEntry g k q x * (christoffel g q a p x * christoffel g p b l x) +
           gEntry g l q x * (christoffel g q a p x * christoffel g p b k x)) +
          (christoffel g p b l x * christoffel g q a k x * gEntry g p q x +
           christoffel g p b k x * christoffel g q a l x * gEntry g q p x) := fun p q => by
        rw [show gEntry g q k x = gEntry g k q x from
          congrArg (fun f : SmoothPeriodic n => f x) (gEntry_symm g q k)]
        ring
      simp_rw [ha, Finset.sum_add_distrib]
      congr 1
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
    rw [hsplit_c i j, hsplit_c j i, hsym_mid i j]
    have hg_sym : ∀ p : Fin n, gEntry g p k x = gEntry g k p x := fun p =>
      congrArg (fun f : SmoothPeriodic n => f x) (gEntry_symm g p k)
    have hR1 : rmnLow g l k i j x =
        (∑ p : Fin n, gEntry g l p x * SmoothPeriodic.partialDeriv n i (christoffel g p j k) x) -
        (∑ p : Fin n, gEntry g l p x * SmoothPeriodic.partialDeriv n j (christoffel g p i k) x) +
        (∑ q : Fin n, gEntry g l q x *
          ∑ p : Fin n, christoffel g q i p x * christoffel g p j k x) -
        (∑ q : Fin n, gEntry g l q x *
          ∑ p : Fin n, christoffel g q j p x * christoffel g p i k x) := by
      simp only [rmnLow, riemann, sp_sum_apply, sp_mul_apply, sp_add_apply, sp_sub_apply,
        mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.sum_sub_distrib, add_sub_assoc]
    have hR2 : rmnLow g k l i j x =
        (∑ p : Fin n, SmoothPeriodic.partialDeriv n i (christoffel g p j l) x * gEntry g p k x) -
        (∑ p : Fin n, SmoothPeriodic.partialDeriv n j (christoffel g p i l) x * gEntry g p k x) +
        (∑ q : Fin n, gEntry g k q x *
          ∑ p : Fin n, christoffel g q i p x * christoffel g p j l x) -
        (∑ q : Fin n, gEntry g k q x *
          ∑ p : Fin n, christoffel g q j p x * christoffel g p i l x) := by
      simp only [rmnLow, riemann, sp_sum_apply, sp_mul_apply, sp_add_apply, sp_sub_apply,
        mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have a1 : ∑ p : Fin n, gEntry g k p x *
          SmoothPeriodic.partialDeriv n i (christoffel g p j l) x =
          ∑ p : Fin n, SmoothPeriodic.partialDeriv n i (christoffel g p j l) x *
          gEntry g p k x :=
        Finset.sum_congr rfl fun p _ => by rw [hg_sym p]; ring
      have a2 : ∑ p : Fin n, gEntry g k p x *
          SmoothPeriodic.partialDeriv n j (christoffel g p i l) x =
          ∑ p : Fin n, SmoothPeriodic.partialDeriv n j (christoffel g p i l) x *
          gEntry g p k x :=
        Finset.sum_congr rfl fun p _ => by rw [hg_sym p]; ring
      rw [a1, a2, add_sub_assoc]
    rw [hR1, hR2]
    have hpd1 : ∑ p : Fin n, gEntry g l p x *
          SmoothPeriodic.partialDeriv n i (christoffel g p j k) x =
        ∑ p : Fin n, SmoothPeriodic.partialDeriv n i (christoffel g p j k) x * gEntry g l p x :=
      Finset.sum_congr rfl fun p _ => by ring
    have hpd2 : ∑ p : Fin n, gEntry g l p x *
          SmoothPeriodic.partialDeriv n j (christoffel g p i k) x =
        ∑ p : Fin n, SmoothPeriodic.partialDeriv n j (christoffel g p i k) x * gEntry g l p x :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [hpd1, hpd2]; ring
  rw [sp_neg_apply]
  have hzero : SmoothPeriodic.partialDeriv n i (SmoothPeriodic.partialDeriv n j (gEntry g l k)) x -
      SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n i (gEntry g l k)) x = 0 := by
    rw [sp_pd_comm i j (gEntry g l k), sub_self]
  linarith

/-- Pair-exchange symmetry: `R_{lkij} = R_{ijlk}`. -/
theorem rmnLow_pair_swap {n : ℕ} (g : SmoothMetric n) (l k i j : Fin n) :
    rmnLow g l k i j = rmnLow g i j l k := by
  apply sp_ext; intro x
  have b1 := congrArg (fun f : SmoothPeriodic n => f x) (rmnLow_bianchi1 g l k i j)
  have b2 := congrArg (fun f : SmoothPeriodic n => f x) (rmnLow_bianchi1 g k i j l)
  have b3 := congrArg (fun f : SmoothPeriodic n => f x) (rmnLow_bianchi1 g i j l k)
  have b4 := congrArg (fun f : SmoothPeriodic n => f x) (rmnLow_bianchi1 g j l k i)
  have slk : ∀ a b c d : Fin n, rmnLow g a b c d x = -rmnLow g b a c d x := fun a b c d =>
    congrArg (fun f : SmoothPeriodic n => f x) (rmnLow_skew_lk g a b c d)
  have sij : ∀ a b c d : Fin n, rmnLow g a b c d x = -rmnLow g a b d c x := fun a b c d =>
    congrArg (fun f : SmoothPeriodic n => f x) (rmnLow_skew_ij g a b c d)
  simp only [sp_add_apply, sp_zero_apply] at b1 b2 b3 b4
  have e1 : rmnLow g l j k i x = -rmnLow g j l k i x := slk l j k i
  have e2 : rmnLow g k j l i x = -rmnLow g k j i l x := sij k j l i
  have e3 : rmnLow g k j i l x = -rmnLow g j k i l x := slk k j i l
  have e4 : rmnLow g j k i l x = -rmnLow g j k l i x := sij j k i l
  have e5 : rmnLow g k l i j x = -rmnLow g l k i j x := slk k l i j
  have e6 : rmnLow g i l k j x = -rmnLow g l i k j x := slk i l k j
  have e7 : rmnLow g l i k j x = -rmnLow g l i j k x := sij l i k j
  have e8 : rmnLow g i k j l x = -rmnLow g i k l j x := sij i k j l
  have e9 : rmnLow g i k l j x = -rmnLow g k i l j x := slk i k l j
  have e10 : rmnLow g k i l j x = -rmnLow g k i j l x := sij k i l j
  have e11 : rmnLow g j i l k x = -rmnLow g i j l k x := slk j i l k
  have e12 : rmnLow g j i k l x = -rmnLow g j i l k x := sij j i k l
  linarith

/-- Symmetry of the Ricci tensor: `Ric_{jk} = Ric_{kj}`. -/
theorem ricci_symm {n : ℕ} (g : SmoothMetric n) (j k : Fin n) :
    ricci g j k = ricci g k j := by
  apply sp_ext; intro x
  have hrep : ∀ a b : Fin n, ricci g a b x =
      ∑ i : Fin n, ∑ l : Fin n, gInvEntry g i l x * rmnLow g l b i a x := fun a b => by
    simp only [ricci, rmnLow, sp_sum_apply, sp_mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc riemann g i i a b x
        = ∑ p : Fin n, (if i = p then (1 : ℝ) else 0) * riemann g p i a b x := by simp
      _ = ∑ p : Fin n, (∑ l : Fin n, gInvEntry g i l x * gEntry g l p x) *
            riemann g p i a b x :=
          Finset.sum_congr rfl fun p _ => by rw [gInv_mul_g]
      _ = ∑ l : Fin n, gInvEntry g i l x * ∑ p : Fin n, gEntry g l p x * riemann g p i a b x := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [hrep j k, hrep k j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show gInvEntry g i l x = gInvEntry g l i x from
      congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g i l),
    show rmnLow g l k i j x = rmnLow g i j l k x from
      congrArg (fun f : SmoothPeriodic n => f x) (rmnLow_pair_swap g l k i j)]

private theorem sum5_reorder {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ j, ∑ a, ∑ b, ∑ p, ∑ l, f j a b p l = ∑ l, ∑ a, ∑ b, ∑ j, ∑ p, f j a b p l := by
  trans ∑ j, ∑ a, ∑ b, ∑ l, ∑ p, f j a b p l
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_comm
  trans ∑ j, ∑ a, ∑ l, ∑ b, ∑ p, f j a b p l
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
  trans ∑ j, ∑ l, ∑ a, ∑ b, ∑ p, f j a b p l
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  trans ∑ l, ∑ j, ∑ a, ∑ b, ∑ p, f j a b p l
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun l _ => ?_
  trans ∑ a, ∑ j, ∑ b, ∑ p, f j a b p l
  · exact Finset.sum_comm
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Exact Bochner–Weitzenböck curvature contraction:
`∑_{a,b,p} g^{ij} g^{ab} R^p_{bia} eta_p eta_j = - ∑_{i,l} eta^i eta^l Ric_{li}`. -/
theorem bochner_ricci_contraction {n : ℕ} (g : SmoothMetric n) (eta : Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
      gInvEntry g i j x * gInvEntry g a b x * riemann g p b i a x * eta p * eta j =
    - ∑ i : Fin n, ∑ l : Fin n, ricci g i l x *
      (∑ j : Fin n, gInvEntry g i j x * eta j) *
      (∑ p : Fin n, gInvEntry g l p x * eta p) := by
  have hcontract : ∀ l i : Fin n,
      ∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b x * rmnLow g l a b i x = -ricci g i l x :=
    fun l i => by
      have hric : ricci g i l x =
          ∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b x * rmnLow g b l a i x := by
        simp only [ricci, rmnLow, sp_sum_apply, sp_mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        calc riemann g a a i l x
            = ∑ p : Fin n, (if a = p then (1 : ℝ) else 0) * riemann g p a i l x := by simp
          _ = ∑ p : Fin n, (∑ b : Fin n, gInvEntry g a b x * gEntry g b p x) *
                riemann g p a i l x :=
              Finset.sum_congr rfl fun p _ => by rw [gInv_mul_g]
          _ = ∑ b : Fin n, gInvEntry g a b x *
                ∑ p : Fin n, gEntry g b p x * riemann g p a i l x := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      rw [hric]
      have h1 : ∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b x * rmnLow g l a b i x =
          - ∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b x * rmnLow g a l b i x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        have s1 : rmnLow g l a b i x = -rmnLow g a l b i x :=
          congrArg (fun f : SmoothPeriodic n => f x) (rmnLow_skew_lk g l a b i)
        rw [s1]; ring
      rw [h1]; congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
        rw [show gInvEntry g a b x = gInvEntry g b a x from
          congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g a b)]
  have hrmn : ∀ b i a p : Fin n,
      riemann g p b i a x = ∑ l : Fin n, gInvEntry g l p x * rmnLow g l a b i x := fun b i a p => by
    simp only [rmnLow, sp_sum_apply, sp_mul_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc riemann g p b i a x
        = ∑ q : Fin n, (if p = q then (1 : ℝ) else 0) * riemann g q b i a x := by simp
      _ = ∑ q : Fin n, (∑ l : Fin n, gInvEntry g p l x * gEntry g l q x) *
            riemann g q b i a x :=
          Finset.sum_congr rfl fun q _ => by rw [gInv_mul_g]
      _ = ∑ q : Fin n, ∑ l : Fin n,
            gInvEntry g l p x * (gEntry g l q x * riemann g q b i a x) :=
          Finset.sum_congr rfl fun q _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by
              rw [show gInvEntry g p l x = gInvEntry g l p x from
                congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g p l)]
              ring
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
          gInvEntry g i j x * gInvEntry g a b x * riemann g p b i a x * eta p * eta j
      = ∑ i : Fin n, ∑ l : Fin n,
          (∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b x * rmnLow g l a b i x) *
          (∑ j : Fin n, gInvEntry g i j x * eta j) *
          (∑ p : Fin n, gInvEntry g l p x * eta p) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hLHS : ∑ j, ∑ a, ∑ b, ∑ p,
              gInvEntry g i j x * gInvEntry g a b x * riemann g p b i a x * eta p * eta j =
            ∑ l, ∑ a, ∑ b, ∑ j, ∑ p,
              gInvEntry g a b x * rmnLow g l a b i x *
                (gInvEntry g i j x * eta j) * (gInvEntry g l p x * eta p) := by
          simp_rw [hrmn, Finset.mul_sum, Finset.sum_mul]
          rw [sum5_reorder]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun p _ => by ring
        have hRHS : ∑ l : Fin n,
              (∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b x * rmnLow g l a b i x) *
              (∑ j : Fin n, gInvEntry g i j x * eta j) *
              (∑ p : Fin n, gInvEntry g l p x * eta p) =
            ∑ l, ∑ a, ∑ b, ∑ j, ∑ p,
              gInvEntry g a b x * rmnLow g l a b i x *
                (gInvEntry g i j x * eta j) * (gInvEntry g l p x * eta p) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have hAB : (∑ a : Fin n, ∑ b : Fin n, gInvEntry g a b x * rmnLow g l a b i x) *
                (∑ j : Fin n, gInvEntry g i j x * eta j) =
              ∑ a, ∑ b, ∑ j,
                gInvEntry g a b x * rmnLow g l a b i x * (gInvEntry g i j x * eta j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
          rw [hAB, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        rw [hLHS, hRHS]
    _ = - ∑ i : Fin n, ∑ l : Fin n, ricci g i l x *
          (∑ j : Fin n, gInvEntry g i j x * eta j) *
          (∑ p : Fin n, gInvEntry g l p x * eta p) := by
        simp_rw [hcontract, neg_mul, Finset.sum_neg_distrib]

end BotgeAnalysis2Lean.Frontiers
