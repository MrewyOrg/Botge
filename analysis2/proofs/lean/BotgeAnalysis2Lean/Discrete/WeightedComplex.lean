/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HodgeDiracSpectral
public import BotgeAnalysis2Lean.Core.MixedHodge
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weighted finite-dimensional cochain complexes (Theorem 1.1)

Instantiates the abstract Hilbert-complex backbone (`Core/HilbertComplex`, `Core/MixedHodge`,
`Core/HodgeDirac`, `Core/HodgeDiracSpectral`) on finite-dimensional weighted cochain complexes
`(C^\bullet, d, W_\bullet)` over `ℝ`, covering DEC primal–dual diagonal weights and general SPD
Gram weights:

* `PosWeight E` and `WeightedVec E W`: real Hilbert space with inner product `⟪x, W.op y⟫`,
  equivalent to `E` as a topological vector space (`WeightedVec.equivCLM`).
* `FiniteCochainComplex n`: finite-length complex `C₀ → C₁ → ... → C_n` with `d_{k+1} ∘ d_k = 0`,
  reweighting `reweight`, boundary-safe neighbors `degPred`/`degSucc`, `dIn`/`dOut`,
  two-step segment `segment k : Core.HilbertComplexAt`, and graded complex `toGraded`.
* `lapDown`, `lapUp`, `laplacian`: discrete Hodge–Helmholtz Laplacian split `Δ = Δ↓ + Δ↑`
  with `Δ↓ ∘ Δ↑ = Δ↑ ∘ Δ↓ = 0`, `ker Δ = harmonic`, and orthogonal nonzero eigenspaces.
* `thm_discrete_hodge_helmholtz` (Theorem 1.1): bundles Hodge decomposition, cohomology
  isomorphism, unique minimum-norm cycle representatives, Poincaré–Friedrichs, mixed
  Hodge–Laplace well-posedness, up/down orthogonal split, and Hodge–Dirac spectral calculus.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Discrete

open BotgeAnalysis2Lean.Core

/-! ### Positive symmetric metric weights -/

/-- A positive symmetric coercive weight operator `W.op : E →L[ℝ] E`, defining a weighted
real inner product `⟪x, y⟫_W := ⟪x, W.op y⟫`. -/
structure PosWeight (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Symmetric positive definite weight operator. -/
  op : E →L[ℝ] E
  /-- Self-adjointness of `op` with respect to the base inner product. -/
  symm : op.IsSymmetric
  /-- Uniform coercivity lower bound. -/
  lb : ℝ
  /-- Positivity of `lb`. -/
  lb_pos : 0 < lb
  /-- Coercivity inequality `lb * ‖x‖² ≤ ⟪x, op x⟫`. -/
  coerc : ∀ x : E, lb * ‖x‖ ^ 2 ≤ ⟪x, op x⟫

namespace PosWeight

/-- The identity weight `W.op = id`. -/
def id (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : PosWeight E where
  op := ContinuousLinearMap.id ℝ E
  symm := fun _ _ => rfl
  lb := 1
  lb_pos := one_pos
  coerc := fun x => by simp

/-- Diagonal positive weight on `EuclideanSpace ℝ ι` (DEC primal–dual metric weights). -/
def diag {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    PosWeight (EuclideanSpace ℝ ι) :=
  letI : Decidable (Nonempty ι) := Classical.propDecidable (Nonempty ι)
  let op : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 fun i => w i * x.ofLp i
        map_add' := fun x y => by
          apply WithLp.ofLp_injective 2; ext i; simp [mul_add]
        map_smul' := fun r x => by
          apply WithLp.ofLp_injective 2; ext i; simp [mul_left_comm] }
  let lb : ℝ := if h : Nonempty ι then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr h) w else 1
  { op := op
    symm := fun x y => by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      change y.ofLp i * (w i * x.ofLp i) = (w i * y.ofLp i) * x.ofLp i
      ring
    lb := lb
    lb_pos := by
      dsimp only [lb]
      by_cases h : Nonempty ι
      · rw [dite_eq_left h]
        exact (Finset.lt_inf'_iff _).mpr fun i _ => hw i
      · rw [dite_eq_right h]; exact one_pos
    coerc := fun x => by
      dsimp only [lb]
      by_cases h : Nonempty ι
      · rw [dite_eq_left h]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr h) w ≤ w i :=
          Finset.inf'_le w (Finset.mem_univ i)
        change Finset.univ.inf' (Finset.univ_nonempty_iff.mpr h) w * x.ofLp i ^ 2 ≤
          (w i * x.ofLp i) * x.ofLp i
        nlinarith [sq_nonneg (x.ofLp i)]
      · have : IsEmpty ι := not_nonempty_iff.mp h
        have hx0 : x = 0 := by apply WithLp.ofLp_injective 2; ext i; exact isEmptyElim i
        rw [hx0]; simp }

end PosWeight

/-- Wrapper type carrying the `W`-weighted inner product `⟪x, y⟫_W = ⟪x.val, W.op y.val⟫`. -/
@[ext]
structure WeightedVec (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : PosWeight E) where
  /-- Underlying vector in `E`. -/
  val : E

namespace WeightedVec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : PosWeight E}

instance : Zero (WeightedVec E W) := ⟨⟨0⟩⟩
instance : Add (WeightedVec E W) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (WeightedVec E W) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (WeightedVec E W) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ (WeightedVec E W) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (WeightedVec E W) := ⟨fun z x => ⟨z • x.val⟩⟩
instance : SMul ℝ (WeightedVec E W) := ⟨fun r x => ⟨r • x.val⟩⟩

@[simp] theorem val_zero : (0 : WeightedVec E W).val = 0 := rfl
@[simp] theorem val_add (x y : WeightedVec E W) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : WeightedVec E W) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : WeightedVec E W) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_smul (r : ℝ) (x : WeightedVec E W) : (r • x).val = r • x.val := rfl

instance : AddCommGroup (WeightedVec E W) where
  add_assoc a b c := WeightedVec.ext (add_assoc a.val b.val c.val)
  zero_add a := WeightedVec.ext (zero_add a.val)
  add_zero a := WeightedVec.ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := WeightedVec.ext (zero_smul ℕ a.val)
  nsmul_succ n a := WeightedVec.ext (succ_nsmul a.val n)
  zsmul := (· • ·)
  zsmul_zero' a := WeightedVec.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := WeightedVec.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := WeightedVec.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := WeightedVec.ext (neg_add_cancel a.val)
  add_comm a b := WeightedVec.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := WeightedVec.ext (sub_eq_add_neg a.val b.val)

instance : Module ℝ (WeightedVec E W) where
  one_smul a := WeightedVec.ext (one_smul ℝ a.val)
  mul_smul r s a := WeightedVec.ext (mul_smul r s a.val)
  smul_zero r := WeightedVec.ext (smul_zero r)
  smul_add r a b := WeightedVec.ext (smul_add r a.val b.val)
  add_smul r s a := WeightedVec.ext (add_smul r s a.val)
  zero_smul a := WeightedVec.ext (zero_smul ℝ a.val)

/-- Real inner-product core on `WeightedVec E W`. -/
@[instance_reducible]
def innerCore (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : PosWeight E) :
    InnerProductSpace.Core ℝ (WeightedVec E W) where
  inner x y := ⟪x.val, W.op y.val⟫
  conj_inner_symm x y := by
    simp only [conj_trivial]
    calc ⟪y.val, W.op x.val⟫
        = ⟪W.op x.val, y.val⟫ := real_inner_comm _ _
      _ = ⟪x.val, W.op y.val⟫ := W.symm x.val y.val
  re_inner_nonneg x :=
    (mul_nonneg W.lb_pos.le (sq_nonneg ‖x.val‖)).trans (W.coerc x.val)
  definite x hx := by
    have h0 : W.lb * ‖x.val‖ ^ 2 ≤ 0 := (W.coerc x.val).trans hx.le
    have hsq : ‖x.val‖ ^ 2 = 0 := by nlinarith [W.lb_pos, sq_nonneg ‖x.val‖]
    exact WeightedVec.ext (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
  add_left x y z := by
    change ⟪x.val + y.val, W.op z.val⟫ = ⟪x.val, W.op z.val⟫ + ⟪y.val, W.op z.val⟫
    exact inner_add_left _ _ _
  smul_left x y r := by
    change ⟪r • x.val, W.op y.val⟫ = r * ⟪x.val, W.op y.val⟫
    rw [inner_smul_left, conj_trivial]

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedVec E W) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedVec E W) _ _ _ (innerCore E W)

instance instInnerProductSpace : InnerProductSpace ℝ (WeightedVec E W) :=
  @InnerProductSpace.ofCore ℝ (WeightedVec E W) _ _ _ (innerCore E W).toCore

theorem inner_def (x y : WeightedVec E W) : ⟪x, y⟫ = ⟪x.val, W.op y.val⟫ := rfl

theorem norm_sq_def (x : WeightedVec E W) : ‖x‖ ^ 2 = ⟪x.val, W.op x.val⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

/-- Lower norm equivalence `W.lb * ‖x.val‖² ≤ ‖x‖²`. -/
theorem norm_sq_ge (x : WeightedVec E W) : W.lb * ‖x.val‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_def]; exact W.coerc x.val

/-- Upper norm equivalence `‖x‖² ≤ ‖W.op‖ * ‖x.val‖²`. -/
theorem norm_sq_le (x : WeightedVec E W) : ‖x‖ ^ 2 ≤ ‖W.op‖ * ‖x.val‖ ^ 2 := by
  rw [norm_sq_def]
  calc ⟪x.val, W.op x.val⟫
      ≤ ‖x.val‖ * ‖W.op x.val‖ := real_inner_le_norm _ _
    _ ≤ ‖x.val‖ * (‖W.op‖ * ‖x.val‖) :=
          mul_le_mul_of_nonneg_left (W.op.le_opNorm x.val) (norm_nonneg _)
    _ = ‖W.op‖ * ‖x.val‖ ^ 2 := by ring

/-- Underlying linear equivalence `WeightedVec E W ≃ₗ[ℝ] E`. -/
def equiv : WeightedVec E W ≃ₗ[ℝ] E where
  toFun := WeightedVec.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Continuous linear equivalence `WeightedVec E W ≃L[ℝ] E`. -/
def equivCLM : WeightedVec E W ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous equiv.toLinearMap (Real.sqrt W.lb)⁻¹ fun x => by
      have hpos : 0 < Real.sqrt W.lb := Real.sqrt_pos.mpr W.lb_pos
      have hsq : ‖x.val‖ ^ 2 ≤ ((Real.sqrt W.lb)⁻¹ * ‖x‖) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt W.lb_pos.le]
        have h := norm_sq_ge x
        have : W.lb⁻¹ * (W.lb * ‖x.val‖ ^ 2) ≤ W.lb⁻¹ * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr W.lb_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ W.lb_pos.ne', one_mul] at this
      by_contra hgt; push Not at hgt
      have hlt : ((Real.sqrt W.lb)⁻¹ * ‖x‖) ^ 2 < ‖x.val‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
      linarith)
    (LinearMap.mkContinuous equiv.symm.toLinearMap (Real.sqrt ‖W.op‖) fun x => by
      have hsq : ‖(⟨x⟩ : WeightedVec E W)‖ ^ 2 ≤ (Real.sqrt ‖W.op‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg W.op)]
        exact norm_sq_le ⟨x⟩
      by_contra hgt; push Not at hgt
      have hlt : (Real.sqrt ‖W.op‖ * ‖x‖) ^ 2 < ‖(⟨x⟩ : WeightedVec E W)‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
      linarith)
    (fun _ => rfl) (fun _ => rfl)

instance instFiniteDimensional [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (WeightedVec E W) :=
  Module.Finite.equiv equiv.symm

instance instCompleteSpace [FiniteDimensional ℝ E] :
    CompleteSpace (WeightedVec E W) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcu : CauchySeq (fun m => equivCLM (u m)) :=
    (equivCLM (E := E) (W := W)).toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨equivCLM.symm y, ?_⟩
  have h := (equivCLM (E := E) (W := W)).symm.continuous.continuousAt.tendsto.comp hy
  simpa [Function.comp_def] using h

theorem finrank_eq : Module.finrank ℝ (WeightedVec E W) = Module.finrank ℝ E :=
  equiv.finrank_eq

end WeightedVec

/-! ### Finite-dimensional cochain complexes -/

/-- Zero real Hilbert space used at complex boundaries `k = 0` and `k = n`. -/
abbrev ZeroSpace : Type := EuclideanSpace ℝ (Fin 0)

/-- A finite-length finite-dimensional real cochain complex
`C₀ → C₁ → ... → C_n` with `d_{k+1} ∘ d_k = 0`. -/
structure FiniteCochainComplex (n : ℕ) where
  /-- Cochain space `C^k` at degree `k : Fin (n + 1)`. -/
  C : Fin (n + 1) → Type
  /-- Normed additive commutative group instance on `C k`. -/
  [instNorm : ∀ k, NormedAddCommGroup (C k)]
  /-- Real inner product space instance on `C k`. -/
  [instInner : ∀ k, InnerProductSpace ℝ (C k)]
  /-- Finite-dimensionality of `C k`. -/
  [instFin : ∀ k, FiniteDimensional ℝ (C k)]
  /-- Coboundary operator `d_k : C^k → C^{k+1}`. -/
  d : ∀ k : Fin n, C k.castSucc →L[ℝ] C k.succ
  /-- Complex property `d_{k+1} ∘ d_k = 0`. -/
  comp_zero : ∀ (k : ℕ) (hk : k + 1 < n) (x : C ⟨k, by omega⟩),
    d ⟨k + 1, hk⟩ (d ⟨k, by omega⟩ x) = 0

attribute [instance] FiniteCochainComplex.instNorm
attribute [instance] FiniteCochainComplex.instInner
attribute [instance] FiniteCochainComplex.instFin

namespace FiniteCochainComplex

variable {n : ℕ} (K : FiniteCochainComplex n)

instance instComplete (k : Fin (n + 1)) : CompleteSpace (K.C k) :=
  FiniteDimensional.completeSpace ℝ (K.C k)

/-- Equip `K` with a new family of positive metric weights `W k` without changing `d`. -/
def reweight (W : ∀ k, PosWeight (K.C k)) : FiniteCochainComplex n where
  C k := WeightedVec (K.C k) (W k)
  instNorm k := WeightedVec.instNormedAddCommGroup
  instInner k := WeightedVec.instInnerProductSpace
  instFin k := WeightedVec.instFiniteDimensional
  d k := (WeightedVec.equivCLM.symm.toContinuousLinearMap).comp
    ((K.d k).comp WeightedVec.equivCLM.toContinuousLinearMap)
  comp_zero k hk x := by
    apply WeightedVec.ext
    exact K.comp_zero k hk x.val

/-- Degree-indexed optional space: `none ↦ ZeroSpace`, `some k ↦ K.C k`. -/
def optSpace : Option (Fin (n + 1)) → Type
  | none => ZeroSpace
  | some k => K.C k

instance instNormOptSpace (o : Option (Fin (n + 1))) : NormedAddCommGroup (K.optSpace o) :=
  match o with
  | none => inferInstanceAs (NormedAddCommGroup ZeroSpace)
  | some k => K.instNorm k

instance instInnerOptSpace (o : Option (Fin (n + 1))) : InnerProductSpace ℝ (K.optSpace o) :=
  match o with
  | none => inferInstanceAs (InnerProductSpace ℝ ZeroSpace)
  | some k => K.instInner k

instance instFinOptSpace (o : Option (Fin (n + 1))) : FiniteDimensional ℝ (K.optSpace o) :=
  match o with
  | none => inferInstanceAs (FiniteDimensional ℝ ZeroSpace)
  | some k => K.instFin k

instance instCompleteOptSpace (o : Option (Fin (n + 1))) : CompleteSpace (K.optSpace o) :=
  FiniteDimensional.completeSpace ℝ (K.optSpace o)

/-- Optional predecessor degree index. -/
def predIdx (k : Fin (n + 1)) : Option (Fin (n + 1)) :=
  match k with
  | ⟨0, _⟩ => none
  | ⟨i + 1, h⟩ => some ⟨i, by omega⟩

/-- Optional successor degree index. -/
def succIdx (k : Fin (n + 1)) : Option (Fin (n + 1)) :=
  if h : k.1 < n then some ⟨k.1 + 1, by omega⟩ else none

@[simp] theorem predIdx_zero : predIdx (0 : Fin (n + 1)) = none := rfl
@[simp] theorem predIdx_succ (i : Fin n) : predIdx i.succ = some i.castSucc := rfl
@[simp] theorem succIdx_last : succIdx (Fin.last n) = none := by simp [succIdx]
@[simp] theorem succIdx_castSucc (i : Fin n) : succIdx i.castSucc = some i.succ := by
  simp [succIdx, i.2]
  rfl

/-- Predecessor space `C^{k-1}` with `ZeroSpace` at `k = 0`. -/
abbrev degPred (k : Fin (n + 1)) : Type := K.optSpace (predIdx k)

/-- Successor space `C^{k+1}` with `ZeroSpace` at `k = n`. -/
abbrev degSucc (k : Fin (n + 1)) : Type := K.optSpace (succIdx k)

/-- Incoming differential `d_{k-1} : K.degPred k →L[ℝ] K.C k` (`0` at `k = 0`). -/
def dIn (k : Fin (n + 1)) : K.degPred k →L[ℝ] K.C k :=
  match k with
  | ⟨0, _⟩ => (0 : ZeroSpace →L[ℝ] K.C 0)
  | ⟨i + 1, h⟩ => K.d ⟨i, by omega⟩

/-- Helper defining `dOut` by matching on an optional target index `o`. -/
def dOutOpt (k : Fin (n + 1)) : (o : Option (Fin (n + 1))) → succIdx k = o →
    K.C k →L[ℝ] K.optSpace o
  | none, _ => (0 : K.C k →L[ℝ] ZeroSpace)
  | some j, ho =>
    have hkn : k.1 < n := by
      unfold succIdx at ho; split_ifs at ho with h
      exact h
    have hjk : j = ⟨k.1 + 1, by omega⟩ := by
      unfold succIdx at ho; rw [dite_eq_left hkn] at ho
      exact (Option.some.inj ho).symm
    hjk ▸ K.d ⟨k.1, hkn⟩

/-- Outgoing differential `d_k : K.C k →L[ℝ] K.degSucc k` (`0` at `k = n`). -/
def dOut (k : Fin (n + 1)) : K.C k →L[ℝ] K.degSucc k :=
  K.dOutOpt k (succIdx k) rfl

@[simp] theorem dIn_zero : K.dIn 0 = (0 : ZeroSpace →L[ℝ] K.C 0) := rfl

@[simp] theorem dIn_succ (i : Fin n) : K.dIn i.succ = K.d i := rfl

/-- Boundary-safe evaluation of `dOut` at `Fin.last n`. -/
@[simp] theorem dOut_last_apply (x : K.C (Fin.last n)) : K.dOut (Fin.last n) x = 0 := by
  have heq : ∀ (o : Option (Fin (n + 1))) (ho : succIdx (Fin.last n) = o),
      K.dOutOpt (Fin.last n) o ho x = 0 := by
    rintro (_ | j) ho
    · rfl
    · exfalso; rw [succIdx_last] at ho; cases ho
  exact heq (succIdx (Fin.last n)) rfl

/-- Boundary-safe `dOut` on `i.castSucc` equals `K.d i` under `succIdx_castSucc`. -/
theorem dOut_castSucc_apply (i : Fin n) (x : K.C i.castSucc) :
    cast (congrArg K.optSpace (succIdx_castSucc i)) (K.dOut i.castSucc x) = K.d i x := by
  unfold dOut
  have : ∀ (o : Option (Fin (n + 1))) (ho : succIdx i.castSucc = o) (hjo : o = some i.succ),
      cast (congrArg K.optSpace hjo) (K.dOutOpt i.castSucc o ho x) = K.d i x := by
    rintro o ho hjo; subst hjo; simp only [dOutOpt, cast_eq]
    have hEq : (⟨i.1, i.2⟩ : Fin n) = i := Fin.ext rfl
    cases hEq; rfl
  exact this (succIdx i.castSucc) rfl (succIdx_castSucc i)

/-- Boundary-safe complex property `dOut k (dIn k x) = 0`. -/
theorem dOut_comp_dIn (k : Fin (n + 1)) (x : K.degPred k) :
    K.dOut k (K.dIn k x) = 0 := by
  rcases k with ⟨m, hm⟩
  cases m with
  | zero =>
    have hx : K.dIn ⟨0, hm⟩ x = 0 := rfl
    rw [hx, map_zero]
  | succ i =>
    unfold dOut
    have hgo : ∀ (o : Option (Fin (n + 1))) (ho : succIdx ⟨i + 1, hm⟩ = o),
        K.dOutOpt ⟨i + 1, hm⟩ o ho (K.d ⟨i, by omega⟩ x) = 0 := by
      rintro (_ | j) ho
      · rfl
      · have hkn : i + 1 < n := by
          unfold succIdx at ho; split_ifs at ho with h
          exact h
        have hjk : j = ⟨i + 1 + 1, by omega⟩ := by
          unfold succIdx at ho; rw [dite_eq_left hkn] at ho
          exact (Option.some.inj ho).symm
        subst hjk
        simp only [dOutOpt]
        exact K.comp_zero i hkn x
    exact hgo (succIdx ⟨i + 1, hm⟩) rfl

/-- Total `LinearPMap` wrapper for a continuous linear map on full domain `⊤`. -/
def clmToPMap {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) : E →ₗ.[ℝ] F :=
  T.toLinearMap.toPMap ⊤

theorem clmToPMap_dense {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) :
    Dense ((clmToPMap T).domain : Set E) := by
  change Dense ((⊤ : Submodule ℝ E) : Set E)
  simp [dense_univ]

theorem clmToPMap_closed {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) :
    (clmToPMap T).IsClosed := by
  have heq : (clmToPMap T).graph = {p : E × F | T p.1 = p.2} := by
    ext p
    simp [clmToPMap]
  change IsClosed ((clmToPMap T).graph : Set (E × F))
  rw [heq]
  exact isClosed_eq (T.continuous.comp continuous_fst) continuous_snd

theorem adjoint_clmToPMap_dom {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : (clmToPMap T)†.domain = ⊤ := by
  ext y
  constructor
  · intro _; trivial
  · intro _
    exact LinearPMap.mem_adjoint_domain_of_exists y ⟨T.adjoint y, fun x => by
      change ⟪T.adjoint y, x.1⟫ = ⟪y, T x.1⟫
      exact ContinuousLinearMap.adjoint_inner_left T x.1 y⟩

theorem adjoint_clmToPMap_apply {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (y : (clmToPMap T)†.domain) :
    (clmToPMap T)† y = T.adjoint y.1 := by
  have hdense := clmToPMap_dense T
  refine hdense.eq_of_inner_left ℝ fun x hx => ?_
  have h1 := LinearPMap.adjoint_isFormalAdjoint hdense y ⟨x, hx⟩
  have h2 := ContinuousLinearMap.adjoint_inner_left T x y.1
  change ⟪(clmToPMap T)† y, x⟫ = ⟪y.1, T x⟫ at h1
  exact h1.trans h2.symm

/-- Two-step `Core.HilbertComplexAt` segment centered at degree `k`. -/
def segment (k : Fin (n + 1)) : HilbertComplexAt (K.degPred k) (K.C k) (K.degSucc k) where
  d₀ := clmToPMap (K.dIn k)
  d₁ := clmToPMap (K.dOut k)
  d₀_dense := clmToPMap_dense (K.dIn k)
  d₀_closed := clmToPMap_closed (K.dIn k)
  d₁_dense := clmToPMap_dense (K.dOut k)
  d₁_closed := clmToPMap_closed (K.dOut k)
  comp_zero x := ⟨Submodule.mem_top, K.dOut_comp_dIn k x.1⟩

/-- Automatic compactness of `DomBoth.incl (K.segment k)` in finite dimensions. -/
theorem segment_compact (k : Fin (n + 1)) :
    IsCompactOperator (HilbertComplexAt.DomBoth.incl (K.segment k)) :=
  (isCompactOperator_id_iff_finiteDimensional.mpr (K.instFin k)).comp_clm
    (HilbertComplexAt.DomBoth.incl (K.segment k))

/-- Graded Hilbert complex view of `K` for the global Hodge–Dirac operator `D = d + d*`. -/
def toGraded : GradedHilbertComplex n where
  W := K.C
  d k := clmToPMap (K.d k)
  d_dense k := clmToPMap_dense (K.d k)
  d_closed k := clmToPMap_closed (K.d k)
  comp_zero k hk x := ⟨Submodule.mem_top, K.comp_zero k hk x.1⟩

/-- Density of `K.toGraded.extDeriv.domain` (it is `⊤`). -/
theorem toGraded_extDeriv_dense :
    Dense (K.toGraded.extDeriv.domain : Set K.toGraded.TotalSpace) := by
  have htop : K.toGraded.extDeriv.domain = ⊤ := by
    ext u; constructor
    · intro _; trivial
    · intro _ _; trivial
  rw [htop]; simp [dense_univ]

/-- Automatic compactness of `GraphSpace.incl (diracOp K.toGraded.extDeriv)`. -/
theorem toGraded_dirac_compact :
    IsCompactOperator (GraphSpace.incl (diracOp K.toGraded.extDeriv)) := by
  have hfin : FiniteDimensional ℝ K.toGraded.TotalSpace :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (∀ k, K.C k)).symm
  have hid : IsCompactOperator (ContinuousLinearMap.id ℝ K.toGraded.TotalSpace) :=
    isCompactOperator_id_iff_finiteDimensional.mpr hfin
  exact hid.comp_clm (GraphSpace.incl (diracOp K.toGraded.extDeriv))

/-! ### Up/Down Hodge Laplacians and orthogonal split (Theorem 1.1) -/

/-- Down-Laplacian `Δ↓_k = d_{k-1} ∘ d_{k-1}*` on `K.C k`. -/
def lapDown (k : Fin (n + 1)) : K.C k →L[ℝ] K.C k :=
  (K.dIn k).comp (K.dIn k).adjoint

/-- Up-Laplacian `Δ↑_k = d_k* ∘ d_k` on `K.C k`. -/
def lapUp (k : Fin (n + 1)) : K.C k →L[ℝ] K.C k :=
  (K.dOut k).adjoint.comp (K.dOut k)

/-- Full discrete Hodge Laplacian `Δ_k = Δ↓_k + Δ↑_k` on `K.C k`. -/
def laplacian (k : Fin (n + 1)) : K.C k →L[ℝ] K.C k :=
  K.lapDown k + K.lapUp k

theorem lapDown_inner (k : Fin (n + 1)) (u v : K.C k) :
    ⟪K.lapDown k u, v⟫ = ⟪(K.dIn k).adjoint u, (K.dIn k).adjoint v⟫ := by
  change ⟪K.dIn k ((K.dIn k).adjoint u), v⟫ = _
  exact (ContinuousLinearMap.adjoint_inner_right (K.dIn k) _ v).symm

theorem lapUp_inner (k : Fin (n + 1)) (u v : K.C k) :
    ⟪K.lapUp k u, v⟫ = ⟪K.dOut k u, K.dOut k v⟫ := by
  change ⟪(K.dOut k).adjoint (K.dOut k u), v⟫ = _
  exact ContinuousLinearMap.adjoint_inner_left (K.dOut k) v (K.dOut k u)

/-- Boundary evaluation: `lapUp (Fin.last n) = 0`. -/
theorem lapUp_last (u : K.C (Fin.last n)) : K.lapUp (Fin.last n) u = 0 := by
  change (K.dOut (Fin.last n)).adjoint (K.dOut (Fin.last n) u) = 0
  rw [K.dOut_last_apply, map_zero]

/-- Interior evaluation: `lapUp i.castSucc u = (K.d i)† (K.d i u)`. -/
theorem lapUp_castSucc (i : Fin n) (u : K.C i.castSucc) :
    K.lapUp i.castSucc u = (K.d i).adjoint (K.d i u) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [K.lapUp_inner i.castSucc u v, ContinuousLinearMap.adjoint_inner_left (K.d i) v (K.d i u)]
  unfold dOut
  have hgo : ∀ (o : Option (Fin (n + 1))) (ho : succIdx i.castSucc = o) (hjo : o = some i.succ),
      ⟪K.dOutOpt i.castSucc o ho u, K.dOutOpt i.castSucc o ho v⟫ = ⟪K.d i u, K.d i v⟫ := by
    rintro o ho hjo; subst hjo
    have heq : K.dOutOpt i.castSucc (some i.succ) ho = K.d i := by
      simp only [dOutOpt]
      have hfi : (⟨i.1, i.2⟩ : Fin n) = i := Fin.ext rfl
      cases hfi; rfl
    rw [heq]; rfl
  exact hgo (succIdx i.castSucc) rfl (succIdx_castSucc i)

theorem lapDown_isSymmetric (k : Fin (n + 1)) : (K.lapDown k).IsSymmetric := fun u v => by
  change ⟪K.lapDown k u, v⟫ = ⟪u, K.lapDown k v⟫
  rw [K.lapDown_inner k u v, real_inner_comm ((K.dIn k).adjoint v), ← K.lapDown_inner k v u,
    real_inner_comm]

theorem lapUp_isSymmetric (k : Fin (n + 1)) : (K.lapUp k).IsSymmetric := fun u v => by
  change ⟪K.lapUp k u, v⟫ = ⟪u, K.lapUp k v⟫
  rw [K.lapUp_inner k u v, real_inner_comm (K.dOut k v), ← K.lapUp_inner k v u, real_inner_comm]

theorem laplacian_isSymmetric (k : Fin (n + 1)) : (K.laplacian k).IsSymmetric := fun u v => by
  change ⟪K.lapDown k u + K.lapUp k u, v⟫ = ⟪u, K.lapDown k v + K.lapUp k v⟫
  rw [inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·) (K.lapDown_isSymmetric k u v) (K.lapUp_isSymmetric k u v)

theorem lapDown_nonneg (k : Fin (n + 1)) (u : K.C k) : 0 ≤ ⟪K.lapDown k u, u⟫ := by
  rw [K.lapDown_inner k u u]; exact real_inner_self_nonneg

theorem lapUp_nonneg (k : Fin (n + 1)) (u : K.C k) : 0 ≤ ⟪K.lapUp k u, u⟫ := by
  rw [K.lapUp_inner k u u]; exact real_inner_self_nonneg

theorem laplacian_nonneg (k : Fin (n + 1)) (u : K.C k) : 0 ≤ ⟪K.laplacian k u, u⟫ := by
  change 0 ≤ ⟪K.lapDown k u + K.lapUp k u, u⟫
  rw [inner_add_left]
  exact add_nonneg (K.lapDown_nonneg k u) (K.lapUp_nonneg k u)

/-- Orthogonality of up and down Laplacians: `Δ↑_k ∘ Δ↓_k = 0`. -/
theorem lapUp_comp_lapDown (k : Fin (n + 1)) : (K.lapUp k).comp (K.lapDown k) = 0 := by
  ext u
  change (K.dOut k).adjoint (K.dOut k (K.dIn k ((K.dIn k).adjoint u))) = 0
  rw [K.dOut_comp_dIn, map_zero]

/-- Orthogonality of down and up Laplacians: `Δ↓_k ∘ Δ↑_k = 0`. -/
theorem lapDown_comp_lapUp (k : Fin (n + 1)) : (K.lapDown k).comp (K.lapUp k) = 0 := by
  ext u
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  change ⟪K.lapDown k (K.lapUp k u), K.lapDown k (K.lapUp k u)⟫ = 0
  have h0 : ⟪K.lapDown k (K.lapUp k u), K.lapDown k (K.lapUp k u)⟫ =
      ⟪K.lapUp k u, K.lapDown k (K.lapDown k (K.lapUp k u))⟫ :=
    K.lapDown_isSymmetric k _ _
  have h1 : ⟪K.lapUp k u, K.lapDown k (K.lapDown k (K.lapUp k u))⟫ =
      ⟪u, K.lapUp k (K.lapDown k (K.lapDown k (K.lapUp k u)))⟫ :=
    K.lapUp_isSymmetric k _ _
  have h2 : K.lapUp k (K.lapDown k (K.lapDown k (K.lapUp k u))) = 0 :=
    congrArg (fun T : K.C k →L[ℝ] K.C k => T (K.lapDown k (K.lapUp k u)))
      (K.lapUp_comp_lapDown k)
  rw [h0, h1, h2, inner_zero_right]

/-- Kernel characterization: `ker Δ_k = (K.segment k).harmonic`. -/
theorem ker_laplacian_eq_harmonic (k : Fin (n + 1)) :
    LinearMap.ker (K.laplacian k).toLinearMap = (K.segment k).harmonic := by
  ext u
  rw [LinearMap.mem_ker]
  constructor
  · intro hu
    have hsum : ⟪K.lapDown k u, u⟫ + ⟪K.lapUp k u, u⟫ = 0 := by
      rw [← inner_add_left]
      change ⟪K.laplacian k u, u⟫ = 0
      rw [show (K.laplacian k) u = 0 from hu, inner_zero_left]
    rw [K.lapDown_inner k u u, K.lapUp_inner k u u,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsum
    have hdIn0 : (K.dIn k).adjoint u = 0 :=
      norm_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
        (by linarith only [hsum, sq_nonneg ‖(K.dIn k).adjoint u‖, sq_nonneg ‖K.dOut k u‖]))
    have hdOut0 : K.dOut k u = 0 :=
      norm_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
        (by linarith only [hsum, sq_nonneg ‖(K.dIn k).adjoint u‖, sq_nonneg ‖K.dOut k u‖]))
    refine ⟨mem_kerSub_iff.mpr ⟨Submodule.mem_top, hdOut0⟩,
      mem_kerSub_iff.mpr ⟨?_, ?_⟩⟩
    · exact (adjoint_clmToPMap_dom (K.dIn k)).symm ▸ Submodule.mem_top
    · exact (adjoint_clmToPMap_apply (K.dIn k) _).trans hdIn0
  · rintro ⟨hk1, hk0⟩
    rcases mem_kerSub_iff.mp hk1 with ⟨_, hdOut0⟩
    rcases mem_kerSub_iff.mp hk0 with ⟨hdom0, hdIn0⟩
    have hdIn0' : (K.dIn k).adjoint u = 0 :=
      (adjoint_clmToPMap_apply (K.dIn k) ⟨u, hdom0⟩).symm.trans hdIn0
    change K.dIn k ((K.dIn k).adjoint u) + (K.dOut k).adjoint (K.dOut k u) = 0
    rw [hdIn0', show K.dOut k u = 0 from hdOut0, map_zero, map_zero, add_zero]

/-- Mutual orthogonality and decoupling of nonzero eigenspaces of `Δ↓` and `Δ↑`. -/
theorem eigenspace_down_orthogonal_up (k : Fin (n + 1)) {u v : K.C k} {μ ν : ℝ}
    (hμ : μ ≠ 0) (hu : K.lapDown k u = μ • u)
    (hν : ν ≠ 0) (hv : K.lapUp k v = ν • v) :
    ⟪u, v⟫ = 0 ∧ K.lapUp k u = 0 ∧ K.laplacian k u = μ • u ∧
    K.lapDown k v = 0 ∧ K.laplacian k v = ν • v := by
  have hu_up : K.lapUp k u = 0 := by
    have h1 : μ • K.lapUp k u = K.lapUp k (K.lapDown k u) := by rw [hu, map_smul]
    have h2 : K.lapUp k (K.lapDown k u) = 0 :=
      congrArg (fun T : K.C k →L[ℝ] K.C k => T u) (K.lapUp_comp_lapDown k)
    rw [h2] at h1
    exact (smul_eq_zero.mp h1).resolve_left hμ
  have hv_dn : K.lapDown k v = 0 := by
    have h1 : ν • K.lapDown k v = K.lapDown k (K.lapUp k v) := by rw [hv, map_smul]
    have h2 : K.lapDown k (K.lapUp k v) = 0 :=
      congrArg (fun T : K.C k →L[ℝ] K.C k => T v) (K.lapDown_comp_lapUp k)
    rw [h2] at h1
    exact (smul_eq_zero.mp h1).resolve_left hν
  have horth : ⟪u, v⟫ = 0 := by
    have h1 : μ * ⟪u, v⟫ = ⟪K.lapDown k u, v⟫ := by
      rw [hu, inner_smul_left, conj_trivial]
    have h2 : ⟪K.lapDown k u, v⟫ = ⟪u, K.lapDown k v⟫ := K.lapDown_isSymmetric k u v
    rw [hv_dn, inner_zero_right] at h2
    exact (mul_eq_zero.mp (h1.trans h2)).resolve_left hμ
  refine ⟨horth, hu_up, ?_, hv_dn, ?_⟩
  · change K.lapDown k u + K.lapUp k u = μ • u
    rw [hu, hu_up, add_zero]
  · change K.lapDown k v + K.lapUp k v = ν • v
    rw [hv_dn, hv, zero_add]

/-- **Theorem 1.1** (Weighted finite Hodge–Helmholtz, up/down orthogonal split, and
Hodge–Dirac spectral calculus): for every finite-dimensional (optionally weighted) real cochain
complex `K` and degree `k`, compactness is automatic, so `Core` Theorems 0.1a, 0.1b, 0.2, 0.3a,
and 0.3b hold together with the orthogonal up/down Laplacian decomposition `Δ = Δ↓ + Δ↑`. -/
theorem thm_discrete_hodge_helmholtz (k : Fin (n + 1)) :
    let S := K.segment k
    (IsClosed (S.im₀ : Set (K.C k)) ∧ IsClosed (rangeSub S.d₁ : Set (K.degSucc k))) ∧
    Nonempty (S.harmonic ≃ₗ[ℝ]
      (S.ker₁ ⧸ (Submodule.comap S.ker₁.subtype S.im₀))) ∧
    (∀ u ∈ S.ker₁, ∀ h ∈ S.harmonic, u - h ∈ S.im₀ →
      ∀ b ∈ S.im₀, ‖h‖ ≤ ‖h + b‖ ∧ (‖h‖ = ‖h + b‖ → b = 0)) ∧
    (∃ cP : ℝ, 0 < cP ∧ ∀ u : S.DomBoth, u.val ∈ S.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖)) ∧
    (∃ C_stab : ℝ, 0 < C_stab ∧ ∀ f : K.C k,
      ∃! sol : GraphSpace S.d₀ × GraphSpace S.d₁ × S.harmonic,
        S.IsMixedHodgeSolution f sol.1 sol.2.1 sol.2.2 ∧
        ‖sol.1‖ + ‖sol.2.1‖ + ‖sol.2.2.1‖ ≤ C_stab * ‖f‖) ∧
    (K.laplacian k = K.lapDown k + K.lapUp k ∧
      (K.lapDown k).IsSymmetric ∧ (K.lapUp k).IsSymmetric ∧
      (∀ u, 0 ≤ ⟪K.lapDown k u, u⟫) ∧ (∀ u, 0 ≤ ⟪K.lapUp k u, u⟫) ∧
      (K.lapDown k).comp (K.lapUp k) = 0 ∧ (K.lapUp k).comp (K.lapDown k) = 0 ∧
      LinearMap.ker (K.laplacian k).toLinearMap = S.harmonic ∧
      (∀ {u v : K.C k} {μ ν : ℝ}, μ ≠ 0 → K.lapDown k u = μ • u →
        ν ≠ 0 → K.lapUp k v = ν • v → ⟪u, v⟫ = 0)) ∧
    IsSelfAdjoint (diracOp K.toGraded.extDeriv) ∧
    (∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℝ K.toGraded.TotalSpace) (μ : ι → ℝ),
      (∀ j, ∃ hj : b j ∈ (diracOp K.toGraded.extDeriv).domain,
        diracOp K.toGraded.extDeriv ⟨b j, hj⟩ = μ j • b j) ∧
      (∀ M : ℝ, Set.Finite {j : ι | |μ j| ≤ M})) := by
  intro S
  obtain ⟨h0, h1⟩ := S.isClosed_ranges_of_compact (K.segment_compact k)
  obtain ⟨_, _, _, hcohom, hmin, hPF⟩ := S.thm_closed_range_hodge h0 h1
  have hmixed := S.thm_mixed_hodge_well_posed h0 h1
  have hsa := thm_hodge_dirac_self_adjoint
    K.toGraded_extDeriv_dense K.toGraded.extDeriv_closed K.toGraded.extDeriv_nilpotent
  obtain ⟨ι, hcount, b, μ, hbeig, hbfin, _⟩ := thm_hodge_dirac_spectral_functional_calculus
    K.toGraded_extDeriv_dense K.toGraded.extDeriv_closed K.toGraded.extDeriv_nilpotent
    K.toGraded_dirac_compact
  refine ⟨⟨h0, h1⟩, hcohom, hmin, hPF, hmixed,
    ⟨rfl, K.lapDown_isSymmetric k, K.lapUp_isSymmetric k,
      K.lapDown_nonneg k, K.lapUp_nonneg k,
      K.lapDown_comp_lapUp k, K.lapUp_comp_lapDown k,
      K.ker_laplacian_eq_harmonic k,
      fun hμ hu hν hv => (K.eigenspace_down_orthogonal_up k hμ hu hν hv).1⟩,
    hsa.1, ⟨ι, hcount, b, μ, hbeig, hbfin⟩⟩

end FiniteCochainComplex

end BotgeAnalysis2Lean.Discrete
