/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

/-!
# Finite-dimensional `𝔰𝔩₂(ℂ)` representations, Hard Lefschetz, and primitive decomposition

Pure linear-algebraic module proving the finite-dimensional `𝔰𝔩₂(ℂ)` Hard Lefschetz theorem and
Lefschetz primitive decomposition for a graded `ℂ`-vector space `V : ℕ → Type*` supported in
degrees `0 ≤ k ≤ 2m` with operators `L : V k →ₗ[ℂ] V (k + 2)` and `Λ : V (k + 2) →ₗ[ℂ] V k`
satisfying `[Λ, L] = (m - k) id` (equivalently `[L, Λ] = H` with `H|_{V_k} = (k - m) id`).

Main results:
* `SL2Rep.primitive_eq_bot_of_gt`: `P^k = ⊥` for all `k > m`.
* `SL2Rep.iterL_injective`: `L^{m - k} : V k →ₗ[ℂ] V (2 * m - k)` is injective for `k ≤ m`.
* `SL2Rep.finrank_symm`: `finrank ℂ (V k) = finrank ℂ (V (2 * m - k))` for `k ≤ m`.
* `SL2Rep.hardLefschetzEquiv`: `L^{m - k} : V k ≃ₗ[ℂ] V (2 * m - k)` for `k ≤ m`.
* `SL2Rep.primitiveDecompEquiv` and `SL2Rep.finrank_primitiveDecomp`: unique Lefschetz primitive
  decomposition `V k ≃ₗ[ℂ] ∏ r ∈ Icc (k - m) (k / 2), P^{k - 2r}` and its dimension formula.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset Submodule

namespace BotgeAnalysis2Lean.Kahler

/-- Graded `ℂ`-linear equivalence induced by an equality of degrees. -/
def degCast {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    {a b : ℕ} (h : a = b) : V a ≃ₗ[ℂ] V b :=
  h ▸ LinearEquiv.refl ℂ (V a)

@[simp] theorem degCast_refl {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    {a : ℕ} (x : V a) : degCast (V := V) (rfl : a = a) x = x := rfl

theorem degCast_degCast {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : V a) :
    degCast h₂ (degCast h₁ x) = degCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

theorem degCast_symm_apply {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    {a b : ℕ} (h : a = b) (x : V a) :
    degCast h.symm (degCast h x) = x := by
  subst h; rfl

/-- Scalar `(r + 1)(m - k - r) ∈ ℂ` appearing in `[Λ, L^{r+1}]` on primitive `k`-forms. -/
def lefschetzCoeff (m k r : ℕ) : ℂ :=
  ((r + 1 : ℕ) : ℂ) * ((m : ℂ) - (k : ℂ) - (r : ℂ))

theorem lefschetzCoeff_ne_zero_of_ne {m k r : ℕ} (h : k + r ≠ m) :
    lefschetzCoeff m k r ≠ 0 := by
  unfold lefschetzCoeff
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) ?_
  intro hz
  have hcast : ((k + r : ℕ) : ℂ) = (m : ℂ) := by
    push_cast
    linear_combination -hz
  exact h (Nat.cast_injective hcast)

/-- Finite-dimensional `𝔰𝔩₂(ℂ)` representation on a graded `ℂ`-vector space supported in
degrees `0, ..., 2m`, satisfying `[Λ, L] = (m - k) id` on degree `k`. -/
structure SL2Rep (m : ℕ) (V : ℕ → Type*) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] where
  /-- Vanishing above top degree `2m`. -/
  zero_above : ∀ k, 2 * m < k → Subsingleton (V k)
  /-- Lefschetz raising operator `L : V k →ₗ[ℂ] V (k + 2)`. -/
  L : ∀ k, V k →ₗ[ℂ] V (k + 2)
  /-- Dual Lefschetz lowering operator `Λ : V (k + 2) →ₗ[ℂ] V k`. -/
  Λ : ∀ k, V (k + 2) →ₗ[ℂ] V k
  /-- `𝔰𝔩₂` relation in degree `0`: `Λ L = m id`. -/
  comm_zero : ∀ v : V 0, Λ 0 (L 0 v) = (m : ℂ) • v
  /-- `𝔰𝔩₂` relation in degree `1`: `Λ L = (m - 1) id`. -/
  comm_one : ∀ v : V 1, Λ 1 (L 1 v) = ((m : ℂ) - 1) • v
  /-- `𝔰𝔩₂` relation in degree `k + 2`: `(Λ L - L Λ) = (m - (k + 2)) id`. -/
  comm_succ_succ : ∀ k (v : V (k + 2)),
    Λ (k + 2) (L (k + 2) v) - L k (Λ k v) = ((m : ℂ) - ((k + 2 : ℕ) : ℂ)) • v

/-- Dual graded space `V*(j) = V(2m - j)` for `j ≤ 2m` and trivial above `2m`. -/
@[ext]
structure DualAt (m : ℕ) (V : ℕ → Type*) (j : ℕ) where
  /-- Underlying element of `V (2m - j)` when `j ≤ 2m`. -/
  val : ∀ _ : j ≤ 2 * m, V (2 * m - j)

section DualAtInstances

variable {m : ℕ} {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]

instance dualAtAddCommGroup (j : ℕ) : AddCommGroup (DualAt m V j) where
  zero := ⟨fun _ => 0⟩
  add x y := ⟨fun h => x.val h + y.val h⟩
  neg x := ⟨fun h => -x.val h⟩
  sub x y := ⟨fun h => x.val h - y.val h⟩
  nsmul n x := ⟨fun h => n • x.val h⟩
  zsmul z x := ⟨fun h => z • x.val h⟩
  add_assoc _ _ _ := by ext h; exact add_assoc _ _ _
  zero_add _ := by ext h; exact zero_add _
  add_zero _ := by ext h; exact add_zero _
  add_comm _ _ := by ext h; exact add_comm _ _
  neg_add_cancel _ := by ext h; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext h; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext h; exact zero_nsmul _
  nsmul_succ _ _ := by ext h; exact succ_nsmul _ _
  zsmul_zero' _ := by ext h; exact zero_zsmul _
  zsmul_succ' _ _ := by ext h; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext h; exact SubNegMonoid.zsmul_neg' _ _

instance dualAtModule (j : ℕ) : Module ℂ (DualAt m V j) where
  smul c x := ⟨fun h => c • x.val h⟩
  one_smul _ := by ext h; exact one_smul _ _
  mul_smul _ _ _ := by ext h; exact mul_smul _ _ _
  smul_zero _ := by ext h; exact smul_zero _
  smul_add _ _ _ := by ext h; exact smul_add _ _ _
  add_smul _ _ _ := by ext h; exact add_smul _ _ _
  zero_smul _ := by ext h; exact zero_smul _ _

/-- Equivalence `DualAt m V j ≃ₗ[ℂ] V (2m - j)` for `j ≤ 2m`. -/
def dualAtEquiv {j : ℕ} (hj : j ≤ 2 * m) : DualAt m V j ≃ₗ[ℂ] V (2 * m - j) where
  toFun x := x.val hj
  invFun v := ⟨fun _ => v⟩
  left_inv x := by ext h; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance dualAtFiniteDimensional [∀ k, FiniteDimensional ℂ (V k)] (j : ℕ) :
    FiniteDimensional ℂ (DualAt m V j) := by
  by_cases hj : j ≤ 2 * m
  · exact (dualAtEquiv (m := m) (V := V) hj).symm.finiteDimensional
  · have : Subsingleton (DualAt m V j) := ⟨fun _ _ => by ext h; exact absurd h hj⟩
    infer_instance

end DualAtInstances

namespace SL2Rep

variable {m : ℕ} {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
variable (R : SL2Rep m V)

/-- Iterated Lefschetz raising map `L^r : V k →ₗ[ℂ] V (k + 2r)`. -/
def iterL (k : ℕ) : ∀ r : ℕ, V k →ₗ[ℂ] V (k + 2 * r)
  | 0 => LinearMap.id
  | r + 1 => (R.L (k + 2 * r)).comp (iterL k r)

/-- Iterated dual Lefschetz lowering map `Λ^r : V (k + 2r) →ₗ[ℂ] V k`. -/
def iterΛ (k : ℕ) : ∀ r : ℕ, V (k + 2 * r) →ₗ[ℂ] V k
  | 0 => LinearMap.id
  | r + 1 => (iterΛ k r).comp (R.Λ (k + 2 * r))

@[simp] theorem iterL_zero (k : ℕ) (v : V k) : R.iterL k 0 v = v := rfl

@[simp] theorem iterL_succ (k r : ℕ) (v : V k) :
    R.iterL k (r + 1) v = R.L (k + 2 * r) (R.iterL k r v) := rfl

@[simp] theorem iterΛ_zero (k : ℕ) (v : V k) : R.iterΛ k 0 v = v := rfl

@[simp] theorem iterΛ_succ (k r : ℕ) (v : V (k + 2 * (r + 1))) :
    R.iterΛ k (r + 1) v = R.iterΛ k r (R.Λ (k + 2 * r) v) := rfl

/-- Primitive subspace `P^k ⊆ V^k`: `⊤` for `k = 0, 1` and `ker Λ` for `k ≥ 2`. -/
def primitive : ∀ k : ℕ, Submodule ℂ (V k)
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => LinearMap.ker (R.Λ k)

theorem mem_primitive_zero (v : V 0) : v ∈ R.primitive 0 := trivial
theorem mem_primitive_one (v : V 1) : v ∈ R.primitive 1 := trivial
theorem mem_primitive_succ_succ {k : ℕ} {v : V (k + 2)} :
    v ∈ R.primitive (k + 2) ↔ R.Λ k v = 0 := Iff.rfl

theorem mem_primitive_cast {a b : ℕ} (h : a = b) {v : V a}
    (hv : v ∈ R.primitive a) : degCast h v ∈ R.primitive b := by
  subst h; exact hv

/-- Master `𝔰𝔩₂` commutator identity: `Λ (L^{r+1} p) = (r + 1)(m - k - r) L^r p`
for primitive `p ∈ P^k`. -/
theorem Λ_iterL_of_primitive {k : ℕ} {p : V k} (hp : p ∈ R.primitive k) :
    ∀ r : ℕ, R.Λ (k + 2 * r) (R.iterL k (r + 1) p) = lefschetzCoeff m k r • R.iterL k r p
  | 0 => by
    unfold lefschetzCoeff
    match k with
    | 0 =>
      simpa [iterL, Nat.cast_zero] using R.comm_zero p
    | 1 =>
      simpa [iterL] using R.comm_one p
    | s + 2 =>
      have h0 : R.Λ s p = 0 := hp
      have hc := R.comm_succ_succ s p
      rw [h0, map_zero, sub_zero] at hc
      simpa [iterL] using hc
  | r + 1 => by
    have hc := R.comm_succ_succ (k + 2 * r) (R.iterL k (r + 1) p)
    have hih := Λ_iterL_of_primitive hp r
    have hstep : R.Λ (k + 2 * (r + 1)) (R.iterL k (r + 2) p) =
        R.L (k + 2 * r) (R.Λ (k + 2 * r) (R.iterL k (r + 1) p)) +
        ((m : ℂ) - ((k + 2 * (r + 1) : ℕ) : ℂ)) • R.iterL k (r + 1) p :=
      eq_add_of_sub_eq' hc
    rw [hstep, hih, map_smul, ← iterL_succ, ← add_smul]
    congr 1
    unfold lefschetzCoeff
    push_cast
    ring

private theorem Λ_degCast {a b : ℕ} (h : a = b) (y : V (a + 2)) :
    R.Λ b (degCast (V := V) (show a + 2 = b + 2 by omega) y) = degCast h (R.Λ a y) := by
  subst h; rfl

private theorem L_degCast {a b : ℕ} (h : a = b) (y : V a) :
    degCast (V := V) (show a + 2 = b + 2 by omega) (R.L a y) = R.L b (degCast h y) := by
  subst h; rfl

theorem iterL_cast_shift {k d r : ℕ} (x : V k) :
    degCast (V := V) (show k + 2 * (d + r) = (k + 2 * d) + 2 * r by omega)
      (R.iterL k (d + r) x) = R.iterL (k + 2 * d) r (R.iterL k d x) := by
  induction r with
  | zero => simp [iterL]
  | succ r ih =>
    calc degCast (V := V) (show k + 2 * (d + (r + 1)) = (k + 2 * d) + 2 * (r + 1) by omega)
          (R.iterL k (d + (r + 1)) x)
        = R.L ((k + 2 * d) + 2 * r)
            (degCast (V := V) (show k + 2 * (d + r) = (k + 2 * d) + 2 * r by omega)
              (R.iterL k (d + r) x)) :=
          R.L_degCast (show k + 2 * (d + r) = (k + 2 * d) + 2 * r by omega) (R.iterL k (d + r) x)
      _ = R.L ((k + 2 * d) + 2 * r) (R.iterL (k + 2 * d) r (R.iterL k d x)) := by rw [ih]

/-- Applying `Λ^s` to `L^{d+s} p` for primitive `p ∈ P^k` yields a scalar multiple of `L^d p`. -/
theorem iterΛ_iterL_of_primitive {k : ℕ} {p : V k} (hp : p ∈ R.primitive k) (d s : ℕ) :
    R.iterΛ (k + 2 * d) s
      (degCast (show k + 2 * (d + s) = (k + 2 * d) + 2 * s by omega)
        (R.iterL k (d + s) p)) =
      (∏ j ∈ Finset.range s, lefschetzCoeff m k (d + j)) • R.iterL k d p := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, mul_smul, iterΛ_succ]
    have hmid : R.Λ ((k + 2 * d) + 2 * s)
        (degCast (V := V) (show k + 2 * (d + (s + 1)) = (k + 2 * d) + 2 * (s + 1) by omega)
          (R.iterL k (d + (s + 1)) p)) =
        degCast (show k + 2 * (d + s) = (k + 2 * d) + 2 * s by omega)
          (R.Λ (k + 2 * (d + s)) (R.iterL k (d + (s + 1)) p)) :=
      R.Λ_degCast (show k + 2 * (d + s) = (k + 2 * d) + 2 * s by omega)
        (R.iterL k (d + (s + 1)) p)
    have hstep' : R.Λ (k + 2 * (d + s)) (R.iterL k (d + (s + 1)) p) =
        lefschetzCoeff m k (d + s) • R.iterL k (d + s) p := by
      have hgen : ∀ {r₁ r₂ : ℕ} (h : r₁ = r₂) (h1 : k + 2 * r₁ = k + 2 * (d + s) + 2)
          (h2 : k + 2 * r₂ = k + 2 * (d + s) + 2),
          R.Λ (k + 2 * (d + s)) (degCast h1 (R.iterL k r₁ p)) =
            lefschetzCoeff m k (d + s) • R.iterL k (d + s) p →
          R.Λ (k + 2 * (d + s)) (degCast h2 (R.iterL k r₂ p)) =
            lefschetzCoeff m k (d + s) • R.iterL k (d + s) p := by
        intro r₁ r₂ h h1 h2 hr; subst h; exact hr
      exact hgen (Nat.add_assoc d s 1) rfl (by omega) (R.Λ_iterL_of_primitive hp (d + s))
    rw [hmid, hstep', map_smul, map_smul, ih, smul_comm]

/-- Cast-free specialization of `iterΛ_iterL_of_primitive`:
`Λ^r (L^r p) = (∏_{j<r} (j+1)(m-k-j)) p` for primitive `p ∈ P^k`. -/
theorem iterΛ_iterL_zero_of_primitive {k : ℕ} {p : V k} (hp : p ∈ R.primitive k) :
    ∀ r : ℕ, R.iterΛ k r (R.iterL k r p) = (∏ j ∈ Finset.range r, lefschetzCoeff m k j) • p
  | 0 => by simp
  | r + 1 => by
    rw [iterΛ_succ, R.Λ_iterL_of_primitive hp r, map_smul,
      iterΛ_iterL_zero_of_primitive hp r, smul_comm, Finset.prod_range_succ, mul_smul]

/-- Applying `Λ^s` to `L^r p` kills `p ∈ P^k` whenever `r < s`. -/
theorem iterΛ_iterL_eq_zero_of_gt {k d r s : ℕ} {p : V k} (hp : p ∈ R.primitive k)
    (heq : k + 2 * r = d + 2 * s) (hrs : r < s) :
    R.iterΛ d s (degCast heq (R.iterL k r p)) = 0 := by
  induction r generalizing s d with
  | zero =>
    cases s with
    | zero => omega
    | succ s' =>
      have hk : k = (d + 2 * s') + 2 := by omega
      have hp' : degCast hk p ∈ R.primitive ((d + 2 * s') + 2) := R.mem_primitive_cast hk hp
      rw [iterΛ_succ]
      have h0 : R.Λ (d + 2 * s') (degCast hk p) = 0 := hp'
      have heq' : degCast heq (R.iterL k 0 p) = degCast hk p := rfl
      rw [heq', h0, map_zero]
  | succ r' ih =>
    cases s with
    | zero => omega
    | succ s' =>
      rw [iterΛ_succ]
      have h1 : R.Λ (d + 2 * s') (degCast heq (R.iterL k (r' + 1) p)) =
          degCast (show k + 2 * r' = d + 2 * s' by omega)
            (R.Λ (k + 2 * r') (R.iterL k (r' + 1) p)) :=
        R.Λ_degCast (show k + 2 * r' = d + 2 * s' by omega) (R.iterL k (r' + 1) p)
      rw [h1, R.Λ_iterL_of_primitive hp r', map_smul, map_smul,
        ih (show k + 2 * r' = d + 2 * s' by omega) (by omega), smul_zero]

/-- Primitive subspaces vanish strictly above the middle degree `m`. -/
theorem primitive_eq_bot_of_gt {k : ℕ} (hk : m < k) : R.primitive k = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  have hzero : ∀ r : ℕ, 2 * m < k + 2 * r → R.iterL k r p = 0 := fun r hr =>
    @Subsingleton.elim _ (R.zero_above (k + 2 * r) hr) _ _
  have hdesc : ∀ r : ℕ, R.iterL k (r + 1) p = 0 → R.iterL k r p = 0 := by
    intro r hr
    have hΛ := R.Λ_iterL_of_primitive hp r
    rw [hr, map_zero] at hΛ
    have hne : lefschetzCoeff m k r ≠ 0 := lefschetzCoeff_ne_zero_of_ne (by omega)
    exact (smul_eq_zero.mp hΛ.symm).resolve_left hne
  have hdown : ∀ n : ℕ, R.iterL k n p = 0 → p = 0 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => intro hn; exact ih (hdesc n hn)
  exact hdown (m + 1) (hzero (m + 1) (by omega))

/-- For `k ≤ m` and `p ∈ P^k`, `L^{m - k + 1} p = 0`. -/
theorem iterL_succ_sub_eq_zero_of_primitive {k : ℕ} (hk : k ≤ m) {p : V k}
    (hp : p ∈ R.primitive k) : R.iterL k (m - k + 1) p = 0 := by
  have hprim : R.iterL k (m - k + 1) p ∈ R.primitive ((k + 2 * (m - k)) + 2) := by
    rw [mem_primitive_succ_succ, R.Λ_iterL_of_primitive hp (m - k)]
    have hcz : lefschetzCoeff m k (m - k) = 0 := by
      unfold lefschetzCoeff
      have : (m : ℂ) - (k : ℂ) - ((m - k : ℕ) : ℂ) = 0 := by
        rw [Nat.cast_sub hk]; ring
      rw [this, mul_zero]
    rw [hcz, zero_smul]
  have hbot : R.primitive ((k + 2 * (m - k)) + 2) = ⊥ := R.primitive_eq_bot_of_gt (by omega)
  rw [hbot, Submodule.mem_bot] at hprim
  exact hprim

/-- Linear independence of the Lefschetz sum `∑_{r ∈ Icc (k - m) (k / 2)} L^r p_r`. -/
theorem primitive_sum_eq_zero {k : ℕ} (_hk : k ≤ 2 * m)
    (p : ∀ r : ℕ, V (k - 2 * r))
    (hp : ∀ r ∈ Finset.Icc (k - m) (k / 2), p r ∈ R.primitive (k - 2 * r))
    (hsum : ∑ r ∈ Finset.Icc (k - m) (k / 2),
      (if hr : 2 * r ≤ k then
        degCast (show (k - 2 * r) + 2 * r = k by omega) (R.iterL (k - 2 * r) r (p r))
      else 0) = 0) :
    ∀ r ∈ Finset.Icc (k - m) (k / 2), p r = 0 := by
  classical
  let S := (Finset.Icc (k - m) (k / 2)).filter fun r => p r ≠ 0
  suffices hS : S = ∅ by
    intro r hr
    by_contra hne
    have : r ∈ S := Finset.mem_filter.mpr ⟨hr, hne⟩
    rw [hS] at this
    exact Finset.notMem_empty r this
  by_contra hne
  have hne' : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  let r₀ := S.max' hne'
  have hr₀_mem : r₀ ∈ S := Finset.max'_mem S hne'
  have hr₀_Icc : r₀ ∈ Finset.Icc (k - m) (k / 2) := (Finset.mem_filter.mp hr₀_mem).1
  have hr₀_ne : p r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hr₀_bounds := Finset.mem_Icc.mp hr₀_Icc
  let d := k - 2 * r₀
  have hdk : d + 2 * r₀ = k := by omega
  have happly := congrArg (fun x : V k => R.iterΛ d r₀ (degCast hdk.symm x)) hsum
  rw [map_zero, map_zero, map_sum, map_sum] at happly
  have hterm : ∀ r ∈ Finset.Icc (k - m) (k / 2),
      R.iterΛ d r₀ (degCast hdk.symm
        (if hr : 2 * r ≤ k then
          degCast (show (k - 2 * r) + 2 * r = k by omega) (R.iterL (k - 2 * r) r (p r))
        else 0)) =
      if r = r₀ then (∏ j ∈ Finset.range r₀, lefschetzCoeff m d j) • p r₀ else 0 := by
    intro r hr
    have h2r : 2 * r ≤ k := by have := (Finset.mem_Icc.mp hr).2; omega
    rw [dite_eq_left h2r]
    by_cases hrr₀ : r = r₀
    · subst hrr₀
      rw [ite_eq_left rfl, degCast_degCast, degCast_refl]
      exact R.iterΛ_iterL_zero_of_primitive (hp r₀ hr₀_Icc) r₀
    · rw [ite_eq_right hrr₀]
      by_cases hgt : r₀ < r
      · have hnot : r ∉ S := fun hmem =>
          not_lt_of_ge (Finset.le_max' S r hmem) hgt
        have hpz : p r = 0 := by
          by_contra hnz
          exact hnot (Finset.mem_filter.mpr ⟨hr, hnz⟩)
        rw [hpz, map_zero, map_zero, map_zero, map_zero]
      · have hlt : r < r₀ := lt_of_le_of_ne (not_lt.mp hgt) hrr₀
        rw [degCast_degCast]
        exact R.iterΛ_iterL_eq_zero_of_gt (hp r hr) (by omega) hlt
  rw [Finset.sum_congr rfl (fun r hr => hterm r hr)] at happly
  simp only [Finset.sum_ite_eq', hr₀_Icc, ite_true] at happly
  have hprod_ne : (∏ j ∈ Finset.range r₀, lefschetzCoeff m d j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hjlt : j < r₀ := Finset.mem_range.mp hj
    exact lefschetzCoeff_ne_zero_of_ne (by omega)
  exact hr₀_ne ((smul_eq_zero.mp happly).resolve_left hprod_ne)

/-- Every `x ∈ V k` with `k ≤ m` is a sum `∑_{r ≤ k/2} L^r p_r` of primitive forms. -/
theorem exists_primitive_decomp_le {k : ℕ} (hk : k ≤ m) (x : V k) :
    ∃ p : ∀ r : ℕ, V (k - 2 * r),
      (∀ r ∈ Finset.Icc 0 (k / 2), p r ∈ R.primitive (k - 2 * r)) ∧
      x = ∑ r ∈ Finset.Icc 0 (k / 2),
        if hr : 2 * r ≤ k then
          degCast (show (k - 2 * r) + 2 * r = k by omega) (R.iterL (k - 2 * r) r (p r))
        else 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨fun r => if hr : r = 0 then degCast (by omega) x else 0, ?_, ?_⟩
      · intro r hr
        have hr0 : r = 0 := by have := (Finset.mem_Icc.mp hr).2; omega
        subst hr0; trivial
      · simp
    | 1 =>
      refine ⟨fun r => if hr : r = 0 then degCast (by omega) x else 0, ?_, ?_⟩
      · intro r hr
        have hr0 : r = 0 := by have := (Finset.mem_Icc.mp hr).2; omega
        subst hr0; trivial
      · simp
    | s + 2 =>
      have hs : s ≤ m := by omega
      obtain ⟨q, hq_prim, hq_sum⟩ := ih s (by omega) hs (R.Λ s x)
      let c : ℕ → ℂ := fun r => lefschetzCoeff m (s - 2 * r) r
      have hc_ne : ∀ r ∈ Finset.Icc 0 (s / 2), c r ≠ 0 := fun r hr => by
        have hrle : r ≤ s / 2 := (Finset.mem_Icc.mp hr).2
        exact lefschetzCoeff_ne_zero_of_ne (by omega)
      let y : V (s + 2) := ∑ r ∈ Finset.Icc 0 (s / 2),
        if hr : 2 * r ≤ s then
          (c r)⁻¹ • degCast (show (s - 2 * r) + 2 * (r + 1) = s + 2 by omega)
            (R.iterL (s - 2 * r) (r + 1) (q r))
        else 0
      have hΛy : R.Λ s y = R.Λ s x := by
        rw [hq_sum, map_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have h2r : 2 * r ≤ s := by have := (Finset.mem_Icc.mp hr).2; omega
        rw [dite_eq_left h2r, dite_eq_left h2r, map_smul]
        have h1 := R.Λ_degCast (show (s - 2 * r) + 2 * r = s by omega)
          (R.iterL (s - 2 * r) (r + 1) (q r))
        rw [h1, R.Λ_iterL_of_primitive (hq_prim r hr) r, map_smul,
          smul_smul, inv_mul_cancel₀ (hc_ne r hr), one_smul]
      have hprim0 : x - y ∈ R.primitive (s + 2) := by
        rw [mem_primitive_succ_succ, map_sub, hΛy, sub_self]
      let p : ∀ r : ℕ, V (s + 2 - 2 * r) := fun r =>
        match r with
        | 0 => x - y
        | r' + 1 =>
          (c r')⁻¹ • degCast (show s - 2 * r' = s + 2 - 2 * (r' + 1) by omega) (q r')
      refine ⟨p, ?_, ?_⟩
      · intro r hr
        match r with
        | 0 => exact hprim0
        | r' + 1 =>
          have hrb := Finset.mem_Icc.mp hr
          have hr' : r' ∈ Finset.Icc 0 (s / 2) := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
          have hdeg : s - 2 * r' = s + 2 - 2 * (r' + 1) := by omega
          exact Submodule.smul_mem _ _ (R.mem_primitive_cast hdeg (hq_prim r' hr'))
      · have hsplit : Finset.Icc 0 ((s + 2) / 2) =
            insert 0 ((Finset.Icc 0 (s / 2)).image (· + 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro ⟨_, hle⟩
            cases r with
            | zero => exact Or.inl rfl
            | succ r' => exact Or.inr ⟨r', ⟨Nat.zero_le _, by omega⟩, rfl⟩
          · rintro (rfl | ⟨r', ⟨_, hr'⟩, rfl⟩) <;> omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => by omega)]
        have hhead : (if hr : 2 * 0 ≤ s + 2 then
            degCast (show s + 2 - 2 * 0 + 2 * 0 = s + 2 by omega)
              (R.iterL (s + 2 - 2 * 0) 0 (p 0)) else 0) = x - y := by
          rw [dite_eq_left (by omega)]; rfl
        rw [hhead]
        have htail : ∑ r' ∈ Finset.Icc 0 (s / 2),
            (if hr : 2 * (r' + 1) ≤ s + 2 then
              degCast (show s + 2 - 2 * (r' + 1) + 2 * (r' + 1) = s + 2 by omega)
                (R.iterL (s + 2 - 2 * (r' + 1)) (r' + 1) (p (r' + 1)))
            else 0) = y := by
          refine Finset.sum_congr rfl fun r' hr' => ?_
          have h2r' : 2 * r' ≤ s := by have := (Finset.mem_Icc.mp hr').2; omega
          rw [dite_eq_left (by omega), dite_eq_left h2r']
          have hLcast : ∀ {a b : ℕ} (h : a = b) (ha : a + 2 * (r' + 1) = s + 2)
              (hb : b + 2 * (r' + 1) = s + 2) (z : V a),
              degCast (V := V) hb (R.iterL b (r' + 1) (degCast h z)) =
              degCast (V := V) ha (R.iterL a (r' + 1) z) := by
            intro a b h ha hb z; subst h; rfl
          simp only [p, map_smul]
          congr 1
          exact hLcast (show s - 2 * r' = s + 2 - 2 * (r' + 1) by omega)
            (by omega) (by omega) (q r')
        rw [htail, sub_add_cancel]

/-- For `k ≤ m`, the Lefschetz map `L^{m - k} : V k →ₗ[ℂ] V (2m - k)` is injective. -/
theorem iterL_injective {k : ℕ} (hk : k ≤ m) :
    Function.Injective (R.iterL k (m - k)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, hp_prim, hx_sum⟩ := R.exists_primitive_decomp_le hk x
  let k' := 2 * m - k
  have hk' : k' ≤ 2 * m := by omega
  let q : ∀ r : ℕ, V (k' - 2 * r) := fun r =>
    if h : m - k ≤ r ∧ r ≤ k' / 2 then
      degCast (show k - 2 * (r - (m - k)) = k' - 2 * r by omega) (p (r - (m - k)))
    else 0
  have hq_prim : ∀ r ∈ Finset.Icc (k' - m) (k' / 2), q r ∈ R.primitive (k' - 2 * r) := by
    intro r hr
    have hrb := Finset.mem_Icc.mp hr
    have hcond : m - k ≤ r ∧ r ≤ k' / 2 := ⟨by omega, hrb.2⟩
    simp only [q, dite_eq_left hcond]
    exact R.mem_primitive_cast _
      (hp_prim (r - (m - k)) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩))
  have hq_sum : ∑ r ∈ Finset.Icc (k' - m) (k' / 2),
      (if hr : 2 * r ≤ k' then
        degCast (show (k' - 2 * r) + 2 * r = k' by omega) (R.iterL (k' - 2 * r) r (q r))
      else 0) = 0 := by
    have hzero : degCast (show k + 2 * (m - k) = k' by omega) (R.iterL k (m - k) x) = 0 := by
      rw [hx, map_zero]
    rw [← hzero, hx_sum, map_sum, map_sum]
    have hbij : Finset.Icc (k' - m) (k' / 2) =
        (Finset.Icc 0 (k / 2)).image (· + (m - k)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨r - (m - k), ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · rintro ⟨s, ⟨_, hs⟩, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsb := Finset.mem_Icc.mp hs
    have hcond : m - k ≤ s + (m - k) ∧ s + (m - k) ≤ k' / 2 := ⟨by omega, by omega⟩
    have h2s : 2 * s ≤ k := by omega
    have h2sr : 2 * (s + (m - k)) ≤ k' := by omega
    have hksub : k - 2 * s = k' - 2 * (s + (m - k)) := by omega
    have hshift : ∀ {a b : ℕ} (h : a = b) (ha : a + 2 * s = k) (hb : b + 2 * (s + (m - k)) = k')
        (z : V a),
        degCast (V := V) hb (R.iterL b (s + (m - k)) (degCast h z)) =
        degCast (V := V) (show k + 2 * (m - k) = k' by omega)
          (R.iterL k (m - k) (degCast (V := V) ha (R.iterL a s z))) := by
      intro a b h ha hb z; subst h
      have h1 := R.iterL_cast_shift (k := a) (d := s) (r := m - k) z
      have h2 : ∀ {u v : ℕ} (huv : u = v) (hv : v + 2 * (m - k) = k') (w : V u),
          degCast (V := V) hv (R.iterL v (m - k) (degCast huv w)) =
          degCast (V := V) (show u + 2 * (m - k) = k' by omega) (R.iterL u (m - k) w) := by
        intro u v huv hv w; subst huv; rfl
      rw [h2 ha (show k + 2 * (m - k) = k' by omega) (R.iterL a s z), ← h1, degCast_degCast]
      rfl
    have hps_cast : degCast (show k - 2 * (s + (m - k) - (m - k)) = k' - 2 * (s + (m - k)) by omega)
        (p (s + (m - k) - (m - k))) = degCast hksub (p s) := by
      have hcast_eq : ∀ {a b : ℕ} (h : a = b) (ha : k - 2 * a = k' - 2 * (s + (m - k)))
          (hb : k - 2 * b = k' - 2 * (s + (m - k))),
          degCast ha (p a) = degCast hb (p b) := by
        intro a b h ha hb; subst h; rfl
      exact hcast_eq (by omega) _ hksub
    have hq_eq : q (s + (m - k)) = degCast hksub (p s) := by
      simp only [q, dite_eq_left hcond, hps_cast]
    rw [dite_eq_left h2sr, dite_eq_left h2s, hq_eq]
    exact hshift hksub (by omega) (by omega) (p s)
  have hqz := R.primitive_sum_eq_zero hk' q hq_prim hq_sum
  rw [hx_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hsb := Finset.mem_Icc.mp hs
  have hr_mem : s + (m - k) ∈ Finset.Icc (k' - m) (k' / 2) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hz := hqz (s + (m - k)) hr_mem
  have hcond : m - k ≤ s + (m - k) ∧ s + (m - k) ≤ k' / 2 := ⟨by omega, by omega⟩
  simp only [q, dite_eq_left hcond] at hz
  have hpz : p s = 0 := by
    have hsub : s + (m - k) - (m - k) = s := by omega
    have hcast : ∀ {a b : ℕ} (h : a = b) (heq : k - 2 * a = k' - 2 * (s + (m - k))),
        degCast heq (p a) = 0 → p b = 0 := by
      intro a b h heq hz'
      subst h
      have := congrArg (degCast heq.symm) hz'
      rw [degCast_symm_apply, map_zero] at this
      exact this
    exact hcast hsub _ hz
  rw [dite_eq_left (by omega), hpz, map_zero, map_zero]

/-- Dual `𝔰𝔩₂(ℂ)` representation on `DualAt m V`, swapping `L` and `Λ`. -/
def dualRep : SL2Rep m (DualAt m V) where
  zero_above j hj := ⟨fun _ _ => by ext h; exact absurd h (by omega)⟩
  L j :=
    { toFun := fun v => ⟨fun h =>
        degCast (show 2 * m - j - 2 = 2 * m - (j + 2) by omega)
          (R.Λ (2 * m - j - 2)
            (degCast (show 2 * m - j = (2 * m - j - 2) + 2 by omega) (v.val (by omega))))⟩
      map_add' := fun x y => by
        ext h; change _ = _ + _
        simp [show (x + y).val _ = x.val _ + y.val _ from rfl]
      map_smul' := fun c x => by
        ext h; change _ = c • _
        simp [show (c • x).val _ = c • x.val _ from rfl] }
  Λ j :=
    { toFun := fun v => ⟨fun h =>
        if h2 : j + 2 ≤ 2 * m then
          degCast (show (2 * m - j - 2) + 2 = 2 * m - j by omega)
            (R.L (2 * m - j - 2)
              (degCast (show 2 * m - (j + 2) = 2 * m - j - 2 by omega) (v.val h2)))
        else 0⟩
      map_add' := fun x y => by
        ext h; change _ = _ + _
        by_cases h2 : j + 2 ≤ 2 * m
        · simp [h2, show (x + y).val h2 = x.val h2 + y.val h2 from rfl]
        · simp [h2]
      map_smul' := fun c x => by
        ext h; change _ = c • _
        by_cases h2 : j + 2 ≤ 2 * m
        · simp [h2, show (c • x).val h2 = c • x.val h2 from rfl]
        · simp [h2] }
  comm_zero v := by
    ext h0
    change (if h2 : 0 + 2 ≤ 2 * m then _ else 0) = (m : ℂ) • v.val h0
    by_cases h2 : 0 + 2 ≤ 2 * m
    · rw [dite_eq_left h2]
      set u : V ((2 * m - 0 - 2) + 2) :=
        degCast (show 2 * m - 0 = (2 * m - 0 - 2) + 2 by omega) (v.val h0)
      have htop : R.L ((2 * m - 0 - 2) + 2) u = 0 :=
        @Subsingleton.elim _ (R.zero_above _ (by omega)) _ _
      have hc := R.comm_succ_succ (2 * m - 0 - 2) u
      rw [htop, map_zero, zero_sub] at hc
      have hLΛ : R.L (2 * m - 0 - 2) (R.Λ (2 * m - 0 - 2) u) = (m : ℂ) • u := by
        have h1 : R.L (2 * m - 0 - 2) (R.Λ (2 * m - 0 - 2) u) =
            -((m : ℂ) - (((2 * m - 0 - 2) + 2 : ℕ) : ℂ)) • u := by
          rw [neg_smul]; exact neg_eq_iff_eq_neg.mp hc
        rw [h1]
        congr 1
        have heq : (2 * m - 0 - 2) + 2 = 2 * m := by omega
        rw [heq]; push_cast; ring
      change degCast _ (R.L (2 * m - 0 - 2) (degCast _ (degCast _ (R.Λ (2 * m - 0 - 2) u)))) = _
      rw [degCast_symm_apply, hLΛ, map_smul, degCast_symm_apply]
    · rw [dite_eq_right h2]
      have hm0 : m = 0 := by omega
      subst hm0; simp
  comm_one v := by
    ext h1
    change (if h2 : 1 + 2 ≤ 2 * m then _ else 0) = ((m : ℂ) - 1) • v.val h1
    by_cases h2 : 1 + 2 ≤ 2 * m
    · rw [dite_eq_left h2]
      set u : V ((2 * m - 1 - 2) + 2) :=
        degCast (show 2 * m - 1 = (2 * m - 1 - 2) + 2 by omega) (v.val h1)
      have htop : R.L ((2 * m - 1 - 2) + 2) u = 0 :=
        @Subsingleton.elim _ (R.zero_above _ (by omega)) _ _
      have hc := R.comm_succ_succ (2 * m - 1 - 2) u
      rw [htop, map_zero, zero_sub] at hc
      have hLΛ : R.L (2 * m - 1 - 2) (R.Λ (2 * m - 1 - 2) u) = ((m : ℂ) - 1) • u := by
        have h1' : R.L (2 * m - 1 - 2) (R.Λ (2 * m - 1 - 2) u) =
            -((m : ℂ) - (((2 * m - 1 - 2) + 2 : ℕ) : ℂ)) • u := by
          rw [neg_smul]; exact neg_eq_iff_eq_neg.mp hc
        rw [h1']
        congr 1
        have heq : (2 * m - 1 - 2) + 2 = 2 * m - 1 := by omega
        rw [heq, Nat.cast_sub (by omega)]; push_cast; ring
      change degCast _ (R.L (2 * m - 1 - 2) (degCast _ (degCast _ (R.Λ (2 * m - 1 - 2) u)))) = _
      rw [degCast_symm_apply, hLΛ, map_smul, degCast_symm_apply]
    · rw [dite_eq_right h2]
      have hm1 : m = 1 := by omega
      subst hm1; simp
  comm_succ_succ j v := by
    have hcomm0 : ∀ {k : ℕ} (hk : k = 0) (w : V k), R.Λ k (R.L k w) = (m : ℂ) • w := by
      intro k hk w; subst hk; exact R.comm_zero w
    have hcomm1 : ∀ {k : ℕ} (hk : k = 1) (w : V k), R.Λ k (R.L k w) = ((m : ℂ) - 1) • w := by
      intro k hk w; subst hk; exact R.comm_one w
    have hcomm_at : ∀ {k r : ℕ} (hk : k = r + 2) (w : V k),
        degCast (show r + 2 = k by exact hk.symm)
          (R.L r (R.Λ r (degCast hk w))) - R.Λ k (R.L k w) =
        (((k : ℕ) : ℂ) - (m : ℂ)) • w := by
      intro k r hk w; subst hk
      have hc := congrArg Neg.neg (R.comm_succ_succ r w)
      simp only [neg_sub, ← neg_smul] at hc
      simpa [neg_sub] using hc
    have hΛL_cast : ∀ {a b : ℕ} (h : a = b) (w : V b),
        degCast h (R.Λ a (R.L a (degCast h.symm w))) = R.Λ b (R.L b w) := by
      intro a b h w; subst h; rfl
    ext hj
    set u : V (2 * m - (j + 2)) := v.val hj
    have h2term :
        degCast (show 2 * m - j - 2 = 2 * m - (j + 2) by omega)
          (R.Λ (2 * m - j - 2)
            (degCast (show 2 * m - j = (2 * m - j - 2) + 2 by omega)
              (degCast (show (2 * m - j - 2) + 2 = 2 * m - j by omega)
                (R.L (2 * m - j - 2)
                  (degCast (show 2 * m - (j + 2) = 2 * m - j - 2 by omega) u))))) =
        R.Λ (2 * m - (j + 2)) (R.L (2 * m - (j + 2)) u) := by
      rw [degCast_symm_apply]
      exact hΛL_cast (show 2 * m - j - 2 = 2 * m - (j + 2) by omega) u
    change (if h4 : j + 2 + 2 ≤ 2 * m then
        degCast (show (2 * m - (j + 2) - 2) + 2 = 2 * m - (j + 2) by omega)
          (R.L (2 * m - (j + 2) - 2)
            (degCast (show 2 * m - (j + 2 + 2) = 2 * m - (j + 2) - 2 by omega)
              (degCast (show 2 * m - (j + 2) - 2 = 2 * m - (j + 2 + 2) by omega)
                (R.Λ (2 * m - (j + 2) - 2)
                  (degCast (show 2 * m - (j + 2) = (2 * m - (j + 2) - 2) + 2 by omega) u)))))
      else 0) -
      degCast (show 2 * m - j - 2 = 2 * m - (j + 2) by omega)
        (R.Λ (2 * m - j - 2)
          (degCast (show 2 * m - j = (2 * m - j - 2) + 2 by omega)
            (if h2 : j + 2 ≤ 2 * m then
              degCast (show (2 * m - j - 2) + 2 = 2 * m - j by omega)
                (R.L (2 * m - j - 2)
                  (degCast (show 2 * m - (j + 2) = 2 * m - j - 2 by omega) (v.val h2)))
            else 0))) =
      ((m : ℂ) - ((j + 2 : ℕ) : ℂ)) • u
    rw [dite_eq_left hj, h2term]
    by_cases h4 : j + 2 + 2 ≤ 2 * m
    · rw [dite_eq_left h4, degCast_symm_apply]
      have hsub := hcomm_at (k := 2 * m - (j + 2)) (r := 2 * m - (j + 2) - 2) (by omega) u
      rw [hsub]
      congr 1
      have hcast : ((2 * m - (j + 2) : ℕ) : ℂ) + ((j + 2 : ℕ) : ℂ) = 2 * (m : ℂ) := by
        exact_mod_cast (show 2 * m - (j + 2) + (j + 2) = 2 * m by omega)
      linear_combination hcast
    · rw [dite_eq_right h4, zero_sub]
      by_cases hk0 : 2 * m - (j + 2) = 0
      · have h0 := hcomm0 hk0 u
        rw [h0, ← neg_smul]
        congr 1
        have : j + 2 = 2 * m := by omega
        rw [this]; push_cast; ring
      · have hk1 : 2 * m - (j + 2) = 1 := by omega
        have h1 := hcomm1 hk1 u
        rw [h1, ← neg_smul]
        congr 1
        have : j + 2 = 2 * m - 1 := by omega
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring

/-- Symmetry of dimensions: `finrank ℂ (V k) = finrank ℂ (V (2m - k))` for `k ≤ m`. -/
theorem finrank_symm (R : SL2Rep m V) [∀ k, FiniteDimensional ℂ (V k)] {k : ℕ} (hk : k ≤ m) :
    Module.finrank ℂ (V k) = Module.finrank ℂ (V (2 * m - k)) := by
  have hle : Module.finrank ℂ (V k) ≤ Module.finrank ℂ (V (2 * m - k)) := by
    have hinj := R.iterL_injective hk
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    have hdeg : Module.finrank ℂ (V (k + 2 * (m - k))) = Module.finrank ℂ (V (2 * m - k)) :=
      LinearEquiv.finrank_eq (degCast (by omega))
    exact hdeg ▸ h1
  have hge : Module.finrank ℂ (V (2 * m - k)) ≤ Module.finrank ℂ (V k) := by
    have hinj := R.dualRep.iterL_injective hk
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    have e1 : Module.finrank ℂ (DualAt m V k) = Module.finrank ℂ (V (2 * m - k)) :=
      LinearEquiv.finrank_eq (dualAtEquiv (by omega))
    have e2 : Module.finrank ℂ (DualAt m V (k + 2 * (m - k))) = Module.finrank ℂ (V k) :=
      LinearEquiv.finrank_eq
        ((dualAtEquiv (by omega)).trans (degCast (show 2 * m - (k + 2 * (m - k)) = k by omega)))
    rw [e1, e2] at h1
    exact h1
  exact le_antisymm hle hge

/-- Hard Lefschetz theorem: `L^{m - k} : V k ≃ₗ[ℂ] V (2m - k)` is a `ℂ`-linear isomorphism
for every `k ≤ m`. -/
def hardLefschetzEquiv [∀ k, FiniteDimensional ℂ (V k)] {k : ℕ} (hk : k ≤ m) :
    V k ≃ₗ[ℂ] V (2 * m - k) :=
  LinearEquiv.ofBijective
    ((degCast (show k + 2 * (m - k) = 2 * m - k by omega)).toLinearMap.comp (R.iterL k (m - k)))
    ⟨(degCast _).injective.comp (R.iterL_injective hk),
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (R.finrank_symm hk)).mp
        ((degCast _).injective.comp (R.iterL_injective hk))⟩

theorem hardLefschetzEquiv_apply [∀ k, FiniteDimensional ℂ (V k)] {k : ℕ} (hk : k ≤ m)
    (v : V k) :
    R.hardLefschetzEquiv hk v =
      degCast (show k + 2 * (m - k) = 2 * m - k by omega) (R.iterL k (m - k) v) := rfl

/-- Lefschetz primitive decomposition map sending a family `(p_r)_{r ∈ Icc (k-m) (k/2)}`
of primitive `(k - 2r)`-vectors to `∑ L^r p_r ∈ V k`. -/
def primitiveDecompMap (k : ℕ) :
    (∀ r : Finset.Icc (k - m) (k / 2), R.primitive (k - 2 * r.1)) →ₗ[ℂ] V k where
  toFun p := ∑ r : Finset.Icc (k - m) (k / 2),
    degCast (show (k - 2 * r.1) + 2 * r.1 = k by
      have := (Finset.mem_Icc.mp r.2).2; omega)
      (R.iterL (k - 2 * r.1) r.1 (p r).1)
  map_add' p q := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, RingHom.id_apply, Finset.smul_sum]

/-- Lefschetz primitive decomposition isomorphism for all degrees `k ≤ 2m`. -/
def primitiveDecompEquiv [∀ k, FiniteDimensional ℂ (V k)] {k : ℕ} (hk : k ≤ 2 * m) :
    (∀ r : Finset.Icc (k - m) (k / 2), R.primitive (k - 2 * r.1)) ≃ₗ[ℂ] V k := by
  refine LinearEquiv.ofBijective (R.primitiveDecompMap k) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro p hp
    let pExt : ∀ r : ℕ, V (k - 2 * r) := fun r =>
      if h : r ∈ Finset.Icc (k - m) (k / 2) then (p ⟨r, h⟩).1 else 0
    have hp_prim : ∀ r ∈ Finset.Icc (k - m) (k / 2), pExt r ∈ R.primitive (k - 2 * r) := by
      intro r hr; simp only [pExt, dite_eq_left hr]; exact (p ⟨r, hr⟩).2
    have hsum : ∑ r ∈ Finset.Icc (k - m) (k / 2),
        (if hr : 2 * r ≤ k then
          degCast (show (k - 2 * r) + 2 * r = k by omega) (R.iterL (k - 2 * r) r (pExt r))
        else 0) = 0 := by
      rw [← hp, primitiveDecompMap, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h2r : 2 * r.1 ≤ k := by have := (Finset.mem_Icc.mp r.2).2; omega
      simp only [pExt, dite_eq_left h2r, dite_eq_left r.2]
    have hz := R.primitive_sum_eq_zero hk pExt hp_prim hsum
    ext r
    have hzr := hz r.1 r.2
    simp only [pExt, dite_eq_left r.2] at hzr
    exact hzr
  · intro x
    by_cases hle : k ≤ m
    · obtain ⟨q, hq_prim, hq_sum⟩ := R.exists_primitive_decomp_le hle x
      have hIcc : Finset.Icc (k - m) (k / 2) = Finset.Icc 0 (k / 2) := by
        rw [Nat.sub_eq_zero_of_le hle]
      refine ⟨fun r => ⟨q r.1, hq_prim r.1 (hIcc ▸ r.2)⟩, ?_⟩
      change ∑ r : Finset.Icc (k - m) (k / 2), _ = x
      rw [hq_sum]
      calc ∑ r : Finset.Icc (k - m) (k / 2),
            degCast (show (k - 2 * r.1) + 2 * r.1 = k by
              have := (Finset.mem_Icc.mp r.2).2; omega)
              (R.iterL (k - 2 * r.1) r.1 (q r.1))
          = ∑ r : Finset.Icc (k - m) (k / 2),
              (if hr : 2 * r.1 ≤ k then
                degCast (show (k - 2 * r.1) + 2 * r.1 = k by omega)
                  (R.iterL (k - 2 * r.1) r.1 (q r.1))
              else 0) :=
            Finset.sum_congr rfl fun r _ => by
              have h2r : 2 * r.1 ≤ k := by have := (Finset.mem_Icc.mp r.2).2; omega
              rw [dite_eq_left h2r]
        _ = ∑ r ∈ Finset.Icc (k - m) (k / 2),
              (if hr : 2 * r ≤ k then
                degCast (show (k - 2 * r) + 2 * r = k by omega)
                  (R.iterL (k - 2 * r) r (q r))
              else 0) :=
            Finset.sum_coe_sort (Finset.Icc (k - m) (k / 2))
              (fun r => if hr : 2 * r ≤ k then
                degCast (show (k - 2 * r) + 2 * r = k by omega)
                  (R.iterL (k - 2 * r) r (q r))
              else 0)
        _ = ∑ r ∈ Finset.Icc 0 (k / 2),
              (if hr : 2 * r ≤ k then
                degCast (show (k - 2 * r) + 2 * r = k by omega)
                  (R.iterL (k - 2 * r) r (q r))
              else 0) := by rw [hIcc]
    · let k₀ := 2 * m - k
      have hk₀ : k₀ ≤ m := by omega
      let y : V k₀ := (R.hardLefschetzEquiv hk₀).symm (degCast (show k = 2 * m - k₀ by omega) x)
      have hy : degCast (show k₀ + 2 * (m - k₀) = k by omega) (R.iterL k₀ (m - k₀) y) = x := by
        have happ := (R.hardLefschetzEquiv hk₀).apply_symm_apply
          (degCast (show k = 2 * m - k₀ by omega) x)
        have h1 := congrArg (degCast (show 2 * m - k₀ = k by omega)) happ
        rw [hardLefschetzEquiv_apply, degCast_degCast, degCast_symm_apply] at h1
        exact h1
      obtain ⟨q, hq_prim, hq_sum⟩ := R.exists_primitive_decomp_le hk₀ y
      let p : ∀ r : Finset.Icc (k - m) (k / 2), R.primitive (k - 2 * r.1) := fun r =>
        let s := r.1 - (m - k₀)
        have hs_mem : s ∈ Finset.Icc 0 (k₀ / 2) := by
          have := Finset.mem_Icc.mp r.2; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
        ⟨degCast (show k₀ - 2 * s = k - 2 * r.1 by
            have := Finset.mem_Icc.mp r.2; omega) (q s),
          R.mem_primitive_cast _ (hq_prim s hs_mem)⟩
      refine ⟨p, ?_⟩
      change ∑ r : Finset.Icc (k - m) (k / 2), _ = x
      rw [← hy, hq_sum, map_sum, map_sum]
      have hlhs : ∑ r : Finset.Icc (k - m) (k / 2),
          degCast (show (k - 2 * r.1) + 2 * r.1 = k by
            have := (Finset.mem_Icc.mp r.2).2; omega)
            (R.iterL (k - 2 * r.1) r.1 (p r).1) =
          ∑ r ∈ Finset.Icc (k - m) (k / 2),
            (if hr : r ∈ Finset.Icc (k - m) (k / 2) then
              degCast (show (k - 2 * r) + 2 * r = k by
                have := (Finset.mem_Icc.mp hr).2; omega)
                (R.iterL (k - 2 * r) r (p ⟨r, hr⟩).1)
            else 0) := by
        rw [← Finset.sum_coe_sort (Finset.Icc (k - m) (k / 2))]
        refine Finset.sum_congr rfl fun r _ => by rw [dite_eq_left r.2]
      rw [hlhs]
      refine Finset.sum_bij (fun r _ => r - (m - k₀))
        (fun r hr => by
          have := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
        (fun s hs => ⟨s + (m - k₀), by
            have := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by omega⟩)
        (fun r hr => ?_)
      have hrb := Finset.mem_Icc.mp hr
      set s := r - (m - k₀)
      have hsr : s + (m - k₀) = r := by omega
      rw [dite_eq_left hr, dite_eq_left (by omega)]
      have hshift : ∀ {a b : ℕ} (h : a = b) (ha : a + 2 * s = k₀) (hb : b + 2 * r = k) (z : V a),
          degCast (V := V) hb (R.iterL b r (degCast h z)) =
          degCast (V := V) (show k₀ + 2 * (m - k₀) = k by omega)
            (R.iterL k₀ (m - k₀) (degCast (V := V) ha (R.iterL a s z))) := by
        intro a b h ha hb z; subst h
        have h1 := R.iterL_cast_shift (k := a) (d := s) (r := m - k₀) z
        have h2 : ∀ {u v : ℕ} (huv : u = v) (hv : v + 2 * (m - k₀) = k) (w : V u),
            degCast (V := V) hv (R.iterL v (m - k₀) (degCast huv w)) =
            degCast (V := V) (show u + 2 * (m - k₀) = k by omega)
              (R.iterL u (m - k₀) w) := by
          intro u v huv hv w; subst huv; rfl
        have h3 : ∀ {r₁ r₂ : ℕ} (hrr : r₁ = r₂) (h1r : a + 2 * r₁ = k) (h2r : a + 2 * r₂ = k)
            (w : V a),
            degCast (V := V) h1r (R.iterL a r₁ w) = degCast (V := V) h2r (R.iterL a r₂ w) := by
          intro r₁ r₂ hrr h1r h2r w; subst hrr; rfl
        rw [h2 ha (show k₀ + 2 * (m - k₀) = k by omega) (R.iterL a s z), ← h1, degCast_degCast]
        have htr : degCast (show a = a by rfl) z = z := rfl
        exact h3 hsr.symm hb (by omega) z
      exact hshift (show k₀ - 2 * s = k - 2 * r by omega) (by omega) (by omega) (q s)

/-- Dimension formula for the Lefschetz primitive decomposition. -/
theorem finrank_primitiveDecomp [∀ k, FiniteDimensional ℂ (V k)] {k : ℕ} (hk : k ≤ 2 * m) :
    Module.finrank ℂ (V k) =
      ∑ r ∈ Finset.Icc (k - m) (k / 2), Module.finrank ℂ (R.primitive (k - 2 * r)) := by
  have heq := LinearEquiv.finrank_eq (R.primitiveDecompEquiv hk)
  rw [← heq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort (Finset.Icc (k - m) (k / 2))
    (fun r => Module.finrank ℂ (R.primitive (k - 2 * r)))

end SL2Rep

end BotgeAnalysis2Lean.Kahler
