/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.TriebelLizorkinPara
public import BotgeAnalysis3Lean.Paradifferential.EllipticParametrix

/-!
# Matrix-Valued Paradifferential Symbols and Symbolic Calculus

Foundation for **Theorem 5.1** (`thm:book-matrix-systems`) of Analysis Book Three on
`𝕋ⁿ = UnitAddTorus (Fin n)` with `N × N` matrix symbols in `Γ^m_r(𝕋ⁿ; ℂ^{N × N})`:

* `MatrixSymbol n N m r`, `VecPeriodicDist`, `VecBesovSpace`, `VecSobolevH`, `VecTL`.
* `matParaOp`, `matParaOpBesovCLM`, `matParaOpTLCLM` (mapping on `(B^s_{p,q})^N` and
  `(F^s_{p,q})^N`).
* `matSymMul`, `matSymAdd`, `matSymSmul`, `matSymZero`, `matSymOne`, `matSymComp`,
  `matSymAdjoint`, `matSymComm`, `matSymWeakenOrder`, `matSymCastOrder`.
* Matrix composition remainder `T_A ∘ T_B - T_{A #_r B}` of order `m₁ + m₂ - r` on `(B^s_{p,q})^N`.
* Matrix adjoint remainder `(T_A)^* - T_{A^{*_r}}` of order `m - r` on `(B^s_{p,q})^N` and
  `(H^s)^N`, plus exact `L^2` Parseval duality on `(C^∞(𝕋ⁿ))^N`.
* Non-commutative matrix commutator `[T_A, T_B] - T_{[A, B]}` of order `m₁ + m₂ - min 1 r` on
  `(B^s_{p,q})^N` (and order `m₁ + m₂ - min 1 r` for `[T_A, T_B]` when `[A, B] = 0`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Matrix symbols and vector-valued function spaces -/

/-- Matrix-valued paradifferential symbol class `Γ^m_r(𝕋ⁿ; ℂ^{N × N})`. -/
abbrev MatrixSymbol (n N : ℕ) (m r : ℝ) := Fin N → Fin N → SymbolClass n m r

/-- Vector-valued periodic distributions `(𝒟'(𝕋ⁿ))^N`. -/
abbrev VecPeriodicDist (n N : ℕ) := Fin N → PeriodicDist n

/-- Vector-valued Besov spaces `(B^s_{p,q}(𝕋ⁿ))^N`. -/
abbrev VecBesovSpace (n N : ℕ) (s : ℝ) (p q : ℝ≥0∞) := Fin N → BesovSpace n s p q

/-- Vector-valued Sobolev spaces `(H^s(𝕋ⁿ))^N`. -/
abbrev VecSobolevH (n N : ℕ) (s : ℝ) := Fin N → SobolevH n s

/-- Vector-valued Triebel–Lizorkin spaces `(F^s_{p,q}(𝕋ⁿ))^N`. -/
abbrev VecTL (n N : ℕ) (s : ℝ) (p q : ℝ≥0∞) := Fin N → TriebelLizorkinSpace n s p q

/-- Zero matrix symbol in `Γ^m_r(𝕋ⁿ; ℂ^{N × N})`. -/
def matSymZero (n N : ℕ) (m r : ℝ) : MatrixSymbol n N m r :=
  fun _ _ => symZero n m r

/-- Identity matrix symbol `I_N` in `Γ^0_r(𝕋ⁿ; ℂ^{N × N})`. -/
def matSymOne (n N : ℕ) (r : ℝ) : MatrixSymbol n N 0 r :=
  fun i j => if i = j then symOne n r else symZero n 0 r

/-- Entrywise addition of matrix symbols. -/
def matSymAdd {n N : ℕ} {m r : ℝ} (A B : MatrixSymbol n N m r) : MatrixSymbol n N m r :=
  fun i j => symAdd (A i j) (B i j)

/-- Entrywise scalar multiplication of matrix symbols. -/
def matSymSmul {n N : ℕ} {m r : ℝ} (c : ℂ) (A : MatrixSymbol n N m r) : MatrixSymbol n N m r :=
  fun i j => symSmul c (A i j)

/-- Entrywise negation of matrix symbols. -/
def matSymNeg {n N : ℕ} {m r : ℝ} (A : MatrixSymbol n N m r) : MatrixSymbol n N m r :=
  matSymSmul (-1) A

/-- Entrywise subtraction of matrix symbols. -/
def matSymSub {n N : ℕ} {m r : ℝ} (A B : MatrixSymbol n N m r) : MatrixSymbol n N m r :=
  matSymAdd A (matSymNeg B)

/-- Entrywise order cast of matrix symbols. -/
def matSymCastOrder {n N : ℕ} {m₁ m₂ r : ℝ} (h : m₁ = m₂)
    (A : MatrixSymbol n N m₁ r) : MatrixSymbol n N m₂ r :=
  fun i j => symCastOrder h (A i j)

/-- Entrywise order weakening of matrix symbols. -/
def matSymWeakenOrder {n N : ℕ} {m₁ m₂ r : ℝ} (h : m₁ ≤ m₂)
    (A : MatrixSymbol n N m₁ r) : MatrixSymbol n N m₂ r :=
  fun i j => symWeakenOrder h (A i j)

/-- Entrywise regularity cast of matrix symbols. -/
def matSymCastReg {n N : ℕ} {m r₁ r₂ : ℝ} (h : r₁ = r₂)
    (A : MatrixSymbol n N m r₁) : MatrixSymbol n N m r₂ :=
  fun i j => symCastReg h (A i j)

/-- Finite sum of `N` scalar symbols using `List.finRange` (no commutativity instance needed). -/
def symFinSum {n N : ℕ} {m r : ℝ} (F : Fin N → SymbolClass n m r) : SymbolClass n m r :=
  (List.finRange N).foldr (fun k acc => symAdd (F k) acc) (symZero n m r)

/-- Finite sum of `K` matrix symbols using `List.finRange`. -/
def matSymSum {n N K : ℕ} {m r : ℝ} (F : Fin K → MatrixSymbol n N m r) : MatrixSymbol n N m r :=
  fun i j => symFinSum (fun k => F k i j)

/-- Principal matrix product `(A B)_{i j} = ∑_k A_{i k} B_{k j}` in `Γ^{m₁ + m₂}_r`. -/
def matSymMul {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r) :
    MatrixSymbol n N (m₁ + m₂) r :=
  fun i j => symFinSum (fun k => symMul hr (A i k) (B k j))

/-- Matrix symbol commutator `[A, B] = A B - B A` in `Γ^{m₁ + m₂}_r`. -/
def matSymComm {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r) :
    MatrixSymbol n N (m₁ + m₂) r :=
  matSymSub (matSymMul hr A B) (matSymCastOrder (add_comm m₂ m₁) (matSymMul hr B A))

/-- Matrix symbolic composition `(A #_r B)_{i j} = ∑_k A_{i k} #_r B_{k j}` in
`Γ^{m₁ + m₂}_{symResidReg r}`. -/
def matSymComp {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r) :
    MatrixSymbol n N (m₁ + m₂) (symResidReg r) :=
  fun i j => symFinSum (fun k => symComp hr (A i k) (B k j))

/-- Matrix formal adjoint `(A^{*_r})_{i j} = (A_{j i})^{*_r}` in `Γ^m_{symResidReg r}`. -/
def matSymAdjoint {n N : ℕ} {m r : ℝ} (hr : 0 < r) (A : MatrixSymbol n N m r) :
    MatrixSymbol n N m (symResidReg r) :=
  fun i j => symAdjoint hr (A j i)

/-- Matrix symbol seminorm `max_{i, j} symbolSeminorm k (A i j)`. -/
def matSymSeminorm {n N : ℕ} {m r : ℝ} (k : ℕ) (A : MatrixSymbol n N m r) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, symbolSeminorm k (A i j)

theorem matSymSeminorm_nonneg {n N : ℕ} {m r : ℝ} (k : ℕ) (A : MatrixSymbol n N m r) :
    0 ≤ matSymSeminorm k A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => symbolSeminorm_nonneg k _

/-! ### 2. Matrix paradifferential operator `T_A` and mapping theorems -/

/-- Helper: `paraOp` commutes with `symFinSum`. -/
theorem paraOp_symFinSum {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (F : Fin N → SymbolClass n m r) (u : PeriodicDist n) :
    paraOp hr (symFinSum F) u = ∑ k : Fin N, paraOp hr (F k) u := by
  have h : ∀ l : List (Fin N),
      paraOp hr (l.foldr (fun k acc => symAdd (F k) acc) (symZero n m r)) u =
        (l.map fun k => paraOp hr (F k) u).sum := fun l => by
    induction l with
    | nil => exact paraOp_zero_eq hr u
    | cons a t ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, paraOp_add_eq hr, ih]
  rw [symFinSum, h, ← Fin.sum_univ_def]

/-- Helper: distributional symbol value of `symFinSum`. -/
theorem symFinSum_val_toDist {n N : ℕ} {m r : ℝ} (F : Fin N → SymbolClass n m r)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symFinSum F).val ξ).toDist = ∑ k : Fin N, ((F k).val ξ).toDist := by
  have h : ∀ l : List (Fin N),
      ((l.foldr (fun k acc => symAdd (F k) acc) (symZero n m r)).val ξ).toDist =
        (l.map fun k => ((F k).val ξ).toDist).sum := fun l => by
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact congrArg (((F a).val ξ).toDist + ·) ih
  rw [symFinSum, h, ← Fin.sum_univ_def]

/-- Matrix paradifferential operator `T_A : (𝒟'(𝕋ⁿ))^N →ₗ[ℂ] (𝒟'(𝕋ⁿ))^N`,
`(T_A u)_i = ∑_j T_{A_{i j}} u_j`. -/
def matParaOp {n N : ℕ} {m r : ℝ} (hr : 0 < r) (A : MatrixSymbol n N m r) :
    VecPeriodicDist n N →ₗ[ℂ] VecPeriodicDist n N where
  toFun u i := ∑ j : Fin N, paraOp hr (A i j) (u j)
  map_add' u v := funext fun i => by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := funext fun i => by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

@[simp]
theorem matParaOp_apply {n N : ℕ} {m r : ℝ} (hr : 0 < r) (A : MatrixSymbol n N m r)
    (u : VecPeriodicDist n N) (i : Fin N) :
    matParaOp hr A u i = ∑ j : Fin N, paraOp hr (A i j) (u j) := rfl

theorem matParaOp_add {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (A B : MatrixSymbol n N m r) (u : VecPeriodicDist n N) :
    matParaOp hr (matSymAdd A B) u = matParaOp hr A u + matParaOp hr B u := funext fun i => by
  simp only [matParaOp_apply, matSymAdd, paraOp_add_eq hr, Finset.sum_add_distrib, Pi.add_apply]

theorem matParaOp_smul {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (c : ℂ) (A : MatrixSymbol n N m r) (u : VecPeriodicDist n N) :
    matParaOp hr (matSymSmul c A) u = c • matParaOp hr A u := funext fun i => by
  simp only [matParaOp_apply, matSymSmul, paraOp_smul_eq hr, Finset.smul_sum, Pi.smul_apply]

theorem matParaOp_zero {n N : ℕ} {m r : ℝ} (hr : 0 < r) (u : VecPeriodicDist n N) :
    matParaOp hr (matSymZero n N m r) u = 0 := funext fun i => by
  simp only [matParaOp_apply, matSymZero, paraOp_zero_eq hr, Finset.sum_const_zero, Pi.zero_apply]

theorem matParaOp_sub {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (A B : MatrixSymbol n N m r) (u : VecPeriodicDist n N) :
    matParaOp hr (matSymSub A B) u = matParaOp hr A u - matParaOp hr B u := by
  rw [matSymSub, matParaOp_add, matSymNeg, matParaOp_smul, sub_eq_add_neg, neg_one_smul]

theorem matParaOp_one_sub_eq {n N : ℕ} {r : ℝ} (hr : 0 < r) (u : VecPeriodicDist n N) (i : Fin N) :
    matParaOp hr (matSymOne n N r) u i - u i =
      paraOp hr (symOne n r) (u i) - u i := by
  rw [matParaOp_apply, show ∑ j : Fin N, paraOp hr (matSymOne n N r i j) (u j) =
      paraOp hr (symOne n r) (u i) from
    Finset.sum_eq_single i (fun j _ hne => by simp [matSymOne, hne.symm, paraOp_zero_eq hr])
      (fun h => (h (Finset.mem_univ i)).elim) |>.trans (by simp [matSymOne])]

/-- Matrix paradifferential operator on Besov spaces `(B^s_{p,q})^N →L[ℂ] (B^{s-m}_{p,q})^N`. -/
def matParaOpBesovCLM {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : MatrixSymbol n N m r) :
    VecBesovSpace n N s p q →L[ℂ] VecBesovSpace n N (s - m) p q :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin N, (paraOpCLM hr s (A i j)).comp (ContinuousLinearMap.proj j)

@[simp]
theorem matParaOpBesovCLM_toDist {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : MatrixSymbol n N m r)
    (u : VecBesovSpace n N s p q) (i : Fin N) :
    (matParaOpBesovCLM hr s A u i).toDist = matParaOp hr A (fun j => (u j).toDist) i := by
  simp only [matParaOpBesovCLM, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matParaOp_apply]
  have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → BesovSpace n (s - m) p q),
      (∑ j ∈ S, f j).toDist = ∑ j ∈ S, (f j).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BesovSpace.add_toDist, ih]
  rw [hsum]; rfl

/-- Matrix paradifferential operator on Triebel–Lizorkin spaces
`(F^s_{p,q})^N →L[ℂ] (F^{s-m}_{p,q})^N` for `1 < p < ∞`, `1 < q ≤ ∞`. -/
def matParaOpTLCLM {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hq : 1 < q) (A : MatrixSymbol n N m r) :
    VecTL n N s p q →L[ℂ] VecTL n N (s - m) p q :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin N, (paraOpTLCLM hr s hp hq (A i j)).comp (ContinuousLinearMap.proj j)

@[simp]
theorem matParaOpTLCLM_toDist {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hq : 1 < q) (A : MatrixSymbol n N m r)
    (u : VecTL n N s p q) (i : Fin N) :
    (matParaOpTLCLM hr s hp hq A u i).toDist = matParaOp hr A (fun j => (u j).toDist) i := by
  simp only [matParaOpTLCLM, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matParaOp_apply]
  have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → TriebelLizorkinSpace n (s - m) p q),
      (∑ j ∈ S, f j).toDist = ∑ j ∈ S, (f j).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, TriebelLizorkinSpace.add_toDist, ih]
  rw [hsum]; rfl

/-! ### 3. Matrix composition, adjoint, and non-commutative commutator remainders -/

/-- **Matrix composition remainder** `T_A ∘ T_B - T_{A #_r B}` on `(B^s_{p,q})^N →L[ℂ]
(B^{s - m₁ - m₂ + r}_{p,q})^N`. -/
def matParaCompRemainderCLM {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r) :
    VecBesovSpace n N s p q →L[ℂ] VecBesovSpace n N (s - m₁ - m₂ + r) p q :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin N, ∑ k : Fin N,
      (paraCompRemainderCLM hr s (A i k) (B k j)).comp (ContinuousLinearMap.proj j)

theorem matParaCompRemainderCLM_toDist {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r)
    (u : VecBesovSpace n N s p q) (i : Fin N) :
    (matParaCompRemainderCLM hr s A B u i).toDist =
      matParaOp hr A (matParaOp hr B (fun j => (u j).toDist)) i -
        matParaOp (symResidReg_pos hr) (matSymComp hr A B) (fun j => (u j).toDist) i := by
  have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → BesovSpace n (s - m₁ - m₂ + r) p q),
      (∑ t ∈ S, f t).toDist = ∑ t ∈ S, (f t).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BesovSpace.add_toDist, ih]
  simp only [matParaCompRemainderCLM, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hsum,
    paraCompRemainderCLM_toDist, Finset.sum_sub_distrib]
  simp only [matParaOp_apply, matSymComp, paraOp_symFinSum]
  rw [Finset.sum_comm]
  congr 1
  simp_rw [map_sum]

/-- Matrix formal adjoint operator `((T_A)^* v)_i = ∑_j (T_{A_{j i}})^* v_j`. -/
def matParaAdjoint {n N : ℕ} {m r : ℝ} (hr : 0 < r) (A : MatrixSymbol n N m r) :
    VecPeriodicDist n N →ₗ[ℂ] VecPeriodicDist n N where
  toFun v i := ∑ j : Fin N, paraAdjoint hr (A j i) (v j)
  map_add' u v := funext fun i => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := funext fun i => by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

/-- **Matrix adjoint remainder** on Besov spaces `(B^s_{p,q})^N →L[ℂ] (B^{s - m + r}_{p,q})^N`. -/
def matParaAdjointRemainderBesovCLM {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : MatrixSymbol n N m r) :
    VecBesovSpace n N s p q →L[ℂ] VecBesovSpace n N (s - m + r) p q :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin N,
      (paraAdjointRemainderBesovCLM hr s (A j i)).comp (ContinuousLinearMap.proj j)

theorem matParaAdjointRemainderBesovCLM_toDist {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : MatrixSymbol n N m r)
    (v : VecBesovSpace n N s p q) (i : Fin N) :
    (matParaAdjointRemainderBesovCLM hr s A v i).toDist =
      matParaAdjoint hr A (fun j => (v j).toDist) i -
        matParaOp (symResidReg_pos hr) (matSymAdjoint hr A) (fun j => (v j).toDist) i := by
  have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → BesovSpace n (s - m + r) p q),
      (∑ j ∈ S, f j).toDist = ∑ j ∈ S, (f j).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BesovSpace.add_toDist, ih]
  simp only [matParaAdjointRemainderBesovCLM, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hsum,
    paraAdjointRemainderBesovCLM_toDist, Finset.sum_sub_distrib, matParaAdjoint,
    LinearMap.coe_mk, AddHom.coe_mk, matParaOp_apply, matSymAdjoint]

/-- **Matrix adjoint remainder** on Sobolev spaces `(H^s)^N →L[ℂ] (H^{s - m + r})^N`. -/
def matParaAdjointRemainderCLM {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) :
    VecSobolevH n N s →L[ℂ] VecSobolevH n N (s - m + r) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin N, (paraAdjointRemainderCLM hr s (A j i)).comp (ContinuousLinearMap.proj j)

theorem matParaAdjointRemainderCLM_toDist {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) (v : VecSobolevH n N s) (i : Fin N) :
    (matParaAdjointRemainderCLM hr s A v i).toDist =
      matParaAdjoint hr A (fun j => (v j).toDist) i -
        matParaOp (symResidReg_pos hr) (matSymAdjoint hr A) (fun j => (v j).toDist) i := by
  have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → SobolevH n (s - m + r)),
      (∑ j ∈ S, f j).toDist = ∑ j ∈ S, (f j).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a).toDist + (∑ j ∈ s, f j).toDist = _
      rw [ih]
  simp only [matParaAdjointRemainderCLM, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hsum,
    paraAdjointRemainderCLM_toDist, Finset.sum_sub_distrib, matParaAdjoint,
    LinearMap.coe_mk, AddHom.coe_mk, matParaOp_apply, matSymAdjoint]

/-- Exact `L^2(𝕋ⁿ; ℂ^N)` Parseval duality identity for `matParaOp` and `matParaAdjoint`. -/
theorem matParaOp_parseval_duality {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m r) (u v : Fin N → SmoothPeriodic n) :
    ∑ i : Fin N, ∑' ξ : Freq n,
        PeriodicDist.fourierCoeff n (matParaOp hr A (fun j => smoothToDist n (u j)) i) ξ *
          star ((v i).fourierCoeff ξ) =
      ∑ j : Fin N, ∑' k : Freq n,
        (u j).fourierCoeff k *
          star (PeriodicDist.fourierCoeff n
            (matParaAdjoint hr A (fun i => smoothToDist n (v i)) j) k) := by
  have hsum_pair : ∀ (i j : Fin N), Summable fun ξ : Freq n =>
      PeriodicDist.fourierCoeff n (paraOp hr (A i j) (smoothToDist n (u j))) ξ *
        star ((v i).fourierCoeff ξ) := fun i j => by
    obtain ⟨Na, Ca, hCa0, hCa⟩ := paraOpCoeff_growth hr (A i j) (smoothToDist n (u j))
    obtain ⟨Cv, hCv0, hCv⟩ := (smoothToSchw n (v i)).decay (Na + n + 1)
    refine Summable.of_norm_bounded (g := fun ξ : Freq n =>
      Ca * Cv * ((freqBracket ξ) ^ (n + 1))⁻¹)
      ((summable_freqBracket_inv_pow_succ n).mul_left _) fun ξ => ?_
    rw [fourierCoeff_paraOp, norm_mul, norm_star]
    have hbpos : 0 < freqBracket ξ := freqBracket_pos ξ
    have hv_bd : ‖(v i).fourierCoeff ξ‖ ≤ Cv * ((freqBracket ξ) ^ (Na + n + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hbpos _), mul_comm]; exact hCv ξ
    calc ‖paraOpCoeff (A i j) (smoothToDist n (u j)) ξ‖ * ‖(v i).fourierCoeff ξ‖
        ≤ (Ca * freqBracket ξ ^ Na) * (Cv * (freqBracket ξ ^ (Na + n + 1))⁻¹) :=
          mul_le_mul (hCa ξ) hv_bd (norm_nonneg _) (mul_nonneg hCa0 (pow_nonneg hbpos.le _))
      _ = Ca * Cv * (freqBracket ξ ^ (n + 1))⁻¹ := by
          have hpow : freqBracket ξ ^ (Na + n + 1) =
              freqBracket ξ ^ Na * freqBracket ξ ^ (n + 1) := by
            rw [← pow_add, add_assoc]
          rw [hpow, mul_inv]; field_simp [hbpos.ne']
  have hsum_pair_r : ∀ (i j : Fin N), Summable fun k : Freq n =>
      (u j).fourierCoeff k *
        star (PeriodicDist.fourierCoeff n (paraAdjoint hr (A i j) (smoothToDist n (v i))) k) :=
    fun i j => by
      obtain ⟨Na, Ca, hCa0, hCa⟩ :=
        (PeriodicDist.fourierCoeff n (paraAdjoint hr (A i j) (smoothToDist n (v i)))).growth'
      obtain ⟨Cu, hCu0, hCu⟩ := (smoothToSchw n (u j)).decay (Na + n + 1)
      refine Summable.of_norm_bounded (g := fun k : Freq n =>
        Cu * Ca * ((freqBracket k) ^ (n + 1))⁻¹)
        ((summable_freqBracket_inv_pow_succ n).mul_left _) fun k => ?_
      rw [norm_mul, norm_star]
      have hbpos : 0 < freqBracket k := freqBracket_pos k
      have hu_bd : ‖(u j).fourierCoeff k‖ ≤ Cu * ((freqBracket k) ^ (Na + n + 1))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hbpos _), mul_comm]; exact hCu k
      calc ‖(u j).fourierCoeff k‖ *
              ‖PeriodicDist.fourierCoeff n (paraAdjoint hr (A i j) (smoothToDist n (v i))) k‖
          ≤ (Cu * (freqBracket k ^ (Na + n + 1))⁻¹) * (Ca * freqBracket k ^ Na) :=
            mul_le_mul hu_bd (hCa k) (norm_nonneg _) (by positivity [hCu0, hbpos])
        _ = Cu * Ca * (freqBracket k ^ (n + 1))⁻¹ := by
            have hpow : freqBracket k ^ (Na + n + 1) =
                freqBracket k ^ Na * freqBracket k ^ (n + 1) := by
              rw [← pow_add, add_assoc]
            rw [hpow, mul_inv]; field_simp [hbpos.ne']
  have hsum_fc : ∀ (S : Finset (Fin N)) (f : Fin N → PeriodicDist n) (ξ : Freq n),
      PeriodicDist.fourierCoeff n (∑ k ∈ S, f k) ξ =
        ∑ k ∈ S, PeriodicDist.fourierCoeff n (f k) ξ := fun S f ξ => by
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add]
      exact congrArg (PeriodicDist.fourierCoeff n (f a) ξ + ·) ih
  calc ∑ i : Fin N, ∑' ξ : Freq n,
          PeriodicDist.fourierCoeff n (matParaOp hr A (fun j => smoothToDist n (u j)) i) ξ *
            star ((v i).fourierCoeff ξ)
      = ∑ i : Fin N, ∑ j : Fin N, ∑' ξ : Freq n,
          PeriodicDist.fourierCoeff n (paraOp hr (A i j) (smoothToDist n (u j))) ξ *
            star ((v i).fourierCoeff ξ) := Finset.sum_congr rfl fun i _ => by
        simp_rw [matParaOp_apply, hsum_fc, Finset.sum_mul]
        exact Summable.tsum_finsetSum fun j _ => hsum_pair i j
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑' k : Freq n,
          (u j).fourierCoeff k *
            star (PeriodicDist.fourierCoeff n
              (paraAdjoint hr (A i j) (smoothToDist n (v i))) k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          tsum_fourierCoeff_paraOp_mul_star_eq hr (A i j) (u j) (v i)
    _ = ∑ j : Fin N, ∑ i : Fin N, ∑' k : Freq n,
          (u j).fourierCoeff k *
            star (PeriodicDist.fourierCoeff n
              (paraAdjoint hr (A i j) (smoothToDist n (v i))) k) := Finset.sum_comm
    _ = ∑ j : Fin N, ∑' k : Freq n,
          (u j).fourierCoeff k *
            star (PeriodicDist.fourierCoeff n
              (matParaAdjoint hr A (fun i => smoothToDist n (v i)) j) k) :=
        Finset.sum_congr rfl fun j _ => by
          symm
          simp_rw [matParaAdjoint, LinearMap.coe_mk, AddHom.coe_mk, hsum_fc,
            star_sum, Finset.mul_sum]
          exact Summable.tsum_finsetSum fun i _ => hsum_pair_r i j

/-- Continuous embedding `B^{s₂}_{p,q} →L[ℂ] B^{s₁}_{p,q}` for `s₁ ≤ s₂` (identity when equal). -/
def besovEmbedSLe {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace n s₂ p q →L[ℂ] BesovSpace n s₁ p q :=
  if heq : s₁ = s₂ then
    LinearMap.mkContinuous
      { toFun := fun u => ⟨u.toDist, by rw [heq]; exact u.mem⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      1 fun u => by subst heq; simp
  else
    besovEmbedS (lt_of_le_of_ne h heq) p q q

@[simp]
theorem besovEmbedSLe_toDist {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s₂ p q) :
    (besovEmbedSLe h p q u).toDist = u.toDist := by
  unfold besovEmbedSLe; split_ifs <;> rfl

/-- **Non-commutative matrix commutator remainder**
`[T_A, T_B] - T_{[A, B]} : (B^s_{p,q})^N →L[ℂ] (B^{s - m₁ - m₂ + min 1 r}_{p,q})^N`. -/
def matParaCommRemainderCLM {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r) :
    VecBesovSpace n N s p q →L[ℂ] VecBesovSpace n N (s - m₁ - m₂ + min 1 r) p q :=
  let hord : s - m₁ - m₂ + min 1 r ≤ s - m₁ - m₂ + r := by linarith [min_le_right 1 r]
  let hord1 : s - m₁ - m₂ + min 1 r ≤ s - m₁ - m₂ + 1 := by linarith [min_le_left 1 r]
  let remA : VecBesovSpace n N s p q →L[ℂ] VecBesovSpace n N (s - m₁ - m₂ + r) p q :=
    matParaCompRemainderCLM hr s A B
  let remB : VecBesovSpace n N s p q →L[ℂ] VecBesovSpace n N (s - m₁ - m₂ + r) p q :=
    ContinuousLinearMap.pi fun i =>
      (besovEmbedSLe (by linarith : s - m₁ - m₂ + r ≤ s - m₂ - m₁ + r) p q).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N =>
          BesovSpace n (s - m₂ - m₁ + r) p q) i).comp (matParaCompRemainderCLM hr s B A))
  let hiA : VecBesovSpace n N s p q →L[ℂ] VecBesovSpace n N (s - m₁ - m₂ + 1) p q :=
    ContinuousLinearMap.pi fun i => ∑ j : Fin N, ∑ k : Fin N,
      (besovEmbedSLe (by linarith : s - m₁ - m₂ + 1 ≤ s - (m₁ + m₂ - 1)) p q).comp
        ((paraOpCLM (symResidReg_pos hr) s (symCompHigher hr (A i k) (B k j))).comp
          (ContinuousLinearMap.proj (R := ℂ) j))
  let hiB : VecBesovSpace n N s p q →L[ℂ] VecBesovSpace n N (s - m₁ - m₂ + 1) p q :=
    ContinuousLinearMap.pi fun i => ∑ j : Fin N, ∑ k : Fin N,
      (besovEmbedSLe (by linarith : s - m₁ - m₂ + 1 ≤ s - (m₂ + m₁ - 1)) p q).comp
        ((paraOpCLM (symResidReg_pos hr) s (symCompHigher hr (B i k) (A k j))).comp
          (ContinuousLinearMap.proj (R := ℂ) j))
  ContinuousLinearMap.pi fun i =>
    ((besovEmbedSLe hord p q).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N =>
        BesovSpace n (s - m₁ - m₂ + r) p q) i).comp (remA - remB))) +
    ((besovEmbedSLe hord1 p q).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N =>
        BesovSpace n (s - m₁ - m₂ + 1) p q) i).comp (hiA - hiB)))

/-- Exact operator split `T_{a #_r b} u = T_{a · b} u + T_{symCompHigher a b} u`. -/
private theorem paraOp_symComp_eq_mul_add_higher {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (u : PeriodicDist n) :
    paraOp (symResidReg_pos hr) (symComp hr a b) u =
      paraOp hr (symMul hr a b) u +
        paraOp (symResidReg_pos hr) (symCompHigher hr a b) u := by
  have hval : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ((symComp hr a b).val ξ).toDist =
        ((symMul hr a b).val ξ).toDist + ((symCompHigher hr a b).val ξ).toDist := fun ξ => by
    rw [symComp_val_toDist hr a b ξ, symCompHigher_val_toDist hr a b ξ]
    have h0_abs : Paradifferential.multiIndexAbs (0 : MultiIndex n) = 0 := by
      change ∑ _ : Fin n, (0 : ℕ) = 0; simp
    have h0_mem : (0 : MultiIndex n) ∈ multiIndexBall n (Nat.ceil r) :=
      mem_multiIndexBall_iff.mpr (by rw [h0_abs]; exact Nat.ceil_pos.mpr hr)
    have h0_lt : (Paradifferential.multiIndexAbs (0 : MultiIndex n) : ℝ) < r := by
      rw [h0_abs]; simpa using hr
    rw [← Finset.add_sum_erase _ _ h0_mem]
    congr 1
    rw [dite_eq_left h0_lt]
    simp only [h0_abs, pow_zero, one_mul,
      show multiIndexFact (0 : MultiIndex n) = 1 by unfold multiIndexFact; simp,
      Nat.cast_one, inv_one, one_smul]
    have hpa : partialDerivMulti 0 a.val ξ = a.val ξ := by
      unfold partialDerivMulti
      have hgen : ∀ (k : ℕ) (_ : k = 0) (v : Fin k → EuclideanSpace ℝ (Fin n)),
          iteratedFDeriv ℝ k a.val ξ v = a.val ξ := by
        rintro _ rfl v; exact iteratedFDeriv_zero_apply v
      exact hgen _ h0_abs _
    have h0_le : (LittlewoodPaley.multiIndexAbs (0 : MultiIndex n) : ℝ) ≤ r := by
      change ((∑ _ : Fin n, (0 : ℕ) : ℕ) : ℝ) ≤ r; simpa using hr.le
    have hdb : metivierToContinuous n (sub_pos.mpr h0_lt)
        (metivierDerivCLM n 0 h0_le (b.val ξ)) =
        metivierToContinuous n hr (b.val ξ) := by
      apply continuousToDist_injective n
      refine (continuousToDist_metivierToContinuous (sub_pos.mpr h0_lt) _).trans ?_
      refine Eq.trans ?_ (continuousToDist_metivierToContinuous hr _).symm
      change PeriodicDist.distDeriv (0 : MultiIndex n) (b.val ξ).toDist = (b.val ξ).toDist
      apply (PeriodicDist.distFourierEquiv n).injective; ext k
      change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv 0 (b.val ξ).toDist) k =
        PeriodicDist.fourierCoeff n (b.val ξ).toDist k
      rw [PeriodicDist.fourierCoeff_distDeriv]; simp [fourierDerivSymbol]
    have hmul_c : metivierToContinuous n hr (metivierMul n hr (a.val ξ) (b.val ξ)) =
        metivierToContinuous n hr (a.val ξ) * metivierToContinuous n hr (b.val ξ) :=
      metivierToContinuous_metivierMul hr _ _
    change continuousToDist n _ = continuousToDist n _
    congr 1
    rw [hpa, hdb]
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp (symResidReg_pos hr) (symComp hr a b) u) ξm =
    PeriodicDist.fourierCoeff n
      (paraOp hr (symMul hr a b) u + paraOp (symResidReg_pos hr) (symCompHigher hr a b) u) ξm
  rw [map_add, TempSeq.add_apply, fourierCoeff_paraOp, fourierCoeff_paraOp, fourierCoeff_paraOp]
  unfold paraOpCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [fourierCoeff_paraBlockSmooth _ hj2, fourierCoeff_paraBlockSmooth _ hj2,
    fourierCoeff_paraBlockSmooth _ hj2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hval, map_add,
    TempSeq.add_apply, mul_add, mul_add]

/-- Distributional formula for `matParaCommRemainderCLM`:
`((matParaCommRemainderCLM hr s A B u) i).toDist = ([T_A, T_B] u - T_{[A, B]} u)_i`. -/
theorem matParaCommRemainderCLM_toDist {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r)
    (u : VecBesovSpace n N s p q) (i : Fin N) :
    (matParaCommRemainderCLM hr s A B u i).toDist =
      (matParaOp hr A (matParaOp hr B (fun j => (u j).toDist)) i -
        matParaOp hr B (matParaOp hr A (fun j => (u j).toDist)) i) -
      matParaOp hr (matSymComm hr A B) (fun j => (u j).toDist) i := by
  have hsum : ∀ {s' : ℝ} (S : Finset (Fin N)) (f : Fin N → BesovSpace n s' p q),
      (∑ t ∈ S, f t).toDist = ∑ t ∈ S, (f t).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BesovSpace.add_toDist, ih]
  have hsym_cast : ∀ (u₀ : VecPeriodicDist n N),
      matParaOp hr (matSymCastOrder (add_comm m₂ m₁) (matSymMul hr B A)) u₀ i =
        matParaOp hr (matSymMul hr B A) u₀ i := fun u₀ => by
    simp only [matParaOp_apply, matSymCastOrder]
    exact Finset.sum_congr rfl fun j _ => paraOp_symCastOrder hr _ _ _
  have hcomp_split : ∀ {o₁ o₂ : ℝ} (P : MatrixSymbol n N o₁ r) (Q : MatrixSymbol n N o₂ r)
      (u₀ : VecPeriodicDist n N),
      matParaOp (symResidReg_pos hr) (matSymComp hr P Q) u₀ i =
        matParaOp hr (matSymMul hr P Q) u₀ i +
          ∑ j : Fin N, ∑ k : Fin N,
            paraOp (symResidReg_pos hr) (symCompHigher hr (P i k) (Q k j)) (u₀ j) := by
    intro o₁ o₂ P Q u₀
    simp only [matParaOp_apply, matSymComp, matSymMul, paraOp_symFinSum]
    rw [show (∑ j : Fin N, ∑ k : Fin N,
        paraOp (symResidReg_pos hr) (symCompHigher hr (P i k) (Q k j)) (u₀ j)) =
      ∑ j : Fin N, ∑ k : Fin N,
        paraOp (symResidReg_pos hr) (symCompHigher hr (P i k) (Q k j)) (u₀ j) from rfl,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact paraOp_symComp_eq_mul_add_higher hr (P i k) (Q k j) (u₀ j)
  unfold matParaCommRemainderCLM
  simp only [ContinuousLinearMap.pi_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    sub_apply, Pi.sub_apply, BesovSpace.add_toDist, besovEmbedSLe_toDist,
    BesovSpace.sub_toDist, matParaCompRemainderCLM_toDist,
    sum_apply, hsum]
  change _ - _ + (∑ j : Fin N, ∑ k : Fin N,
      paraOp (symResidReg_pos hr) (symCompHigher hr (A i k) (B k j)) (u j).toDist -
    ∑ j : Fin N, ∑ k : Fin N,
      paraOp (symResidReg_pos hr) (symCompHigher hr (B i k) (A k j)) (u j).toDist) = _
  rw [matSymComm, matParaOp_sub, Pi.sub_apply, hsym_cast,
    hcomp_split A B, hcomp_split B A]
  abel

end BotgeAnalysis3Lean.Frontiers
