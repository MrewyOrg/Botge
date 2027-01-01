/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.MatrixParametrixCore

/-!
# Matrix Elliptic Parametrix Recursion and A Priori Estimates

Parts 3–4 of `MatrixParametrix` (**Theorem 5.1**, `thm:book-matrix-systems`):

* Matrix homogeneity shell decomposition `matParaOp_symComp_eq_mul_add_shells`.
* Finite Neumann-series bucket recursion (`matLeftLoop`, `matEllipticParametrix`, `matRightLoop`).
* Two-sided Besov remainder bounds of order `-r` (`matEllipticParametrix_left_remainder_le`,
  `matEllipticParametrix_right_remainder_le`).
* Elliptic a priori estimates on `(B^s_{p,q})^N` and `(F^s_{p,q})^N` (including sharp `δ = r`
  for `p = q`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 3. Matrix shell decomposition and finite Neumann-series bucket recursion -/

/-- `matParaOp` depends only on the underlying distributions `((A i j).val ξ).toDist`. -/
theorem matParaOp_eq_of_val_toDist_eq {n N : ℕ} {m₁ m₂ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (A : MatrixSymbol n N m₁ r₁) (B : MatrixSymbol n N m₂ r₂)
    (hval : ∀ i j ξ, ((A i j).val ξ).toDist = ((B i j).val ξ).toDist) (u : VecPeriodicDist n N) :
    matParaOp hr₁ A u = matParaOp hr₂ B u := funext fun i => by
  simp only [matParaOp_apply]
  exact Finset.sum_congr rfl fun j _ =>
    paraOp_eq_of_val_toDist_eq hr₁ hr₂ (A i j) (B i j) (hval i j) _

/-- Matrix homogeneity shell `d` (`(d : ℝ) < r`) of `A #_r B`. -/
def matSymCompShell {n N : ℕ} {m₁ m₂ r : ℝ} (A : MatrixSymbol n N m₁ r)
    (B : MatrixSymbol n N m₂ r) (d : ℕ) (hd : (d : ℝ) < r) :
    MatrixSymbol n N (m₁ + m₂ - (d : ℝ)) (r - (d : ℝ)) :=
  fun i j => symFinSum (fun k => symCompShell (A i k) (B k j) d hd)

/-- Shell-by-shell operator decomposition of `T_{A #_r B}`. -/
theorem matParaOp_symComp_eq_mul_add_shells {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r) (u : VecPeriodicDist n N) :
    matParaOp (symResidReg_pos hr) (matSymComp hr A B) u =
      matParaOp hr (matSymMul hr A B) u +
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          matParaOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
            have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
            omega)))
            (matSymCompShell A B d.1 (Nat.lt_ceil.mp (by
              have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
              have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
              omega))) u := funext fun i => by
  simp only [matParaOp_apply, matSymComp, matSymMul, matSymCompShell, paraOp_symFinSum,
    Pi.add_apply, Finset.sum_apply]
  have h1 : ∑ j : Fin N, ∑ k : Fin N,
      paraOp (symResidReg_pos hr) (symComp hr (A i k) (B k j)) (u j) =
    ∑ j : Fin N, ∑ k : Fin N,
      (paraOp hr (symMul hr (A i k) (B k j)) (u j) +
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          paraOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1' : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
            have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2; omega)))
            (symCompShell (A i k) (B k j) d.1 (Nat.lt_ceil.mp (by
              have h1' : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
              have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2; omega))) (u j)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      paraOp_symComp_eq_mul_add_shells hr (A i k) (B k j) (u j)
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  refine congrArg (_ + ·) ?_
  calc ∑ j : Fin N, ∑ k : Fin N, ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach, _
      = ∑ j : Fin N, ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach, ∑ k : Fin N, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach, ∑ j : Fin N, ∑ k : Fin N, _ :=
        Finset.sum_comm

/-- Vector Besov norm `max_i ‖u i‖_{B^s_{p,q}}` helper via `∀ i`. -/
private theorem mat_besovNorm_add_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u v : PeriodicDist n} : besovNorm s p q (u + v) ≤ besovNorm s p q u + besovNorm s p q v :=
  besovNorm_add_le s hp hq u v

private theorem mat_besovNorm_sub_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u v : PeriodicDist n} : besovNorm s p q (u - v) ≤ besovNorm s p q u + besovNorm s p q v := by
  rw [sub_eq_add_neg]; exact (besovNorm_add_le s hp hq u (-v)).trans (by rw [besovNorm_neg])

private theorem vecBesov_bound_sum {n N : ℕ} {s s' : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L : VecPeriodicDist n N → VecPeriodicDist n N}
    (hL : ∀ i j : Fin N, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : PeriodicDist n,
      besovNorm s' p q (L (Function.update 0 j w) i) ≤ ENNReal.ofReal C * besovNorm s p q w)
    (hlin : ∀ u i, L u i = ∑ j : Fin N, L (Function.update 0 j (u j)) i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecPeriodicDist n N, ∀ i : Fin N,
      besovNorm s' p q (L u i) ≤ ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  choose Cij hC0 hC using hL
  set C : ℝ := ∑ i : Fin N, ∑ j : Fin N, Cij i j
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC0 _ _
  refine ⟨C, hC_nn, fun u i => ?_⟩
  rw [hlin u i]
  have hsum_le : ∀ (S : Finset (Fin N)) (f : Fin N → PeriodicDist n),
      besovNorm s' p q (∑ j ∈ S, f j) ≤ ∑ j ∈ S, besovNorm s' p q (f j) := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => simp [besovNorm_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (besovNorm_add_le s' hp hq _ _).trans (add_le_add le_rfl ih)
  refine (hsum_le Finset.univ _).trans ?_
  calc ∑ j : Fin N, besovNorm s' p q (L (Function.update 0 j (u j)) i)
      ≤ ∑ j : Fin N, ENNReal.ofReal (Cij i j) * besovNorm s p q (u j) :=
        Finset.sum_le_sum fun j _ => hC i j (u j)
    _ ≤ ∑ j : Fin N, ENNReal.ofReal C * besovNorm s p q (u j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal
          ((Finset.single_le_sum (f := fun j' : Fin N => Cij i j')
            (fun _ _ => hC0 i _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun i' : Fin N => ∑ j' : Fin N, Cij i' j')
              (fun _ _ => Finset.sum_nonneg fun _ _ => hC0 _ _)
              (Finset.mem_univ i)))) _
    _ = ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := (Finset.mul_sum _ _ _).symm

private theorem matParaOp_symCastOrder {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (h : m₁ = m₂)
    (A : MatrixSymbol n N m₁ r) (u : VecPeriodicDist n N) :
    matParaOp hr (matSymCastOrder h A) u = matParaOp hr A u :=
  matParaOp_eq_of_val_toDist_eq hr hr (matSymCastOrder h A) A
    (fun a b ξ => symCastOrder_val_toDist h (A a b) ξ) u

/-- Matrix `paraOp` Besov bound: `‖(T_A u)_i‖_{B^{s - m₀}} ≤ C ∑_j ‖u_j‖_{B^s}`. -/
theorem exists_vecBesovNorm_matParaOp_le {n N : ℕ} {m₀ r₀ : ℝ} (hr₀ : 0 < r₀) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (A : MatrixSymbol n N m₀ r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecPeriodicDist n N, ∀ i : Fin N,
      besovNorm (s - m₀) p q (matParaOp hr₀ A u i) ≤
        ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  have hsingle : ∀ i j : Fin N, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : PeriodicDist n,
      besovNorm (s - m₀) p q (paraOp hr₀ (A i j) w) ≤ ENNReal.ofReal C * besovNorm s p q w :=
    fun i j => by
      have hband_ne : besovBandedConst 2 (s - m₀) ≠ ∞ := by
        unfold besovBandedConst; exact ENNReal.ofReal_ne_top
      set C₀ : ℝ := lpUniformConst n * paraBlockConst n m₀ hr₀ * (2 : ℝ) ^ (2 * |m₀|) *
        symbolSeminorm (n + 2) (A i j)
      have hC₀ : 0 ≤ C₀ := by
        positivity [lpUniformConst_nonneg n, paraBlockConst_nonneg n m₀ hr₀,
          symbolSeminorm_nonneg (n + 2) (A i j)]
      refine ⟨C₀ * (besovBandedConst 2 (s - m₀)).toReal,
        mul_nonneg hC₀ ENNReal.toReal_nonneg, fun w => ?_⟩
      have h := besovNorm_paraOp_le hr₀ s hp hq (A i j) w
      rwa [← ENNReal.ofReal_toReal hband_ne, ← ENNReal.ofReal_mul hC₀] at h
  refine vecBesov_bound_sum hp hq (fun i j => ?_) (fun u i => ?_)
  · obtain ⟨C, hC0, hC⟩ := hsingle i j
    refine ⟨C, hC0, fun w => ?_⟩
    have heq : matParaOp hr₀ A (Function.update 0 j w) i = paraOp hr₀ (A i j) w := by
      rw [matParaOp_apply]
      refine (Finset.sum_eq_single j (fun l _ hne => ?_)
        (fun h => (h (Finset.mem_univ j)).elim)).trans ?_
      · rw [Function.update_of_ne hne, Pi.zero_apply, map_zero]
      · rw [Function.update_self]
    rw [heq]; exact hC w
  · rw [matParaOp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matParaOp_apply]
    symm
    refine (Finset.sum_eq_single j (fun l _ hne => ?_)
      (fun h => (h (Finset.mem_univ j)).elim)).trans ?_
    · rw [Function.update_of_ne hne, Pi.zero_apply, map_zero]
    · rw [Function.update_self]

/-- Matrix composition remainder Besov bound:
`‖(T_A T_B u - T_{A #_r B} u)_i‖_{B^{s - m₁ - m₂ + r}} ≤ C ∑_j ‖u_j‖_{B^s}`. -/
theorem exists_vecBesovNorm_matParaComp_sub_le {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecPeriodicDist n N, ∀ i : Fin N,
      besovNorm (s - m₁ - m₂ + r) p q
        (matParaOp hr A (matParaOp hr B u) i -
          matParaOp (symResidReg_pos hr) (matSymComp hr A B) u i) ≤
        ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  have hsingle : ∀ i j k : Fin N, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : PeriodicDist n,
      besovNorm (s - m₁ - m₂ + r) p q
        (paraOp hr (A i k) (paraOp hr (B k j) w) -
          paraOp (symResidReg_pos hr) (symComp hr (A i k) (B k j)) w) ≤
        ENNReal.ofReal C * besovNorm s p q w := fun i j k => by
    have h := exists_besovNorm_paraComp_sub_le hr s hp hq (A i k) (B k j)
    rwa [show s - (m₁ + m₂ - r) = s - m₁ - m₂ + r by ring] at h
  choose Cijk hC0 hC using hsingle
  set C : ℝ := ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, Cijk i j k
  refine ⟨C, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hC0 _ _ _, fun u i => ?_⟩
  have hrew : matParaOp hr A (matParaOp hr B u) i -
      matParaOp (symResidReg_pos hr) (matSymComp hr A B) u i =
    ∑ j : Fin N, ∑ k : Fin N,
      (paraOp hr (A i k) (paraOp hr (B k j) (u j)) -
        paraOp (symResidReg_pos hr) (symComp hr (A i k) (B k j)) (u j)) := by
    simp only [matParaOp_apply, matSymComp, paraOp_symFinSum, Finset.sum_sub_distrib]
    congr 1
    simp_rw [map_sum]; rw [Finset.sum_comm]
  rw [hrew]
  have hsum_le : ∀ (S : Finset (Fin N)) (f : Fin N → PeriodicDist n),
      besovNorm (s - m₁ - m₂ + r) p q (∑ t ∈ S, f t) ≤
        ∑ t ∈ S, besovNorm (s - m₁ - m₂ + r) p q (f t) := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => simp only [Finset.sum_empty, besovNorm_zero, le_rfl]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (besovNorm_add_le _ hp hq _ _).trans (add_le_add le_rfl ih)
  let g : Fin N → Fin N → PeriodicDist n := fun j k =>
    paraOp hr (A i k) (paraOp hr (B k j) (u j)) -
      paraOp (symResidReg_pos hr) (symComp hr (A i k) (B k j)) (u j)
  refine (hsum_le Finset.univ (fun j => ∑ k : Fin N, g j k)).trans ?_
  calc ∑ j : Fin N, besovNorm (s - m₁ - m₂ + r) p q (∑ k : Fin N, g j k)
      ≤ ∑ j : Fin N, ∑ k : Fin N, besovNorm (s - m₁ - m₂ + r) p q (g j k) :=
        Finset.sum_le_sum fun j _ => hsum_le Finset.univ (fun k => g j k)
    _ ≤ ∑ j : Fin N, ∑ k : Fin N, ENNReal.ofReal (Cijk i j k) * besovNorm s p q (u j) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hC i j k (u j)
    _ ≤ ∑ j : Fin N, ENNReal.ofReal C * besovNorm s p q (u j) :=
        Finset.sum_le_sum fun j _ => by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => hC0 _ _ _]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hj_le : ∑ k : Fin N, Cijk i j k ≤ ∑ j' : Fin N, ∑ k : Fin N, Cijk i j' k :=
            Finset.single_le_sum (f := fun j' : Fin N => ∑ k : Fin N, Cijk i j' k)
              (fun _ _ => Finset.sum_nonneg fun _ _ => hC0 _ _ _) (Finset.mem_univ j)
          have hi_le : ∑ j' : Fin N, ∑ k : Fin N, Cijk i j' k ≤ C :=
            Finset.single_le_sum
              (f := fun i' : Fin N => ∑ j' : Fin N, ∑ k : Fin N, Cijk i' j' k)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC0 _ _ _)
              (Finset.mem_univ i)
          exact hj_le.trans hi_le
    _ = ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := (Finset.mul_sum _ _ _).symm

/-- Helper: combine two vector Besov bounds under addition. -/
private theorem vecBesov_bound_add {n N : ℕ} {s s' : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L₁ L₂ : VecPeriodicDist n N → VecPeriodicDist n N}
    (h₁ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u i, besovNorm s' p q (L₁ u i) ≤
      ENNReal.ofReal C₁ * ∑ j : Fin N, besovNorm s p q (u j))
    (h₂ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ u i, besovNorm s' p q (L₂ u i) ≤
      ENNReal.ofReal C₂ * ∑ j : Fin N, besovNorm s p q (u j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm s' p q (L₁ u i + L₂ u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁; obtain ⟨C₂, hC₂0, hC₂⟩ := h₂
  exact ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun u i =>
    (besovNorm_add_le s' hp hq _ _).trans ((add_le_add (hC₁ u i) (hC₂ u i)).trans_eq
      (by rw [← add_mul, ← ENNReal.ofReal_add hC₁0 hC₂0]))⟩

/-- Bucket state for the matrix Neumann-series parametrix recursion. -/
structure MatParametrixState (n N : ℕ) (m r : ℝ) (ν : ℕ) where
  /-- Current matrix parametrix in `Γ^{-m}_{symResidReg r}(𝕋ⁿ; ℂ^{N × N})`. -/
  sym : MatrixSymbol n N (-m) (symResidReg r)
  /-- Unresolved error matrix symbol in bucket `j` (`ν ≤ j ≤ ⌈r⌉ - 1`). -/
  err : ∀ j : ℕ, ν ≤ j → j ≤ Nat.ceil r - 1 → MatrixSymbol n N (-(j : ℝ)) (r - (j : ℝ))

/-- Sum of unresolved matrix bucket operators. -/
def matBucketErrOp {n N : ℕ} {m r : ℝ} (hr : 0 < r) {ν : ℕ}
    (st : MatParametrixState n N m r ν) (u : VecPeriodicDist n N) : VecPeriodicDist n N :=
  ∑ j ∈ (Finset.Icc ν (Nat.ceil r - 1)).attach,
    matParaOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
      (st.err j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2) u

private theorem matCeil_sub_nat {r : ℝ} (ν : ℕ) :
    Nat.ceil (r - (ν : ℝ)) = Nat.ceil r - ν := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    rcases le_or_gt (Nat.ceil r) ν with hle | hgt
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
      have : (Nat.ceil r : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hle
      linarith [Nat.le_ceil r]
    · rw [Nat.cast_sub hgt.le]; linarith [Nat.le_ceil r]
  · rw [Nat.sub_le_iff_le_add, Nat.ceil_le, Nat.cast_add]; linarith [Nat.le_ceil (r - (ν : ℝ))]

private theorem matBucketErrOp_split_head {n N : ℕ} {m r : ℝ} (hr : 0 < r) (ν : ℕ)
    (hν : ν ≤ Nat.ceil r - 1) (st : MatParametrixState n N m r ν) (u : VecPeriodicDist n N) :
    matBucketErrOp hr st u =
      matParaOp (bucket_reg_pos hr hν) (st.err ν le_rfl hν) u +
        ∑ j ∈ (Finset.Icc (ν + 1) (Nat.ceil r - 1)).attach,
          matParaOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
            (st.err j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
              (Finset.mem_Icc.mp j.2).2) u := by
  unfold matBucketErrOp
  let g : ℕ → VecPeriodicDist n N := fun j =>
    if h : ν ≤ j ∧ j ≤ Nat.ceil r - 1 then
      matParaOp (bucket_reg_pos hr h.2) (st.err j h.1 h.2) u
    else 0
  have h1 : ∑ j ∈ (Finset.Icc ν (Nat.ceil r - 1)).attach,
      matParaOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
        (st.err j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2) u =
      ∑ j ∈ Finset.Icc ν (Nat.ceil r - 1), g j := by
    rw [← Finset.sum_attach (Finset.Icc ν (Nat.ceil r - 1)) g]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g, Finset.mem_Icc.mp j.2, and_self, ↓reduceDIte]
  have h2 : ∑ j ∈ (Finset.Icc (ν + 1) (Nat.ceil r - 1)).attach,
      matParaOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
        (st.err j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
          (Finset.mem_Icc.mp j.2).2) u =
      ∑ j ∈ Finset.Icc (ν + 1) (Nat.ceil r - 1), g j := by
    rw [← Finset.sum_attach (Finset.Icc (ν + 1) (Nat.ceil r - 1)) g]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := Finset.mem_Icc.mp j.2
    simp only [g, show ν ≤ j.1 ∧ j.1 ≤ Nat.ceil r - 1 from ⟨by omega, hj.2⟩, and_self, ↓reduceDIte]
  rw [h1, h2, show Finset.Icc ν (Nat.ceil r - 1) =
    insert ν (Finset.Icc (ν + 1) (Nat.ceil r - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  congr 1; simp only [g, le_rfl, hν, and_self, ↓reduceDIte]

/-- Entrywise restriction of a matrix symbol into `Γ^{-m}_{symResidReg r}`. -/
def matRestrictToParametrixReg {n N : ℕ} {m r o : ℝ} (hr : 0 < r) (ν : ℕ)
    (hν : ν ≤ Nat.ceil r - 1) (ho : o ≤ -m) (W : MatrixSymbol n N o (r - (ν : ℝ))) :
    MatrixSymbol n N (-m) (symResidReg r) :=
  fun i j => restrictToParametrixReg hr ν hν ho (W i j)

private def matSymOfCompactSupport {n N : ℕ} {m r : ℝ} (Q : MatrixSymbol n N m r) {R : ℝ}
    (hR : 1 ≤ R) (hsupp : ∀ i j ξ, R ≤ ‖ξ‖ → (Q i j).val ξ = 0) (m' : ℝ) :
    MatrixSymbol n N m' r :=
  fun i j => symOfCompactSupport (Q i j) hR (hsupp i j) m'

private theorem matSymMul_val_eq {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r)
    (ξ : EuclideanSpace ℝ (Fin n)) (i j : Fin N) :
    ((matSymMul hr A B i j).val ξ).toDist =
      (matMetivierMul hr (matSymVal A ξ) (matSymVal B ξ) i j).toDist := by
  have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → MetivierSpace n r),
      (∑ k ∈ S, f k).toDist = ∑ k ∈ S, (f k).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).toDist + ·) ih
  unfold matSymMul matMetivierMul matSymVal
  rw [hsum]
  exact symFinSum_val_toDist (fun k => symMul hr (A i k) (B k j)) ξ

private theorem matMetivierMul_toDist_eq_continuousToDist {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (X Y : MatMetivier n N r) (a b : Fin N) :
    (matMetivierMul hr X Y a b).toDist =
      continuousToDist n (∑ k : Fin N,
        metivierToContinuous n hr (X a k) * metivierToContinuous n hr (Y k b)) := by
  have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → MetivierSpace n r),
      (∑ k ∈ S, f k).toDist = ∑ k ∈ S, (f k).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact congrArg ((f x).toDist + ·) ih
  unfold matMetivierMul
  rw [hsum, map_sum (continuousToDist n)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← continuousToDist_metivierToContinuous hr, metivierToContinuous_metivierMul hr]

private theorem matSymMul_entry_toDist_sub {n N : ℕ} {r o : ℝ}
    (P : MatrixSymbol n N o r) (Q : MatrixSymbol n N o r) (i j : Fin N)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ((matSymSub P Q i j).val ξ).toDist = ((P i j).val ξ).toDist - ((Q i j).val ξ).toDist := by
  change ((P i j).val ξ).toDist + (-1 : ℂ) • ((Q i j).val ξ).toDist = _
  rw [neg_one_smul, sub_eq_add_neg]

private theorem matSymSubNatReg_eq {n N : ℕ} {m r : ℝ} (hr : 0 < r) (ν : ℕ)
    (hν_lt : (ν : ℝ) < r) (A : MatrixSymbol n N m r) (ξ : EuclideanSpace ℝ (Fin n)) :
    let hrν : 0 < r - (ν : ℝ) := sub_pos.mpr hν_lt
    ∀ i j : Fin N, metivierToContinuous n hrν ((symSubNatReg ν hν_lt (A i j)).val ξ) =
      metivierToContinuous n hr ((A i j).val ξ) := fun _ _ =>
  continuousToDist_injective n ((continuousToDist_metivierToContinuous _ _).trans
    (continuousToDist_metivierToContinuous hr _).symm)

/-- Initial bucket state for the left matrix parametrix recursion. -/
def matLeftInitState {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) : MatParametrixState n N m r 1 where
  sym := fun i j =>
    have hK_lt : ((Nat.ceil r - 1 : ℕ) : ℝ) < r := by
      have hpos := symResidReg_pos hr; unfold symResidReg at hpos; linarith
    symSubNatReg (Nat.ceil r - 1) hK_lt (principalMatParametrix hr hA i j)
  err := fun j _ hj =>
    have hj_lt : (j : ℝ) < r := by linarith [bucket_reg_pos hr hj]
    matSymCastOrder (by ring) (matSymCompShell (principalMatParametrix hr hA) A j hj_lt)

private theorem matLeftInitState_rem_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u i,
      besovNorm (s + r) p q
        (matParaOp (symResidReg_pos hr) (matLeftInitState hr hA).sym (matParaOp hr A u) i - u i -
          matBucketErrOp hr (matLeftInitState hr hA) u i) ≤
        ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  let B0 := principalMatParametrix hr hA
  let Q0_raw : MatrixSymbol n N 0 r :=
    matSymSub (matSymCastOrder (by ring) (matSymMul hr B0 A)) (matSymOne n N r)
  have hQ0_supp : ∀ i j ξ, 2 * R₀ ≤ ‖ξ‖ → (Q0_raw i j).val ξ = 0 := fun i j ξ hξ => by
    apply MetivierSpace.ext
    rw [matSymMul_entry_toDist_sub, show ((matSymCastOrder _ (matSymMul hr B0 A) i j).val ξ).toDist
      = ((matSymMul hr B0 A i j).val ξ).toDist from symCastOrder_val_toDist _ _ ξ,
      matSymMul_val_eq hr B0 A ξ i j, principalMatParametrix_mul_left hr hA hξ]
    by_cases h : i = j
    · subst h; simp only [matMetivierOne, matSymOne, ↓reduceIte]; exact sub_self _
    · simp only [matMetivierOne, matSymOne, h, ↓reduceIte]; exact sub_self _
  let Q0 : MatrixSymbol n N (-r) r := matSymOfCompactSupport Q0_raw (by linarith [hA.2.1])
    hQ0_supp (-r)
  have hdecomp : ∀ u i,
      matParaOp (symResidReg_pos hr) (matLeftInitState hr hA).sym (matParaOp hr A u) i - u i -
        matBucketErrOp hr (matLeftInitState hr hA) u i =
      (matParaOp hr B0 (matParaOp hr A u) i -
          matParaOp (symResidReg_pos hr) (matSymComp hr B0 A) u i) +
        (matParaOp hr Q0 u i + (matParaOp hr (matSymOne n N r) u i - u i)) := fun u i => by
    have hB0_eq : matParaOp (symResidReg_pos hr) (matLeftInitState hr hA).sym (matParaOp hr A u) =
        matParaOp hr B0 (matParaOp hr A u) :=
      matParaOp_eq_of_val_toDist_eq (symResidReg_pos hr) hr _ _ (fun _ _ _ => rfl) _
    have hQ0_eq : matParaOp hr Q0 u =
        matParaOp hr (matSymMul hr B0 A) u - matParaOp hr (matSymOne n N r) u := by
      rw [matParaOp_eq_of_val_toDist_eq hr hr Q0 Q0_raw (fun _ _ _ => rfl) u,
        matParaOp_sub hr _ _ u, matParaOp_symCastOrder hr _ _ u]
    have hcomp := matParaOp_symComp_eq_mul_add_shells hr B0 A u
    have hbuck : matBucketErrOp hr (matLeftInitState hr hA) u =
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          matParaOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
            have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2; omega)))
            (matSymCompShell B0 A d.1 (Nat.lt_ceil.mp (by
              have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
              have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2; omega))) u :=
      Finset.sum_congr rfl fun j _ => matParaOp_symCastOrder _ _ _ u
    have heq :
        matParaOp (symResidReg_pos hr) (matLeftInitState hr hA).sym (matParaOp hr A u) - u -
          matBucketErrOp hr (matLeftInitState hr hA) u =
        (matParaOp hr B0 (matParaOp hr A u) -
          matParaOp (symResidReg_pos hr) (matSymComp hr B0 A) u) +
        (matParaOp hr Q0 u + (matParaOp hr (matSymOne n N r) u - u)) := by
      rw [hB0_eq, hQ0_eq, hcomp, hbuck]; abel
    exact congrFun heq i
  have h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp hr B0 (matParaOp hr A u) i -
        matParaOp (symResidReg_pos hr) (matSymComp hr B0 A) u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    have h := exists_vecBesovNorm_matParaComp_sub_le hr s hp hq B0 A
    rwa [show s - (-m) - m + r = s + r by ring] at h
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q (matParaOp hr Q0 u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    have h := exists_vecBesovNorm_matParaOp_le hr s hp hq Q0
    rwa [show s - (-r) = s + r by ring] at h
  have h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp hr (matSymOne n N r) u i - u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    obtain ⟨C, hC0, hC⟩ := besovNorm_paraOp_symOne_sub_id_le (n := n) hr s r hp hq
    refine ⟨C, hC0, fun u i => ?_⟩
    rw [matParaOp_one_sub_eq hr u i]
    exact (hC (u i)).trans (mul_le_mul_right
      (Finset.single_le_sum (f := fun j : Fin N => besovNorm s p q (u j))
        (fun _ _ => zero_le) (Finset.mem_univ i)) (ENNReal.ofReal C))
  obtain ⟨C, hC0, hC⟩ := vecBesov_bound_add hp hq h1 (vecBesov_bound_add hp hq h2 h3)
  exact ⟨C, hC0, fun u i => by rw [hdecomp u i]; exact hC u i⟩

/-- Symbol correction term for step `ν` of the left matrix parametrix recursion. -/
def matLeftStepCorr {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : MatParametrixState n N m r ν) : MatrixSymbol n N (-m - (ν : ℝ)) (r - (ν : ℝ)) :=
  let hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  let hν_lt : (ν : ℝ) < r := by linarith
  let B0ν : MatrixSymbol n N (-m) (r - (ν : ℝ)) :=
    fun i j => symSubNatReg ν hν_lt (principalMatParametrix hr hA i j)
  matSymNeg (matSymCastOrder (by ring) (matSymMul hrν (st.err ν le_rfl hν) B0ν))

/-- Bucket-state transition for step `ν` of the left matrix parametrix recursion. -/
def matLeftStepState {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : MatParametrixState n N m r ν) : MatParametrixState n N m r (ν + 1) :=
  let hν_lt : (ν : ℝ) < r := by linarith [bucket_reg_pos hr hν]
  let Aν : MatrixSymbol n N m (r - (ν : ℝ)) := fun i j => symSubNatReg ν hν_lt (A i j)
  let Cν := matLeftStepCorr hr hA ν hν st
  let Cν_res := matRestrictToParametrixReg hr ν hν
    (by linarith [Nat.cast_nonneg (α := ℝ) ν]) Cν
  { sym := matSymAdd st.sym Cν_res
    err := fun j hj1 hj2 =>
      have hd_lt : ((j - ν : ℕ) : ℝ) < r - (ν : ℝ) := by
        have := bucket_reg_pos hr hj2; rw [Nat.cast_sub (by omega)] at *; linarith
      matSymAdd (st.err j (by omega) hj2)
        (matSymCastReg (by rw [Nat.cast_sub (by omega)]; ring)
          (matSymCastOrder (by rw [Nat.cast_sub (by omega)]; ring)
            (matSymCompShell Cν Aν (j - ν) hd_lt))) }

private theorem matLeftStepState_rem_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀) (ν : ℕ)
    (hν : ν ≤ Nat.ceil r - 1) (st : MatParametrixState n N m r ν)
    (hprev : ∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
        (matParaOp (symResidReg_pos hr) st.sym (matParaOp hr A u) i - u i -
          matBucketErrOp hr st u i) ≤ ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j))
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp (symResidReg_pos hr) (matLeftStepState hr hA ν hν st).sym (matParaOp hr A u) i -
        u i - matBucketErrOp hr (matLeftStepState hr hA ν hν st) u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  have hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  have hν_lt : (ν : ℝ) < r := by linarith
  let Aν : MatrixSymbol n N m (r - (ν : ℝ)) := fun i j => symSubNatReg ν hν_lt (A i j)
  let B0ν : MatrixSymbol n N (-m) (r - (ν : ℝ)) :=
    fun i j => symSubNatReg ν hν_lt (principalMatParametrix hr hA i j)
  let Eν := st.err ν le_rfl hν
  let Cν := matLeftStepCorr hr hA ν hν st
  let Qν_raw : MatrixSymbol n N (-(ν : ℝ)) (r - (ν : ℝ)) :=
    matSymAdd (matSymCastOrder (by ring) (matSymMul hrν Cν Aν)) Eν
  have hQν_supp : ∀ i j ξ, 2 * R₀ ≤ ‖ξ‖ → (Qν_raw i j).val ξ = 0 := fun i j ξ hξ => by
    apply MetivierSpace.ext
    change ((matSymCastOrder _ (matSymMul hrν Cν Aν) i j).val ξ).toDist +
      ((Eν i j).val ξ).toDist = 0
    rw [show ((matSymCastOrder _ (matSymMul hrν Cν Aν) i j).val ξ).toDist =
      ((matSymMul hrν Cν Aν i j).val ξ).toDist from symCastOrder_val_toDist _ _ ξ,
      matSymMul_val_eq hrν Cν Aν ξ i j]
    have hba1 : matMetivierMul hrν (matSymVal B0ν ξ) (matSymVal Aν ξ) =
        matMetivierOne n N (r - (ν : ℝ)) := by
      funext a b; apply MetivierSpace.ext
      have hC1 : ∀ k, metivierToContinuous n hrν ((B0ν a k).val ξ) =
          metivierToContinuous n hr ((principalMatParametrix hr hA a k).val ξ) :=
        fun k => matSymSubNatReg_eq hr ν hν_lt _ ξ a k
      have hC2 : ∀ k, metivierToContinuous n hrν ((Aν k b).val ξ) =
          metivierToContinuous n hr ((A k b).val ξ) :=
        fun k => matSymSubNatReg_eq hr ν hν_lt _ ξ k b
      have hr1 := congrArg (fun M => (M a b).toDist) (principalMatParametrix_mul_left hr hA hξ)
      have heq_one : (matMetivierOne n N r a b).toDist =
          (matMetivierOne n N (r - (ν : ℝ)) a b).toDist := by
        by_cases hab : a = b
        · subst hab; simp [matMetivierOne]; rfl
        · simp [matMetivierOne, hab]; rfl
      rw [matMetivierMul_toDist_eq_continuousToDist hrν]
      change continuousToDist n (∑ k : Fin N,
        metivierToContinuous n hrν ((B0ν a k).val ξ) *
          metivierToContinuous n hrν ((Aν k b).val ξ)) = _
      simp_rw [hC1, hC2]
      exact (matMetivierMul_toDist_eq_continuousToDist hr
        (matSymVal (principalMatParametrix hr hA) ξ) (matSymVal A ξ) a b).symm.trans
        (hr1.trans heq_one)
    have hCval : matSymVal Cν ξ =
        (-1 : ℂ) • matMetivierMul hrν (matSymVal Eν ξ) (matSymVal B0ν ξ) := by
      funext a b; apply MetivierSpace.ext
      change (-1 : ℂ) • ((matSymCastOrder _ (matSymMul hrν Eν B0ν) a b).val ξ).toDist = _
      rw [show ((matSymCastOrder _ (matSymMul hrν Eν B0ν) a b).val ξ).toDist =
        ((matSymMul hrν Eν B0ν a b).val ξ).toDist from symCastOrder_val_toDist _ _ ξ,
        matSymMul_val_eq hrν Eν B0ν ξ a b]; rfl
    have hmul : matMetivierMul hrν (matSymVal Cν ξ) (matSymVal Aν ξ) = -matSymVal Eν ξ := by
      rw [hCval]
      have hsm : matMetivierMul hrν ((-1 : ℂ) • matMetivierMul hrν (matSymVal Eν ξ)
          (matSymVal B0ν ξ)) (matSymVal Aν ξ) =
        (-1 : ℂ) • matMetivierMul hrν (matMetivierMul hrν (matSymVal Eν ξ)
          (matSymVal B0ν ξ)) (matSymVal Aν ξ) := by
        funext a b; simp only [matMetivierMul, Pi.smul_apply]
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        change metivierMul n hrν ((-1 : ℂ) • _) _ = (-1 : ℂ) • metivierMul n hrν _ _
        rw [metivierMul_comm hrν ((-1 : ℂ) • _), map_smul, metivierMul_comm hrν]
      rw [hsm, matMetivierMul_assoc hrν, hba1, matMetivierMul_one_right hrν, neg_one_smul]
    rw [hmul]; exact neg_add_cancel _
  let Qν : MatrixSymbol n N (-r) (r - (ν : ℝ)) :=
    matSymOfCompactSupport Qν_raw (by linarith [hA.2.1]) hQν_supp (-r)
  have hQν_eq : ∀ u,
      matParaOp hrν Qν u = matParaOp hrν (matSymMul hrν Cν Aν) u + matParaOp hrν Eν u := fun u => by
    rw [matParaOp_eq_of_val_toDist_eq hrν hrν Qν Qν_raw (fun _ _ _ => rfl) u,
      matParaOp_add hrν _ _ u, matParaOp_symCastOrder hrν _ _ u]
  have hdecomp : ∀ u,
      matParaOp (symResidReg_pos hr) (matLeftStepState hr hA ν hν st).sym (matParaOp hr A u) - u -
        matBucketErrOp hr (matLeftStepState hr hA ν hν st) u =
      (matParaOp (symResidReg_pos hr) st.sym (matParaOp hr A u) - u - matBucketErrOp hr st u) +
        ((matParaOp hrν Cν (matParaOp hrν Aν u) -
            matParaOp (symResidReg_pos hrν) (matSymComp hrν Cν Aν) u) +
          matParaOp hrν Qν u) := fun u => by
    have hsym_add :
        matParaOp (symResidReg_pos hr) (matLeftStepState hr hA ν hν st).sym (matParaOp hr A u) =
        matParaOp (symResidReg_pos hr) st.sym (matParaOp hr A u) +
          matParaOp hrν Cν (matParaOp hrν Aν u) := by
      rw [matLeftStepState, matParaOp_add]
      refine congrArg (matParaOp (symResidReg_pos hr) st.sym (matParaOp hr A u) + ·) ?_
      rw [matParaOp_eq_of_val_toDist_eq hr hrν A Aν (fun _ _ _ => rfl)]
      exact matParaOp_eq_of_val_toDist_eq (symResidReg_pos hr) hrν _ _ (fun a b ξ => by
        change ((symCastReg _ (symSubNatReg _ _ (Cν a b))).val ξ).toDist = ((Cν a b).val ξ).toDist
        rw [symCastReg_val_toDist]; rfl) _
    have hbuck_new : matBucketErrOp hr (matLeftStepState hr hA ν hν st) u =
        (∑ j ∈ (Finset.Icc (ν + 1) (Nat.ceil r - 1)).attach,
          matParaOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
            (st.err j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
              (Finset.mem_Icc.mp j.2).2) u) +
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil (r - (ν : ℝ)) - 1)).attach,
          matParaOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil (r - (ν : ℝ)) :=
              Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hrν).ne'
            have hle : d.1 ≤ Nat.ceil (r - (ν : ℝ)) - 1 := (Finset.mem_Icc.mp d.2).2; omega)))
            (matSymCompShell Cν Aν d.1 (Nat.lt_ceil.mp (by
              have h1 : 1 ≤ Nat.ceil (r - (ν : ℝ)) :=
                Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hrν).ne'
              have hle : d.1 ≤ Nat.ceil (r - (ν : ℝ)) - 1 := (Finset.mem_Icc.mp d.2).2; omega)))
            u := by
      unfold matBucketErrOp matLeftStepState
      simp_rw [matParaOp_add]; rw [Finset.sum_add_distrib]
      refine congrArg (_ + ·) ?_
      have hceil_eq : Nat.ceil (r - (ν : ℝ)) - 1 = (Nat.ceil r - 1) - ν := by
        rw [matCeil_sub_nat]; omega
      exact Finset.sum_bij (fun j _ => ⟨j.1 - ν, by
          have hj := Finset.mem_Icc.mp j.2; rw [Finset.mem_Icc, hceil_eq]; omega⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun j₁ _ j₂ _ hEq => Subtype.ext (by
          have := (Finset.mem_Icc.mp j₁.2).1; have := (Finset.mem_Icc.mp j₂.2).1
          have hval : j₁.1 - ν = j₂.1 - ν := congrArg Subtype.val hEq; omega))
        (fun d _ => ⟨⟨ν + d.1, by
            have := (Finset.mem_Icc.mp d.2).1; have := (Finset.mem_Icc.mp d.2).2
            rw [Finset.mem_Icc]; omega⟩, Finset.mem_attach _ _, Subtype.ext (by simp)⟩)
        (fun j _ => matParaOp_eq_of_val_toDist_eq _ _ _ _ (fun a b ξ => by
          change ((symCastReg _ (symCastOrder _ _)).val ξ).toDist = _
          rw [symCastReg_val_toDist, symCastOrder_val_toDist]) u)
    rw [hsym_add, hQν_eq u,
      matParaOp_symComp_eq_mul_add_shells hrν Cν Aν u, matBucketErrOp_split_head hr ν hν st u,
      hbuck_new]; abel
  have h1 := hprev s hp hq
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp hrν Cν (matParaOp hrν Aν u) i -
        matParaOp (symResidReg_pos hrν) (matSymComp hrν Cν Aν) u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    have h := exists_vecBesovNorm_matParaComp_sub_le hrν s hp hq Cν Aν
    rwa [show s - (-m - (ν : ℝ)) - m + (r - (ν : ℝ)) = s + r by ring] at h
  have h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q (matParaOp hrν Qν u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    have h := exists_vecBesovNorm_matParaOp_le hrν s hp hq Qν
    rwa [show s - (-r) = s + r by ring] at h
  obtain ⟨C, hC0, hC⟩ := vecBesov_bound_add hp hq h1 (vecBesov_bound_add hp hq h2 h3)
  exact ⟨C, hC0, fun u i => by
    have h := congrFun (hdecomp u) i
    simp only [Pi.sub_apply, Pi.add_apply] at h
    rw [h]; exact hC u i⟩

/-- Inductive loop state for the left matrix parametrix recursion. -/
def matLeftLoop {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) :
    ∀ (k : ℕ), k ≤ Nat.ceil r - 1 → MatParametrixState n N m r (k + 1)
  | 0, _ => matLeftInitState hr hA
  | k + 1, hk => matLeftStepState hr hA (k + 1) hk (matLeftLoop hr hA k (by omega))

private theorem matLeftLoop_rem_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀) :
    ∀ (k : ℕ) (hk : k ≤ Nat.ceil r - 1) (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
        (matParaOp (symResidReg_pos hr) (matLeftLoop hr hA k hk).sym (matParaOp hr A u) i -
          u i - matBucketErrOp hr (matLeftLoop hr hA k hk) u i) ≤
        ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j)
  | 0, _, s, _, _, hp, hq => matLeftInitState_rem_le hr hA s hp hq
  | k + 1, hk, s, _, _, hp, hq =>
      matLeftStepState_rem_le hr hA (k + 1) hk (matLeftLoop hr hA k (by omega))
        (fun s' _ _ hp' hq' => matLeftLoop_rem_le hr hA k (by omega) s' hp' hq') s hp hq

/-- **Explicit matrix elliptic parametrix** `B_r ∈ Γ^{-m}_{symResidReg r}(𝕋ⁿ; ℂ^{N × N})`. -/
def matEllipticParametrix {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) : MatrixSymbol n N (-m) (symResidReg r) :=
  (matLeftLoop hr hA (Nat.ceil r - 1) le_rfl).sym

/-- **Left matrix parametrix remainder bound:**
`T_{B_r} ∘ T_A - I : (B^s_{p,q})^N → (B^{s + r}_{p,q})^N`. -/
theorem matEllipticParametrix_left_remainder_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecPeriodicDist n N, ∀ i : Fin N,
      besovNorm (s + r) p q
        (matParaOp (symResidReg_pos hr) (matEllipticParametrix hr hA) (matParaOp hr A u) i -
          u i) ≤ ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  obtain ⟨C, hC0, hC⟩ := matLeftLoop_rem_le hr hA (Nat.ceil r - 1) le_rfl s hp hq
  refine ⟨C, hC0, fun u i => ?_⟩
  have hemp : matBucketErrOp hr (matLeftLoop hr hA (Nat.ceil r - 1) le_rfl) u = 0 :=
    Finset.sum_eq_zero fun j _ => by have := Finset.mem_Icc.mp j.2; omega
  have h := hC u i; rwa [hemp, Pi.zero_apply, sub_zero] at h

/-- **Matrix elliptic a priori Besov estimate:**
`‖u‖_{(B^{s + m}_{p,q})^N} ≤ C (‖T_A u‖_{(B^s_{p,q})^N} + ‖u‖_{(B^{s + m - r}_{p,q})^N})`. -/
theorem matElliptic_apriori_besov_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecPeriodicDist n N, ∀ i : Fin N,
      besovNorm (s + m) p q (u i) ≤
        ENNReal.ofReal C *
          ((∑ j : Fin N, besovNorm s p q (matParaOp hr A u j)) +
            ∑ j : Fin N, besovNorm (s + m - r) p q (u j)) := by
  obtain ⟨C1, hC10, hC1⟩ :=
    exists_vecBesovNorm_matParaOp_le (symResidReg_pos hr) s hp hq (matEllipticParametrix hr hA)
  rw [show s - (-m) = s + m by ring] at hC1
  obtain ⟨C2, hC20, hC2⟩ := matEllipticParametrix_left_remainder_le hr hA (s + m - r) hp hq
  rw [show s + m - r + r = s + m by ring] at hC2
  set C : ℝ := max C1 C2
  refine ⟨C, le_trans hC10 (le_max_left _ _), fun u i => ?_⟩
  have hid : u i =
      matParaOp (symResidReg_pos hr) (matEllipticParametrix hr hA) (matParaOp hr A u) i -
        (matParaOp (symResidReg_pos hr) (matEllipticParametrix hr hA) (matParaOp hr A u) i -
          u i) := (sub_sub_cancel _ _).symm
  rw [hid]
  calc besovNorm (s + m) p q _
      ≤ besovNorm (s + m) p q _ + besovNorm (s + m) p q _ := mat_besovNorm_sub_le (s + m) hp hq
    _ ≤ ENNReal.ofReal C1 * _ + ENNReal.ofReal C2 * _ := add_le_add (hC1 _ i) (hC2 u i)
    _ ≤ ENNReal.ofReal C * _ + ENNReal.ofReal C * _ :=
        add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
    _ = _ := (mul_add _ _ _).symm

/-- **Matrix elliptic a priori Triebel–Lizorkin estimate** (`1 < p < ∞`, `1 < q ≤ ∞`,
`0 < δ < r`). -/
theorem matElliptic_apriori_tl_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p < ∞) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : VecPeriodicDist n N, ∀ i : Fin N,
      triebelLizorkinNorm (s + m) p q (u i) ≤
        ENNReal.ofReal C *
          ((∑ j : Fin N, triebelLizorkinNorm s p q (matParaOp hr A u j)) +
            ∑ j : Fin N, triebelLizorkinNorm (s + m - δ) p q (u j)) := by
  let B := matEllipticParametrix hr hA
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact (p < ∞) := ⟨hp_top⟩
  let : Fact (1 ≤ q) := ⟨hq.le⟩
  obtain ⟨Cb, hCb_pos, hCb⟩ :=
    triebelLizorkinNorm_paraOp_le (n := n) (m := -m) (symResidReg_pos hr) s (p := p) (q := q)
      hp hp_top hq
  obtain ⟨Cr, hCr0, hCr⟩ := matEllipticParametrix_left_remainder_le hr hA (s + m - δ) hp.le
    (q := max p q) (le_trans hp.le (le_max_left _ _))
  set C1 : ℝ := Cb * matSymSeminorm (2 * n + 2) B
  set C2 : ℝ := (besovScaleConst (s + m - δ + r) (s + m)).toReal * Cr
  set C : ℝ := max 1 (max C1 C2)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u i => ?_⟩
  have hsplit : u i = matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i +
      -(matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i - u i) := by abel
  have htri : triebelLizorkinNorm (s + m) p q (u i) ≤
      triebelLizorkinNorm (s + m) p q (matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i) +
      triebelLizorkinNorm (s + m) p q
        (matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i - u i) := by
    conv_lhs => rw [hsplit]
    exact (triebelLizorkinNorm_add_le (s + m) hp.le hp_top.ne hq.le _ _).trans_eq
      (by rw [triebelLizorkinNorm_neg])
  have hsum_tl : ∀ (S : Finset (Fin N)) (f : Fin N → PeriodicDist n),
      triebelLizorkinNorm (s + m) p q (∑ j ∈ S, f j) ≤
        ∑ j ∈ S, triebelLizorkinNorm (s + m) p q (f j) := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => simp only [Finset.sum_empty, triebelLizorkinNorm_zero _ hq.le, le_rfl]
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (triebelLizorkinNorm_add_le (s + m) hp.le hp_top.ne hq.le _ _).trans
        (add_le_add le_rfl ih)
  have hterm1 : triebelLizorkinNorm (s + m) p q
        (matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i) ≤
      ENNReal.ofReal C1 * ∑ j : Fin N, triebelLizorkinNorm s p q (matParaOp hr A u j) := by
    rw [matParaOp_apply]
    refine (hsum_tl Finset.univ _).trans ?_
    calc ∑ j : Fin N, triebelLizorkinNorm (s + m) p q
            (paraOp (symResidReg_pos hr) (B i j) (matParaOp hr A u j))
        ≤ ∑ j : Fin N, ENNReal.ofReal (Cb * symbolSeminorm (2 * n + 2) (B i j)) *
            triebelLizorkinNorm s p q (matParaOp hr A u j) :=
          Finset.sum_le_sum fun j _ => by
            have h := hCb (B i j) (matParaOp hr A u j); rwa [sub_neg_eq_add] at h
      _ ≤ ∑ j : Fin N, ENNReal.ofReal C1 * triebelLizorkinNorm s p q (matParaOp hr A u j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left
              ((Finset.single_le_sum (f := fun j' : Fin N => symbolSeminorm (2 * n + 2) (B i j'))
                (fun _ _ => symbolSeminorm_nonneg _ _) (Finset.mem_univ j)).trans
                (Finset.single_le_sum
                  (f := fun i' : Fin N => ∑ j' : Fin N, symbolSeminorm (2 * n + 2) (B i' j'))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => symbolSeminorm_nonneg _ _)
                  (Finset.mem_univ i))) hCb_pos.le)) _
      _ = ENNReal.ofReal C1 * ∑ j : Fin N, triebelLizorkinNorm s p q (matParaOp hr A u j) :=
          (Finset.mul_sum _ _ _).symm
  have hlt : s + m < s + m - δ + r := by linarith
  have hsc_ne : besovScaleConst (s + m - δ + r) (s + m) ≠ ⊤ := by
    unfold besovScaleConst; exact ENNReal.ofReal_ne_top
  have hterm2 : triebelLizorkinNorm (s + m) p q
        (matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i - u i) ≤
      ENNReal.ofReal C2 * ∑ j : Fin N, triebelLizorkinNorm (s + m - δ) p q (u j) := by
    calc triebelLizorkinNorm (s + m) p q
            (matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i - u i)
        ≤ besovNorm (s + m) p (min p q)
            (matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i - u i) :=
          triebelLizorkinNorm_le_besovNorm_min (s + m) hp.le hp_top.ne hq.le _
      _ ≤ besovScaleConst (s + m - δ + r) (s + m) *
            besovNorm (s + m - δ + r) p (max p q)
              (matParaOp (symResidReg_pos hr) B (matParaOp hr A u) i - u i) :=
          besovNorm_lt_s hlt p (le_trans hp.le (le_max_left _ _)) (le_min hp.le hq.le) _
      _ ≤ besovScaleConst (s + m - δ + r) (s + m) *
            (ENNReal.ofReal Cr * ∑ j : Fin N, besovNorm (s + m - δ) p (max p q) (u j)) :=
          mul_le_mul_right (hCr u i) _
      _ ≤ ENNReal.ofReal C2 * ∑ j : Fin N, triebelLizorkinNorm (s + m - δ) p q (u j) := by
          rw [← mul_assoc, ← ENNReal.ofReal_toReal hsc_ne,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          exact mul_le_mul_right (Finset.sum_le_sum fun j _ =>
            besovNorm_max_le_triebelLizorkinNorm (s + m - δ) hp.le hp_top.ne hq.le (u j)) _
  have _ := hδ
  refine htri.trans ((add_le_add hterm1 hterm2).trans ?_)
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_left C1 C2).trans (le_max_right 1 _))) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_right C1 C2).trans (le_max_right 1 _))) _)

/-- **Sharp matrix elliptic a priori estimate on `(F^s_{p,p})^N = (B^s_{p,p})^N`** (`δ = r`). -/
theorem matElliptic_apriori_tl_diag_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    (s : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecPeriodicDist n N, ∀ i : Fin N,
      triebelLizorkinNorm (s + m) p p (u i) ≤
        ENNReal.ofReal C *
          ((∑ j : Fin N, triebelLizorkinNorm s p p (matParaOp hr A u j)) +
            ∑ j : Fin N, triebelLizorkinNorm (s + m - r) p p (u j)) := by
  obtain ⟨C, hC0, hC⟩ := matElliptic_apriori_besov_le hr hA s hp hp
  refine ⟨C, hC0, fun u i => ?_⟩
  simp_rw [triebelLizorkinNorm_eq_besovNorm_diag _ hp hpt.ne]
  exact hC u i

/-! ### 4. Right matrix parametrix recursion and two-sided remainder bound -/

/-- Initial bucket state for the right matrix parametrix recursion. -/
def matRightInitState {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) : MatParametrixState n N m r 1 where
  sym := fun i j =>
    have hK_lt : ((Nat.ceil r - 1 : ℕ) : ℝ) < r := by
      have hpos := symResidReg_pos hr; unfold symResidReg at hpos; linarith
    symSubNatReg (Nat.ceil r - 1) hK_lt (principalMatParametrix hr hA i j)
  err := fun j _ hj =>
    have hj_lt : (j : ℝ) < r := by linarith [bucket_reg_pos hr hj]
    matSymCastOrder (by ring) (matSymCompShell A (principalMatParametrix hr hA) j hj_lt)

private theorem matRightInitState_rem_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u i,
      besovNorm (s + r) p q
        (matParaOp hr A (matParaOp (symResidReg_pos hr) (matRightInitState hr hA).sym u) i - u i -
          matBucketErrOp hr (matRightInitState hr hA) u i) ≤
        ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  let B0 := principalMatParametrix hr hA
  let Q0_raw : MatrixSymbol n N 0 r :=
    matSymSub (matSymCastOrder (by ring) (matSymMul hr A B0)) (matSymOne n N r)
  have hQ0_supp : ∀ i j ξ, 2 * R₀ ≤ ‖ξ‖ → (Q0_raw i j).val ξ = 0 := fun i j ξ hξ => by
    apply MetivierSpace.ext
    rw [matSymMul_entry_toDist_sub, show ((matSymCastOrder _ (matSymMul hr A B0) i j).val ξ).toDist
      = ((matSymMul hr A B0 i j).val ξ).toDist from symCastOrder_val_toDist _ _ ξ,
      matSymMul_val_eq hr A B0 ξ i j, principalMatParametrix_mul_right hr hA hξ]
    by_cases h : i = j
    · subst h; simp only [matMetivierOne, matSymOne, ↓reduceIte]; exact sub_self _
    · simp only [matMetivierOne, matSymOne, h, ↓reduceIte]; exact sub_self _
  let Q0 : MatrixSymbol n N (-r) r := matSymOfCompactSupport Q0_raw (by linarith [hA.2.1])
    hQ0_supp (-r)
  have hdecomp : ∀ u i,
      matParaOp hr A (matParaOp (symResidReg_pos hr) (matRightInitState hr hA).sym u) i - u i -
        matBucketErrOp hr (matRightInitState hr hA) u i =
      (matParaOp hr A (matParaOp hr B0 u) i -
          matParaOp (symResidReg_pos hr) (matSymComp hr A B0) u i) +
        (matParaOp hr Q0 u i + (matParaOp hr (matSymOne n N r) u i - u i)) := fun u i => by
    have hB0_eq : matParaOp (symResidReg_pos hr) (matRightInitState hr hA).sym u =
        matParaOp hr B0 u :=
      matParaOp_eq_of_val_toDist_eq (symResidReg_pos hr) hr _ _ (fun _ _ _ => rfl) u
    have hQ0_eq : matParaOp hr Q0 u =
        matParaOp hr (matSymMul hr A B0) u - matParaOp hr (matSymOne n N r) u := by
      rw [matParaOp_eq_of_val_toDist_eq hr hr Q0 Q0_raw (fun _ _ _ => rfl) u,
        matParaOp_sub hr _ _ u, matParaOp_symCastOrder hr _ _ u]
    have hcomp := matParaOp_symComp_eq_mul_add_shells hr A B0 u
    have hbuck : matBucketErrOp hr (matRightInitState hr hA) u =
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          matParaOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
            have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2; omega)))
            (matSymCompShell A B0 d.1 (Nat.lt_ceil.mp (by
              have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
              have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2; omega))) u :=
      Finset.sum_congr rfl fun j _ => matParaOp_symCastOrder _ _ _ u
    have heq :
        matParaOp hr A (matParaOp (symResidReg_pos hr) (matRightInitState hr hA).sym u) - u -
          matBucketErrOp hr (matRightInitState hr hA) u =
        (matParaOp hr A (matParaOp hr B0 u) -
          matParaOp (symResidReg_pos hr) (matSymComp hr A B0) u) +
        (matParaOp hr Q0 u + (matParaOp hr (matSymOne n N r) u - u)) := by
      rw [hB0_eq, hQ0_eq, hcomp, hbuck]; abel
    exact congrFun heq i
  have h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp hr A (matParaOp hr B0 u) i -
        matParaOp (symResidReg_pos hr) (matSymComp hr A B0) u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    have h := exists_vecBesovNorm_matParaComp_sub_le hr s hp hq A B0
    rwa [show s - m - (-m) + r = s + r by ring] at h
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q (matParaOp hr Q0 u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    have h := exists_vecBesovNorm_matParaOp_le hr s hp hq Q0
    rwa [show s - (-r) = s + r by ring] at h
  have h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp hr (matSymOne n N r) u i - u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    obtain ⟨C, hC0, hC⟩ := besovNorm_paraOp_symOne_sub_id_le (n := n) hr s r hp hq
    refine ⟨C, hC0, fun u i => ?_⟩
    rw [matParaOp_one_sub_eq hr u i]
    exact (hC (u i)).trans (mul_le_mul_right
      (Finset.single_le_sum (f := fun j : Fin N => besovNorm s p q (u j))
        (fun _ _ => zero_le) (Finset.mem_univ i)) (ENNReal.ofReal C))
  obtain ⟨C, hC0, hC⟩ := vecBesov_bound_add hp hq h1 (vecBesov_bound_add hp hq h2 h3)
  exact ⟨C, hC0, fun u i => by rw [hdecomp u i]; exact hC u i⟩

/-- Symbol correction term for step `ν` of the right matrix parametrix recursion. -/
def matRightStepCorr {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : MatParametrixState n N m r ν) : MatrixSymbol n N (-m - (ν : ℝ)) (r - (ν : ℝ)) :=
  let hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  let hν_lt : (ν : ℝ) < r := by linarith
  let B0ν : MatrixSymbol n N (-m) (r - (ν : ℝ)) :=
    fun i j => symSubNatReg ν hν_lt (principalMatParametrix hr hA i j)
  matSymNeg (matSymCastOrder (by ring) (matSymMul hrν B0ν (st.err ν le_rfl hν)))

/-- Bucket-state transition for step `ν` of the right matrix parametrix recursion. -/
def matRightStepState {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : MatParametrixState n N m r ν) : MatParametrixState n N m r (ν + 1) :=
  let hν_lt : (ν : ℝ) < r := by linarith [bucket_reg_pos hr hν]
  let Aν : MatrixSymbol n N m (r - (ν : ℝ)) := fun i j => symSubNatReg ν hν_lt (A i j)
  let Cν := matRightStepCorr hr hA ν hν st
  let Cν_res := matRestrictToParametrixReg hr ν hν
    (by linarith [Nat.cast_nonneg (α := ℝ) ν]) Cν
  { sym := matSymAdd st.sym Cν_res
    err := fun j hj1 hj2 =>
      have hd_lt : ((j - ν : ℕ) : ℝ) < r - (ν : ℝ) := by
        have := bucket_reg_pos hr hj2; rw [Nat.cast_sub (by omega)] at *; linarith
      matSymAdd (st.err j (by omega) hj2)
        (matSymCastReg (by rw [Nat.cast_sub (by omega)]; ring)
          (matSymCastOrder (by rw [Nat.cast_sub (by omega)]; ring)
            (matSymCompShell Aν Cν (j - ν) hd_lt))) }

private theorem matRightStepState_rem_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀) (ν : ℕ)
    (hν : ν ≤ Nat.ceil r - 1) (st : MatParametrixState n N m r ν)
    (hprev : ∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
        (matParaOp hr A (matParaOp (symResidReg_pos hr) st.sym u) i - u i -
          matBucketErrOp hr st u i) ≤ ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j))
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp hr A (matParaOp (symResidReg_pos hr) (matRightStepState hr hA ν hν st).sym u) i -
        u i - matBucketErrOp hr (matRightStepState hr hA ν hν st) u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  have hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  have hν_lt : (ν : ℝ) < r := by linarith
  let Aν : MatrixSymbol n N m (r - (ν : ℝ)) := fun i j => symSubNatReg ν hν_lt (A i j)
  let B0ν : MatrixSymbol n N (-m) (r - (ν : ℝ)) :=
    fun i j => symSubNatReg ν hν_lt (principalMatParametrix hr hA i j)
  let Eν := st.err ν le_rfl hν
  let Cν := matRightStepCorr hr hA ν hν st
  let Qν_raw : MatrixSymbol n N (-(ν : ℝ)) (r - (ν : ℝ)) :=
    matSymAdd (matSymCastOrder (by ring) (matSymMul hrν Aν Cν)) Eν
  have hQν_supp : ∀ i j ξ, 2 * R₀ ≤ ‖ξ‖ → (Qν_raw i j).val ξ = 0 := fun i j ξ hξ => by
    apply MetivierSpace.ext
    change ((matSymCastOrder _ (matSymMul hrν Aν Cν) i j).val ξ).toDist +
      ((Eν i j).val ξ).toDist = 0
    rw [show ((matSymCastOrder _ (matSymMul hrν Aν Cν) i j).val ξ).toDist =
      ((matSymMul hrν Aν Cν i j).val ξ).toDist from symCastOrder_val_toDist _ _ ξ,
      matSymMul_val_eq hrν Aν Cν ξ i j]
    have hab1 : matMetivierMul hrν (matSymVal Aν ξ) (matSymVal B0ν ξ) =
        matMetivierOne n N (r - (ν : ℝ)) := by
      funext a b; apply MetivierSpace.ext
      have hC1 : ∀ k, metivierToContinuous n hrν ((Aν a k).val ξ) =
          metivierToContinuous n hr ((A a k).val ξ) :=
        fun k => matSymSubNatReg_eq hr ν hν_lt _ ξ a k
      have hC2 : ∀ k, metivierToContinuous n hrν ((B0ν k b).val ξ) =
          metivierToContinuous n hr ((principalMatParametrix hr hA k b).val ξ) :=
        fun k => matSymSubNatReg_eq hr ν hν_lt _ ξ k b
      have hr1 := congrArg (fun M => (M a b).toDist) (principalMatParametrix_mul_right hr hA hξ)
      have heq_one : (matMetivierOne n N r a b).toDist =
          (matMetivierOne n N (r - (ν : ℝ)) a b).toDist := by
        by_cases hab : a = b
        · subst hab; simp [matMetivierOne]; rfl
        · simp [matMetivierOne, hab]; rfl
      rw [matMetivierMul_toDist_eq_continuousToDist hrν]
      change continuousToDist n (∑ k : Fin N,
        metivierToContinuous n hrν ((Aν a k).val ξ) *
          metivierToContinuous n hrν ((B0ν k b).val ξ)) = _
      simp_rw [hC1, hC2]
      exact (matMetivierMul_toDist_eq_continuousToDist hr
        (matSymVal A ξ) (matSymVal (principalMatParametrix hr hA) ξ) a b).symm.trans
        (hr1.trans heq_one)
    have hCval : matSymVal Cν ξ =
        (-1 : ℂ) • matMetivierMul hrν (matSymVal B0ν ξ) (matSymVal Eν ξ) := by
      funext a b; apply MetivierSpace.ext
      change (-1 : ℂ) • ((matSymCastOrder _ (matSymMul hrν B0ν Eν) a b).val ξ).toDist = _
      rw [show ((matSymCastOrder _ (matSymMul hrν B0ν Eν) a b).val ξ).toDist =
        ((matSymMul hrν B0ν Eν a b).val ξ).toDist from symCastOrder_val_toDist _ _ ξ,
        matSymMul_val_eq hrν B0ν Eν ξ a b]; rfl
    have hmul : matMetivierMul hrν (matSymVal Aν ξ) (matSymVal Cν ξ) = -matSymVal Eν ξ := by
      rw [hCval]
      have hsm : matMetivierMul hrν (matSymVal Aν ξ)
          ((-1 : ℂ) • matMetivierMul hrν (matSymVal B0ν ξ) (matSymVal Eν ξ)) =
        (-1 : ℂ) • matMetivierMul hrν (matSymVal Aν ξ)
          (matMetivierMul hrν (matSymVal B0ν ξ) (matSymVal Eν ξ)) := by
        funext a b; simp only [matMetivierMul, Pi.smul_apply]
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        change metivierMul n hrν _ ((-1 : ℂ) • _) = (-1 : ℂ) • metivierMul n hrν _ _
        rw [map_smul]
      rw [hsm, ← matMetivierMul_assoc hrν, hab1, matMetivierMul_one_left hrν, neg_one_smul]
    rw [hmul]; exact neg_add_cancel _
  let Qν : MatrixSymbol n N (-r) (r - (ν : ℝ)) :=
    matSymOfCompactSupport Qν_raw (by linarith [hA.2.1]) hQν_supp (-r)
  have hQν_eq : ∀ u,
      matParaOp hrν Qν u = matParaOp hrν (matSymMul hrν Aν Cν) u + matParaOp hrν Eν u := fun u => by
    rw [matParaOp_eq_of_val_toDist_eq hrν hrν Qν Qν_raw (fun _ _ _ => rfl) u,
      matParaOp_add hrν _ _ u, matParaOp_symCastOrder hrν _ _ u]
  have hdecomp : ∀ u,
      matParaOp hr A (matParaOp (symResidReg_pos hr) (matRightStepState hr hA ν hν st).sym u) - u -
        matBucketErrOp hr (matRightStepState hr hA ν hν st) u =
      (matParaOp hr A (matParaOp (symResidReg_pos hr) st.sym u) - u - matBucketErrOp hr st u) +
        ((matParaOp hrν Aν (matParaOp hrν Cν u) -
            matParaOp (symResidReg_pos hrν) (matSymComp hrν Aν Cν) u) +
          matParaOp hrν Qν u) := fun u => by
    have hsym_add :
        matParaOp hr A (matParaOp (symResidReg_pos hr) (matRightStepState hr hA ν hν st).sym u) =
        matParaOp hr A (matParaOp (symResidReg_pos hr) st.sym u) +
          matParaOp hrν Aν (matParaOp hrν Cν u) := by
      rw [matRightStepState, matParaOp_add, map_add]
      refine congrArg (matParaOp hr A (matParaOp (symResidReg_pos hr) st.sym u) + ·) ?_
      rw [matParaOp_eq_of_val_toDist_eq hr hrν A Aν (fun _ _ _ => rfl)]
      exact congrArg (matParaOp hrν Aν)
        (matParaOp_eq_of_val_toDist_eq (symResidReg_pos hr) hrν _ Cν (fun a b ξ => by
          change ((symCastReg _ (symSubNatReg _ _ (Cν a b))).val ξ).toDist =
            ((Cν a b).val ξ).toDist
          rw [symCastReg_val_toDist]; rfl) u)
    have hbuck_new : matBucketErrOp hr (matRightStepState hr hA ν hν st) u =
        (∑ j ∈ (Finset.Icc (ν + 1) (Nat.ceil r - 1)).attach,
          matParaOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
            (st.err j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
              (Finset.mem_Icc.mp j.2).2) u) +
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil (r - (ν : ℝ)) - 1)).attach,
          matParaOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil (r - (ν : ℝ)) :=
              Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hrν).ne'
            have hle : d.1 ≤ Nat.ceil (r - (ν : ℝ)) - 1 := (Finset.mem_Icc.mp d.2).2; omega)))
            (matSymCompShell Aν Cν d.1 (Nat.lt_ceil.mp (by
              have h1 : 1 ≤ Nat.ceil (r - (ν : ℝ)) :=
                Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hrν).ne'
              have hle : d.1 ≤ Nat.ceil (r - (ν : ℝ)) - 1 := (Finset.mem_Icc.mp d.2).2; omega)))
            u := by
      unfold matBucketErrOp matRightStepState
      simp_rw [matParaOp_add]; rw [Finset.sum_add_distrib]
      refine congrArg (_ + ·) ?_
      have hceil_eq : Nat.ceil (r - (ν : ℝ)) - 1 = (Nat.ceil r - 1) - ν := by
        rw [matCeil_sub_nat]; omega
      exact Finset.sum_bij (fun j _ => ⟨j.1 - ν, by
          have hj := Finset.mem_Icc.mp j.2; rw [Finset.mem_Icc, hceil_eq]; omega⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun j₁ _ j₂ _ hEq => Subtype.ext (by
          have := (Finset.mem_Icc.mp j₁.2).1; have := (Finset.mem_Icc.mp j₂.2).1
          have hval : j₁.1 - ν = j₂.1 - ν := congrArg Subtype.val hEq; omega))
        (fun d _ => ⟨⟨ν + d.1, by
            have := (Finset.mem_Icc.mp d.2).1; have := (Finset.mem_Icc.mp d.2).2
            rw [Finset.mem_Icc]; omega⟩, Finset.mem_attach _ _, Subtype.ext (by simp)⟩)
        (fun j _ => matParaOp_eq_of_val_toDist_eq _ _ _ _ (fun a b ξ => by
          change ((symCastReg _ (symCastOrder _ _)).val ξ).toDist = _
          rw [symCastReg_val_toDist, symCastOrder_val_toDist]) u)
    rw [hsym_add, hQν_eq u,
      matParaOp_symComp_eq_mul_add_shells hrν Aν Cν u, matBucketErrOp_split_head hr ν hν st u,
      hbuck_new]; abel
  have h1 := hprev s hp hq
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp hrν Aν (matParaOp hrν Cν u) i -
        matParaOp (symResidReg_pos hrν) (matSymComp hrν Aν Cν) u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    have h := exists_vecBesovNorm_matParaComp_sub_le hrν s hp hq Aν Cν
    rwa [show s - m - (-m - (ν : ℝ)) + (r - (ν : ℝ)) = s + r by ring] at h
  have h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q (matParaOp hrν Qν u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    have h := exists_vecBesovNorm_matParaOp_le hrν s hp hq Qν
    rwa [show s - (-r) = s + r by ring] at h
  obtain ⟨C, hC0, hC⟩ := vecBesov_bound_add hp hq h1 (vecBesov_bound_add hp hq h2 h3)
  exact ⟨C, hC0, fun u i => by
    have h := congrFun (hdecomp u) i
    simp only [Pi.sub_apply, Pi.add_apply] at h
    rw [h]; exact hC u i⟩

/-- Inductive loop state for the right matrix parametrix recursion. -/
def matRightLoop {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) :
    ∀ (k : ℕ), k ≤ Nat.ceil r - 1 → MatParametrixState n N m r (k + 1)
  | 0, _ => matRightInitState hr hA
  | k + 1, hk => matRightStepState hr hA (k + 1) hk (matRightLoop hr hA k (by omega))

private theorem matRightLoop_rem_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀) :
    ∀ (k : ℕ) (hk : k ≤ Nat.ceil r - 1) (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
        (matParaOp hr A (matParaOp (symResidReg_pos hr) (matRightLoop hr hA k hk).sym u) i -
          u i - matBucketErrOp hr (matRightLoop hr hA k hk) u i) ≤
        ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j)
  | 0, _, s, _, _, hp, hq => matRightInitState_rem_le hr hA s hp hq
  | k + 1, hk, s, _, _, hp, hq =>
      matRightStepState_rem_le hr hA (k + 1) hk (matRightLoop hr hA k (by omega))
        (fun s' _ _ hp' hq' => matRightLoop_rem_le hr hA k (by omega) s' hp' hq') s hp hq

/-- **Right matrix parametrix remainder bound for the SAME symbol `matEllipticParametrix hr hA`:**
`T_A ∘ T_{B_r} - I : (B^s_{p,q})^N → (B^{s + r}_{p,q})^N`. -/
theorem matEllipticParametrix_right_remainder_le {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecPeriodicDist n N, ∀ i : Fin N,
      besovNorm (s + r) p q
        (matParaOp hr A (matParaOp (symResidReg_pos hr) (matEllipticParametrix hr hA) u) i -
          u i) ≤ ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
  let BL := matEllipticParametrix hr hA
  let BR := (matRightLoop hr hA (Nat.ceil r - 1) le_rfl).sym
  have hRR : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + r) p q
      (matParaOp hr A (matParaOp (symResidReg_pos hr) BR u) i - u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    obtain ⟨C, hC0, hC⟩ := matRightLoop_rem_le hr hA (Nat.ceil r - 1) le_rfl s hp hq
    refine ⟨C, hC0, fun u i => ?_⟩
    have hemp : matBucketErrOp hr (matRightLoop hr hA (Nat.ceil r - 1) le_rfl) u = 0 :=
      Finset.sum_eq_zero fun j _ => by have := Finset.mem_Icc.mp j.2; omega
    have h := hC u i; rwa [hemp, Pi.zero_apply, sub_zero] at h
  have hdiff : ∃ C : ℝ, 0 ≤ C ∧ ∀ u i, besovNorm (s + m + r) p q
      (matParaOp (symResidReg_pos hr) BL u i - matParaOp (symResidReg_pos hr) BR u i) ≤
      ENNReal.ofReal C * ∑ j : Fin N, besovNorm s p q (u j) := by
    obtain ⟨C1, hC10, hC1⟩ := matEllipticParametrix_left_remainder_le hr hA (s + m) hp hq
    obtain ⟨C2, hC20, hC2⟩ := exists_vecBesovNorm_matParaOp_le (symResidReg_pos hr) s hp hq BR
    rw [show s - (-m) = s + m by ring] at hC2
    obtain ⟨C3, hC30, hC3⟩ :=
      exists_vecBesovNorm_matParaOp_le (symResidReg_pos hr) (s + r) hp hq BL
    rw [show s + r - (-m) = s + m + r by ring] at hC3
    obtain ⟨C4, hC40, hC4⟩ := hRR
    refine ⟨(N : ℝ) * (C1 * C2 + C3 * C4), by positivity, fun u i => ?_⟩
    have hid : matParaOp (symResidReg_pos hr) BL u i - matParaOp (symResidReg_pos hr) BR u i =
        (matParaOp (symResidReg_pos hr) BL (matParaOp hr A
            (matParaOp (symResidReg_pos hr) BR u)) i - matParaOp (symResidReg_pos hr) BR u i) -
        matParaOp (symResidReg_pos hr) BL
          (matParaOp hr A (matParaOp (symResidReg_pos hr) BR u) - u) i := by
      rw [map_sub, Pi.sub_apply]; abel
    rw [hid]
    have ht1 : besovNorm (s + m + r) p q
        (matParaOp (symResidReg_pos hr) BL (matParaOp hr A
            (matParaOp (symResidReg_pos hr) BR u)) i - matParaOp (symResidReg_pos hr) BR u i) ≤
        ENNReal.ofReal ((N : ℝ) * (C1 * C2)) * ∑ j : Fin N, besovNorm s p q (u j) := by
      calc besovNorm (s + m + r) p q
              (matParaOp (symResidReg_pos hr) BL (matParaOp hr A
                  (matParaOp (symResidReg_pos hr) BR u)) i -
                matParaOp (symResidReg_pos hr) BR u i)
          ≤ ENNReal.ofReal C1 * ∑ k : Fin N,
              besovNorm (s + m) p q (matParaOp (symResidReg_pos hr) BR u k) := hC1 _ i
        _ ≤ ENNReal.ofReal C1 * ∑ _k : Fin N,
              ENNReal.ofReal C2 * ∑ j : Fin N, besovNorm s p q (u j) :=
            mul_le_mul_right (Finset.sum_le_sum fun k _ => hC2 u k) _
        _ = ENNReal.ofReal ((N : ℝ) * (C1 * C2)) * ∑ j : Fin N, besovNorm s p q (u j) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast N,
              ← ENNReal.ofReal_mul hC10, ← ENNReal.ofReal_mul (mul_nonneg hC10 (Nat.cast_nonneg _))]
            congr 2; ring
    have ht2 : besovNorm (s + m + r) p q
        (matParaOp (symResidReg_pos hr) BL
          (matParaOp hr A (matParaOp (symResidReg_pos hr) BR u) - u) i) ≤
        ENNReal.ofReal ((N : ℝ) * (C3 * C4)) * ∑ j : Fin N, besovNorm s p q (u j) := by
      calc besovNorm (s + m + r) p q
              (matParaOp (symResidReg_pos hr) BL
                (matParaOp hr A (matParaOp (symResidReg_pos hr) BR u) - u) i)
          ≤ ENNReal.ofReal C3 * ∑ k : Fin N,
              besovNorm (s + r) p q
                (matParaOp hr A (matParaOp (symResidReg_pos hr) BR u) k - u k) := hC3 _ i
        _ ≤ ENNReal.ofReal C3 * ∑ _k : Fin N,
              ENNReal.ofReal C4 * ∑ j : Fin N, besovNorm s p q (u j) :=
            mul_le_mul_right (Finset.sum_le_sum fun k _ => hC4 u k) _
        _ = ENNReal.ofReal ((N : ℝ) * (C3 * C4)) * ∑ j : Fin N, besovNorm s p q (u j) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast N,
              ← ENNReal.ofReal_mul hC30, ← ENNReal.ofReal_mul (mul_nonneg hC30 (Nat.cast_nonneg _))]
            congr 2; ring
    refine (mat_besovNorm_sub_le (s + m + r) hp hq).trans ((add_le_add ht1 ht2).trans_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  obtain ⟨Ca, hCa0, hCa⟩ := exists_vecBesovNorm_matParaOp_le hr (s + m + r) hp hq A
  rw [show s + m + r - m = s + r by ring] at hCa
  obtain ⟨Cd, hCd0, hCd⟩ := hdiff
  obtain ⟨Cr, hCr0, hCr⟩ := hRR
  refine ⟨(N : ℝ) * Ca * Cd + Cr, by positivity, fun u i => ?_⟩
  have hid : matParaOp hr A (matParaOp (symResidReg_pos hr) BL u) i - u i =
      matParaOp hr A (matParaOp (symResidReg_pos hr) BL u - matParaOp (symResidReg_pos hr) BR u) i +
        (matParaOp hr A (matParaOp (symResidReg_pos hr) BR u) i - u i) := by
    rw [map_sub, Pi.sub_apply]; abel
  rw [hid]
  have ht1 : besovNorm (s + r) p q
      (matParaOp hr A (matParaOp (symResidReg_pos hr) BL u -
        matParaOp (symResidReg_pos hr) BR u) i) ≤
      ENNReal.ofReal ((N : ℝ) * Ca * Cd) * ∑ j : Fin N, besovNorm s p q (u j) := by
    calc besovNorm (s + r) p q
            (matParaOp hr A (matParaOp (symResidReg_pos hr) BL u -
              matParaOp (symResidReg_pos hr) BR u) i)
        ≤ ENNReal.ofReal Ca * ∑ k : Fin N,
            besovNorm (s + m + r) p q
              (matParaOp (symResidReg_pos hr) BL u k - matParaOp (symResidReg_pos hr) BR u k) :=
          hCa _ i
      _ ≤ ENNReal.ofReal Ca * ∑ _k : Fin N,
            ENNReal.ofReal Cd * ∑ j : Fin N, besovNorm s p q (u j) :=
          mul_le_mul_right (Finset.sum_le_sum fun k _ => hCd u k) _
      _ = ENNReal.ofReal ((N : ℝ) * Ca * Cd) * ∑ j : Fin N, besovNorm s p q (u j) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast N,
            ← ENNReal.ofReal_mul hCa0, ← ENNReal.ofReal_mul (mul_nonneg hCa0 (Nat.cast_nonneg _))]
          congr 2; ring
  refine (besovNorm_add_le (s + r) hp hq _ _).trans ((add_le_add ht1 (hCr u i)).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hCr0]

end BotgeAnalysis3Lean.Frontiers
