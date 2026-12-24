/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Discrete.InvarianceEuler
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Discrete cubical `n`-torus Hodge complex and exact DFT spectrum (Theorem 1.3)

Constructs the discrete cubical `n`-torus cochain complex `torusComplex n N` over `ℤ_N^n`:

* `Mask n k` and `orientSign`: combinatorial `k`-cell index set of cardinality `n.choose k` with
  Grassmann and Bochner sign identities.
* `torusD n N k` and `torusComplex n N`: forward-difference exterior derivative with `d² = 0`,
  explicit backward-difference adjoint, and the exact discrete Bochner identity
  `(Δ ω)(x, I) = ∑ j, (2 * ω(x, I) - ω(x + e_j, I) - ω(x - e_j, I))`.
* `dftMulti`: multidimensional discrete Fourier transform bridged to `ZMod.dft`, proving
  inversion and exact diagonalization of the discrete Laplacian with eigenvalues
  `torusEig N m = 4 * ∑ j, sin²(π * m_j / N)`.
* `thm_discrete_torus_hodge_spectrum` (Theorem 1.3): exact spectrum equality, Betti numbers
  `dim H^k(ℤ_N^n) = n.choose k`, and `χ(ℤ_N^n) = 0` for `n ≥ 1`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Finset

namespace BotgeAnalysis2Lean.Discrete

open BotgeAnalysis2Lean.Core

/-! ### Combinatorial `k`-cells and orientation signs -/

/-- Index type of `k`-element subsets of `Fin n` (cubical `k`-cell directions). -/
abbrev Mask (n k : ℕ) : Type :=
  {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard k}

theorem card_mask (n k : ℕ) : Fintype.card (Mask n k) = n.choose k := by
  simp [Mask]

/-- Erase `j ∈ J` from a `(k + 1)`-mask to obtain a `k`-mask. -/
def eraseMask {n k : ℕ} (J : Mask n (k + 1)) (j : Fin n) (hj : j ∈ J.1) : Mask n k :=
  ⟨J.1.erase j,
    Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset j J.1).trans (Finset.subset_univ _), by
        have hc := (Finset.mem_powersetCard.mp J.2).2
        rw [Finset.card_erase_of_mem hj, hc]; omega⟩⟩

/-- Insert `j ∉ I` into a `k`-mask to obtain a `(k + 1)`-mask. -/
def insertMask {n k : ℕ} (I : Mask n k) (j : Fin n) (hj : j ∉ I.1) : Mask n (k + 1) :=
  ⟨insert j I.1,
    Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem hj, (Finset.mem_powersetCard.mp I.2).2]⟩⟩

@[simp]
theorem eraseMask_insertMask {n k : ℕ} (I : Mask n k) (j : Fin n) (hj : j ∉ I.1) :
    eraseMask (insertMask I j hj) j (Finset.mem_insert_self j I.1) = I := by
  apply Subtype.ext; exact Finset.erase_insert hj

@[simp]
theorem insertMask_eraseMask {n k : ℕ} (J : Mask n (k + 1)) (j : Fin n) (hj : j ∈ J.1) :
    insertMask (eraseMask J j hj) j (Finset.notMem_erase j J.1) = J := by
  apply Subtype.ext; exact Finset.insert_erase hj

/-- Orientation sign `(-1)^{|{r ∈ I | r < j}|}` for adding/removing direction `j`. -/
def orientSign {n : ℕ} (j : Fin n) (I : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ (I.filter (· < j)).card

theorem orientSign_sq {n : ℕ} (j : Fin n) (I : Finset (Fin n)) :
    orientSign j I * orientSign j I = 1 := by
  rw [orientSign, ← mul_pow]; norm_num

theorem orientSign_insert_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) {S : Finset (Fin n)}
    (hi : i ∉ S) :
    orientSign j (insert i S) = -orientSign j S := by
  rw [orientSign, orientSign, Finset.filter_insert, ite_eq_left hij,
    Finset.card_insert_of_notMem (by simp [hi]), pow_succ]; ring

theorem orientSign_insert_of_not_lt {n : ℕ} {i j : Fin n} (hij : ¬ i < j) {S : Finset (Fin n)} :
    orientSign j (insert i S) = orientSign j S := by
  rw [orientSign, orientSign, Finset.filter_insert, ite_eq_right hij]

theorem orientSign_erase_self {n : ℕ} (j : Fin n) (S : Finset (Fin n)) :
    orientSign j (S.erase j) = orientSign j S := by
  rw [orientSign, orientSign]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩

/-- Grassmann sign flip: adding `i` then `j` negates adding `j` then `i`. -/
theorem orientSign_anticomm {n : ℕ} {i j : Fin n} (hne : i ≠ j) {S : Finset (Fin n)}
    (hi : i ∉ S) (hj : j ∉ S) :
    orientSign i S * orientSign j (insert i S) +
    orientSign j S * orientSign i (insert j S) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [orientSign_insert_of_lt hlt hi, orientSign_insert_of_not_lt (not_lt.mpr hlt.le)]; ring
  · rw [orientSign_insert_of_lt hgt hj, orientSign_insert_of_not_lt (not_lt.mpr hgt.le)]; ring

/-- Bochner off-diagonal sign identity used for `i ≠ j` cancellation in `Δ↓ + Δ↑`. -/
theorem orientSign_bochner_cancel {n : ℕ} {i j : Fin n} (hne : i ≠ j) {S : Finset (Fin n)}
    (hi : i ∉ S) (hj : j ∉ S) :
    orientSign j (insert i S) * orientSign i (insert j S) +
    orientSign i S * orientSign j S = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [orientSign_insert_of_lt hlt hi, orientSign_insert_of_not_lt (not_lt.mpr hlt.le)]; ring
  · rw [orientSign_insert_of_lt hgt hj, orientSign_insert_of_not_lt (not_lt.mpr hgt.le)]; ring

/-! ### Discrete torus grid and unit shifts -/

/-- Vertex set `ℤ_N^n` of the discrete cubical `n`-torus. -/
abbrev TorusGrid (n N : ℕ) : Type := Fin n → ZMod N

/-- Forward unit shift `x ↦ x + e_j` on `ℤ_N^n`. -/
def shiftFwd {n N : ℕ} (x : TorusGrid n N) (j : Fin n) : TorusGrid n N :=
  Function.update x j (x j + 1)

/-- Backward unit shift `x ↦ x - e_j` on `ℤ_N^n`. -/
def shiftBwd {n N : ℕ} (x : TorusGrid n N) (j : Fin n) : TorusGrid n N :=
  Function.update x j (x j - 1)

@[simp]
theorem shiftBwd_shiftFwd {n N : ℕ} (x : TorusGrid n N) (j : Fin n) :
    shiftBwd (shiftFwd x j) j = x := by
  ext i
  by_cases h : i = j
  · subst h; simp [shiftFwd, shiftBwd]
  · simp [shiftFwd, shiftBwd, h]

@[simp]
theorem shiftFwd_shiftBwd {n N : ℕ} (x : TorusGrid n N) (j : Fin n) :
    shiftFwd (shiftBwd x j) j = x := by
  ext i
  by_cases h : i = j
  · subst h; simp [shiftFwd, shiftBwd]
  · simp [shiftFwd, shiftBwd, h]

theorem shiftFwd_comm {n N : ℕ} (x : TorusGrid n N) (i j : Fin n) :
    shiftFwd (shiftFwd x i) j = shiftFwd (shiftFwd x j) i := by
  ext r
  by_cases hri : r = i
  · subst hri
    by_cases hij : r = j
    · subst hij; rfl
    · simp [shiftFwd, hij]
  · by_cases hrj : r = j
    · subst hrj; simp [shiftFwd, hri]
    · simp [shiftFwd, hri, hrj]

theorem shiftFwd_shiftBwd_comm {n N : ℕ} (x : TorusGrid n N) {i j : Fin n} (hij : i ≠ j) :
    shiftBwd (shiftFwd x i) j = shiftFwd (shiftBwd x j) i := by
  ext r
  by_cases hri : r = i
  · subst hri; simp [shiftFwd, shiftBwd, hij]
  · by_cases hrj : r = j
    · subst hrj; simp [shiftFwd, shiftBwd, hri]
    · simp [shiftFwd, shiftBwd, hri, hrj]

/-- Forward shift equivalence `TorusGrid n N ≃ TorusGrid n N`. -/
def shiftFwdEquiv (n N : ℕ) (j : Fin n) : TorusGrid n N ≃ TorusGrid n N where
  toFun x := shiftFwd x j
  invFun x := shiftBwd x j
  left_inv x := shiftBwd_shiftFwd x j
  right_inv x := shiftFwd_shiftBwd x j

/-! ### Discrete cubical torus cochain complex `torusComplex n N` -/

/-- Real `k`-cochain space on `ℤ_N^n` with standard Euclidean inner product. -/
abbrev TorusCochain (n N k : ℕ) : Type :=
  EuclideanSpace ℝ (TorusGrid n N × Mask n k)

/-- Explicit formula for the discrete exterior derivative `d_k` on `ℤ_N^n`. -/
def torusDFun (n N k : ℕ) (ω : TorusCochain n N k) (p : TorusGrid n N × Mask n (k + 1)) : ℝ :=
  ∑ j ∈ p.2.1.attach,
    orientSign j.1 (p.2.1.erase j.1) *
      (ω.ofLp (shiftFwd p.1 j.1, eraseMask p.2 j.1 j.2) - ω.ofLp (p.1, eraseMask p.2 j.1 j.2))

/-- Bundled continuous discrete exterior derivative `d_k : C^k(ℤ_N^n) →L[ℝ] C^{k+1}(ℤ_N^n)`. -/
def torusD (n N k : ℕ) [NeZero N] : TorusCochain n N k →L[ℝ] TorusCochain n N (k + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ω => WithLp.toLp 2 (torusDFun n N k ω)
      map_add' := fun ω₁ ω₂ => by
        apply WithLp.ofLp_injective 2; ext p
        simp only [torusDFun, Pi.add_apply, WithLp.ofLp_add]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun r ω => by
        apply WithLp.ofLp_injective 2; ext p
        simp only [torusDFun, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

theorem torusD_apply (n N k : ℕ) [NeZero N] (ω : TorusCochain n N k)
    (p : TorusGrid n N × Mask n (k + 1)) :
    (torusD n N k ω).ofLp p =
      ∑ j ∈ p.2.1.attach,
        orientSign j.1 (p.2.1.erase j.1) *
          (ω.ofLp (shiftFwd p.1 j.1, eraseMask p.2 j.1 j.2) -
            ω.ofLp (p.1, eraseMask p.2 j.1 j.2)) := rfl

/-- Equivalent `if`-sum form of `torusD_apply` summing over all `j : Fin n`. -/
theorem torusD_apply_univ (n N k : ℕ) [NeZero N] (ω : TorusCochain n N k)
    (x : TorusGrid n N) (J : Mask n (k + 1)) :
    (torusD n N k ω).ofLp (x, J) =
      ∑ j : Fin n,
        if hj : j ∈ J.1 then
          orientSign j (J.1.erase j) *
            (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj))
        else 0 := by
  rw [torusD_apply]
  have h1 : ∑ j : Fin n,
      (if hj : j ∈ J.1 then
        orientSign j (J.1.erase j) *
          (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj))
      else 0) =
      ∑ j ∈ J.1,
        (if hj : j ∈ J.1 then
          orientSign j (J.1.erase j) *
            (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj))
        else 0) :=
    (Finset.sum_subset (Finset.subset_univ J.1) fun j _ hj => dite_eq_right hj).symm
  rw [h1, ← Finset.sum_attach J.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [dite_eq_left j.2]

/-- Discrete complex property `d_{k+1} ∘ d_k = 0`. -/
theorem torusD_comp_zero (n N : ℕ) [NeZero N] (k : ℕ) (_hk : k + 1 < n)
    (ω : TorusCochain n N k) :
    torusD n N (k + 1) (torusD n N k ω) = 0 := by
  apply WithLp.ofLp_injective 2; ext ⟨x, K⟩
  change (torusD n N (k + 1) (torusD n N k ω)).ofLp (x, K) = 0
  rw [torusD_apply_univ]
  have hexp : ∀ j : Fin n,
      (if hj : j ∈ K.1 then
        orientSign j (K.1.erase j) *
          ((torusD n N k ω).ofLp (shiftFwd x j, eraseMask K j hj) -
            (torusD n N k ω).ofLp (x, eraseMask K j hj))
      else 0) =
      ∑ i : Fin n,
        if h : j ∈ K.1 ∧ i ∈ K.1 ∧ i ≠ j then
          orientSign j (K.1.erase j) * orientSign i ((K.1.erase j).erase i) *
            (ω.ofLp (shiftFwd (shiftFwd x j) i, eraseMask (eraseMask K j h.1) i
              (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
             ω.ofLp (shiftFwd x j, eraseMask (eraseMask K j h.1) i
              (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
             ω.ofLp (shiftFwd x i, eraseMask (eraseMask K j h.1) i
              (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) +
             ω.ofLp (x, eraseMask (eraseMask K j h.1) i
              (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)))
        else 0 := fun j => by
    by_cases hj : j ∈ K.1
    · rw [dite_eq_left hj, torusD_apply_univ, torusD_apply_univ, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ (eraseMask K j hj).1
      · have hiK : i ∈ K.1 := Finset.mem_of_mem_erase hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left ⟨hj, hiK, hij⟩]
        dsimp only [eraseMask]
        ring
      · have hnot : ¬ (j ∈ K.1 ∧ i ∈ K.1 ∧ i ≠ j) := fun ⟨_, hiK, hij⟩ =>
          hi (Finset.mem_erase.mpr ⟨hij, hiK⟩)
        rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right hnot]; ring
    · rw [dite_eq_right hj]
      symm
      refine Finset.sum_eq_zero fun i _ => dite_eq_right (fun h => hj h.1)
  have hsum_eq : ∑ j : Fin n,
      (if hj : j ∈ K.1 then
        orientSign j (K.1.erase j) *
          ((torusD n N k ω).ofLp (shiftFwd x j, eraseMask K j hj) -
            (torusD n N k ω).ofLp (x, eraseMask K j hj))
      else 0) =
      ∑ j : Fin n, ∑ i : Fin n,
        if h : j ∈ K.1 ∧ i ∈ K.1 ∧ i ≠ j then
          orientSign j (K.1.erase j) * orientSign i ((K.1.erase j).erase i) *
            (ω.ofLp (shiftFwd (shiftFwd x j) i, eraseMask (eraseMask K j h.1) i
              (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
             ω.ofLp (shiftFwd x j, eraseMask (eraseMask K j h.1) i
              (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
             ω.ofLp (shiftFwd x i, eraseMask (eraseMask K j h.1) i
              (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) +
             ω.ofLp (x, eraseMask (eraseMask K j h.1) i
              (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)))
        else 0 := Finset.sum_congr rfl fun j _ => hexp j
  rw [hsum_eq]
  have hanti : ∀ j i : Fin n,
      (if h : j ∈ K.1 ∧ i ∈ K.1 ∧ i ≠ j then
        orientSign j (K.1.erase j) * orientSign i ((K.1.erase j).erase i) *
          (ω.ofLp (shiftFwd (shiftFwd x j) i, eraseMask (eraseMask K j h.1) i
            (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
           ω.ofLp (shiftFwd x j, eraseMask (eraseMask K j h.1) i
            (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
           ω.ofLp (shiftFwd x i, eraseMask (eraseMask K j h.1) i
            (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) +
           ω.ofLp (x, eraseMask (eraseMask K j h.1) i
            (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)))
      else 0) +
      (if h : i ∈ K.1 ∧ j ∈ K.1 ∧ j ≠ i then
        orientSign i (K.1.erase i) * orientSign j ((K.1.erase i).erase j) *
          (ω.ofLp (shiftFwd (shiftFwd x i) j, eraseMask (eraseMask K i h.1) j
            (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
           ω.ofLp (shiftFwd x i, eraseMask (eraseMask K i h.1) j
            (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
           ω.ofLp (shiftFwd x j, eraseMask (eraseMask K i h.1) j
            (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) +
           ω.ofLp (x, eraseMask (eraseMask K i h.1) j
            (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)))
      else 0) = 0 := fun j i => by
    by_cases h : j ∈ K.1 ∧ i ∈ K.1 ∧ i ≠ j
    · rcases h with ⟨hj, hi, hij⟩
      have h' : i ∈ K.1 ∧ j ∈ K.1 ∧ j ≠ i := ⟨hi, hj, hij.symm⟩
      rw [dite_eq_left ⟨hj, hi, hij⟩, dite_eq_left h']
      let S := (K.1.erase j).erase i
      have hS_eq : (K.1.erase i).erase j = S := by
        ext r; simp [S, and_left_comm]
      have hmask : eraseMask (eraseMask K i hi) j (Finset.mem_erase.mpr ⟨hij.symm, hj⟩) =
          eraseMask (eraseMask K j hj) i (Finset.mem_erase.mpr ⟨hij, hi⟩) := by
        apply Subtype.ext; exact hS_eq
      have hKj : K.1.erase j = insert i S := by
        ext r; simp only [S, Finset.mem_erase, Finset.mem_insert]; constructor
        · rintro ⟨hrj, hrK⟩
          by_cases hri : r = i
          · exact Or.inl hri
          · exact Or.inr ⟨hri, hrj, hrK⟩
        · rintro (rfl | ⟨_, hrj, hrK⟩)
          · exact ⟨hij, hi⟩
          · exact ⟨hrj, hrK⟩
      have hKi : K.1.erase i = insert j S := by
        ext r; simp only [S, Finset.mem_erase, Finset.mem_insert]; constructor
        · rintro ⟨hri, hrK⟩
          by_cases hrj : r = j
          · exact Or.inl hrj
          · exact Or.inr ⟨hri, hrj, hrK⟩
        · rintro (rfl | ⟨hri, _, hrK⟩)
          · exact ⟨hij.symm, hj⟩
          · exact ⟨hri, hrK⟩
      have hiS : i ∉ S := by simp [S]
      have hjS : j ∉ S := by simp [S]
      have hsgn := orientSign_anticomm hij.symm hjS hiS
      have h1 : orientSign j (K.1.erase j) = orientSign j (insert i S) :=
        congrArg (orientSign j) hKj
      have h2 : orientSign i (K.1.erase i) = orientSign i (insert j S) :=
        congrArg (orientSign i) hKi
      rw [hS_eq, hmask, shiftFwd_comm x i j, h1, h2]
      set V :=
        ω.ofLp (shiftFwd (shiftFwd x j) i, eraseMask (eraseMask K j hj) i
          (Finset.mem_erase.mpr ⟨hij, hi⟩)) -
        ω.ofLp (shiftFwd x j, eraseMask (eraseMask K j hj) i
          (Finset.mem_erase.mpr ⟨hij, hi⟩)) -
        ω.ofLp (shiftFwd x i, eraseMask (eraseMask K j hj) i
          (Finset.mem_erase.mpr ⟨hij, hi⟩)) +
        ω.ofLp (x, eraseMask (eraseMask K j hj) i
          (Finset.mem_erase.mpr ⟨hij, hi⟩))
      linear_combination V * hsgn
    · have h' : ¬ (i ∈ K.1 ∧ j ∈ K.1 ∧ j ≠ i) := fun ⟨hi, hj, hji⟩ => h ⟨hj, hi, hji.symm⟩
      rw [dite_eq_right h, dite_eq_right h', add_zero]
  set F : Fin n → Fin n → ℝ := fun j i =>
    if h : j ∈ K.1 ∧ i ∈ K.1 ∧ i ≠ j then
      orientSign j (K.1.erase j) * orientSign i ((K.1.erase j).erase i) *
        (ω.ofLp (shiftFwd (shiftFwd x j) i, eraseMask (eraseMask K j h.1) i
          (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
         ω.ofLp (shiftFwd x j, eraseMask (eraseMask K j h.1) i
          (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) -
         ω.ofLp (shiftFwd x i, eraseMask (eraseMask K j h.1) i
          (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)) +
         ω.ofLp (x, eraseMask (eraseMask K j h.1) i
          (Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩)))
    else 0
  have h2sum : (∑ j : Fin n, ∑ i : Fin n, F j i) + (∑ j : Fin n, ∑ i : Fin n, F j i) = 0 := by
    rw [show (∑ j : Fin n, ∑ i : Fin n, F j i) + (∑ j : Fin n, ∑ i : Fin n, F j i) =
      (∑ j : Fin n, ∑ i : Fin n, F j i) + (∑ j : Fin n, ∑ i : Fin n, F i j) from by
        congr 1; exact Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => hanti j i
  linarith

/-- Discrete cubical `n`-torus cochain complex `ℤ_N^n`. -/
def torusComplex (n N : ℕ) [NeZero N] : FiniteCochainComplex n where
  C k := TorusCochain n N k.1
  d k := torusD n N k.1
  comp_zero k hk x := torusD_comp_zero n N k hk x

/-- Explicit formula for the adjoint `d_k* : C^{k+1}(ℤ_N^n) →L[ℝ] C^k(ℤ_N^n)`. -/
theorem torusD_adjoint_apply (n N k : ℕ) [NeZero N] (τ : TorusCochain n N (k + 1))
    (x : TorusGrid n N) (I : Mask n k) :
    ((torusD n N k).adjoint τ).ofLp (x, I) =
      ∑ j : Fin n,
        if hj : j ∉ I.1 then
          orientSign j I.1 *
            (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj))
        else 0 := by
  let g : TorusCochain n N k := WithLp.toLp 2 fun p =>
    ∑ j : Fin n,
      if hj : j ∉ p.2.1 then
        orientSign j p.2.1 *
          (τ.ofLp (shiftBwd p.1 j, insertMask p.2 j hj) - τ.ofLp (p.1, insertMask p.2 j hj))
      else 0
  have heq : (torusD n N k).adjoint τ = g := by
    refine ext_inner_left ℝ fun ω => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_prod_type]
    have hlhs : ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1),
        (torusD n N k ω).ofLp (x, J) * τ.ofLp (x, J) =
        ∑ j : Fin n, ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1),
          if hj : j ∈ J.1 then
            orientSign j (J.1.erase j) *
              (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
              τ.ofLp (x, J)
          else 0 := by
      calc ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1),
              (torusD n N k ω).ofLp (x, J) * τ.ofLp (x, J)
          = ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1), ∑ j : Fin n,
              (if hj : j ∈ J.1 then
                orientSign j (J.1.erase j) *
                  (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
                  τ.ofLp (x, J)
              else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun J _ => ?_
            rw [torusD_apply_univ, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∈ J.1 <;> simp [hj]
        _ = ∑ j : Fin n, ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1),
              (if hj : j ∈ J.1 then
                orientSign j (J.1.erase j) *
                  (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
                  τ.ofLp (x, J)
              else 0) := by
            calc ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1), ∑ j : Fin n,
                    (if hj : j ∈ J.1 then
                      orientSign j (J.1.erase j) *
                        (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
                        τ.ofLp (x, J)
                    else 0)
                = ∑ x : TorusGrid n N, ∑ j : Fin n, ∑ J : Mask n (k + 1),
                    (if hj : j ∈ J.1 then
                      orientSign j (J.1.erase j) *
                        (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
                        τ.ofLp (x, J)
                    else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
    have hrhs : ∑ x : TorusGrid n N, ∑ I : Mask n k,
        ω.ofLp (x, I) * g.ofLp (x, I) =
        ∑ j : Fin n, ∑ x : TorusGrid n N, ∑ I : Mask n k,
          if hj : j ∉ I.1 then
            ω.ofLp (x, I) * orientSign j I.1 *
              (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj))
          else 0 := by
      calc ∑ x : TorusGrid n N, ∑ I : Mask n k, ω.ofLp (x, I) * g.ofLp (x, I)
          = ∑ x : TorusGrid n N, ∑ I : Mask n k, ∑ j : Fin n,
              (if hj : j ∉ I.1 then
                ω.ofLp (x, I) * orientSign j I.1 *
                  (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj))
              else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun I _ => ?_
            change ω.ofLp (x, I) * ∑ j : Fin n, _ = _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∉ I.1 <;> simp [hj]; ring
        _ = ∑ j : Fin n, ∑ x : TorusGrid n N, ∑ I : Mask n k,
              (if hj : j ∉ I.1 then
                ω.ofLp (x, I) * orientSign j I.1 *
                  (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj))
              else 0) := by
            calc ∑ x : TorusGrid n N, ∑ I : Mask n k, ∑ j : Fin n,
                    (if hj : j ∉ I.1 then
                      ω.ofLp (x, I) * orientSign j I.1 *
                        (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj))
                    else 0)
                = ∑ x : TorusGrid n N, ∑ j : Fin n, ∑ I : Mask n k,
                    (if hj : j ∉ I.1 then
                      ω.ofLp (x, I) * orientSign j I.1 *
                        (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj))
                    else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
    have hstep : ∀ j : Fin n,
        ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1),
          (if hj : j ∈ J.1 then
            orientSign j (J.1.erase j) *
              (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
              τ.ofLp (x, J)
          else 0) =
        ∑ x : TorusGrid n N, ∑ I : Mask n k,
          (if hj : j ∉ I.1 then
            ω.ofLp (x, I) * orientSign j I.1 *
              (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj))
          else 0) := fun j => by
      have hmask_swap : ∀ x : TorusGrid n N,
          ∑ J : Mask n (k + 1),
            (if hj : j ∈ J.1 then
              orientSign j (J.1.erase j) *
                (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
                τ.ofLp (x, J)
            else 0) =
          ∑ I : Mask n k,
            (if hj : j ∉ I.1 then
              orientSign j I.1 *
                (ω.ofLp (shiftFwd x j, I) - ω.ofLp (x, I)) *
                τ.ofLp (x, insertMask I j hj)
            else 0) := fun x => by
        let sJ : Finset (Mask n (k + 1)) := Finset.univ.filter fun J => j ∈ J.1
        let sI : Finset (Mask n k) := Finset.univ.filter fun I => j ∉ I.1
        have hL : ∑ J : Mask n (k + 1),
            (if hj : j ∈ J.1 then
              orientSign j (J.1.erase j) *
                (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
                τ.ofLp (x, J)
            else 0) =
            ∑ J ∈ sJ.attach,
              orientSign j (J.1.1.erase j) *
                (ω.ofLp (shiftFwd x j, eraseMask J.1 j (Finset.mem_filter.mp J.2).2) -
                  ω.ofLp (x, eraseMask J.1 j (Finset.mem_filter.mp J.2).2)) *
                τ.ofLp (x, J.1) := by
          rw [← Finset.sum_subset (Finset.subset_univ sJ) (fun J _ hJ => by
            have hn : j ∉ J.1 := by simpa [sJ] using hJ
            exact dite_eq_right hn), ← Finset.sum_attach sJ]
          exact Finset.sum_congr rfl fun J _ => dite_eq_left (Finset.mem_filter.mp J.2).2
        have hR : ∑ I : Mask n k,
            (if hj : j ∉ I.1 then
              orientSign j I.1 *
                (ω.ofLp (shiftFwd x j, I) - ω.ofLp (x, I)) *
                τ.ofLp (x, insertMask I j hj)
            else 0) =
            ∑ I ∈ sI.attach,
              orientSign j I.1.1 *
                (ω.ofLp (shiftFwd x j, I.1) - ω.ofLp (x, I.1)) *
                τ.ofLp (x, insertMask I.1 j (Finset.mem_filter.mp I.2).2) := by
          rw [← Finset.sum_subset (Finset.subset_univ sI) (fun I _ hI => by
            have hm : j ∈ I.1 := by
              by_contra hn; exact hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
            exact dite_eq_right (not_not.mpr hm)), ← Finset.sum_attach sI]
          exact Finset.sum_congr rfl fun I _ => dite_eq_left (Finset.mem_filter.mp I.2).2
        rw [hL, hR]
        refine Finset.sum_bij
          (fun J _ => ⟨eraseMask J.1 j (Finset.mem_filter.mp J.2).2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j J.1.1⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun J₁ _ J₂ _ heq => by
            apply Subtype.ext
            have h := congrArg (fun I : {I // I ∈ sI} =>
              insertMask I.1 j (Finset.mem_filter.mp I.2).2) heq
            simpa only [insertMask_eraseMask] using h)
          (fun I _ =>
            ⟨⟨insertMask I.1 j (Finset.mem_filter.mp I.2).2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j I.1.1⟩⟩,
              Finset.mem_attach _ _,
              by
                apply Subtype.ext
                exact eraseMask_insertMask I.1 j (Finset.mem_filter.mp I.2).2⟩)
          (fun J _ => by
            have hj := (Finset.mem_filter.mp J.2).2
            change orientSign j (J.1.1.erase j) *
                (ω.ofLp (shiftFwd x j, eraseMask J.1 j hj) - ω.ofLp (x, eraseMask J.1 j hj)) *
                τ.ofLp (x, J.1) =
              orientSign j (eraseMask J.1 j hj).1 *
                (ω.ofLp (shiftFwd x j, eraseMask J.1 j hj) - ω.ofLp (x, eraseMask J.1 j hj)) *
                τ.ofLp (x, insertMask (eraseMask J.1 j hj) j (Finset.notMem_erase j J.1.1))
            have h1 : (eraseMask J.1 j hj).1 = J.1.1.erase j := rfl
            have h2 : insertMask (eraseMask J.1 j hj) j (Finset.notMem_erase j J.1.1) = J.1 :=
              insertMask_eraseMask J.1 j hj
            rw [h1, h2])
      calc ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1),
              (if hj : j ∈ J.1 then
                orientSign j (J.1.erase j) *
                  (ω.ofLp (shiftFwd x j, eraseMask J j hj) - ω.ofLp (x, eraseMask J j hj)) *
                  τ.ofLp (x, J)
              else 0)
          = ∑ x : TorusGrid n N, ∑ I : Mask n k,
              (if hj : j ∉ I.1 then
                orientSign j I.1 *
                  (ω.ofLp (shiftFwd x j, I) - ω.ofLp (x, I)) *
                  τ.ofLp (x, insertMask I j hj)
              else 0) := Finset.sum_congr rfl fun x _ => hmask_swap x
        _ = ∑ I : Mask n k, ∑ x : TorusGrid n N, _ := Finset.sum_comm
        _ = ∑ I : Mask n k, ∑ x : TorusGrid n N,
              (if hj : j ∉ I.1 then
                ω.ofLp (x, I) * orientSign j I.1 *
                  (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj))
              else 0) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hj : j ∉ I.1
            · simp_rw [dite_eq_left hj]
              have hshift : ∑ x : TorusGrid n N,
                  orientSign j I.1 * ω.ofLp (shiftFwd x j, I) * τ.ofLp (x, insertMask I j hj) =
                  ∑ x : TorusGrid n N,
                  orientSign j I.1 * ω.ofLp (x, I) *
                    τ.ofLp (shiftBwd x j, insertMask I j hj) :=
                Fintype.sum_equiv (shiftFwdEquiv n N j) _ _ fun x => by
                  simp [shiftFwdEquiv]
              have hL' : ∑ x : TorusGrid n N,
                  orientSign j I.1 * (ω.ofLp (shiftFwd x j, I) - ω.ofLp (x, I)) *
                    τ.ofLp (x, insertMask I j hj) =
                  (∑ x : TorusGrid n N,
                    orientSign j I.1 * ω.ofLp (shiftFwd x j, I) * τ.ofLp (x, insertMask I j hj)) -
                  (∑ x : TorusGrid n N,
                    orientSign j I.1 * ω.ofLp (x, I) * τ.ofLp (x, insertMask I j hj)) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun x _ => by ring
              have hR' : ∑ x : TorusGrid n N,
                  ω.ofLp (x, I) * orientSign j I.1 *
                    (τ.ofLp (shiftBwd x j, insertMask I j hj) - τ.ofLp (x, insertMask I j hj)) =
                  (∑ x : TorusGrid n N,
                    orientSign j I.1 * ω.ofLp (x, I) * τ.ofLp (shiftBwd x j, insertMask I j hj)) -
                  (∑ x : TorusGrid n N,
                    orientSign j I.1 * ω.ofLp (x, I) * τ.ofLp (x, insertMask I j hj)) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun x _ => by ring
              rw [hL', hR', hshift]
            · simp [hj]
        _ = ∑ x : TorusGrid n N, ∑ I : Mask n k, _ := Finset.sum_comm
    calc ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1),
            τ.ofLp (x, J) * (torusD n N k ω).ofLp (x, J)
        = ∑ x : TorusGrid n N, ∑ J : Mask n (k + 1),
            (torusD n N k ω).ofLp (x, J) * τ.ofLp (x, J) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun J _ => mul_comm _ _
      _ = _ := hlhs
      _ = _ := Finset.sum_congr rfl fun j _ => hstep j
      _ = _ := hrhs.symm
      _ = ∑ x : TorusGrid n N, ∑ I : Mask n k, g.ofLp (x, I) * ω.ofLp (x, I) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun I _ => mul_comm _ _
  exact congrArg (fun u : TorusCochain n N k => u.ofLp (x, I)) heq

/-! ### Scalar discrete Laplacian and Bochner identity on `ℤ_N^n` -/

/-- Scalar discrete Laplacian `(Δ_0 f)(x) = ∑ j, (2 f(x) - f(x + e_j) - f(x - e_j))`. -/
def scalarLaplacian {n N : ℕ} (f : TorusGrid n N → ℝ) (x : TorusGrid n N) : ℝ :=
  ∑ j : Fin n, (2 * f x - f (shiftFwd x j) - f (shiftBwd x j))

/-- Complex scalar discrete Laplacian for DFT diagonalization. -/
def scalarLaplacianC {n N : ℕ} (f : TorusGrid n N → ℂ) (x : TorusGrid n N) : ℂ :=
  ∑ j : Fin n, (2 * f x - f (shiftFwd x j) - f (shiftBwd x j))

/-- `lapDown` formula on `TorusCochain n N (k + 1)`. -/
theorem torusLapDown_apply (n N k : ℕ) [NeZero N] (ω : TorusCochain n N (k + 1))
    (x : TorusGrid n N) (J : Mask n (k + 1)) :
    (torusD n N k ((torusD n N k).adjoint ω)).ofLp (x, J) =
      (∑ j : Fin n, if j ∈ J.1 then
        2 * ω.ofLp (x, J) - ω.ofLp (shiftFwd x j, J) - ω.ofLp (shiftBwd x j, J) else 0) +
      (∑ j : Fin n, ∑ i : Fin n,
        if h : j ∈ J.1 ∧ i ∉ J.1 then
          orientSign j (J.1.erase j) * orientSign i (J.1.erase j) *
            (ω.ofLp (shiftBwd (shiftFwd x j) i, insertMask (eraseMask J j h.1) i
              (fun hc => h.2 (Finset.mem_of_mem_erase hc))) -
             ω.ofLp (shiftFwd x j, insertMask (eraseMask J j h.1) i
              (fun hc => h.2 (Finset.mem_of_mem_erase hc))) -
             ω.ofLp (shiftBwd x i, insertMask (eraseMask J j h.1) i
              (fun hc => h.2 (Finset.mem_of_mem_erase hc))) +
             ω.ofLp (x, insertMask (eraseMask J j h.1) i
              (fun hc => h.2 (Finset.mem_of_mem_erase hc))))
        else 0) := by
  rw [torusD_apply_univ]
  have hexp : ∀ j : Fin n,
      (if hj : j ∈ J.1 then
        orientSign j (J.1.erase j) *
          (((torusD n N k).adjoint ω).ofLp (shiftFwd x j, eraseMask J j hj) -
            ((torusD n N k).adjoint ω).ofLp (x, eraseMask J j hj))
      else 0) =
      (if j ∈ J.1 then
        2 * ω.ofLp (x, J) - ω.ofLp (shiftFwd x j, J) - ω.ofLp (shiftBwd x j, J) else 0) +
      ∑ i : Fin n,
        if h : j ∈ J.1 ∧ i ∉ J.1 then
          orientSign j (J.1.erase j) * orientSign i (J.1.erase j) *
            (ω.ofLp (shiftBwd (shiftFwd x j) i, insertMask (eraseMask J j h.1) i
              (fun hc => h.2 (Finset.mem_of_mem_erase hc))) -
             ω.ofLp (shiftFwd x j, insertMask (eraseMask J j h.1) i
              (fun hc => h.2 (Finset.mem_of_mem_erase hc))) -
             ω.ofLp (shiftBwd x i, insertMask (eraseMask J j h.1) i
              (fun hc => h.2 (Finset.mem_of_mem_erase hc))) +
             ω.ofLp (x, insertMask (eraseMask J j h.1) i
              (fun hc => h.2 (Finset.mem_of_mem_erase hc))))
        else 0 := fun j => by
    by_cases hj : j ∈ J.1
    · rw [dite_eq_left hj, ite_eq_left hj, torusD_adjoint_apply, torusD_adjoint_apply,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hsplit : ∀ i : Fin n,
          orientSign j (J.1.erase j) *
            ((if hi : i ∉ (eraseMask J j hj).1 then
              orientSign i (eraseMask J j hj).1 *
                (ω.ofLp (shiftBwd (shiftFwd x j) i, insertMask (eraseMask J j hj) i hi) -
                  ω.ofLp (shiftFwd x j, insertMask (eraseMask J j hj) i hi))
            else 0) -
            (if hi : i ∉ (eraseMask J j hj).1 then
              orientSign i (eraseMask J j hj).1 *
                (ω.ofLp (shiftBwd x i, insertMask (eraseMask J j hj) i hi) -
                  ω.ofLp (x, insertMask (eraseMask J j hj) i hi))
            else 0)) =
          (if i = j then
            2 * ω.ofLp (x, J) - ω.ofLp (shiftFwd x j, J) - ω.ofLp (shiftBwd x j, J)
          else 0) +
          (if h : j ∈ J.1 ∧ i ∉ J.1 then
            orientSign j (J.1.erase j) * orientSign i (J.1.erase j) *
              (ω.ofLp (shiftBwd (shiftFwd x j) i, insertMask (eraseMask J j h.1) i
                (fun hc => h.2 (Finset.mem_of_mem_erase hc))) -
               ω.ofLp (shiftFwd x j, insertMask (eraseMask J j h.1) i
                (fun hc => h.2 (Finset.mem_of_mem_erase hc))) -
               ω.ofLp (shiftBwd x i, insertMask (eraseMask J j h.1) i
                (fun hc => h.2 (Finset.mem_of_mem_erase hc))) +
               ω.ofLp (x, insertMask (eraseMask J j h.1) i
                (fun hc => h.2 (Finset.mem_of_mem_erase hc))))
          else 0) := fun i => by
        by_cases hij : i = j
        · subst hij
          have hi : i ∉ (eraseMask J i hj).1 := Finset.notMem_erase i J.1
          rw [dite_eq_left hi, dite_eq_left hi, ite_eq_left rfl,
            dite_eq_right (fun h => h.2 hj), add_zero, insertMask_eraseMask, shiftBwd_shiftFwd]
          dsimp only [eraseMask]
          have hs := orientSign_sq i (J.1.erase i)
          linear_combination
            (2 * ω.ofLp (x, J) - ω.ofLp (shiftFwd x i, J) - ω.ofLp (shiftBwd x i, J)) * hs
        · rw [ite_eq_right hij, zero_add]
          by_cases hiJ : i ∈ J.1
          · have hi : i ∈ (eraseMask J j hj).1 := Finset.mem_erase.mpr ⟨hij, hiJ⟩
            rw [dite_eq_right (not_not.mpr hi), dite_eq_right (not_not.mpr hi),
              dite_eq_right (fun h => h.2 hiJ)]
            ring
          · have hi : i ∉ (eraseMask J j hj).1 := fun hc => hiJ (Finset.mem_of_mem_erase hc)
            rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left ⟨hj, hiJ⟩]
            dsimp only [eraseMask]
            ring
      calc ∑ i : Fin n, _
          = ∑ i : Fin n, ((if i = j then _ else 0) + (if h : j ∈ J.1 ∧ i ∉ J.1 then _ else 0)) :=
            Finset.sum_congr rfl fun i _ => hsplit i
        _ = (∑ i : Fin n, if i = j then _ else 0) + _ := Finset.sum_add_distrib
        _ = _ := by simp
    · rw [dite_eq_right hj, ite_eq_right hj, zero_add]
      symm; exact Finset.sum_eq_zero fun i _ => dite_eq_right (fun h => hj h.1)
  calc ∑ j : Fin n, _
      = ∑ j : Fin n, ((if j ∈ J.1 then _ else 0) + ∑ i : Fin n, _) :=
        Finset.sum_congr rfl fun j _ => hexp j
    _ = _ := Finset.sum_add_distrib

/-- `lapUp` formula on `TorusCochain n N k`. -/
theorem torusLapUp_apply (n N k : ℕ) [NeZero N] (ω : TorusCochain n N k)
    (x : TorusGrid n N) (I : Mask n k) :
    ((torusD n N k).adjoint (torusD n N k ω)).ofLp (x, I) =
      (∑ i : Fin n, if i ∉ I.1 then
        2 * ω.ofLp (x, I) - ω.ofLp (shiftFwd x i, I) - ω.ofLp (shiftBwd x i, I) else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if h : i ∉ I.1 ∧ j ∈ I.1 then
          orientSign i I.1 * orientSign j (insert i (I.1.erase j)) *
            (ω.ofLp (shiftFwd (shiftBwd x i) j, eraseMask (insertMask I i h.1) j
              (Finset.mem_insert_of_mem h.2)) -
             ω.ofLp (shiftBwd x i, eraseMask (insertMask I i h.1) j
              (Finset.mem_insert_of_mem h.2)) -
             ω.ofLp (shiftFwd x j, eraseMask (insertMask I i h.1) j
              (Finset.mem_insert_of_mem h.2)) +
             ω.ofLp (x, eraseMask (insertMask I i h.1) j
              (Finset.mem_insert_of_mem h.2)))
        else 0) := by
  rw [torusD_adjoint_apply]
  have hexp : ∀ i : Fin n,
      (if hi : i ∉ I.1 then
        orientSign i I.1 *
          ((torusD n N k ω).ofLp (shiftBwd x i, insertMask I i hi) -
            (torusD n N k ω).ofLp (x, insertMask I i hi))
      else 0) =
      (if i ∉ I.1 then
        2 * ω.ofLp (x, I) - ω.ofLp (shiftFwd x i, I) - ω.ofLp (shiftBwd x i, I) else 0) +
      ∑ j : Fin n,
        if h : i ∉ I.1 ∧ j ∈ I.1 then
          orientSign i I.1 * orientSign j (insert i (I.1.erase j)) *
            (ω.ofLp (shiftFwd (shiftBwd x i) j, eraseMask (insertMask I i h.1) j
              (Finset.mem_insert_of_mem h.2)) -
             ω.ofLp (shiftBwd x i, eraseMask (insertMask I i h.1) j
              (Finset.mem_insert_of_mem h.2)) -
             ω.ofLp (shiftFwd x j, eraseMask (insertMask I i h.1) j
              (Finset.mem_insert_of_mem h.2)) +
             ω.ofLp (x, eraseMask (insertMask I i h.1) j
              (Finset.mem_insert_of_mem h.2)))
        else 0 := fun i => by
    by_cases hi : i ∉ I.1
    · rw [dite_eq_left hi, ite_eq_left hi, torusD_apply_univ, torusD_apply_univ,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hsplit : ∀ j : Fin n,
          orientSign i I.1 *
            ((if hj : j ∈ (insertMask I i hi).1 then
              orientSign j ((insertMask I i hi).1.erase j) *
                (ω.ofLp (shiftFwd (shiftBwd x i) j, eraseMask (insertMask I i hi) j hj) -
                  ω.ofLp (shiftBwd x i, eraseMask (insertMask I i hi) j hj))
            else 0) -
            (if hj : j ∈ (insertMask I i hi).1 then
              orientSign j ((insertMask I i hi).1.erase j) *
                (ω.ofLp (shiftFwd x j, eraseMask (insertMask I i hi) j hj) -
                  ω.ofLp (x, eraseMask (insertMask I i hi) j hj))
            else 0)) =
          (if j = i then
            2 * ω.ofLp (x, I) - ω.ofLp (shiftFwd x i, I) - ω.ofLp (shiftBwd x i, I)
          else 0) +
          (if h : i ∉ I.1 ∧ j ∈ I.1 then
            orientSign i I.1 * orientSign j (insert i (I.1.erase j)) *
              (ω.ofLp (shiftFwd (shiftBwd x i) j, eraseMask (insertMask I i h.1) j
                (Finset.mem_insert_of_mem h.2)) -
               ω.ofLp (shiftBwd x i, eraseMask (insertMask I i h.1) j
                (Finset.mem_insert_of_mem h.2)) -
               ω.ofLp (shiftFwd x j, eraseMask (insertMask I i h.1) j
                (Finset.mem_insert_of_mem h.2)) +
               ω.ofLp (x, eraseMask (insertMask I i h.1) j
                (Finset.mem_insert_of_mem h.2)))
          else 0) := fun j => by
        by_cases hji : j = i
        · subst hji
          have hj : j ∈ (insertMask I j hi).1 := Finset.mem_insert_self j I.1
          rw [dite_eq_left hj, dite_eq_left hj, ite_eq_left rfl,
            dite_eq_right (fun h => hi h.2), add_zero, eraseMask_insertMask, shiftFwd_shiftBwd]
          have hIer : (insertMask I j hi).1.erase j = I.1 := Finset.erase_insert hi
          rw [hIer]
          have hs := orientSign_sq j I.1
          linear_combination
            (2 * ω.ofLp (x, I) - ω.ofLp (shiftFwd x j, I) - ω.ofLp (shiftBwd x j, I)) * hs
        · rw [ite_eq_right hji, zero_add]
          by_cases hjI : j ∈ I.1
          · have hj : j ∈ (insertMask I i hi).1 := Finset.mem_insert_of_mem hjI
            rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left ⟨hi, hjI⟩]
            have her : (insertMask I i hi).1.erase j = insert i (I.1.erase j) := by
              change (insert i I.1).erase j = insert i (I.1.erase j)
              rw [Finset.erase_insert_of_ne (Ne.symm hji)]
            rw [her]; ring
          · have hj : j ∉ (insertMask I i hi).1 := by
              change j ∉ insert i I.1; simp [hji, hjI]
            rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right (fun h => hjI h.2)]; ring
      calc ∑ j : Fin n, _
          = ∑ j : Fin n, ((if j = i then _ else 0) + (if h : i ∉ I.1 ∧ j ∈ I.1 then _ else 0)) :=
            Finset.sum_congr rfl fun j _ => hsplit j
        _ = (∑ j : Fin n, if j = i then _ else 0) + _ := Finset.sum_add_distrib
        _ = _ := by simp
    · rw [dite_eq_right hi, ite_eq_right hi, zero_add]
      symm; exact Finset.sum_eq_zero fun j _ => dite_eq_right (fun h => hi h.1)
  calc ∑ i : Fin n, _
      = ∑ i : Fin n, ((if i ∉ I.1 then _ else 0) + ∑ j : Fin n, _) :=
        Finset.sum_congr rfl fun i _ => hexp i
    _ = _ := Finset.sum_add_distrib

/-- **Discrete Bochner–Weitzenböck identity on `ℤ_N^n`**: the Hodge Laplacian at every degree `k`
acts componentwise as the scalar discrete Laplacian! -/
theorem torusLaplacian_apply (n N : ℕ) [NeZero N] (k : Fin (n + 1))
    (ω : TorusCochain n N k.1) (x : TorusGrid n N) (I : Mask n k.1) :
    ((torusComplex n N).laplacian k ω).ofLp (x, I) =
      scalarLaplacian (fun y => ω.ofLp (y, I)) x := by
  have hdiag : ∀ (a : Fin n → ℝ),
      (∑ j : Fin n, if j ∈ I.1 then a j else 0) +
      (∑ j : Fin n, if j ∉ I.1 then a j else 0) = ∑ j : Fin n, a j := fun a => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ I.1 <;> simp [hj]
  change ((torusComplex n N).lapDown k ω).ofLp (x, I) +
    ((torusComplex n N).lapUp k ω).ofLp (x, I) = _
  rcases k with ⟨m, hm⟩
  cases m with
  | zero =>
    have hdn0 : ((torusComplex n N).lapDown ⟨0, hm⟩ ω).ofLp (x, I) = 0 := by
      change ((torusComplex n N).lapDown 0 ω).ofLp (x, I) = 0
      simp only [FiniteCochainComplex.lapDown, FiniteCochainComplex.dIn_zero]
      rfl
    rw [hdn0, zero_add]
    by_cases hn : 0 < n
    · have hup_eq : ((torusComplex n N).lapUp ⟨0, hm⟩ ω).ofLp (x, I) =
          ((torusD n N 0).adjoint (torusD n N 0 ω)).ofLp (x, I) :=
        congrArg (fun u : TorusCochain n N 0 => u.ofLp (x, I))
          (FiniteCochainComplex.lapUp_castSucc (torusComplex n N) ⟨0, hn⟩ ω)
      rw [hup_eq, torusLapUp_apply]
      have hnot : ∀ i : Fin n, i ∉ I.1 := fun i hi => by
        have hcard : I.1.card = 0 := (Finset.mem_powersetCard.mp I.2).2
        rw [Finset.card_eq_zero.mp hcard] at hi; exact Finset.notMem_empty i hi
      simp [hnot, scalarLaplacian]
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      have hup0 : ((torusComplex 0 N).lapUp ⟨0, hm⟩ ω).ofLp (x, I) = 0 :=
        congrArg (fun u : TorusCochain 0 N 0 => u.ofLp (x, I))
          ((torusComplex 0 N).lapUp_last ω)
      rw [hup0]
      simp [scalarLaplacian]
  | succ k' =>
    have hdn_eq : ((torusComplex n N).lapDown ⟨k' + 1, hm⟩ ω).ofLp (x, I) =
        (torusD n N k' ((torusD n N k').adjoint ω)).ofLp (x, I) := by
      change (((torusComplex n N).dIn (⟨k', by omega⟩ : Fin n).succ)
        (((torusComplex n N).dIn (⟨k', by omega⟩ : Fin n).succ).adjoint ω)).ofLp (x, I) = _
      rw [FiniteCochainComplex.dIn_succ]
      rfl
    by_cases hkn : k' + 1 < n
    · have hup_eq : ((torusComplex n N).lapUp ⟨k' + 1, hm⟩ ω).ofLp (x, I) =
          ((torusD n N (k' + 1)).adjoint (torusD n N (k' + 1) ω)).ofLp (x, I) :=
        congrArg (fun u : TorusCochain n N (k' + 1) => u.ofLp (x, I))
          (FiniteCochainComplex.lapUp_castSucc (torusComplex n N) ⟨k' + 1, hkn⟩ ω)
      rw [hdn_eq, hup_eq, torusLapDown_apply, torusLapUp_apply]
      have hcross :
          (∑ j : Fin n, ∑ i : Fin n,
            if h : j ∈ I.1 ∧ i ∉ I.1 then
              orientSign j (I.1.erase j) * orientSign i (I.1.erase j) *
                (ω.ofLp (shiftBwd (shiftFwd x j) i, insertMask (eraseMask I j h.1) i
                  (fun hc => h.2 (Finset.mem_of_mem_erase hc))) -
                 ω.ofLp (shiftFwd x j, insertMask (eraseMask I j h.1) i
                  (fun hc => h.2 (Finset.mem_of_mem_erase hc))) -
                 ω.ofLp (shiftBwd x i, insertMask (eraseMask I j h.1) i
                  (fun hc => h.2 (Finset.mem_of_mem_erase hc))) +
                 ω.ofLp (x, insertMask (eraseMask I j h.1) i
                  (fun hc => h.2 (Finset.mem_of_mem_erase hc))))
            else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
            if h : i ∉ I.1 ∧ j ∈ I.1 then
              orientSign i I.1 * orientSign j (insert i (I.1.erase j)) *
                (ω.ofLp (shiftFwd (shiftBwd x i) j, eraseMask (insertMask I i h.1) j
                  (Finset.mem_insert_of_mem h.2)) -
                 ω.ofLp (shiftBwd x i, eraseMask (insertMask I i h.1) j
                  (Finset.mem_insert_of_mem h.2)) -
                 ω.ofLp (shiftFwd x j, eraseMask (insertMask I i h.1) j
                  (Finset.mem_insert_of_mem h.2)) +
                 ω.ofLp (x, eraseMask (insertMask I i h.1) j
                  (Finset.mem_insert_of_mem h.2)))
            else 0) = 0 := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun i j => if h : i ∉ I.1 ∧ j ∈ I.1 then _ else 0)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h : j ∈ I.1 ∧ i ∉ I.1
        · rcases h with ⟨hj, hi⟩
          rw [dite_eq_left ⟨hj, hi⟩, dite_eq_left ⟨hi, hj⟩]
          have hne : j ≠ i := fun heq => hi (heq ▸ hj)
          let S := I.1.erase j
          have hI_eq : I.1 = insert j S := (Finset.insert_erase hj).symm
          have hiS : i ∉ S := fun hc => hi (Finset.mem_of_mem_erase hc)
          have hjS : j ∉ S := Finset.notMem_erase j I.1
          have hmask : eraseMask (insertMask I i hi) j (Finset.mem_insert_of_mem hj) =
              insertMask (eraseMask I j hj) i hiS := by
            apply Subtype.ext
            change (insert i I.1).erase j = insert i (I.1.erase j)
            rw [Finset.erase_insert_of_ne hne.symm]
          have hsgn := orientSign_bochner_cancel hne.symm hiS hjS
          have hsh : shiftFwd (shiftBwd x i) j = shiftBwd (shiftFwd x j) i :=
            (shiftFwd_shiftBwd_comm x hne).symm
          rw [hmask, hsh]
          have hI_sgn : orientSign i I.1 = orientSign i (insert j S) :=
            congrArg (orientSign i) hI_eq
          rw [hI_sgn]
          set W :=
            ω.ofLp (shiftBwd (shiftFwd x j) i, insertMask (eraseMask I j hj) i hiS) -
            ω.ofLp (shiftFwd x j, insertMask (eraseMask I j hj) i hiS) -
            ω.ofLp (shiftBwd x i, insertMask (eraseMask I j hj) i hiS) +
            ω.ofLp (x, insertMask (eraseMask I j hj) i hiS)
          linear_combination W * hsgn
        · have h' : ¬ (i ∉ I.1 ∧ j ∈ I.1) := fun ⟨hi, hj⟩ => h ⟨hj, hi⟩
          rw [dite_eq_right h, dite_eq_right h', add_zero]
      have hrearr : ∀ a b c d : ℝ, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ => by ring
      rw [hrearr, hcross, add_zero, hdiag]
      rfl
    · have hk_last : (⟨k' + 1, hm⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
      have hup0 : ((torusComplex n N).lapUp ⟨k' + 1, hm⟩ ω).ofLp (x, I) = 0 := by
        have h : ∀ (r : Fin (n + 1)) (hr : r = Fin.last n)
            (v : (torusComplex n N).C r),
            ((torusComplex n N).lapUp r v) = 0 := by
          intro r hr v; subst hr; exact (torusComplex n N).lapUp_last v
        rw [h ⟨k' + 1, hm⟩ hk_last ω]; rfl
      rw [hdn_eq, hup0, add_zero, torusLapDown_apply]
      have hfull : ∀ i : Fin n, i ∈ I.1 := fun i => by
        by_contra hi
        have hcard : I.1.card = n := by
          have hc : I.1.card = k' + 1 := (Finset.mem_powersetCard.mp I.2).2
          omega
        have hlt : I.1.card < (Finset.univ : Finset (Fin n)).card :=
          Finset.card_lt_card
            (Finset.ssubset_univ_iff.mpr fun h => hi (by rw [h]; exact Finset.mem_univ i))
        simp [hcard] at hlt
      simp [hfull, scalarLaplacian]

/-! ### Multidimensional DFT bridged to `ZMod.dft` and exact spectrum -/

/-- Multiplicative character `χ_m(x) = ∏ j, exp(2π i x_j m_j / N)` on `ℤ_N^n`. -/
def torusChar {n N : ℕ} [NeZero N] (m x : TorusGrid n N) : ℂ :=
  ∏ j : Fin n, ZMod.stdAddChar (x j * m j)

/-- Multidimensional discrete Fourier transform on `ℤ_N^n`. -/
def dftMulti {n N : ℕ} [NeZero N] (Φ : TorusGrid n N → ℂ) (m : TorusGrid n N) : ℂ :=
  ∑ x : TorusGrid n N, (∏ j : Fin n, ZMod.stdAddChar (-(x j * m j))) * Φ x

/-- Compatibility with Mathlib's 1D `ZMod.dft` at `n = 1`. -/
theorem dftMulti_one_eq_zmod_dft (N : ℕ) [NeZero N] (Φ : ZMod N → ℂ) (m : ZMod N) :
    dftMulti (fun x : TorusGrid 1 N => Φ (x 0)) (fun _ => m) = ZMod.dft Φ m := by
  rw [dftMulti, ZMod.dft_apply]
  refine Fintype.sum_equiv
    { toFun := fun x : TorusGrid 1 N => x 0
      invFun := fun a : ZMod N => fun _ => a
      left_inv := fun x => by ext j; fin_cases j; rfl
      right_inv := fun _ => rfl } _ _ fun x => ?_
  simp [smul_eq_mul]

/-- Character orthogonality sum `∑ x : ℤ_N^n, ∏ j, stdAddChar (t j * x j)`. -/
theorem sum_torusChar_eq {n N : ℕ} [NeZero N] (t : TorusGrid n N) :
    ∑ x : TorusGrid n N, (∏ j : Fin n, ZMod.stdAddChar (t j * x j)) =
      if t = 0 then (N : ℂ) ^ n else 0 := by
  have hprod : ∑ x : TorusGrid n N, (∏ j : Fin n, ZMod.stdAddChar (t j * x j)) =
      ∏ j : Fin n, ∑ a : ZMod N, ZMod.stdAddChar (t j * a) := by
    rw [Fintype.prod_sum]
  rw [hprod]
  have h1 : ∀ a : ZMod N, ∑ i : ZMod N, ZMod.stdAddChar (a * i) = if a = 0 then (N : ℂ) else 0 :=
    fun a => by
      split_ifs with ha
      · simp [ha]
      · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ha)
  simp_rw [h1]
  by_cases ht : t = 0
  · subst ht; simp
  · rw [ite_eq_right ht]
    have hex : ∃ j : Fin n, t j ≠ 0 := by
      by_contra hall; push Not at hall; exact ht (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Multidimensional DFT inversion formula on `ℤ_N^n`. -/
theorem dftMulti_inv {n N : ℕ} [NeZero N] (Φ : TorusGrid n N → ℂ) (y : TorusGrid n N) :
    (N : ℂ) ^ n * Φ y =
      ∑ m : TorusGrid n N, torusChar m y * dftMulti Φ m := by
  have hexp : ∑ m : TorusGrid n N, torusChar m y * dftMulti Φ m =
      ∑ x : TorusGrid n N,
        (∑ m : TorusGrid n N, ∏ j : Fin n, ZMod.stdAddChar ((y j - x j) * m j)) * Φ x := by
    calc ∑ m : TorusGrid n N, torusChar m y * dftMulti Φ m
        = ∑ m : TorusGrid n N, ∑ x : TorusGrid n N,
            (∏ j : Fin n, ZMod.stdAddChar ((y j - x j) * m j)) * Φ x := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [dftMulti, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_assoc]; congr 1
          rw [torusChar, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← AddChar.map_add_eq_mul]
          congr 1; ring
      _ = ∑ x : TorusGrid n N, ∑ m : TorusGrid n N, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  rw [hexp]
  have hdelta : ∀ x : TorusGrid n N,
      (∑ m : TorusGrid n N, ∏ j : Fin n, ZMod.stdAddChar ((y j - x j) * m j)) =
      if y = x then (N : ℂ) ^ n else 0 := fun x => by
    rw [sum_torusChar_eq]
    by_cases hyx : y = x
    · subst hyx; simp only [sub_self, ite_true]
      exact ite_eq_left rfl
    · have hne : (fun j => y j - x j) ≠ 0 := fun h =>
        hyx (funext fun j => sub_eq_zero.mp (congrFun h j))
      rw [ite_eq_right hne, ite_eq_right hyx]
  simp_rw [hdelta]
  simp

/-- Exact discrete `n`-torus eigenvalue `λ_m = 4 * ∑ j, sin²(π * m_j / N)`. -/
def torusEig {n : ℕ} (N : ℕ) (m : TorusGrid n N) : ℝ :=
  4 * ∑ j : Fin n, (Real.sin (Real.pi * (m j).val / N)) ^ 2

/-- Fundamental character-symbol identity:
`2 - exp(2πi a/N) - exp(-2πi a/N) = 4 sin²(π a/N)`. -/
theorem two_sub_stdAddChar_add_neg {N : ℕ} [NeZero N] (a : ZMod N) :
    (2 : ℂ) - ZMod.stdAddChar a - ZMod.stdAddChar (-a) =
      ((4 * (Real.sin (Real.pi * a.val / N)) ^ 2 : ℝ) : ℂ) := by
  have hchar : ZMod.stdAddChar a =
      Complex.exp (↑(2 * Real.pi * a.val / N) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1; push_cast; ring
  have hneg : ZMod.stdAddChar (-a) =
      Complex.exp (-(↑(2 * Real.pi * a.val / N) * Complex.I)) := by
    have hmul : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hchar] at hmul
    have hinv : ZMod.stdAddChar (-a) = (Complex.exp (↑(2 * Real.pi * a.val / N) * Complex.I))⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    rw [hinv, Complex.exp_neg]
  rw [hchar, hneg]
  have hcos : Complex.exp (↑(2 * Real.pi * a.val / N) * Complex.I) +
      Complex.exp (-(↑(2 * Real.pi * a.val / N) * Complex.I)) =
      2 * (Real.cos (2 * Real.pi * a.val / N) : ℂ) := by
    rw [show -(↑(2 * Real.pi * a.val / N) * Complex.I) =
      ↑(-(2 * Real.pi * a.val / N)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h1 : (2 : ℂ) - Complex.exp (↑(2 * Real.pi * a.val / N) * Complex.I) -
      Complex.exp (-(↑(2 * Real.pi * a.val / N) * Complex.I)) =
      ((2 - 2 * Real.cos (2 * Real.pi * a.val / N) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -hcos
  rw [h1]
  congr 1
  have hdouble : 2 * Real.pi * a.val / N = 2 * (Real.pi * a.val / N) := by ring
  rw [hdouble, Real.cos_two_mul,
    show 2 - 2 * (2 * Real.cos (Real.pi * a.val / N) ^ 2 - 1) =
      4 * (1 - Real.cos (Real.pi * a.val / N) ^ 2) by ring, ← Real.sin_sq]

/-- Action of `scalarLaplacianC` on a torus character `torusChar m`. -/
theorem scalarLaplacianC_torusChar {n N : ℕ} [NeZero N] (m x : TorusGrid n N) :
    scalarLaplacianC (torusChar m) x = (torusEig N m : ℂ) * torusChar m x := by
  rw [scalarLaplacianC, torusEig]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfwd : torusChar m (shiftFwd x j) = ZMod.stdAddChar (m j) * torusChar m x := by
    rw [torusChar, torusChar, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hrest : ∏ i ∈ Finset.univ.erase j, ZMod.stdAddChar (shiftFwd x j i * m i) =
        ∏ i ∈ Finset.univ.erase j, ZMod.stdAddChar (x i * m i) :=
      Finset.prod_congr rfl fun i hi => by
        simp [shiftFwd, (Finset.mem_erase.mp hi).1]
    rw [hrest, show shiftFwd x j j = x j + 1 by simp [shiftFwd], add_mul, one_mul,
      AddChar.map_add_eq_mul]
    ring
  have hbwd : torusChar m (shiftBwd x j) = ZMod.stdAddChar (-m j) * torusChar m x := by
    rw [torusChar, torusChar, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hrest : ∏ i ∈ Finset.univ.erase j, ZMod.stdAddChar (shiftBwd x j i * m i) =
        ∏ i ∈ Finset.univ.erase j, ZMod.stdAddChar (x i * m i) :=
      Finset.prod_congr rfl fun i hi => by
        simp [shiftBwd, (Finset.mem_erase.mp hi).1]
    rw [hrest, show shiftBwd x j j = x j - 1 by simp [shiftBwd], sub_mul, one_mul,
      sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [hfwd, hbwd]
  have hsym := two_sub_stdAddChar_add_neg (m j)
  push_cast at hsym
  linear_combination hsym * torusChar m x

/-- DFT diagonalization: `dftMulti (Δ_0 Φ) m = torusEig N m * dftMulti Φ m`. -/
theorem dftMulti_scalarLaplacian {n N : ℕ} [NeZero N] (Φ : TorusGrid n N → ℂ)
    (m : TorusGrid n N) :
    dftMulti (scalarLaplacianC Φ) m = (torusEig N m : ℂ) * dftMulti Φ m := by
  have hswap : ∀ j : Fin n,
      ∑ x : TorusGrid n N,
        (∏ r : Fin n, ZMod.stdAddChar (-(x r * m r))) *
          (2 * Φ x - Φ (shiftFwd x j) - Φ (shiftBwd x j)) =
      (2 - ZMod.stdAddChar (m j) - ZMod.stdAddChar (-m j)) * dftMulti Φ m := fun j => by
    have hf : ∑ x : TorusGrid n N,
        (∏ r : Fin n, ZMod.stdAddChar (-(x r * m r))) * Φ (shiftFwd x j) =
        ZMod.stdAddChar (m j) * dftMulti Φ m := by
      rw [dftMulti, Finset.mul_sum]
      refine Fintype.sum_equiv (shiftFwdEquiv n N j) _ _ fun x => ?_
      change (∏ r, ZMod.stdAddChar (-(x r * m r))) * Φ (shiftFwd x j) =
        ZMod.stdAddChar (m j) *
          ((∏ r, ZMod.stdAddChar (-(shiftFwd x j r * m r))) * Φ (shiftFwd x j))
      rw [← mul_assoc]; congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hrest : ∏ r ∈ Finset.univ.erase j, ZMod.stdAddChar (-(shiftFwd x j r * m r)) =
          ∏ r ∈ Finset.univ.erase j, ZMod.stdAddChar (-(x r * m r)) :=
        Finset.prod_congr rfl fun r hr => by simp [shiftFwd, (Finset.mem_erase.mp hr).1]
      rw [hrest, show shiftFwd x j j = x j + 1 by simp [shiftFwd], add_mul, one_mul, neg_add,
        AddChar.map_add_eq_mul, ← mul_assoc, ← mul_assoc,
        show ZMod.stdAddChar (m j) * ZMod.stdAddChar (-(x j * m j)) * ZMod.stdAddChar (-m j) =
          ZMod.stdAddChar (-(x j * m j)) by
            rw [mul_right_comm, ← AddChar.map_add_eq_mul, add_neg_cancel,
              AddChar.map_zero_eq_one, one_mul]]
    have hb : ∑ x : TorusGrid n N,
        (∏ r : Fin n, ZMod.stdAddChar (-(x r * m r))) * Φ (shiftBwd x j) =
        ZMod.stdAddChar (-m j) * dftMulti Φ m := by
      rw [dftMulti, Finset.mul_sum]
      refine Fintype.sum_equiv (shiftFwdEquiv n N j).symm _ _ fun x => ?_
      change (∏ r, ZMod.stdAddChar (-(x r * m r))) * Φ (shiftBwd x j) =
        ZMod.stdAddChar (-m j) *
          ((∏ r, ZMod.stdAddChar (-(shiftBwd x j r * m r))) * Φ (shiftBwd x j))
      rw [← mul_assoc]; congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hrest : ∏ r ∈ Finset.univ.erase j, ZMod.stdAddChar (-(shiftBwd x j r * m r)) =
          ∏ r ∈ Finset.univ.erase j, ZMod.stdAddChar (-(x r * m r)) :=
        Finset.prod_congr rfl fun r hr => by simp [shiftBwd, (Finset.mem_erase.mp hr).1]
      rw [hrest, show shiftBwd x j j = x j - 1 by simp [shiftBwd], sub_mul, one_mul, neg_sub,
        sub_eq_add_neg, AddChar.map_add_eq_mul, ← mul_assoc, ← mul_assoc,
        show ZMod.stdAddChar (-m j) * ZMod.stdAddChar (m j) * ZMod.stdAddChar (-(x j * m j)) =
          ZMod.stdAddChar (-(x j * m j)) by
            rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]]
    have hexp : ∑ x : TorusGrid n N,
        (∏ r : Fin n, ZMod.stdAddChar (-(x r * m r))) *
          (2 * Φ x - Φ (shiftFwd x j) - Φ (shiftBwd x j)) =
        2 * dftMulti Φ m -
        (∑ x, (∏ r, ZMod.stdAddChar (-(x r * m r))) * Φ (shiftFwd x j)) -
        (∑ x, (∏ r, ZMod.stdAddChar (-(x r * m r))) * Φ (shiftBwd x j)) := by
      rw [dftMulti, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, hf, hb]; ring
  calc dftMulti (scalarLaplacianC Φ) m
      = ∑ x : TorusGrid n N, ∑ j : Fin n,
          (∏ r : Fin n, ZMod.stdAddChar (-(x r * m r))) *
            (2 * Φ x - Φ (shiftFwd x j) - Φ (shiftBwd x j)) := by
        rw [dftMulti]
        exact Finset.sum_congr rfl fun x _ => by rw [scalarLaplacianC, Finset.mul_sum]
    _ = ∑ j : Fin n, ∑ x : TorusGrid n N, _ := Finset.sum_comm
    _ = ∑ j : Fin n, (2 - ZMod.stdAddChar (m j) - ZMod.stdAddChar (-m j)) * dftMulti Φ m :=
        Finset.sum_congr rfl fun j _ => hswap j
    _ = (∑ j : Fin n, ((4 * (Real.sin (Real.pi * (m j).val / N)) ^ 2 : ℝ) : ℂ)) * dftMulti Φ m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [two_sub_stdAddChar_add_neg]
    _ = (torusEig N m : ℂ) * dftMulti Φ m := by
        rw [torusEig, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
        conv_lhs => rw [Finset.sum_mul]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring

/-- Real cosine-mode eigenfunction of `scalarLaplacian`. -/
theorem scalarLaplacian_re_char {n N : ℕ} [NeZero N] (m : TorusGrid n N) :
    (fun x => (torusChar m x).re) 0 = 1 ∧
    ∀ x, scalarLaplacian (fun y => (torusChar m y).re) x =
      torusEig N m * (torusChar m x).re := by
  constructor
  · simp [torusChar]
  · intro x
    have h := congrArg Complex.re (scalarLaplacianC_torusChar m x)
    simp only [scalarLaplacianC, Complex.re_sum, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat,
      Complex.im_ofNat] at h
    exact h

/-- Exact spectrum of `(torusComplex n N).laplacian k`: eigenvalues are precisely `torusEig N m`. -/
theorem torusLaplacian_hasEigenvalue_iff {n N : ℕ} [NeZero N] (k : Fin (n + 1)) (μ : ℝ) :
    Module.End.HasEigenvalue ((torusComplex n N).laplacian k).toLinearMap μ ↔
      ∃ m : TorusGrid n N, μ = torusEig N m := by
  constructor
  · intro hμ
    obtain ⟨ω, hω_mem, hω_ne⟩ := hμ.exists_hasEigenvector
    have hΔω : (torusComplex n N).laplacian k ω = μ • ω :=
      Module.End.mem_eigenspace_iff.mp hω_mem
    have hex_I : ∃ I : Mask n k.1, (fun x => ω.ofLp (x, I)) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hω_ne; apply WithLp.ofLp_injective 2; ext ⟨x, I⟩
      exact congrFun (hall I) x
    rcases hex_I with ⟨I, hI_ne⟩
    let Φ : TorusGrid n N → ℂ := fun x => (ω.ofLp (x, I) : ℂ)
    have hΦ_ne : Φ ≠ 0 := fun h0 => hI_ne (funext fun x => by
      have := congrArg Complex.re (congrFun h0 x); simpa [Φ] using this)
    have hex_m : ∃ m : TorusGrid n N, dftMulti Φ m ≠ 0 := by
      by_contra hall; push Not at hall
      apply hΦ_ne; funext y
      have hinv := dftMulti_inv Φ y
      simp only [hall, mul_zero, Finset.sum_const_zero] at hinv
      have hNne : ((N : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne N))
      exact (mul_eq_zero.mp hinv).resolve_left hNne
    rcases hex_m with ⟨m, hm_ne⟩
    have hlap_eq : scalarLaplacianC Φ = (μ : ℂ) • Φ := by
      funext x
      have h := congrArg (fun u : TorusCochain n N k.1 => (u.ofLp (x, I) : ℂ)) hΔω
      have hsmul : (μ • ω).ofLp (x, I) = μ * ω.ofLp (x, I) := rfl
      have hlap := torusLaplacian_apply n N k ω x I
      change ((((torusComplex n N).laplacian k ω).ofLp (x, I) : ℝ) : ℂ) = _ at h
      rw [hlap, hsmul, Complex.ofReal_mul] at h
      simpa [scalarLaplacianC, scalarLaplacian, Φ] using h
    have hdft := dftMulti_scalarLaplacian Φ m
    rw [hlap_eq, show dftMulti ((μ : ℂ) • Φ) m = (μ : ℂ) * dftMulti Φ m by
      rw [dftMulti, dftMulti, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp; ring] at hdft
    have hμc : (μ : ℂ) = (torusEig N m : ℂ) :=
      mul_right_cancel₀ hm_ne hdft
    exact ⟨m, Complex.ofReal_injective hμc⟩
  · rintro ⟨m, rfl⟩
    have hcard : 0 < Fintype.card (Mask n k.1) := by
      rw [card_mask]; exact Nat.choose_pos (Nat.lt_succ_iff.mp k.2)
    have : Nonempty (Mask n k.1) := Fintype.card_pos_iff.mp hcard
    let I₀ : Mask n k.1 := Classical.arbitrary (Mask n k.1)
    let ω : TorusCochain n N k.1 := WithLp.toLp 2 fun p =>
      if p.2 = I₀ then (torusChar m p.1).re else 0
    have hne : ω ≠ 0 := fun h0 => by
      have h := congrArg (fun u : TorusCochain n N k.1 => u.ofLp (0, I₀)) h0
      simp [ω, (scalarLaplacian_re_char m).1] at h
    have heig : (torusComplex n N).laplacian k ω = torusEig N m • ω := by
      apply WithLp.ofLp_injective 2; ext ⟨x, I⟩
      change ((torusComplex n N).laplacian k ω).ofLp (x, I) = torusEig N m * ω.ofLp (x, I)
      rw [torusLaplacian_apply]
      by_cases hI : I = I₀
      · subst hI
        simpa [ω] using (scalarLaplacian_re_char m).2 x
      · simp [ω, scalarLaplacian, hI]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heig, hne⟩

/-- `torusEig N m = 0 ↔ m = 0`. -/
theorem torusEig_eq_zero_iff {n N : ℕ} [NeZero N] (m : TorusGrid n N) :
    torusEig N m = 0 ↔ m = 0 := by
  constructor
  · intro h0
    have hsum : ∑ j : Fin n, (Real.sin (Real.pi * (m j).val / N)) ^ 2 = 0 := by
      unfold torusEig at h0; linarith
    funext j
    have hterm : (Real.sin (Real.pi * (m j).val / N)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum j (Finset.mem_univ j)
    have hsin : Real.sin (Real.pi * (m j).val / N) = 0 := eq_zero_of_pow_eq_zero hterm
    have hval_lt : (m j).val < N := ZMod.val_lt (m j)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hlt_pi : Real.pi * (m j).val / N < Real.pi := by
      rw [div_lt_iff₀ hNpos]
      have : ((m j).val : ℝ) < N := Nat.cast_lt.mpr hval_lt
      nlinarith [Real.pi_pos]
    have hval0 : (m j).val = 0 := by
      by_contra hne
      have hpos : 0 < Real.pi * (m j).val / N :=
        div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))) hNpos
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' hsin
    have hz := ZMod.natCast_zmod_val (m j)
    rw [hval0, Nat.cast_zero] at hz
    exact hz.symm
  · rintro rfl; simp [torusEig]

/-- Harmonic `k`-cochains on `ℤ_N^n` are precisely the spatially constant cochains. -/
def torusHarmonicEquivMask (n N : ℕ) [NeZero N] (k : Fin (n + 1)) :
    ((torusComplex n N).segment k).harmonic ≃ₗ[ℝ] (Mask n k.1 → ℝ) where
  toFun ω I := ω.1.ofLp (0, I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨(WithLp.toLp 2 fun p => c p.2 : (torusComplex n N).C k), by
      let v : (torusComplex n N).C k := WithLp.toLp 2 fun p => c p.2
      have hv : (torusComplex n N).laplacian k v = 0 := by
        apply WithLp.ofLp_injective 2; ext ⟨x, I⟩
        change ((torusComplex n N).laplacian k (v : TorusCochain n N k.1)).ofLp (x, I) = 0
        rw [torusLaplacian_apply]
        simp [scalarLaplacian]; ring
      change v ∈ ((torusComplex n N).segment k).harmonic
      rw [← (torusComplex n N).ker_laplacian_eq_harmonic k]
      exact LinearMap.mem_ker.mpr hv⟩
  left_inv ω := by
    apply Subtype.ext; apply WithLp.ofLp_injective 2; ext ⟨x, I⟩
    have hker : (torusComplex n N).laplacian k ω.1 = 0 := by
      have hmem : ω.1 ∈ LinearMap.ker ((torusComplex n N).laplacian k).toLinearMap := by
        rw [(torusComplex n N).ker_laplacian_eq_harmonic k]
        exact ω.2
      exact LinearMap.mem_ker.mp hmem
    have henergy : ∑ y : TorusGrid n N, ∑ j : Fin n,
        (ω.1.ofLp (shiftFwd y j, I) - ω.1.ofLp (y, I)) ^ 2 = 0 := by
      have h0 : ∑ y : TorusGrid n N,
          ω.1.ofLp (y, I) * scalarLaplacian (fun z => ω.1.ofLp (z, I)) y = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have h := torusLaplacian_apply n N k ω.1 y I
        have h0y : ((torusComplex n N).laplacian k ω.1).ofLp (y, I) = 0 := by
          rw [hker]; rfl
        rw [h0y] at h
        rw [← h, mul_zero]
      have hid : ∀ j : Fin n,
          ∑ y : TorusGrid n N, (ω.1.ofLp (shiftFwd y j, I) - ω.1.ofLp (y, I)) ^ 2 =
          ∑ y : TorusGrid n N,
            ω.1.ofLp (y, I) * (2 * ω.1.ofLp (y, I) - ω.1.ofLp (shiftFwd y j, I) -
              ω.1.ofLp (shiftBwd y j, I)) := fun j => by
        have hsq : ∑ y : TorusGrid n N, ω.1.ofLp (shiftFwd y j, I) ^ 2 =
            ∑ y : TorusGrid n N, ω.1.ofLp (y, I) ^ 2 :=
          Fintype.sum_equiv (shiftFwdEquiv n N j) _ _ fun _ => rfl
        have hcross : ∑ y : TorusGrid n N, ω.1.ofLp (y, I) * ω.1.ofLp (shiftBwd y j, I) =
            ∑ y : TorusGrid n N, ω.1.ofLp (shiftFwd y j, I) * ω.1.ofLp (y, I) :=
          Fintype.sum_equiv (shiftFwdEquiv n N j).symm _ _ fun y => by
            simp [shiftFwdEquiv]
        calc ∑ y : TorusGrid n N, (ω.1.ofLp (shiftFwd y j, I) - ω.1.ofLp (y, I)) ^ 2
            = (∑ y, ω.1.ofLp (shiftFwd y j, I) ^ 2) + (∑ y, ω.1.ofLp (y, I) ^ 2) -
              2 * (∑ y, ω.1.ofLp (shiftFwd y j, I) * ω.1.ofLp (y, I)) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 2 * (∑ y, ω.1.ofLp (y, I) ^ 2) -
              (∑ y, ω.1.ofLp (y, I) * ω.1.ofLp (shiftFwd y j, I)) -
              (∑ y, ω.1.ofLp (y, I) * ω.1.ofLp (shiftBwd y j, I)) := by
                rw [hsq, hcross]
                have hcomm : ∑ y, ω.1.ofLp (shiftFwd y j, I) * ω.1.ofLp (y, I) =
                    ∑ y, ω.1.ofLp (y, I) * ω.1.ofLp (shiftFwd y j, I) :=
                  Finset.sum_congr rfl fun _ _ => mul_comm _ _
                rw [hcomm]; ring
          _ = _ := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun _ _ => by ring
      calc ∑ y : TorusGrid n N, ∑ j : Fin n, (ω.1.ofLp (shiftFwd y j, I) - ω.1.ofLp (y, I)) ^ 2
          = ∑ j : Fin n, ∑ y : TorusGrid n N,
              (ω.1.ofLp (shiftFwd y j, I) - ω.1.ofLp (y, I)) ^ 2 := Finset.sum_comm
        _ = ∑ j : Fin n, ∑ y : TorusGrid n N,
              ω.1.ofLp (y, I) * (2 * ω.1.ofLp (y, I) - ω.1.ofLp (shiftFwd y j, I) -
                ω.1.ofLp (shiftBwd y j, I)) := Finset.sum_congr rfl fun j _ => hid j
        _ = ∑ y : TorusGrid n N, ∑ j : Fin n, _ := Finset.sum_comm
        _ = ∑ y : TorusGrid n N,
              ω.1.ofLp (y, I) * scalarLaplacian (fun z => ω.1.ofLp (z, I)) y :=
            Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := h0
    have hstep : ∀ (y : TorusGrid n N) (j : Fin n),
        ω.1.ofLp (shiftFwd y j, I) = ω.1.ofLp (y, I) := fun y j => by
      have h1 : ∑ j' : Fin n, (ω.1.ofLp (shiftFwd y j', I) - ω.1.ofLp (y, I)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp henergy y (Finset.mem_univ y)
      have h2 : (ω.1.ofLp (shiftFwd y j, I) - ω.1.ofLp (y, I)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 j (Finset.mem_univ j)
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
    have hconst_add : ∀ (y : TorusGrid n N) (j : Fin n) (m : ℕ),
        ω.1.ofLp (Function.update y j (y j + (m : ZMod N)), I) = ω.1.ofLp (y, I) := fun y j m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have hupd : Function.update y j (y j + ((m + 1 : ℕ) : ZMod N)) =
            shiftFwd (Function.update y j (y j + (m : ZMod N))) j := by
          ext r
          by_cases hr : r = j
          · subst hr; simp [shiftFwd, add_assoc]
          · simp [shiftFwd, hr]
        rw [hupd, hstep, ih]
    have hconst : ∀ (m : ℕ) (y : TorusGrid n N),
        (∀ j : Fin n, m ≤ j.1 → y j = 0) → ω.1.ofLp (y, I) = ω.1.ofLp (0, I) := fun m => by
      induction m with
      | zero =>
        intro y hy
        have : y = 0 := funext fun j => hy j (Nat.zero_le _)
        rw [this]
      | succ m ih =>
        intro y hy
        by_cases hm : m < n
        · let j₀ : Fin n := ⟨m, hm⟩
          let y' : TorusGrid n N := Function.update y j₀ 0
          have heq_y : y = Function.update y' j₀ (y' j₀ + ((y j₀).val : ZMod N)) := by
            ext r
            by_cases hr : r = j₀
            · subst hr; simp [y']
            · simp [y', hr]
          have h1 := hconst_add y' j₀ (y j₀).val
          rw [← heq_y] at h1
          exact h1.trans (ih y' fun j hj => by
            by_cases heq : j = j₀
            · subst heq; simp [y']
            · have hge : m + 1 ≤ j.1 := by
                have : j.1 ≠ m := fun h => heq (Fin.ext h)
                omega
              simpa [y', heq] using hy j hge)
        · exact ih y fun j hj => by omega
    exact (hconst n x (fun j hj => absurd hj (not_le_of_gt j.2))).symm
  right_inv _ := rfl

/-- Betti numbers of the discrete `n`-torus: `dim H^k(ℤ_N^n) = n.choose k`. -/
theorem finrank_torusHarmonic (n N : ℕ) [NeZero N] (k : Fin (n + 1)) :
    Module.finrank ℝ ((torusComplex n N).segment k).harmonic = n.choose k.1 := by
  rw [(torusHarmonicEquivMask n N k).finrank_eq, Module.finrank_fintype_fun_eq_card, card_mask]

/-- Euler characteristic of `ℤ_N^n` vanishes for all `n ≥ 1`. -/
theorem euler_torusComplex {n N : ℕ} [NeZero N] (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ ((torusComplex n N).segment k).harmonic : ℤ) = 0 := by
  have h1 : ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ ((torusComplex n N).segment k).harmonic : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (-1 : ℤ) ^ k * (n.choose k : ℤ)) (n + 1) |>.symm]
    exact Finset.sum_congr rfl fun k _ => by rw [finrank_torusHarmonic]
  rw [h1]
  exact Int.alternating_sum_range_choose_of_ne (by omega : n ≠ 0)

/-- **Theorem 1.3** (Discrete `n`-torus Hodge spectrum, Betti numbers, and Euler characteristic):
on `ℤ_N^n` (`N ≥ 1`), the Hodge Laplacian agrees componentwise with the scalar discrete Laplacian,
is diagonalized by the multidimensional DFT with exact eigenvalues
`torusEig N m = 4 ∑_j sin²(π m_j / N)`, has Betti numbers `dim H^k = n.choose k`, and satisfies
`χ(ℤ_N^n) = 0` for all `n ≥ 1`. -/
theorem thm_discrete_torus_hodge_spectrum (n N : ℕ) [NeZero N] :
    (∀ (k : Fin (n + 1)) (ω : TorusCochain n N k.1) (x : TorusGrid n N) (I : Mask n k.1),
      ((torusComplex n N).laplacian k ω).ofLp (x, I) =
        scalarLaplacian (fun y => ω.ofLp (y, I)) x) ∧
    (∀ (Φ : TorusGrid n N → ℂ) (m : TorusGrid n N),
      dftMulti (scalarLaplacianC Φ) m = (torusEig N m : ℂ) * dftMulti Φ m) ∧
    (∀ (k : Fin (n + 1)) (μ : ℝ),
      Module.End.HasEigenvalue ((torusComplex n N).laplacian k).toLinearMap μ ↔
        ∃ m : TorusGrid n N, μ = torusEig N m) ∧
    (∀ (k : Fin (n + 1)),
      Module.finrank ℝ ((torusComplex n N).segment k).harmonic = n.choose k.1) ∧
    (1 ≤ n →
      ∑ k : Fin (n + 1),
        (-1 : ℤ) ^ (k : ℕ) *
          (Module.finrank ℝ ((torusComplex n N).segment k).harmonic : ℤ) = 0 ∧
      ∑ k : Fin (n + 1),
        (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ ((torusComplex n N).C k) : ℤ) = 0) :=
  ⟨fun k ω x I => torusLaplacian_apply n N k ω x I,
    fun Φ m => dftMulti_scalarLaplacian Φ m,
    fun k μ => torusLaplacian_hasEigenvalue_iff k μ,
    fun k => finrank_torusHarmonic n N k,
    fun hn => ⟨euler_torusComplex hn,
      (euler_poincare (torusComplex n N)).trans (euler_torusComplex hn)⟩⟩

end BotgeAnalysis2Lean.Discrete

