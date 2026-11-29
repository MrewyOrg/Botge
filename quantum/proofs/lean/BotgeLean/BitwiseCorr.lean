/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Kernel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Botge's bitwise correlations (Theorem 3.3, `thm:bitwise-corr`)

The cross-register and intra-register moments use the same centered kernel, at any common
readout angle. The cross-register kernel omits the factor of the directly coupled bit.

`Corr` of two `±1` observables is `(E[fg] - E[f] E[g]) / √(Var f Var g)`; every Pauli-`Z` bit has
mean `0` and variance `1`, so `Corr = Cov = E[Z Z]`.
-/

open Complex Finset Function

namespace BotgeLean

@[expose] public section

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pearson correlation of two observables under the Born law. -/
noncomputable def corr (φ : ℝ) (J : ι → ι → ℝ) (f g : (ι → Fin 2) → ℝ) : ℝ :=
  (expect φ J (fun y ↦ f y * g y) - expect φ J f * expect φ J g) /
    Real.sqrt ((expect φ J (fun y ↦ f y ^ 2) - expect φ J f ^ 2) *
      (expect φ J (fun y ↦ g y ^ 2) - expect φ J g ^ 2))

/-- Relabelling the qubits along `e` leaves every correlation unchanged. -/
theorem corr_relabel {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (φ : ℝ)
    (J : ι → ι → ℝ) (f g : (ι → Fin 2) → ℝ) :
    corr φ (fun p q ↦ J (e p) (e q)) (fun y ↦ f (y ∘ e.symm)) (fun y ↦ g (y ∘ e.symm)) =
      corr φ J f g := by
  simp only [corr]
  rw [expect_relabel e φ J (fun y ↦ f y * g y), expect_relabel e φ J f, expect_relabel e φ J g,
    expect_relabel e φ J (fun y ↦ f y ^ 2), expect_relabel e φ J (fun y ↦ g y ^ 2)]

/-- Pauli-`Z` bits have mean `0` and variance `1`, so `Corr(Z_p, Z_q) = Cov(Z_p, Z_q)
= E[Z_p Z_q]`. -/
theorem corr_spin (φ : ℝ) (J : ι → ι → ℝ) (p q : ι) :
    corr φ J (fun y ↦ spin (y p)) (fun y ↦ spin (y q)) =
      expect φ J (fun y ↦ spin (y p) * spin (y q)) := by
  have hsq : ∀ r : ι, expect φ J (fun y ↦ spin (y r) ^ 2) = 1 := by
    intro r
    simp only [expect, sq, spin_mul_self, mul_one, sum_born]
  simp [corr, thm_3_3_mean_spin, hsq]

end General

/-- The standard readout gives the prefactor `-sin(2α) = 1`. -/
theorem sin_two_mul_neg_pi_div_four : Real.sin (2 * -(Real.pi / 4)) = -1 := by
  rw [show 2 * -(Real.pi / 4) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]

/-- The product with bit `j` omitted, expressed as two centered kernels. -/
noncomputable def bitKernel {n : ℕ} (j : Fin n) (z : ℝ) : ℝ :=
  dirichlet (2 ^ (j : ℕ)) z * dirichlet (2 ^ (n - j - 1)) (2 ^ ((j : ℕ) + 1) * z)

/-- The cosine factors below and above `j` are the two factors of `K_{n,j}`. -/
theorem bitKernel_eq_prod {n : ℕ} (j : Fin n) (z : ℝ) :
    bitKernel j z = ∏ k ∈ univ.erase j, Real.cos (2 ^ (k : ℕ) * z) := by
  let f : ℕ → ℝ := fun k ↦ Real.cos (2 ^ k * z)
  let a : ℕ := j
  let b : ℕ := n - j - 1
  let shift : ℕ ↪ ℕ := ⟨fun k ↦ k + (a + 1), fun _ _ h ↦ Nat.add_right_cancel h⟩
  have hj : a < n := j.isLt
  have hd : Disjoint (range a) ((range b).map shift) := by
    simp only [disjoint_left, mem_range, mem_map]
    rintro k hk ⟨l, -, rfl⟩
    change l + (a + 1) < a at hk
    omega
  have hset : (univ.erase j).map Fin.valEmbedding = range a ∪ (range b).map shift := by
    ext k
    simp only [mem_map, mem_erase, mem_univ, and_true, mem_union, mem_range, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hil := i.isLt
      have hne : (i : ℕ) ≠ a := fun h ↦ hi (Fin.ext h)
      by_cases h : (i : ℕ) < a
      · exact Or.inl h
      · exact Or.inr ⟨(i : ℕ) - (a + 1), by dsimp [b, a] at *; omega, by
          change (i : ℕ) - (a + 1) + (a + 1) = i
          omega⟩
    · rintro (hk | ⟨l, hl, rfl⟩)
      · exact ⟨⟨k, hk.trans hj⟩, fun h ↦ (ne_of_lt hk) (congrArg Fin.val h), rfl⟩
      · have h : l + (a + 1) < n := by dsimp [b, a] at *; omega
        exact ⟨⟨l + (a + 1), h⟩, fun h ↦ by
          have he := congrArg Fin.val h
          change l + (a + 1) = a at he
          omega, rfl⟩
  change dirichlet (2 ^ a) z * dirichlet (2 ^ b) (2 ^ (a + 1) * z) =
    ∏ k ∈ univ.erase j, f k
  have hmap : ∏ k ∈ univ.erase j, f (k : ℕ) =
      ∏ k ∈ (univ.erase j).map Fin.valEmbedding, f k := by
    rw [Finset.prod_map]
    rfl
  rw [hmap, hset, Finset.prod_union hd, Finset.prod_map, dirichlet_two_pow, dirichlet_two_pow,
    Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range
      (fun k ↦ Real.cos (2 ^ k * (2 ^ (a + 1) * z)))]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by
    have hs : shift k = k + (a + 1) := rfl
    rw [hs]
    simp only [f]
    congr 1
    ring

section Botge

variable (nb no : ℕ) (u : ℝ)

/-- The qubits other than `b_j` and `o_l`: every other qubit of both registers. -/
theorem rest_inl_inr (j : Fin nb) (l : Fin no) :
    rest (Sum.inl j : Fin nb ⊕ Fin no) (Sum.inr l) =
      ((univ.erase j).map Embedding.inl).disjUnion ((univ.erase l).map Embedding.inr)
        (by simp [Finset.disjoint_left]) := by
  ext r
  rcases r with j' | l' <;> simp [rest, and_comm]

/-- The qubits other than `b_j` and `b_j'`. -/
theorem rest_inl_inl (j j' : Fin nb) :
    rest (Sum.inl j : Fin nb ⊕ Fin no) (Sum.inl j') =
      (((univ.erase j).erase j').map Embedding.inl).disjUnion (univ.map Embedding.inr)
        (by simp [Finset.disjoint_left]) := by
  ext r
  rcases r with i | l' <;> simp [rest, and_comm]

/-- Cross-register correlation at any common readout angle (`eq:bitwise-corr`). -/
theorem thm_3_3_bitwise_corr (α : ℝ) (j : Fin nb) (l : Fin no) :
    let t := u / (2 : ℝ) ^ max nb no
    corr α (coupling nb no u) (fun y ↦ spin (y (.inl j))) (fun y ↦ spin (y (.inr l))) =
      -(Real.sin (2 * α) / 2) * Real.sin (t * 2 ^ ((j : ℕ) + (l : ℕ))) *
        (bitKernel j (t * 2 ^ (l : ℕ)) + bitKernel l (t * 2 ^ (j : ℕ))) := by
  intro t
  rw [corr_spin, isingTwoPoint α _ (coupling_symm nb no u) (coupling_self nb no u)
    Sum.inl_ne_inr, rest_inl_inr, bitKernel_eq_prod, bitKernel_eq_prod]
  simp only [prod_disjUnion, prod_map, Embedding.inl_apply, Embedding.inr_apply, coupling,
    Real.cos_zero, prod_const_one, one_mul, mul_one, sub_zero, zero_sub, Real.cos_neg, add_zero]
  have hθ (j' : Fin nb) (l' : Fin no) :
      theta nb no u j' l' = -(t * 2 ^ (j' : ℕ) * 2 ^ (l' : ℕ)) := by
    unfold theta t
    ring
  simp only [hθ, Real.sin_neg, Real.cos_neg, pow_add]
  have h₁ (j' : Fin nb) :
      t * 2 ^ (j' : ℕ) * 2 ^ (l : ℕ) = 2 ^ (j' : ℕ) * (t * 2 ^ (l : ℕ)) := by ring
  have h₂ (l' : Fin no) :
      t * 2 ^ (j : ℕ) * 2 ^ (l' : ℕ) = 2 ^ (l' : ℕ) * (t * 2 ^ (j : ℕ)) := by ring
  rw [show t * (2 ^ (j : ℕ) * 2 ^ (l : ℕ)) = t * 2 ^ (j : ℕ) * 2 ^ (l : ℕ) by ring]
  simp only [h₁, h₂]
  ring_nf
  simp only [Real.cos_neg]
  ring

/-- Intra-register correlation in the base register at any readout angle (`eq:intra-corr`). -/
theorem thm_3_3_intra_corr_base (α : ℝ) (j j' : Fin nb) (hjj : j < j') :
    let t := u / (2 : ℝ) ^ max nb no
    corr α (coupling nb no u) (fun y ↦ spin (y (.inl j))) (fun y ↦ spin (y (.inl j'))) =
      Real.sin α ^ 2 / 2 *
        (dirichlet (2 ^ no) (t * (2 ^ (j' : ℕ) - 2 ^ (j : ℕ))) -
          dirichlet (2 ^ no) (t * (2 ^ (j' : ℕ) + 2 ^ (j : ℕ)))) := by
  intro t
  rw [corr_spin, isingTwoPoint _ _ (coupling_symm nb no u) (coupling_self nb no u)
    (fun h ↦ (ne_of_lt hjj) (Sum.inl_injective h)), rest_inl_inl,
    dirichlet_two_pow, dirichlet_two_pow]
  simp only [prod_disjUnion, prod_map, Embedding.inl_apply, Embedding.inr_apply, coupling,
    Real.sin_zero, mul_zero, zero_mul, zero_add, sub_zero, add_zero, Real.cos_zero,
    prod_const_one, one_mul]
  have hminus (l : Fin no) :
      theta nb no u j l - theta nb no u j' l =
        2 ^ (l : ℕ) * (t * (2 ^ (j' : ℕ) - 2 ^ (j : ℕ))) := by
    unfold theta t
    ring
  have hplus (l : Fin no) :
      Real.cos (theta nb no u j l + theta nb no u j' l) =
        Real.cos (2 ^ (l : ℕ) * (t * (2 ^ (j' : ℕ) + 2 ^ (j : ℕ)))) := by
    rw [← Real.cos_neg]
    congr 1
    unfold theta t
    ring
  simp only [hminus, hplus]

/-- Intra-register correlation in the overlay register at any readout angle (`eq:intra-corr`). -/
theorem thm_3_3_intra_corr_overlay (α : ℝ) (l l' : Fin no) (hll : l < l') :
    let t := u / (2 : ℝ) ^ max nb no
    corr α (coupling nb no u) (fun y ↦ spin (y (.inr l))) (fun y ↦ spin (y (.inr l'))) =
      Real.sin α ^ 2 / 2 *
        (dirichlet (2 ^ nb) (t * (2 ^ (l' : ℕ) - 2 ^ (l : ℕ))) -
          dirichlet (2 ^ nb) (t * (2 ^ (l' : ℕ) + 2 ^ (l : ℕ)))) := by
  intro t
  have hJ : coupling nb no u =
      fun p q ↦ coupling no nb u (Equiv.sumComm _ _ p) (Equiv.sumComm _ _ q) :=
    funext fun p ↦ funext fun q ↦ coupling_swap no nb u p q
  rw [hJ]
  refine (corr_relabel (Equiv.sumComm (Fin nb) (Fin no)) _ (coupling no nb u)
    (fun z ↦ spin (z (.inl l))) (fun z ↦ spin (z (.inl l')))).trans ?_
  simpa only [t, max_comm no nb] using thm_3_3_intra_corr_base no nb u α l l' hll

end Botge

end

end BotgeLean
