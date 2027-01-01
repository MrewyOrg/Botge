/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Discrete.DiscreteTorus

/-!
# Discrete isometric Hodge star and Poincaré duality on `ℤ_N^n`

Extends Theorem 1.3 (`Discrete.DiscreteTorus`) with the exact dual-lattice Hodge star
`discreteHodgeStar n N k : TorusCochain n N k ≃ₗᵢ[ℝ] TorusCochain n N (n - k)`:

* `complMaskPair`: complement of a `k`-mask into a `k'`-mask along `k + k' = n`.
* `starShift`: shifts coordinate `i` by `-1` when `i ∈ S` (dual-cell shift).
* `starSign`: orientation sign `(-1)^{|{(a, b) ∈ S × Sᶜ | b < a}|}`.
* `discreteHodgeStar_d`: exact intertwining `⋆ d = (-1)^k d* ⋆` on the cubical torus `ℤ_N^n`.
* `discreteHodgeStar_laplacian`: `⋆ Δ_k = Δ_{n-k} ⋆`.
* `discreteHarmonicStar`: isometric Poincaré duality `H^k(ℤ_N^n) ≃ₗᵢ[ℝ] H^{n-k}(ℤ_N^n)` and
  Betti symmetry `dim H^k = dim H^{n-k}`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Finset

namespace BotgeAnalysis2Lean.Discrete

/-- Complement of a `k`-mask inside `Fin n`, producing a `k'`-mask along `k + k' = n`. -/
def complMaskPair {n k k' : ℕ} (h : k + k' = n) (I : Mask n k) : Mask n k' :=
  ⟨I.1ᶜ,
    Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        have hc := (Finset.mem_powersetCard.mp I.2).2
        rw [Finset.card_compl, Fintype.card_fin, hc]; omega⟩⟩

@[simp] theorem complMaskPair_val {n k k' : ℕ} (h : k + k' = n) (I : Mask n k) :
    (complMaskPair h I).1 = I.1ᶜ := rfl

theorem complMaskPair_symm {n k k' : ℕ} (h : k + k' = n) (I : Mask n k) :
    complMaskPair (show k' + k = n by omega) (complMaskPair h I) = I :=
  Subtype.ext (compl_compl I.1)

/-- Dual-cell grid shift: subtracts `1` in every coordinate belonging to `S`. -/
def starShift {n N : ℕ} (x : TorusGrid n N) (S : Finset (Fin n)) : TorusGrid n N :=
  fun i => if i ∈ S then x i - 1 else x i

/-- Inverse dual-cell grid shift: adds `1` in every coordinate belonging to `S`. -/
def starUnshift {n N : ℕ} (x : TorusGrid n N) (S : Finset (Fin n)) : TorusGrid n N :=
  fun i => if i ∈ S then x i + 1 else x i

theorem starUnshift_starShift {n N : ℕ} (x : TorusGrid n N) (S : Finset (Fin n)) :
    starUnshift (starShift x S) S = x := by
  funext i; dsimp only [starShift, starUnshift]
  by_cases hi : i ∈ S <;> simp [hi]

theorem starShift_starUnshift {n N : ℕ} (x : TorusGrid n N) (S : Finset (Fin n)) :
    starShift (starUnshift x S) S = x := by
  funext i; dsimp only [starShift, starUnshift]
  by_cases hi : i ∈ S <;> simp [hi]

theorem starShift_shiftBwd {n N : ℕ} (x : TorusGrid n N) (S : Finset (Fin n))
    {j : Fin n} (hj : j ∉ S) :
    starShift (shiftBwd x j) S = starShift x (insert j S) := by
  funext i; dsimp only [starShift, shiftBwd]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · simp [hij]

theorem shiftFwd_starShift {n N : ℕ} (x : TorusGrid n N) (S : Finset (Fin n))
    {j : Fin n} (hj : j ∈ S) :
    shiftFwd (starShift x S) j = starShift x (S.erase j) := by
  funext i; dsimp only [starShift, shiftFwd]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · by_cases hS : i ∈ S <;> simp [starShift, hij, hS]

/-- Sign `(-1)^{|{(a, b) ∈ S × Sᶜ | b < a}|}` for the discrete Hodge star. -/
def starSign {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ (∑ a ∈ S, (Sᶜ.filter (· < a)).card)

theorem starSign_sq {n : ℕ} (S : Finset (Fin n)) :
    starSign S * starSign S = 1 := by
  rw [starSign, ← mul_pow]; norm_num

/-- Key sign intertwining identity: moving `j ∈ S` from `S` to `Sᶜ` satisfies
`starSign S * orientSign j (S.erase j) = (-1)^{|S.erase j|} * starSign (S.erase j) *
orientSign j Sᶜ`. -/
theorem starSign_move {n : ℕ} (S : Finset (Fin n)) {j : Fin n} (hj : j ∈ S) :
    starSign S * orientSign j (S.erase j) =
      (-1 : ℝ) ^ (S.erase j).card * starSign (S.erase j) * orientSign j Sᶜ := by
  let S' := S.erase j
  have hS_eq : S = insert j S' := (Finset.insert_erase hj).symm
  have hj_not : j ∉ S' := Finset.notMem_erase j S
  have hSc_eq : S'ᶜ = insert j Sᶜ := by
    ext x; simp only [S', Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
  have hj_not_c : j ∉ Sᶜ := by simp [hj]
  have hsum_L : ∑ a ∈ S, (Sᶜ.filter (· < a)).card =
      (Sᶜ.filter (· < j)).card + ∑ a ∈ S', (Sᶜ.filter (· < a)).card := by
    conv_lhs => arg 1; rw [hS_eq]
    rw [Finset.sum_insert hj_not]
  have hsum_R : ∑ a ∈ S', (S'ᶜ.filter (· < a)).card =
      (S'.filter (j < ·)).card + ∑ a ∈ S', (Sᶜ.filter (· < a)).card := by
    rw [hSc_eq]
    have hstep : ∀ a ∈ S', ((insert j Sᶜ).filter (· < a)).card =
        (if j < a then 1 else 0) + (Sᶜ.filter (· < a)).card := fun a _ => by
      rw [Finset.filter_insert]
      by_cases hlt : j < a
      · rw [ite_eq_left hlt, ite_eq_left hlt,
          Finset.card_insert_of_notMem (by simp [hj_not_c])]; omega
      · rw [ite_eq_right hlt, ite_eq_right hlt, zero_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  have hpart : (S'.filter (· < j)).card + (S'.filter (j < ·)).card = S'.card := by
    have hdisj : Disjoint (S'.filter (· < j)) (S'.filter (j < ·)) :=
      Finset.disjoint_left.mpr fun a h1 h2 =>
        lt_irrefl a (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hunion : S'.filter (· < j) ∪ S'.filter (j < ·) = S' := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha
        have hne : a ≠ j := fun h => hj_not (h ▸ ha)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp only [starSign, orientSign]
  rw [hsum_L, hsum_R, ← pow_add, ← pow_add, ← pow_add]
  have hexp : S'.card + ((S'.filter (j < ·)).card + ∑ a ∈ S', (Sᶜ.filter (· < a)).card) +
        (Sᶜ.filter (· < j)).card =
      ((Sᶜ.filter (· < j)).card + ∑ a ∈ S', (Sᶜ.filter (· < a)).card +
        (S'.filter (· < j)).card) + 2 * (S'.filter (j < ·)).card := by
    omega
  rw [show (S.erase j).card = S'.card from rfl,
    show (S.erase j).filter (· < j) = S'.filter (· < j) from rfl, hexp,
    pow_add (-1 : ℝ) _ (2 * (S'.filter (j < ·)).card),
    pow_mul (-1 : ℝ) 2 (S'.filter (j < ·)).card,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]

/-- **Discrete dual-lattice Hodge star** along an arbitrary complementary pair `k + k' = n`:
`⋆ : C^k(ℤ_N^n) ≃ₗᵢ[ℝ] C^{k'}(ℤ_N^n)`. -/
def discreteHodgeStarPair {n N k k' : ℕ} [NeZero N] (h : k + k' = n) :
    TorusCochain n N k ≃ₗᵢ[ℝ] TorusCochain n N k' :=
  let h' : k' + k = n := by omega
  let fwd : TorusCochain n N k →ₗ[ℝ] TorusCochain n N k' :=
    { toFun := fun ω => WithLp.toLp 2 fun p =>
        starSign p.2.1ᶜ * ω.ofLp (starShift p.1 p.2.1ᶜ, complMaskPair h' p.2)
      map_add' := fun _ _ => by
        apply WithLp.ofLp_injective 2; ext p; dsimp; ring
      map_smul' := fun _ _ => by
        apply WithLp.ofLp_injective 2; ext p; dsimp; ring }
  let bwd : TorusCochain n N k' →ₗ[ℝ] TorusCochain n N k :=
    { toFun := fun τ => WithLp.toLp 2 fun p =>
        starSign p.2.1 * τ.ofLp (starUnshift p.1 p.2.1, complMaskPair h p.2)
      map_add' := fun _ _ => by
        apply WithLp.ofLp_injective 2; ext p; dsimp; ring
      map_smul' := fun _ _ => by
        apply WithLp.ofLp_injective 2; ext p; dsimp; ring }
  have hleft : ∀ ω, bwd (fwd ω) = ω := fun ω => by
    apply WithLp.ofLp_injective 2; funext ⟨x, I⟩
    change starSign I.1 * (starSign (complMaskPair h I).1ᶜ *
      ω.ofLp (starShift (starUnshift x I.1) (complMaskPair h I).1ᶜ,
        complMaskPair h' (complMaskPair h I))) = ω.ofLp (x, I)
    rw [complMaskPair_val, compl_compl, complMaskPair_symm, starShift_starUnshift,
      ← mul_assoc, starSign_sq, one_mul]
  have hright : ∀ τ, fwd (bwd τ) = τ := fun τ => by
    apply WithLp.ofLp_injective 2; funext ⟨x, J⟩
    change starSign J.1ᶜ * (starSign (complMaskPair h' J).1 *
      τ.ofLp (starUnshift (starShift x J.1ᶜ) (complMaskPair h' J).1,
        complMaskPair h (complMaskPair h' J))) = τ.ofLp (x, J)
    rw [complMaskPair_val, complMaskPair_symm, starUnshift_starShift,
      ← mul_assoc, starSign_sq, one_mul]
  let e : TorusCochain n N k ≃ₗ[ℝ] TorusCochain n N k' :=
    LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)
  { toLinearEquiv := e
    norm_map' := fun ω => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_bij (fun J _ => complMaskPair h' J)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ he => Subtype.ext (compl_injective (congrArg Subtype.val he)))
        (fun I _ => ⟨complMaskPair h I, Finset.mem_univ _, complMaskPair_symm h I⟩)
        (fun J _ => ?_)
      refine Finset.sum_bij (fun x _ => starShift x J.1ᶜ)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ he => by
          have := congrArg (fun y => starUnshift y J.1ᶜ) he
          rwa [starUnshift_starShift, starUnshift_starShift] at this)
        (fun y _ => ⟨starUnshift y J.1ᶜ, Finset.mem_univ _, starShift_starUnshift y J.1ᶜ⟩)
        (fun x _ => ?_)
      change ‖starSign J.1ᶜ * ω.ofLp (starShift x J.1ᶜ, complMaskPair h' J)‖ ^ 2 =
        ‖ω.ofLp (starShift x J.1ᶜ, complMaskPair h' J)‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
        show starSign J.1ᶜ ^ 2 = starSign J.1ᶜ * starSign J.1ᶜ by ring, starSign_sq, one_mul] }

theorem discreteHodgeStarPair_apply {n N k k' : ℕ} [NeZero N] (h : k + k' = n)
    (ω : TorusCochain n N k) (p : TorusGrid n N × Mask n k') :
    (discreteHodgeStarPair h ω).ofLp p =
      starSign p.2.1ᶜ * ω.ofLp (starShift p.1 p.2.1ᶜ, complMaskPair (by omega) p.2) := rfl

/-- **Discrete dual-lattice Hodge star** `⋆ : C^k(ℤ_N^n) ≃ₗᵢ[ℝ] C^{n-k}(ℤ_N^n)`. -/
def discreteHodgeStar (n N k : ℕ) [NeZero N] (hk : k ≤ n) :
    TorusCochain n N k ≃ₗᵢ[ℝ] TorusCochain n N (n - k) :=
  discreteHodgeStarPair (Nat.add_sub_of_le hk)

/-- **Exact intertwining identity on `ℤ_N^n`**: `⋆ d_k = (-1)^{k+1} d*_{n-k-1} ⋆`. -/
theorem discreteHodgeStar_d {n N k : ℕ} [NeZero N] (hk : k + 1 ≤ n)
    (ω : TorusCochain n N k) :
    discreteHodgeStar n N (k + 1) hk (torusD n N k ω) =
      (-1 : ℝ) ^ (k + 1) • (torusD n N (n - (k + 1))).adjoint
        (discreteHodgeStarPair (show k + (n - (k + 1) + 1) = n by omega) ω) := by
  let h1 : n - (k + 1) + (k + 1) = n := Nat.sub_add_cancel hk
  let h2 : (n - (k + 1) + 1) + k = n := by omega
  apply WithLp.ofLp_injective 2; funext ⟨x, J⟩
  change starSign J.1ᶜ * (torusD n N k ω).ofLp
      (starShift x J.1ᶜ, complMaskPair h1 J) =
    (-1 : ℝ) ^ (k + 1) * ((torusD n N (n - (k + 1))).adjoint
      (discreteHodgeStarPair (show k + (n - (k + 1) + 1) = n by omega) ω)).ofLp (x, J)
  rw [torusD_apply_univ, torusD_adjoint_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∉ J.1
  · have hjc : j ∈ (complMaskPair h1 J).1 := by
      rw [complMaskPair_val]; exact Finset.mem_compl.mpr hj
    have hjc' : j ∈ J.1ᶜ := Finset.mem_compl.mpr hj
    rw [dite_eq_left hjc, dite_eq_left hj]
    have hcard : (J.1ᶜ.erase j).card = k := by
      have hc : J.1ᶜ.card = k + 1 := by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp J.2).2]; omega
      rw [Finset.card_erase_of_mem hjc', hc]; omega
    have hsign := starSign_move J.1ᶜ hjc'
    rw [compl_compl, hcard] at hsign
    have hmask1 : eraseMask (complMaskPair h1 J) j hjc =
        complMaskPair h2 (insertMask J j hj) := by
      apply Subtype.ext; ext r; simp [eraseMask, complMaskPair, insertMask]
    have hgrid1 : shiftFwd (starShift x J.1ᶜ) j =
        starShift x (insertMask J j hj).1ᶜ := by
      rw [shiftFwd_starShift x J.1ᶜ hjc']
      congr 1; ext r; simp [insertMask]
    have hgrid2 : starShift x J.1ᶜ =
        starShift (shiftBwd x j) (insertMask J j hj).1ᶜ := by
      rw [starShift_shiftBwd x (insertMask J j hj).1ᶜ (by simp [insertMask])]
      congr 1; ext r; simp only [insertMask, Finset.mem_compl, Finset.mem_insert]
      by_cases h : r = j
      · subst h; simp [hj]
      · simp [h]
    have hL_val : starSign J.1ᶜ *
        (orientSign j ((complMaskPair h1 J).1.erase j) *
          (ω.ofLp (shiftFwd (starShift x J.1ᶜ) j,
              eraseMask (complMaskPair h1 J) j hjc) -
            ω.ofLp (starShift x J.1ᶜ,
              eraseMask (complMaskPair h1 J) j hjc))) =
        (starSign J.1ᶜ * orientSign j (J.1ᶜ.erase j)) *
          (ω.ofLp (starShift x (insertMask J j hj).1ᶜ,
              complMaskPair h2 (insertMask J j hj)) -
            ω.ofLp (starShift (shiftBwd x j) (insertMask J j hj).1ᶜ,
              complMaskPair h2 (insertMask J j hj))) := by
      rw [complMaskPair_val, hmask1, hgrid1, hgrid2]; ring
    rw [hsign] at hL_val
    have heq_s : (insertMask J j hj).1ᶜ = J.1ᶜ.erase j := by
      ext r; simp [insertMask]
    rw [hL_val, discreteHodgeStarPair_apply, discreteHodgeStarPair_apply]
    simp only [heq_s, pow_succ]
    ring
  · have hjc : j ∉ (complMaskPair h1 J).1 := by
      rw [complMaskPair_val]; simpa using hj
    rw [dite_eq_right hjc, dite_eq_right hj, mul_zero, mul_zero]

/-- Adjoint intertwining identity on `ℤ_N^n`: `d_{n-k-1} ⋆ = (-1)^{k+1} ⋆ d_k*`. -/
theorem torusD_discreteHodgeStar {n N k : ℕ} [NeZero N] (hk : k + 1 ≤ n)
    (τ : TorusCochain n N (k + 1)) :
    torusD n N (n - (k + 1)) (discreteHodgeStar n N (k + 1) hk τ) =
      (-1 : ℝ) ^ (k + 1) • discreteHodgeStarPair (show k + (n - (k + 1) + 1) = n by omega)
        ((torusD n N k).adjoint τ) := by
  let S₁ := discreteHodgeStar n N (k + 1) hk
  let S₀ := discreteHodgeStarPair (n := n) (N := N) (show k + (n - (k + 1) + 1) = n by omega)
  refine ext_inner_right ℝ fun η => ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_smul_left]
  have hη : η = S₀ (S₀.symm η) := (S₀.apply_symm_apply η).symm
  have h1 : ⟪S₁ τ, (torusD n N (n - (k + 1))).adjoint η⟫ =
      ⟪S₁ τ, (torusD n N (n - (k + 1))).adjoint (S₀ (S₀.symm η))⟫ := by rw [← hη]
  rw [h1]
  have hst := discreteHodgeStar_d (n := n) (N := N) (k := k) hk (S₀.symm η)
  have hinv : (torusD n N (n - (k + 1))).adjoint (S₀ (S₀.symm η)) =
      (-1 : ℝ) ^ (k + 1) • S₁ (torusD n N k (S₀.symm η)) := by
    rw [hst, smul_smul, ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_smul]
  rw [hinv, real_inner_smul_right, S₁.inner_map_map]
  congr 1
  calc ⟪τ, torusD n N k (S₀.symm η)⟫
      = ⟪(torusD n N k).adjoint τ, S₀.symm η⟫ :=
        (ContinuousLinearMap.adjoint_inner_left (torusD n N k) (S₀.symm η) τ).symm
    _ = ⟪S₀ ((torusD n N k).adjoint τ), S₀ (S₀.symm η)⟫ := (S₀.inner_map_map _ _).symm
    _ = ⟪S₀ ((torusD n N k).adjoint τ), η⟫ := by rw [S₀.apply_symm_apply]

/-- **Componentwise Laplacian intertwining**: `⋆ Δ_k = Δ_{n-k} ⋆` on `ℤ_N^n`. -/
theorem discreteHodgeStar_laplacian (n N : ℕ) [NeZero N] (k : Fin (n + 1))
    (ω : TorusCochain n N k.1) :
    discreteHodgeStar n N k.1 (Nat.lt_succ_iff.mp k.2) ((torusComplex n N).laplacian k ω) =
      (torusComplex n N).laplacian ⟨n - k.1, by omega⟩
        (discreteHodgeStar n N k.1 (Nat.lt_succ_iff.mp k.2) ω) := by
  let hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  let h2 : (n - k.1) + k.1 = n := Nat.sub_add_cancel hk
  have hsc : ∀ (f : TorusGrid n N → ℝ) (S : Finset (Fin n)) (x : TorusGrid n N),
      scalarLaplacian (fun y => f (starShift y S)) x =
        scalarLaplacian f (starShift x S) := fun f S x => by
    have hfwd : ∀ j : Fin n, starShift (shiftFwd x j) S = shiftFwd (starShift x S) j := fun j => by
      funext i; dsimp only [shiftFwd]
      by_cases h : i = j
      · subst h; by_cases hS : i ∈ S <;> simp [starShift, hS]
      · by_cases hS : i ∈ S <;> simp [starShift, h, hS]
    have hbwd : ∀ j : Fin n, starShift (shiftBwd x j) S = shiftBwd (starShift x S) j := fun j => by
      funext i; dsimp only [shiftBwd]
      by_cases h : i = j
      · subst h; by_cases hS : i ∈ S <;> simp [starShift, hS]
      · by_cases hS : i ∈ S <;> simp [starShift, h, hS]
    dsimp only [scalarLaplacian]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfwd j, hbwd j]
  apply WithLp.ofLp_injective 2; funext ⟨x, J⟩
  have hL := torusLaplacian_apply n N k ω (starShift x J.1ᶜ) (complMaskPair h2 J)
  have hR := torusLaplacian_apply n N ⟨n - k.1, by omega⟩ (discreteHodgeStar n N k.1 hk ω) x J
  have hfn : (fun y => (discreteHodgeStar n N k.1 hk ω).ofLp (y, J)) =
      fun y => starSign J.1ᶜ * ω.ofLp (starShift y J.1ᶜ, complMaskPair h2 J) := rfl
  rw [hfn] at hR
  change starSign J.1ᶜ * ((torusComplex n N).laplacian k ω).ofLp
      (starShift x J.1ᶜ, complMaskPair h2 J) =
    ((torusComplex n N).laplacian ⟨n - k.1, by omega⟩ (discreteHodgeStar n N k.1 hk ω)).ofLp (x, J)
  rw [hL, hR]
  rw [← hsc (fun y => ω.ofLp (y, complMaskPair h2 J)) J.1ᶜ x]
  dsimp only [scalarLaplacian]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Discrete harmonic Hodge star**: isometric Poincaré duality
`H^k(ℤ_N^n) ≃ₗᵢ[ℝ] H^{n-k}(ℤ_N^n)` on the cubical torus `ℤ_N^n`. -/
def discreteHarmonicStar (n N : ℕ) [NeZero N] (k : Fin (n + 1)) :
    ((torusComplex n N).segment k).harmonic ≃ₗᵢ[ℝ]
      ((torusComplex n N).segment ⟨n - k.1, by omega⟩).harmonic :=
  let hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  let k' : Fin (n + 1) := ⟨n - k.1, by omega⟩
  let S := discreteHodgeStar n N k.1 hk
  have hfwd : ∀ ω ∈ ((torusComplex n N).segment k).harmonic,
      S ω ∈ ((torusComplex n N).segment k').harmonic := fun ω hω => by
    rw [← FiniteCochainComplex.ker_laplacian_eq_harmonic] at hω ⊢
    change (torusComplex n N).laplacian k' (S ω) = 0
    rw [← discreteHodgeStar_laplacian n N k ω,
      show (torusComplex n N).laplacian k ω = 0 from hω]
    exact S.map_zero
  have hbwd : ∀ τ ∈ ((torusComplex n N).segment k').harmonic,
      S.symm τ ∈ ((torusComplex n N).segment k).harmonic := fun τ hτ => by
    rw [← FiniteCochainComplex.ker_laplacian_eq_harmonic] at hτ ⊢
    apply S.injective
    change S ((torusComplex n N).laplacian k (S.symm τ)) = S 0
    rw [S.map_zero, discreteHodgeStar_laplacian n N k (S.symm τ)]
    change (torusComplex n N).laplacian k' (S (S.symm τ)) = 0
    have hss : S (S.symm τ) = τ := S.apply_symm_apply τ
    rw [hss]; exact hτ
  { toFun := fun ω => ⟨S ω.1, hfwd ω.1 ω.2⟩
    invFun := fun τ => ⟨S.symm τ.1, hbwd τ.1 τ.2⟩
    left_inv := fun ω => Subtype.ext (S.symm_apply_apply ω.1)
    right_inv := fun τ => Subtype.ext (S.apply_symm_apply τ.1)
    map_add' := fun a b => Subtype.ext (map_add S a.1 b.1)
    map_smul' := fun r a => Subtype.ext (map_smul S r a.1)
    norm_map' := fun ω => S.norm_map ω.1 }

/-- Discrete Betti symmetry `dim H^k(ℤ_N^n) = dim H^{n-k}(ℤ_N^n)`. -/
theorem finrank_torusHarmonic_symm (n N : ℕ) [NeZero N] (k : Fin (n + 1)) :
    Module.finrank ℝ ((torusComplex n N).segment k).harmonic =
      Module.finrank ℝ ((torusComplex n N).segment ⟨n - k.1, by omega⟩).harmonic :=
  (discreteHarmonicStar n N k).toLinearEquiv.finrank_eq

/-- Companion capstone to Theorem 1.3: exact dual-lattice Hodge star intertwining,
Laplacian commutation, isometric harmonic Poincaré duality, and Betti symmetry on `ℤ_N^n`. -/
theorem thm_discrete_torus_poincare (n N : ℕ) [NeZero N] :
    (∀ (k : ℕ) (hk : k + 1 ≤ n) (ω : TorusCochain n N k),
      discreteHodgeStar n N (k + 1) hk (torusD n N k ω) =
        (-1 : ℝ) ^ (k + 1) • (torusD n N (n - (k + 1))).adjoint
          (discreteHodgeStarPair (show k + (n - (k + 1) + 1) = n by omega) ω)) ∧
    (∀ (k : Fin (n + 1)) (ω : TorusCochain n N k.1),
      discreteHodgeStar n N k.1 (Nat.lt_succ_iff.mp k.2) ((torusComplex n N).laplacian k ω) =
        (torusComplex n N).laplacian ⟨n - k.1, by omega⟩
          (discreteHodgeStar n N k.1 (Nat.lt_succ_iff.mp k.2) ω)) ∧
    (∀ (k : Fin (n + 1)),
      Nonempty (((torusComplex n N).segment k).harmonic ≃ₗᵢ[ℝ]
        ((torusComplex n N).segment ⟨n - k.1, by omega⟩).harmonic) ∧
      Module.finrank ℝ ((torusComplex n N).segment k).harmonic =
        Module.finrank ℝ ((torusComplex n N).segment ⟨n - k.1, by omega⟩).harmonic) :=
  ⟨fun _ hk ω => discreteHodgeStar_d hk ω,
    fun k ω => discreteHodgeStar_laplacian n N k ω,
    fun k => ⟨⟨discreteHarmonicStar n N k⟩, finrank_torusHarmonic_symm n N k⟩⟩

end BotgeAnalysis2Lean.Discrete
