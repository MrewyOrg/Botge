/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.PenroseTree
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kotecký–Preiss Cluster Expansion for Finite Polymer Gases

Derives the Kotecký–Preiss convergent cluster expansion strictly from the Penrose tree-graph
inequality (`PenroseTree.lean`) on any finite polymer space `(Γ, incompat, w)`:
1. Compatibility sets `IsCompatSet`, polymer partition function `polymerZ`, and Ursell tuple
   weights `ursellCoeff`.
2. Root-splitting spanning-tree induction (`kotecky_preiss_pinned_bound`) under
   `∑_{γ' ≁ γ} |w γ'| exp(a γ') ≤ a γ`.
3. Elementary ODE proof (`polymerZ_eq_exp_clusterSum`, `polymerZ_pos`) via the 1-parameter
   interpolation `t ∈ [0, 1]`, `HasDerivAt`, and connected-component factorization with
   `PenroseTree.compatIndicator_eq_sum_powerset`.
4. Volume-uniform log-ratio bound (`polymerZ_ratio_bound`) and tilted exponential cluster decay
   (`kotecky_preiss_connected_decay`).
-/

namespace BotgeAnalysisLean

@[expose] public section

open scoped BigOperators

section PolymerGas

variable {Γ : Type*}

/-! ### Polymer Partition Function and Compatibility Graph -/

/-- Pairwise compatibility of a finite polymer configuration `S : Finset Γ`. -/
def IsCompatSet (incompat : Γ → Γ → Prop) (S : Finset Γ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ incompat a b

instance [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat] (S : Finset Γ) :
    Decidable (IsCompatSet incompat S) :=
  inferInstanceAs (Decidable (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ incompat a b))

/-- Polymer partition function `Z(Λ) = ∑_{S ⊆ Λ compat} ∏_{γ ∈ S} w(γ)`. -/
def polymerZ [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) : ℝ :=
  ∑ S ∈ Λ.powerset.filter (IsCompatSet incompat), ∏ γ ∈ S, w γ

/-- Tuple compatibility predicate on `Fin n → Γ`. -/
def IsCompatTuple (incompat : Γ → Γ → Prop) {n : ℕ} (v : Fin n → Γ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ incompat (v i) (v j)

instance (incompat : Γ → Γ → Prop) [DecidableRel incompat] {n : ℕ} (v : Fin n → Γ) :
    Decidable (IsCompatTuple incompat v) :=
  inferInstanceAs (Decidable (∀ i j : Fin n, i ≠ j → ¬ incompat (v i) (v j)))

/-- Incompatibility graph on `Fin (k + 1)` induced by a polymer tuple `v : Fin (k + 1) → Γ`. -/
def incompatEdgeGraph (incompat : Γ → Γ → Prop) [DecidableRel incompat] {k : ℕ}
    (v : Fin (k + 1) → Γ) : Finset (Sym2 (Fin (k + 1))) :=
  ((Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter
    (fun p => p.1 ≠ p.2 ∧ incompat (v p.1) (v p.2))).image (fun p => s(p.1, p.2))

theorem mem_incompatEdgeGraph_iff {incompat : Γ → Γ → Prop} [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a) {k : ℕ} (v : Fin (k + 1) → Γ)
    {a b : Fin (k + 1)} :
    s(a, b) ∈ incompatEdgeGraph incompat v ↔ a ≠ b ∧ incompat (v a) (v b) := by
  unfold incompatEdgeGraph
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact ⟨hxy.1.symm, h_symm _ _ hxy.2⟩
  · intro h
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem incompatEdgeGraph_loopFree (incompat : Γ → Γ → Prop) [DecidableRel incompat] {k : ℕ}
    (v : Fin (k + 1) → Γ) : IsLoopFree (incompatEdgeGraph incompat v) := by
  intro e he hdiag
  unfold incompatEdgeGraph at he
  rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
  exact hxy.1 (Sym2.mk_isDiag_iff.mp hdiag)

theorem incompatEdgeGraph_eq_empty_iff {incompat : Γ → Γ → Prop} [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a) {k : ℕ} (v : Fin (k + 1) → Γ) :
    incompatEdgeGraph incompat v = ∅ ↔ IsCompatTuple incompat v := by
  constructor
  · intro h i j hij hin
    have hmem : s(i, j) ∈ incompatEdgeGraph incompat v :=
      (mem_incompatEdgeGraph_iff h_symm v).mpr ⟨hij, hin⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  · intro h
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.notMem_empty, iff_false]
    intro hmem
    rcases (mem_incompatEdgeGraph_iff h_symm v).mp hmem with ⟨hab, hin⟩
    exact h a b hab hin

/-- Ursell connected graph weight `φ_T(v)` on a tuple `v : Fin (k + 1) → Γ`. -/
def ursellCoeff (incompat : Γ → Γ → Prop) [DecidableRel incompat] {k : ℕ}
    (v : Fin (k + 1) → Γ) : ℝ :=
  (ursellGraphSum (incompatEdgeGraph incompat v) : ℝ)

theorem ursellCoeff_ne_zero_connected {incompat : Γ → Γ → Prop} [DecidableRel incompat]
    {k : ℕ} {v : Fin (k + 1) → Γ} (hne : ursellCoeff incompat v ≠ 0) :
    IsConnectedEdges (incompatEdgeGraph incompat v) := by
  unfold ursellCoeff ursellGraphSum at hne
  by_contra hnc
  have hzero : ((incompatEdgeGraph incompat v).powerset.filter IsConnectedEdges).sum
      (fun F => (-1 : ℤ) ^ F.card) = 0 := by
    apply Finset.sum_eq_zero
    intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFE, hFc⟩
    exfalso
    exact hnc (fun w hw => bfsReach_subset_of_subset (Finset.mem_powerset.mp hFE) k (hFc hw))
  exact hne (by simp [hzero])

/-- Degree-`n` cluster expansion term on `Λ` (`n = k + 1 ≥ 1`). -/
noncomputable def clusterTerm (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) (k : ℕ) : ℝ :=
  (1 / (((k + 1).factorial : ℕ) : ℝ)) *
    ∑ v : Fin (k + 1) → Λ, ursellCoeff incompat (fun i => (v i : Γ)) *
      ∏ i : Fin (k + 1), w (v i)

/-- Degree-`m` term of the polymer partition function `Z(Λ) = ∑_{m=0}^{|Λ|} z_m t^m`. -/
def polyZCoeff [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) (m : ℕ) : ℝ :=
  ∑ S ∈ (Λ.powerset.filter (IsCompatSet incompat)).filter (fun S => S.card = m),
    ∏ γ ∈ S, w γ

theorem polyZCoeff_zero [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) : polyZCoeff incompat w Λ 0 = 1 := by
  unfold polyZCoeff
  have hs : (Λ.powerset.filter (IsCompatSet incompat)).filter (fun S => S.card = 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · exact fun ⟨_, h⟩ => h
    · rintro rfl
      exact ⟨⟨Finset.empty_subset _, fun _ ha => absurd ha (Finset.notMem_empty _)⟩, rfl⟩
  rw [hs, Finset.sum_singleton, Finset.prod_empty]

theorem polyZCoeff_eq_zero_of_lt [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) {m : ℕ} (hm : Λ.card < m) :
    polyZCoeff incompat w Λ m = 0 := by
  unfold polyZCoeff
  apply Finset.sum_eq_zero
  intro S hS
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
  have hcard := (Finset.mem_filter.mp hS).2
  have := Finset.card_le_card hsub
  omega

theorem polymerZ_scaled_eq_sum [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) (t : ℝ) :
    polymerZ incompat (fun γ => t * w γ) Λ =
      ∑ m ∈ Finset.range (Λ.card + 1), polyZCoeff incompat w Λ m * t ^ m := by
  unfold polymerZ
  have hfib : (Λ.powerset.filter (IsCompatSet incompat)) =
      (Finset.range (Λ.card + 1)).biUnion fun m =>
        (Λ.powerset.filter (IsCompatSet incompat)).filter (fun S => S.card = m) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_range]
    constructor
    · rintro ⟨hS, hc⟩
      exact ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card hS), ⟨⟨hS, hc⟩, rfl⟩⟩
    · rintro ⟨_, _, ⟨hS, hc⟩, _⟩
      exact ⟨hS, hc⟩
  rw [hfib, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    unfold polyZCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = m := (Finset.mem_filter.mp hS).2
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    ring
  · intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- For `h_refl`, compatible tuples `Fin m → Λ` count each compatible `m`-subset `m!` times. -/
theorem sum_compatTuple_eq_factorial_mul_polyZCoeff [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat] (h_refl : ∀ γ, incompat γ γ)
    (w : Γ → ℝ) (Λ : Finset Γ) (m : ℕ) :
    (∑ v : Fin m → Λ,
      if IsCompatTuple incompat (fun i => (v i : Γ)) then ∏ i : Fin m, w (v i) else 0) =
      (m.factorial : ℝ) * polyZCoeff incompat w Λ m := by
  have hinj : ∀ (v : Fin m → Λ), IsCompatTuple incompat (fun i => (v i : Γ)) →
      Function.Injective v := by
    intro v hv i j hij
    by_contra hne
    exact hv i j hne (by simpa [congrArg Subtype.val hij] using h_refl (v i : Γ))
  let compatTuples := (Finset.univ : Finset (Fin m → Λ)).filter
    (fun v => IsCompatTuple incompat (fun i => (v i : Γ)))
  have hsum_filt :
      (∑ v : Fin m → Λ,
        if IsCompatTuple incompat (fun i => (v i : Γ)) then ∏ i : Fin m, w (v i) else 0) =
      ∑ v ∈ compatTuples, ∏ i : Fin m, w (v i) := by
    rw [← Finset.sum_filter]
  rw [hsum_filt]
  let img (v : Fin m → Λ) : Finset Γ := Finset.univ.image (fun i => (v i : Γ))
  let target := (Λ.powerset.filter (IsCompatSet incompat)).filter (fun S => S.card = m)
  have hmaps : ∀ v ∈ compatTuples, img v ∈ target := by
    intro v hv
    have hv_c : IsCompatTuple incompat (fun i => (v i : Γ)) := (Finset.mem_filter.mp hv).2
    have hvi : Function.Injective (fun i => (v i : Γ)) :=
      Subtype.val_injective.comp (hinj v hv_c)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · intro γ hγ
      rcases Finset.mem_image.mp hγ with ⟨i, _, rfl⟩
      exact (v i).2
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      exact hv_c i j (fun h => hab (congrArg (fun x => (v x : Γ)) h))
    · rw [Finset.card_image_of_injective _ hvi, Finset.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold polyZCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS_sub : S ⊆ Λ :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
  have hS_compat : IsCompatSet incompat S :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
  have hS_card : S.card = m := (Finset.mem_filter.mp hS).2
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let g : Equiv.Perm (Fin m) → (Fin m → Λ) := fun σ i => ⟨(e (σ i) : Γ), hS_sub (e (σ i)).2⟩
  have hfib_bij : ∑ v ∈ compatTuples.filter (fun v => img v = S), ∏ i : Fin m, w (v i) =
      ∑ _σ : Equiv.Perm (Fin m), ∏ γ ∈ S, w γ := by
    refine Finset.sum_bij'
      (fun v hv =>
        have hv_c := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hv_img : img v = S := (Finset.mem_filter.mp hv).2
        have hmem_S : ∀ i, (v i : Γ) ∈ S := fun i =>
          hv_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        Equiv.ofBijective (fun i => e.symm ⟨(v i : Γ), hmem_S i⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j hij => hinj v hv_c (by
              have hval := congrArg (fun x => (e x : Γ)) hij
              simp only [Equiv.apply_symm_apply] at hval
              exact Subtype.ext hval), rfl⟩))
      (fun σ _ => g σ) ?_ ?_ ?_ ?_ ?_
    · intro v _
      simp only [Finset.mem_univ]
    · intro σ _
      have hg_inj : Function.Injective (fun i => (g σ i : Γ)) :=
        fun i j hij => σ.injective (e.injective (Subtype.ext hij))
      have hg_img : img (g σ) = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro γ hγ
          rcases Finset.mem_image.mp hγ with ⟨i, _, rfl⟩
          exact (e (σ i)).2
        · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin, hS_card]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hg_img⟩
      intro i j hij
      apply hS_compat
      · exact (e (σ i)).2
      · exact (e (σ j)).2
      · exact fun heq => hij (hg_inj heq)
    · intro v _
      ext i
      simp [g]
    · intro σ _
      ext i
      simp [g]
    · intro v hv
      have hv_c := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hv_img : img v = S := (Finset.mem_filter.mp hv).2
      rw [← hv_img]
      exact (Finset.prod_image fun i _ j _ hij =>
        hinj v hv_c (Subtype.ext hij)).symm
  rw [hfib_bij, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-! ### Graph Connected Components and Edge-Count Bound -/

/-- Edges inside `F` that are non-diagonal and have both endpoints in `V`. -/
def inducedEdges {M : ℕ} (V : Finset (Fin M)) (F : Finset (Sym2 (Fin M))) :
    Finset (Sym2 (Fin M)) :=
  F.filter fun e => ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ V

/-- Adjacency relation induced by `E` on `V`. -/
def compAdj {M : ℕ} (V : Finset (Fin M)) (E : Finset (Sym2 (Fin M))) (u v : Fin M) : Prop :=
  s(u, v) ∈ inducedEdges V E

theorem compAdj_symm {M : ℕ} {V : Finset (Fin M)} {E : Finset (Sym2 (Fin M))} {u v : Fin M}
    (h : compAdj V E u v) : compAdj V E v u := by
  unfold compAdj at h ⊢
  rwa [Sym2.eq_swap]

theorem reflTransGen_compAdj_symm {M : ℕ} {V : Finset (Fin M)} {E : Finset (Sym2 (Fin M))}
    {x y : Fin M} (h : Relation.ReflTransGen (compAdj V E) x y) :
    Relation.ReflTransGen (compAdj V E) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (compAdj_symm hab) ih

theorem reflTransGen_compAdj_left_mem {M : ℕ} {V : Finset (Fin M)} {E : Finset (Sym2 (Fin M))}
    {x y : Fin M} (hy : y ∈ V) (h : Relation.ReflTransGen (compAdj V E) x y) : x ∈ V := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy
  | head hab _ => exact (Finset.mem_filter.mp hab).2.2 x (Sym2.mem_iff.mpr (Or.inl rfl))

/-- Connected component of `x` in `(V, E)`. -/
noncomputable def compOf {M : ℕ} (V : Finset (Fin M)) (E : Finset (Sym2 (Fin M)))
    (x : Fin M) : Finset (Fin M) := by
  classical
  exact V.filter (fun y => Relation.ReflTransGen (compAdj V E) x y)

theorem mem_compOf_self {M : ℕ} {V : Finset (Fin M)} {E : Finset (Sym2 (Fin M))} {x : Fin M}
    (hx : x ∈ V) : x ∈ compOf V E x := by
  classical
  exact Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩

theorem compOf_subset {M : ℕ} {V : Finset (Fin M)} {E : Finset (Sym2 (Fin M))} {x : Fin M} :
    compOf V E x ⊆ V := by
  classical
  exact Finset.filter_subset _ V

theorem compOf_symm {M : ℕ} {V : Finset (Fin M)} {E : Finset (Sym2 (Fin M))} {x y : Fin M}
    (h : y ∈ compOf V E x) : x ∈ compOf V E y := by
  classical
  rcases Finset.mem_filter.mp h with ⟨hyV, hrt⟩
  exact Finset.mem_filter.mpr
    ⟨reflTransGen_compAdj_left_mem hyV hrt, reflTransGen_compAdj_symm hrt⟩

theorem compOf_eq_of_mem {M : ℕ} {V : Finset (Fin M)} {E : Finset (Sym2 (Fin M))} {x y : Fin M}
    (h : y ∈ compOf V E x) : compOf V E y = compOf V E x := by
  classical
  have hy : Relation.ReflTransGen (compAdj V E) x y := (Finset.mem_filter.mp h).2
  have hyx : Relation.ReflTransGen (compAdj V E) y x :=
    (Finset.mem_filter.mp (compOf_symm h)).2
  ext z
  simp only [compOf, Finset.mem_filter]
  exact ⟨fun ⟨hz, h1⟩ => ⟨hz, hy.trans h1⟩, fun ⟨hz, h1⟩ => ⟨hz, hyx.trans h1⟩⟩

theorem compOf_mono {M : ℕ} {V : Finset (Fin M)} {E₁ E₂ : Finset (Sym2 (Fin M))}
    (hE : E₁ ⊆ E₂) (x : Fin M) : compOf V E₁ x ⊆ compOf V E₂ x := by
  classical
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hyV, hrt⟩
  refine Finset.mem_filter.mpr ⟨hyV, ?_⟩
  clear hyV hy
  induction hrt with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rcases Finset.mem_filter.mp hab with ⟨huE, hnd, hall⟩
    exact ih.tail (Finset.mem_filter.mpr ⟨hE huE, hnd, hall⟩)

/-- Set of connected components of `(V, E)`. -/
noncomputable def graphComponents {M : ℕ} (V : Finset (Fin M)) (E : Finset (Sym2 (Fin M))) :
    Finset (Finset (Fin M)) :=
  V.image (compOf V E)

theorem graphComponents_insert_le {M : ℕ} (V : Finset (Fin M)) (E : Finset (Sym2 (Fin M)))
    (e : Sym2 (Fin M)) :
    (graphComponents V E).card ≤ (graphComponents V (insert e E)).card + 1 := by
  classical
  induction e using Sym2.ind with | _ a b =>
  by_cases hab : a ≠ b ∧ a ∈ V ∧ b ∈ V
  swap
  · have hind : inducedEdges V (insert s(a, b) E) = inducedEdges V E := by
      ext f
      simp only [inducedEdges, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hf, hnd, hall⟩
        · exfalso
          apply hab
          refine ⟨fun h => hnd (Sym2.mk_isDiag_iff.mpr h), hall a (by simp), hall b (by simp)⟩
        · exact ⟨hf, hnd, hall⟩
      · rintro ⟨hf, hnd, hall⟩
        exact ⟨Or.inr hf, hnd, hall⟩
    have heq : ∀ x, compOf V (insert s(a, b) E) x = compOf V E x := fun x => by
      simp only [compOf]
      rw [show compAdj V (insert s(a, b) E) = compAdj V E from by funext u v; simp [compAdj, hind]]
    have hgc : graphComponents V (insert s(a, b) E) = graphComponents V E :=
      Finset.image_congr fun x _ => heq x
    rw [hgc]; omega
  · rcases hab with ⟨hne, haV, hbV⟩
    have hadj_ab : compAdj V (insert s(a, b) E) a b :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
        fun h => hne (Sym2.mk_isDiag_iff.mp h),
        fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
    by_cases hsame : b ∈ compOf V E a
    · have hrt_ab : Relation.ReflTransGen (compAdj V E) a b := (Finset.mem_filter.mp hsame).2
      have hrt_ba : Relation.ReflTransGen (compAdj V E) b a :=
        (Finset.mem_filter.mp (compOf_symm hsame)).2
      have heq : ∀ x, compOf V (insert s(a, b) E) x = compOf V E x := fun x => by
        apply Finset.Subset.antisymm _ (compOf_mono (Finset.subset_insert _ _) x)
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyV, hrt⟩
        refine Finset.mem_filter.mpr ⟨hyV, ?_⟩
        clear hyV hy
        induction hrt with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases Finset.mem_filter.mp hstep with ⟨hmem, hnd, hall⟩
          rcases Finset.mem_insert.mp hmem with heq_e | hmemE
          · rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ih.trans hrt_ab
            · exact ih.trans hrt_ba
          · exact ih.tail (Finset.mem_filter.mpr ⟨hmemE, hnd, hall⟩)
      have hgc : graphComponents V (insert s(a, b) E) = graphComponents V E :=
        Finset.image_congr fun x _ => heq x
      rw [hgc]; omega
    · let C0 := graphComponents V E
      let C1 := graphComponents V (insert s(a, b) E)
      let Ca := compOf V E a
      let Cb := compOf V E b
      let Cab := compOf V (insert s(a, b) E) a
      have hCab_mem : Cab ∈ C1 := Finset.mem_image_of_mem _ haV
      have hCab_not_C0 : Cab ∉ C0 := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨y, _, hy_eq⟩
        have ha_in_y : a ∈ compOf V E y := by rw [hy_eq]; exact mem_compOf_self haV
        have hCa_eq : compOf V E y = Ca := (compOf_eq_of_mem ha_in_y).symm
        rw [hCa_eq] at hy_eq
        have hb_in_Cab : b ∈ Cab :=
          Finset.mem_filter.mpr ⟨hbV, Relation.ReflTransGen.single hadj_ab⟩
        rw [← hy_eq] at hb_in_Cab
        exact hsame hb_in_Cab
      have hkeep : ∀ S ∈ C0, S ≠ Ca → S ≠ Cb → S ∈ C1 := by
        intro S hS hne_a hne_b
        rcases Finset.mem_image.mp hS with ⟨x, hxV, rfl⟩
        have ha_not : a ∉ compOf V E x := fun ha_x => hne_a (compOf_eq_of_mem ha_x).symm
        have hb_not : b ∉ compOf V E x := fun hb_x => hne_b (compOf_eq_of_mem hb_x).symm
        suffices heq : compOf V (insert s(a, b) E) x = compOf V E x by
          rw [← heq]; exact Finset.mem_image_of_mem _ hxV
        apply Finset.Subset.antisymm _ (compOf_mono (Finset.subset_insert _ _) x)
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyV, hrt⟩
        have hprop : Relation.ReflTransGen (compAdj V E) x y ∧ a ≠ y ∧ b ≠ y := by
          clear hyV hy
          induction hrt with
          | refl =>
            exact ⟨Relation.ReflTransGen.refl,
              fun h => ha_not (h.symm ▸ mem_compOf_self hxV),
              fun h => hb_not (h.symm ▸ mem_compOf_self hxV)⟩
          | @tail w z _ hstep ih =>
            rcases ih with ⟨hw_rt, hwa, hwb⟩
            rcases Finset.mem_filter.mp hstep with ⟨hmem, hnd, hall⟩
            rcases Finset.mem_insert.mp hmem with heq_e | hmemE
            · exfalso
              rcases Sym2.eq_iff.mp heq_e with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hwa rfl
              · exact hwb rfl
            · have hz_rt : Relation.ReflTransGen (compAdj V E) x z :=
                hw_rt.tail (Finset.mem_filter.mpr ⟨hmemE, hnd, hall⟩)
              have hzV : z ∈ V := hall z (by simp)
              have hz_mem : z ∈ compOf V E x := Finset.mem_filter.mpr ⟨hzV, hz_rt⟩
              exact ⟨hz_rt, fun h => ha_not (h ▸ hz_mem), fun h => hb_not (h ▸ hz_mem)⟩
        exact Finset.mem_filter.mpr ⟨hyV, hprop.1⟩
      have hsub : (C0.erase Ca).erase Cb ⊆ C1.erase Cab := by
        intro S hS
        rw [Finset.mem_erase, Finset.mem_erase] at hS
        rcases hS with ⟨hne_b, hne_a, hSC0⟩
        exact Finset.mem_erase.mpr ⟨fun heq => hCab_not_C0 (heq ▸ hSC0), hkeep S hSC0 hne_a hne_b⟩
      have hcard_le := Finset.card_le_card hsub
      have hc1 : C0.card - 2 ≤ ((C0.erase Ca).erase Cb).card := by
        have := Finset.pred_card_le_card_erase (s := C0) (a := Ca)
        have := Finset.pred_card_le_card_erase (s := C0.erase Ca) (a := Cb)
        omega
      have hc2 : (C1.erase Cab).card = C1.card - 1 := Finset.card_erase_of_mem hCab_mem
      have hc3 : 1 ≤ C1.card := Finset.card_pos.mpr ⟨Cab, hCab_mem⟩
      change C0.card ≤ C1.card + 1
      omega

/-- Edge-counting inequality: `|V| ≤ |components(V, E)| + |E|`. -/
theorem card_le_graphComponents_add_edges {M : ℕ} (V : Finset (Fin M))
    (E : Finset (Sym2 (Fin M))) :
    V.card ≤ (graphComponents V E).card + E.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have hcomp : ∀ x ∈ V, compOf V ∅ x = {x} := by
      intro x hxV
      ext y
      simp only [compOf, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hrt⟩
        cases hrt with
        | refl => rfl
        | tail _ h => exact absurd (Finset.mem_filter.mp h).1 (Finset.notMem_empty _)
      · rintro rfl
        exact ⟨hxV, Relation.ReflTransGen.refl⟩
    have hgc : graphComponents V ∅ = V.image (fun x => ({x} : Finset (Fin M))) :=
      Finset.image_congr hcomp
    rw [hgc, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
      Finset.card_empty, add_zero]
  | @insert e E he_not ih =>
    have hstep := graphComponents_insert_le V E e
    rw [Finset.card_insert_of_notMem he_not]
    omega

/-- All non-diagonal edges with both endpoints in `V`. -/
def allEdgesOn {M : ℕ} (V : Finset (Fin M)) : Finset (Sym2 (Fin M)) :=
  ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).image (fun p => s(p.1, p.2))

theorem mem_allEdgesOn_iff {M : ℕ} {V : Finset (Fin M)} {e : Sym2 (Fin M)} :
    e ∈ allEdgesOn V ↔ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ V := by
  induction e using Sym2.ind with | _ a b =>
  unfold allEdgesOn
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, heq⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hxy
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun h => hxy.2 (Sym2.mk_isDiag_iff.mp h), fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hxy.1.1; exact hxy.1.2]
    · refine ⟨fun h => hxy.2 (Sym2.mk_isDiag_iff.mp h).symm, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hxy.1.2; exact hxy.1.1]
  · rintro ⟨hnd, hall⟩
    refine ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hall a (by simp), hall b (by simp)⟩,
        fun h => hnd (Sym2.mk_isDiag_iff.mp h)⟩, rfl⟩

/-- Spanning trees on vertex subset `V ⊆ Fin M`. -/
def IsTreeOn {M : ℕ} (V : Finset (Fin M)) (T : Finset (Sym2 (Fin M))) : Prop :=
  T ⊆ allEdgesOn V ∧ (∃ r ∈ V, compOf V T r = V) ∧ T.card + 1 = V.card

/-- Finset of all spanning trees on vertex subset `V`. -/
noncomputable def treesOn {M : ℕ} (V : Finset (Fin M)) :
    Finset (Finset (Sym2 (Fin M))) := by
  classical
  exact (allEdgesOn V).powerset.filter (IsTreeOn V)

theorem mem_treesOn_iff {M : ℕ} {V : Finset (Fin M)} {T : Finset (Sym2 (Fin M))} :
    T ∈ treesOn V ↔ IsTreeOn V T := by
  classical
  simp only [treesOn, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem isTreeOn_of_isSpanningTree {k : ℕ} {E_G T : Finset (Sym2 (Fin (k + 1)))}
    (hloop : IsLoopFree E_G) (hT : IsSpanningTree E_G T) :
    IsTreeOn (Finset.univ : Finset (Fin (k + 1))) T := by
  classical
  refine ⟨fun e he => mem_allEdgesOn_iff.mpr ⟨hloop e (hT.1 he), fun _ _ => Finset.mem_univ _⟩,
    ⟨0, Finset.mem_univ _, ?_⟩, ?_⟩
  · have hreach : ∀ d (x : Fin (k + 1)), x ∈ bfsReach T d →
        x ∈ compOf (Finset.univ : Finset (Fin (k + 1))) T 0 := by
      intro d x hx
      induction d generalizing x with
      | zero =>
        simp only [bfsReach, Finset.mem_singleton] at hx
        subst hx
        exact mem_compOf_self (Finset.mem_univ _)
      | succ d ih =>
        rcases Finset.mem_union.mp hx with hx0 | hx1
        · exact ih x hx0
        · rcases Finset.mem_filter.mp hx1 with ⟨_, u, hu, he⟩
          have hu_rt := (Finset.mem_filter.mp (ih u hu)).2
          have hadj : compAdj Finset.univ T u x := Finset.mem_filter.mpr
            ⟨he, hloop _ (hT.1 he), fun _ _ => Finset.mem_univ _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_rt.tail hadj⟩
    ext x
    simp only [Finset.mem_univ, iff_true]
    exact hreach k x (hT.2.1 (Finset.mem_univ x))
  · simpa [Finset.card_univ, Fintype.card_fin] using hT.2.2

theorem isTreeOn_compOf_all {M : ℕ} {V : Finset (Fin M)} {T : Finset (Sym2 (Fin M))}
    (hT : IsTreeOn V T) {x : Fin M} (hx : x ∈ V) : compOf V T x = V := by
  rcases hT.2.1 with ⟨r, _, hr_eq⟩
  have hx_r : x ∈ compOf V T r := hr_eq.symm ▸ hx
  rw [compOf_eq_of_mem hx_r, hr_eq]

/-! ### Ordered Partition Counting and Pinned Spanning-Tree Bound -/

/-- Sum over ordered `d`-partitions of `V'` into nonempty disjoint subsets covering `V'`. -/
def IsOrderedPartition {α : Type*} [DecidableEq α] (V' : Finset α) {d : ℕ}
    (π : Fin d → Finset α) : Prop :=
  (∀ j, (π j).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (π i) (π j)) ∧
    ((Finset.univ : Finset (Fin d)).biUnion π = V')

instance {α : Type*} [DecidableEq α] (V' : Finset α) {d : ℕ} (π : Fin d → Finset α) :
    Decidable (IsOrderedPartition V' π) :=
  inferInstanceAs (Decidable ((∀ j, (π j).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (π i) (π j)) ∧
    ((Finset.univ : Finset (Fin d)).biUnion π = V')))

theorem ordered_partition_sum_eq {α : Type*} [DecidableEq α] (d : ℕ) :
    ∀ (V' : Finset α) (f : ℕ → ℝ),
      (∑ π ∈ (Finset.univ : Finset (Fin d → V'.powerset)).filter
          (fun π => IsOrderedPartition V' (fun j => (π j : Finset α))),
        ∏ j : Fin d, ((((π j : Finset α).card).factorial : ℝ) * f (π j : Finset α).card)) =
      ((V'.card.factorial : ℝ)) *
        ∑ s ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (V'.card + 1))).filter
          (fun s => (∀ j, 1 ≤ s j ∧ s j ≤ V'.card) ∧ ∑ j, s j = V'.card),
          ∏ j : Fin d, f (s j) := by
  induction d with
  | zero =>
    intro V' f
    by_cases hV : V' = ∅
    · subst hV
      have h1 : (Finset.univ : Finset (Fin 0 → (∅ : Finset α).powerset)).filter
          (fun π => IsOrderedPartition (∅ : Finset α) (fun j => (π j : Finset α))) =
          {fun j => j.elim0} := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext j; exact j.elim0
        · rintro rfl; refine ⟨fun j => j.elim0, fun i => i.elim0, ?_⟩; simp
      have h2 : (Fintype.piFinset (fun _ : Fin 0 => Finset.range ((∅ : Finset α).card + 1))).filter
          (fun s => (∀ j, 1 ≤ s j ∧ s j ≤ (∅ : Finset α).card) ∧
            ∑ j, s j = (∅ : Finset α).card) = {fun j => j.elim0} := by
        ext s
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _; ext j; exact j.elim0
        · rintro rfl; exact ⟨fun j => j.elim0, ⟨fun j => j.elim0, by simp⟩⟩
      rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]
      simp only [Finset.card_empty, Nat.factorial_zero, Nat.cast_one, Finset.univ_eq_empty,
        Finset.prod_empty, one_mul]
    · have h1 : (Finset.univ : Finset (Fin 0 → V'.powerset)).filter
          (fun π => IsOrderedPartition V' (fun j => (π j : Finset α))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        have hbi := (Finset.mem_filter.mp hπ).2.2.2
        simp only [Finset.univ_eq_empty, Finset.biUnion_empty] at hbi
        exact hV hbi.symm
      have h2 : (Fintype.piFinset (fun _ : Fin 0 => Finset.range (V'.card + 1))).filter
          (fun s => (∀ j, 1 ≤ s j ∧ s j ≤ V'.card) ∧ ∑ j, s j = V'.card) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have hsum := (Finset.mem_filter.mp hs).2.2
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
        exact hV (Finset.card_eq_zero.mp hsum.symm)
      rw [h1, h2]; simp
  | @succ d ih =>
    intro V' f
    let lhsSet := (Finset.univ : Finset (Fin (d + 1) → V'.powerset)).filter
      (fun π => IsOrderedPartition V' (fun j => (π j : Finset α)))
    let headSet := V'.powerset.filter Finset.Nonempty
    have hfib : ∀ π ∈ lhsSet, (π 0 : Finset α) ∈ headSet := by
      intro π hπ
      have hop := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hop.1 0⟩
      exact Finset.mem_powerset.mp (π 0).2
    rw [← Finset.sum_fiberwise_of_maps_to hfib]
    have hhead_split : ∀ U ∈ headSet,
        (∑ π ∈ lhsSet.filter (fun π => (π 0 : Finset α) = U),
          ∏ j : Fin (d + 1), (((π j : Finset α).card.factorial : ℝ) * f (π j : Finset α).card)) =
        ((U.card.factorial : ℝ) * f U.card) *
          (((V' \ U).card.factorial : ℝ) *
            ∑ s ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range ((V' \ U).card + 1))).filter
              (fun s => (∀ j, 1 ≤ s j ∧ s j ≤ (V' \ U).card) ∧ ∑ j, s j = (V' \ U).card),
              ∏ j : Fin d, f (s j)) := by
      intro U hU
      have hUV : U ⊆ V' := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hUne : U.Nonempty := (Finset.mem_filter.mp hU).2
      let restSet := (Finset.univ : Finset (Fin d → (V' \ U).powerset)).filter
        (fun π' => IsOrderedPartition (V' \ U) (fun j => (π' j : Finset α)))
      have hbij : ∑ π ∈ lhsSet.filter (fun π => (π 0 : Finset α) = U),
            ∏ j : Fin (d + 1),
              (((π j : Finset α).card.factorial : ℝ) * f (π j : Finset α).card) =
          ∑ π' ∈ restSet, ((U.card.factorial : ℝ) * f U.card) *
            ∏ j : Fin d, (((π' j : Finset α).card.factorial : ℝ) * f (π' j : Finset α).card) := by
        refine Finset.sum_bij'
          (fun π hπ => fun j => ⟨(π j.succ : Finset α), Finset.mem_powerset.mpr (by
            have hop := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
            have h0 : (π 0 : Finset α) = U := (Finset.mem_filter.mp hπ).2
            intro x hx
            rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · rw [← hop.2.2]
              exact Finset.mem_biUnion.mpr ⟨j.succ, Finset.mem_univ _, hx⟩
            · have hdisj := hop.2.1 0 j.succ (Fin.succ_ne_zero j).symm
              dsimp only at hdisj
              rw [h0] at hdisj
              exact Finset.disjoint_right.mp hdisj hx)⟩)
          (fun π' _ => Fin.cons ⟨U, Finset.mem_powerset.mpr hUV⟩
            (fun j => ⟨(π' j : Finset α),
              Finset.mem_powerset.mpr
                ((Finset.mem_powerset.mp (π' j).2).trans Finset.sdiff_subset)⟩))
          ?_ ?_ ?_ ?_ ?_
        · intro π hπ
          have hop := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
          have h0 : (π 0 : Finset α) = U := (Finset.mem_filter.mp hπ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => hop.1 j.succ,
            fun i j hij => hop.2.1 i.succ j.succ (Fin.succ_injective _ |>.ne hij), ?_⟩⟩
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨j, hj⟩
            have hxV : x ∈ V' := by
              rw [← hop.2.2]
              exact Finset.mem_biUnion.mpr ⟨j.succ, Finset.mem_univ _, hj⟩
            have hdisj := hop.2.1 0 j.succ (Fin.succ_ne_zero j).symm
            dsimp only at hdisj
            rw [h0] at hdisj
            exact ⟨hxV, Finset.disjoint_right.mp hdisj hj⟩
          · rintro ⟨hxV, hxU⟩
            have hx_bi : x ∈ (Finset.univ : Finset (Fin (d + 1))).biUnion
                (fun i => (π i : Finset α)) := by
              rw [hop.2.2]; exact hxV
            rcases Finset.mem_biUnion.mp hx_bi with ⟨i, _, hi⟩
            cases i using Fin.cases with
            | zero => exact absurd (h0 ▸ hi) hxU
            | succ j => exact ⟨j, hi⟩
        · intro π' hπ'
          have hop' := (Finset.mem_filter.mp hπ').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · intro i
            cases i using Fin.cases with | zero => exact hUne | succ j => exact hop'.1 j
          · intro i₁ i₂ hne
            cases i₁ using Fin.cases with
            | zero =>
              cases i₂ using Fin.cases with
              | zero => exact absurd rfl hne
              | succ j =>
                rw [Finset.disjoint_right]
                intro x hx hxU
                exact (Finset.mem_sdiff.mp
                  (Finset.mem_powerset.mp (π' j).2 hx)).2 hxU
            | succ j₁ =>
              cases i₂ using Fin.cases with
              | zero =>
                rw [Finset.disjoint_left]
                intro x hx hxU
                exact (Finset.mem_sdiff.mp
                  (Finset.mem_powerset.mp (π' j₁).2 hx)).2 hxU
              | succ j₂ =>
                exact hop'.2.1 j₁ j₂ (fun h => hne (congrArg Fin.succ h))
          · ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi⟩
              cases i using Fin.cases with
              | zero => exact hUV hi
              | succ j => exact Finset.sdiff_subset (Finset.mem_powerset.mp (π' j).2 hi)
            · intro hxV
              by_cases hxU : x ∈ U
              · exact ⟨0, hxU⟩
              · have hxs : x ∈ V' \ U := Finset.mem_sdiff.mpr ⟨hxV, hxU⟩
                rw [← hop'.2.2] at hxs
                rcases Finset.mem_biUnion.mp hxs with ⟨j, _, hj⟩
                exact ⟨j.succ, hj⟩
        · intro π hπ
          ext j x
          cases j using Fin.cases with
          | zero => simp [(Finset.mem_filter.mp hπ).2]
          | succ j => simp
        · intro π' _
          ext j x; simp
        · intro π hπ
          rw [Fin.prod_univ_succ]
          dsimp only
          rw [(Finset.mem_filter.mp hπ).2]
      rw [hbij, ← Finset.mul_sum, ih (V' \ U) f]
    rw [Finset.sum_congr rfl hhead_split]
    have hhead_sub : headSet = Finset.biUnion (Finset.Icc 1 V'.card)
        (fun k => V'.powersetCard k) := by
      ext U
      simp only [headSet, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hne⟩
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr hne
        exact ⟨U.card, ⟨hpos, Finset.card_le_card hsub⟩, ⟨hsub, rfl⟩⟩
      · rintro ⟨k, ⟨hk1, _⟩, ⟨hsub, hcard⟩⟩
        exact ⟨hsub, Finset.card_pos.mp (hcard ▸ hk1)⟩
    rw [hhead_sub, Finset.sum_biUnion]
    swap
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro U h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    have hrhs_fib :
        ∑ s ∈ (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range (V'.card + 1))).filter
            (fun s => (∀ j, 1 ≤ s j ∧ s j ≤ V'.card) ∧ ∑ j, s j = V'.card),
          ∏ j : Fin (d + 1), f (s j) =
        ∑ k ∈ Finset.Icc 1 V'.card,
          f k * ∑ s' ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (V'.card - k + 1))).filter
            (fun s' => (∀ j, 1 ≤ s' j ∧ s' j ≤ V'.card - k) ∧ ∑ j, s' j = V'.card - k),
            ∏ j : Fin d, f (s' j) := by
      let rhsSet := (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range (V'.card + 1))).filter
        (fun s => (∀ j, 1 ≤ s j ∧ s j ≤ V'.card) ∧ ∑ j, s j = V'.card)
      have hmap : ∀ s ∈ rhsSet, s 0 ∈ Finset.Icc 1 V'.card := fun s hs =>
        Finset.mem_Icc.mpr ((Finset.mem_filter.mp hs).2.1 0)
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_range := Finset.mem_Icc.mp hk
      let rhsRest := (Fintype.piFinset (fun _ : Fin d => Finset.range (V'.card - k + 1))).filter
        (fun s' => (∀ j, 1 ≤ s' j ∧ s' j ≤ V'.card - k) ∧ ∑ j, s' j = V'.card - k)
      have hbij_s : ∑ s ∈ rhsSet.filter (fun s => s 0 = k), ∏ j : Fin (d + 1), f (s j) =
          ∑ s' ∈ rhsRest, f k * ∏ j : Fin d, f (s' j) := by
        refine Finset.sum_bij'
          (fun s _ => fun j => s j.succ)
          (fun s' _ => Fin.cons k s') ?_ ?_ ?_ ?_ ?_
        · intro s hs
          have hs0 := (Finset.mem_filter.mp hs).2
          have hsprop := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
          have hsum_succ : ∑ j : Fin d, s j.succ = V'.card - k := by
            have := hsprop.2
            rw [Fin.sum_univ_succ, hs0] at this
            omega
          have hbound : ∀ j : Fin d, 1 ≤ s j.succ ∧ s j.succ ≤ V'.card - k := fun j => by
            have h0 := (hsprop.1 j.succ).1
            have hle : s j.succ ≤ ∑ i : Fin d, s i.succ :=
              Finset.single_le_sum (fun i _ => Nat.zero_le (s i.succ)) (Finset.mem_univ j)
            omega
          exact Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr (fun j => Finset.mem_range.mpr (by have := hbound j; omega)),
              ⟨hbound, hsum_succ⟩⟩
        · intro s' hs'
          have hs'prop := (Finset.mem_filter.mp hs').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr (fun j => Finset.mem_range.mpr ?_), ⟨fun j => ?_, ?_⟩⟩, rfl⟩
          · cases j using Fin.cases with
            | zero => simp; omega
            | succ j => have := (hs'prop.1 j).2; simp; omega
          · cases j using Fin.cases with
            | zero => exact hk_range
            | succ j => have := hs'prop.1 j; simp; omega
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, hs'prop.2]
            omega
        · intro s hs
          ext j
          cases j using Fin.cases with
          | zero => exact ((Finset.mem_filter.mp hs).2).symm
          | succ j => rfl
        · intro s' _
          ext j
          simp
        · intro s hs
          rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hs).2]
      rw [hbij_s, ← Finset.mul_sum]
    rw [hrhs_fib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_range := Finset.mem_Icc.mp hk
    have hcard_pc : ∀ U ∈ V'.powersetCard k,
        U.card = k ∧ (V' \ U).card = V'.card - k := fun U hU => by
      have hsub := (Finset.mem_powersetCard.mp hU).1
      have hck := (Finset.mem_powersetCard.mp hU).2
      exact ⟨hck, by rw [Finset.card_sdiff_of_subset hsub, hck]⟩
    let S_tail := ∑ s' ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (V'.card - k + 1))).filter
        (fun s' => (∀ j, 1 ≤ s' j ∧ s' j ≤ V'.card - k) ∧ ∑ j, s' j = V'.card - k),
      ∏ j : Fin d, f (s' j)
    have hconst : ∑ U ∈ V'.powersetCard k,
          ((U.card.factorial : ℝ) * f U.card) *
            (((V' \ U).card.factorial : ℝ) *
              ∑ s' ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range ((V' \ U).card + 1))).filter
                (fun s' => (∀ j, 1 ≤ s' j ∧ s' j ≤ (V' \ U).card) ∧ ∑ j, s' j = (V' \ U).card),
                ∏ j : Fin d, f (s' j)) =
        ∑ _U ∈ V'.powersetCard k,
          (((k.factorial : ℝ) * f k) * (((V'.card - k).factorial : ℝ) * S_tail)) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rcases hcard_pc U hU with ⟨hc1, hc2⟩
      rw [hc1, hc2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have hchoose : (Nat.choose V'.card k : ℝ) * (k.factorial : ℝ) * ((V'.card - k).factorial : ℝ) =
        (V'.card.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_range.2
    change (Nat.choose V'.card k : ℝ) * (((k.factorial : ℝ) * f k) *
        (((V'.card - k).factorial : ℝ) * S_tail)) = (V'.card.factorial : ℝ) * (f k * S_tail)
    calc
      (Nat.choose V'.card k : ℝ) * (((k.factorial : ℝ) * f k) *
          (((V'.card - k).factorial : ℝ) * S_tail))
          = ((Nat.choose V'.card k : ℝ) * (k.factorial : ℝ) * ((V'.card - k).factorial : ℝ)) *
              (f k * S_tail) := by ring
      _ = (V'.card.factorial : ℝ) * (f k * S_tail) := by rw [hchoose]

/-- Inductive Kotecký–Preiss tree envelope `B m γ₀`. -/
noncomputable def kpTreeEnv [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) : ℕ → Γ → ℝ
  | 0, γ => |w γ|
  | m + 1, γ =>
    |w γ| * ∑ d ∈ Finset.Icc 1 (m + 1), (1 / (d.factorial : ℝ)) *
      ∑ s ∈ ((Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (m + 1))).filter
        (fun s => ∑ j, s j = m + 1)).attach,
        ∏ j : Fin d, ∑ γ' ∈ Λ.filter (incompat γ),
          kpTreeEnv incompat w Λ (s.1 j - 1) γ'
termination_by m => m
decreasing_by
  have hs := Finset.mem_filter.mp s.2
  have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hs.1 j)
  omega

theorem kpTreeEnv_nonneg [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) (m : ℕ) (γ : Γ) :
    0 ≤ kpTreeEnv incompat w Λ m γ := by
  induction m using Nat.strong_induction_on generalizing γ with
  | ind m ih =>
    cases m with
    | zero => simp [kpTreeEnv]
    | succ m =>
      rw [kpTreeEnv]
      refine mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun d _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
          Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun γ' _ => ?_))
      have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp s.2).1 j)
      exact ih (s.1 j - 1) (by omega) γ'

theorem sum_kpTreeEnv_le_exp [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w a : Γ → ℝ) (Λ : Finset Γ)
    (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ)
    (N : ℕ) :
    ∀ γ ∈ Λ, ∑ m ∈ Finset.range (N + 1), kpTreeEnv incompat w Λ m γ ≤
      |w γ| * Real.exp (a γ) := by
  induction N with
  | zero =>
    intro γ hγ
    rw [Finset.range_one, Finset.sum_singleton, kpTreeEnv]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (ha_nonneg γ hγ))
  | succ N ih =>
    intro γ hγ
    have hsplit : ∑ m ∈ Finset.range (N + 2), kpTreeEnv incompat w Λ m γ =
        kpTreeEnv incompat w Λ 0 γ +
          ∑ m ∈ Finset.range (N + 1), kpTreeEnv incompat w Λ (m + 1) γ := by
      rw [Finset.sum_range_succ']
      ring
    rw [hsplit]
    let S_k := fun k => ∑ γ' ∈ Λ.filter (incompat γ), kpTreeEnv incompat w Λ k γ'
    have hS_nn : ∀ k, 0 ≤ S_k k := fun k => Finset.sum_nonneg fun _ _ => kpTreeEnv_nonneg _ _ _ _ _
    have hm1 : ∀ m ∈ Finset.range (N + 1),
        kpTreeEnv incompat w Λ (m + 1) γ = |w γ| *
          ∑ d ∈ Finset.Icc 1 (m + 1), (1 / (d.factorial : ℝ)) *
            ∑ s ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
              (fun s => ∑ j, s j = m + 1), ∏ j : Fin d, S_k (s j - 1) := by
      intro m hm
      have hm_le : m + 1 ≤ N + 1 := Finset.mem_range.mp hm
      rw [kpTreeEnv]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      rw [Finset.sum_attach
        ((Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (m + 1))).filter
          (fun s => ∑ j, s j = m + 1))
        (fun s => ∏ j : Fin d, S_k (s j - 1))]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, hsum⟩
        exact ⟨fun j => ⟨(h1 j).1, (h1 j).2.trans hm_le⟩, hsum⟩
      · rintro ⟨h1, hsum⟩
        refine ⟨fun j => ⟨(h1 j).1, ?_⟩, hsum⟩
        have hle : s j ≤ ∑ i, s i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
    rw [Finset.sum_congr rfl hm1, ← Finset.mul_sum]
    have hle_tail :
        (∑ m ∈ Finset.range (N + 1),
          ∑ d ∈ Finset.Icc 1 (m + 1), (1 / (d.factorial : ℝ)) *
            ∑ s ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
              (fun s => ∑ j, s j = m + 1), ∏ j : Fin d, S_k (s j - 1)) ≤
        ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) *
          (∑ γ' ∈ Λ.filter (incompat γ), ∑ k ∈ Finset.range (N + 1),
            kpTreeEnv incompat w Λ k γ') ^ d := by
      have hexp_d : ∀ d ∈ Finset.Icc 1 (N + 1),
          (∑ γ' ∈ Λ.filter (incompat γ), ∑ k ∈ Finset.range (N + 1),
            kpTreeEnv incompat w Λ k γ') ^ d =
          ∑ s ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (N + 1)),
            ∏ j : Fin d, S_k (s j) := by
        intro d _
        rw [Finset.sum_comm, Finset.sum_pow']
      calc
        ∑ m ∈ Finset.range (N + 1), ∑ d ∈ Finset.Icc 1 (m + 1), (1 / (d.factorial : ℝ)) *
            ∑ s ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
              (fun s => ∑ j, s j = m + 1), ∏ j : Fin d, S_k (s j - 1)
            ≤ ∑ m ∈ Finset.range (N + 1), ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) *
                ∑ s ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
                  (fun s => ∑ j, s j = m + 1), ∏ j : Fin d, S_k (s j - 1) := by
              refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Finset.mem_range.mp hm)) fun d _ _ =>
                  mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun j _ => hS_nn _)
        _ = ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) *
              ∑ m ∈ Finset.range (N + 1),
                ∑ s ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
                  (fun s => ∑ j, s j = m + 1), ∏ j : Fin d, S_k (s j - 1) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
        _ ≤ ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) *
              (∑ γ' ∈ Λ.filter (incompat γ), ∑ k ∈ Finset.range (N + 1),
                kpTreeEnv incompat w Λ k γ') ^ d := by
              refine Finset.sum_le_sum fun d hd => ?_
              rw [hexp_d d hd]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              let mapShift : (Fin d → ℕ) → (Fin d → ℕ) := fun s j => s j - 1
              rw [← Finset.sum_biUnion]
              · have hinj : ∀ s₁ ∈ ((Finset.range (N + 1)).biUnion fun m =>
                    (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
                      (fun s => ∑ j, s j = m + 1)),
                    ∀ s₂ ∈ ((Finset.range (N + 1)).biUnion fun m =>
                    (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
                      (fun s => ∑ j, s j = m + 1)),
                    mapShift s₁ = mapShift s₂ → s₁ = s₂ := by
                  intro s₁ hs1 s₂ hs2 hmeq
                  rcases Finset.mem_biUnion.mp hs1 with ⟨m₁, _, hs1f⟩
                  rcases Finset.mem_biUnion.mp hs2 with ⟨m₂, _, hs2f⟩
                  ext j
                  have h1 := Finset.mem_Icc.mp
                    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs1f).1 j)
                  have h2 := Finset.mem_Icc.mp
                    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs2f).1 j)
                  have hfj := congrFun hmeq j
                  dsimp [mapShift] at hfj
                  omega
                calc
                  ∑ s ∈ (Finset.range (N + 1)).biUnion (fun m =>
                      (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
                        (fun s => ∑ j, s j = m + 1)),
                      ∏ j : Fin d, S_k (mapShift s j)
                      = ∑ s' ∈ ((Finset.range (N + 1)).biUnion fun m =>
                          (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (N + 1))).filter
                            (fun s => ∑ j, s j = m + 1)).image mapShift,
                          ∏ j : Fin d, S_k (s' j) := by
                        symm
                        exact Finset.sum_image (fun s₁ hs1 s₂ hs2 => hinj s₁ hs1 s₂ hs2)
                  _ ≤ ∑ s' ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (N + 1)),
                        ∏ j : Fin d, S_k (s' j) := by
                        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                          (fun _ _ _ => Finset.prod_nonneg fun _ _ => hS_nn _)
                        intro s' hs'
                        rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
                        rcases Finset.mem_biUnion.mp hs with ⟨m, _, hsf⟩
                        rw [Fintype.mem_piFinset]
                        intro j
                        have h1 := Finset.mem_Icc.mp
                          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hsf).1 j)
                        exact Finset.mem_range.mpr (by dsimp [mapShift]; omega)
              · intro m₁ _ m₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro s h1 h2
                have e1 := (Finset.mem_filter.mp h1).2
                have e2 := (Finset.mem_filter.mp h2).2
                omega
    have ha_sum : ∑ γ' ∈ Λ.filter (incompat γ), ∑ k ∈ Finset.range (N + 1),
        kpTreeEnv incompat w Λ k γ' ≤ a γ := by
      calc
        ∑ γ' ∈ Λ.filter (incompat γ), ∑ k ∈ Finset.range (N + 1),
            kpTreeEnv incompat w Λ k γ'
            ≤ ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') :=
              Finset.sum_le_sum fun γ' hγ' => ih γ' (Finset.mem_filter.mp hγ').1
        _ ≤ a γ := h_kp γ hγ
    have hpow_le : ∀ d,
        (∑ γ' ∈ Λ.filter (incompat γ), ∑ k ∈ Finset.range (N + 1),
          kpTreeEnv incompat w Λ k γ') ^ d ≤ (a γ) ^ d := fun d =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        kpTreeEnv_nonneg _ _ _ _ _) ha_sum d
    have hsum_exp : 1 + ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) * (a γ) ^ d ≤
        Real.exp (a γ) := by
      have hexp := Real.sum_le_exp_of_nonneg (ha_nonneg γ hγ) (N + 2)
      have hsplit2 : ∑ d ∈ Finset.range (N + 2), (a γ) ^ d / (d.factorial : ℝ) =
          1 + ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) * (a γ) ^ d := by
        rw [Finset.sum_range_succ']
        have hIcc : Finset.Icc 1 (N + 1) = (Finset.range (N + 1)).image Nat.succ := by
          ext d
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨d - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Nat.succ_eq_add_one]
        ring
      linarith
    calc
      kpTreeEnv incompat w Λ 0 γ + |w γ| *
          ∑ m ∈ Finset.range (N + 1), ∑ d ∈ Finset.Icc 1 (m + 1), (1 / (d.factorial : ℝ)) * _
          ≤ |w γ| + |w γ| * ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) *
              (∑ γ' ∈ Λ.filter (incompat γ), ∑ k ∈ Finset.range (N + 1),
                kpTreeEnv incompat w Λ k γ') ^ d := by
            simp only [kpTreeEnv]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_tail (abs_nonneg _))
      _ ≤ |w γ| * (1 + ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) * (a γ) ^ d) := by
            have hstep : ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) *
                (∑ γ' ∈ Λ.filter (incompat γ), ∑ k ∈ Finset.range (N + 1),
                  kpTreeEnv incompat w Λ k γ') ^ d ≤
                ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d.factorial : ℝ)) * (a γ) ^ d :=
              Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hpow_le d) (by positivity)
            nlinarith [abs_nonneg (w γ)]
      _ ≤ |w γ| * Real.exp (a γ) := mul_le_mul_of_nonneg_left hsum_exp (abs_nonneg _)

end PolymerGas

end
end BotgeAnalysisLean
