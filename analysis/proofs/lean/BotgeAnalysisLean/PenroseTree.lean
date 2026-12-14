/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Penrose Tree-Graph Inequality and Alternating Cluster Sum Cancellation

Formalizes Penrose's (1967) BFS tree-graph identity and inequality on finite incompatibility
graphs `(Fin (k + 1), E_G)`:
1. Explicit computable BFS reachability `bfsReach`, vertex distance `bfsDepth`, and minimum
   parent selection `bfsParent`, yielding the canonical BFS spanning tree `penroseTree`.
2. Penrose maximal compatible supergraph `penroseMax E_G T` and interval characterization
   `penroseTree_eq_iff`: `penroseTree F = T ↔ penroseTree T = T ∧ T ⊆ F ∧ F ⊆ penroseMax E_G T`.
3. Sign-reversing involution on Boolean intervals `{F ⊆ M | T ⊆ F}`, yielding
   `ursellGraphSum_eq_sum_penroseMax`, **Penrose tree-graph inequality**
   `ursellGraphSum_norm_le_spanningTrees` (`|(ursellGraphSum E_G : ℝ)| ≤ (spanningTrees E_G).card`),
   and `compatIndicator_eq_sum_powerset`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open scoped BigOperators

/-! ### Graph Edges, BFS Connectivity, and Spanning Trees on `Fin (k + 1)` -/

/-- A finite edge set `E : Finset (Sym2 (Fin n))` is loop-free if it contains no diagonal
edge `s(v, v)`. -/
def IsLoopFree {n : ℕ} (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ E, ¬ e.IsDiag

instance {n : ℕ} (E : Finset (Sym2 (Fin n))) : Decidable (IsLoopFree E) :=
  inferInstanceAs (Decidable (∀ e ∈ E, ¬ e.IsDiag))

/-- One BFS expansion step from root `0 : Fin (k + 1)` along edges `F`. -/
def bfsStep {k : ℕ} (F : Finset (Sym2 (Fin (k + 1))))
    (S : Finset (Fin (k + 1))) : Finset (Fin (k + 1)) :=
  S ∪ Finset.univ.filter (fun v => ∃ u ∈ S, s(u, v) ∈ F)

/-- Set of vertices reachable from root `0 : Fin (k + 1)` in at most `d` steps along `F`. -/
def bfsReach {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) : ℕ → Finset (Fin (k + 1))
  | 0 => {0}
  | d + 1 => bfsStep F (bfsReach F d)

theorem bfsReach_mono {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) :
    ∀ d, bfsReach F d ⊆ bfsReach F (d + 1) := fun _ _ hv =>
  Finset.mem_union_left _ hv

theorem bfsReach_mono_le {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) : bfsReach F d₁ ⊆ bfsReach F d₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih => exact ih.trans (bfsReach_mono F m)

theorem zero_mem_bfsReach {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) (d : ℕ) :
    (0 : Fin (k + 1)) ∈ bfsReach F d :=
  bfsReach_mono_le F (Nat.zero_le d) (Finset.mem_singleton_self 0)

/-- An edge set `F` on `Fin (k + 1)` is connected iff every vertex is reachable from `0` within
`k` steps. -/
def IsConnectedEdges {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) : Prop :=
  Finset.univ ⊆ bfsReach F k

instance {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) : Decidable (IsConnectedEdges F) :=
  inferInstanceAs (Decidable (Finset.univ ⊆ bfsReach F k))

theorem bfsReach_subset_of_subset {k : ℕ} {F₁ F₂ : Finset (Sym2 (Fin (k + 1)))}
    (h : F₁ ⊆ F₂) (d : ℕ) : bfsReach F₁ d ⊆ bfsReach F₂ d := by
  induction d with
  | zero => exact Finset.Subset.rfl
  | succ d ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with hv0 | hv1
    · exact Finset.mem_union_left _ (ih hv0)
    · rw [Finset.mem_filter] at hv1
      rcases hv1 with ⟨_, u, hu, he⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, ih hu, h he⟩)

/-- Spanning trees inside `E_G`: connected edge sets of cardinality `k` on `Fin (k + 1)`. -/
def IsSpanningTree {k : ℕ} (E_G T : Finset (Sym2 (Fin (k + 1)))) : Prop :=
  T ⊆ E_G ∧ IsConnectedEdges T ∧ T.card = k

instance {k : ℕ} (E_G T : Finset (Sym2 (Fin (k + 1)))) : Decidable (IsSpanningTree E_G T) :=
  inferInstanceAs (Decidable (T ⊆ E_G ∧ IsConnectedEdges T ∧ T.card = k))

/-- Finset of all spanning trees inside `E_G` on `Fin (k + 1)`. -/
def spanningTrees {k : ℕ} (E_G : Finset (Sym2 (Fin (k + 1)))) :
    Finset (Finset (Sym2 (Fin (k + 1)))) :=
  E_G.powerset.filter (IsSpanningTree E_G)

/-- Ursell connected graph weight `φ_c(E_G) = ∑_{F ⊆ E_G connected} (-1)^|F|`. -/
def ursellGraphSum {k : ℕ} (E_G : Finset (Sym2 (Fin (k + 1)))) : ℤ :=
  ∑ F ∈ E_G.powerset.filter IsConnectedEdges, (-1 : ℤ) ^ F.card

/-! ### BFS Depth, Canonical Parent, and Penrose Partition -/

/-- Minimum BFS distance from root `0` to `v` inside connected edge set `F`. -/
def bfsDepth {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) (v : Fin (k + 1)) : ℕ :=
  (Finset.range (k + 1)).fold min (k + 1) (fun d => if v ∈ bfsReach F d then d else k + 1)

private theorem bfsDepth_eq_zero_iff {k : ℕ} (F : Finset (Sym2 (Fin (k + 1))))
    (v : Fin (k + 1)) : bfsDepth F v = 0 ↔ v = 0 := by
  have hmin0 : ∀ x y : ℕ, min x y = 0 ↔ x = 0 ∨ y = 0 := fun x y => by omega
  have hfold_le : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (s.fold min (k + 1) f = 0 ↔ ∃ d ∈ s, f d = 0) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, hmin0, ih]
      constructor
      · rintro (h0 | ⟨d, hd, hfd⟩)
        · exact ⟨a, Finset.mem_insert_self _ _, h0⟩
        · exact ⟨d, Finset.mem_insert_of_mem hd, hfd⟩
      · rintro ⟨d, hd, hfd⟩
        rcases Finset.mem_insert.mp hd with rfl | hds
        · exact Or.inl hfd
        · exact Or.inr ⟨d, hds, hfd⟩
  unfold bfsDepth
  rw [hfold_le]
  constructor
  · rintro ⟨d, _, hd⟩
    split_ifs at hd with hm
    · subst hd; exact Finset.mem_singleton.mp hm
  · intro hv
    subst hv
    exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), by simp [bfsReach]⟩

private theorem mem_bfsReach_bfsDepth {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hF : IsConnectedEdges F) (v : Fin (k + 1)) :
    v ∈ bfsReach F (bfsDepth F v) ∧ bfsDepth F v ≤ k ∧
      ∀ d < bfsDepth F v, v ∉ bfsReach F d := by
  have hmem_k : v ∈ bfsReach F k := hF (Finset.mem_univ v)
  have hfold_spec : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (∀ d ∈ s, f d ≤ k + 1) →
      s.fold min (k + 1) f ≤ k + 1 ∧
      (∀ d ∈ s, s.fold min (k + 1) f ≤ f d) ∧
      (s.fold min (k + 1) f < k + 1 → ∃ d ∈ s, f d = s.fold min (k + 1) f) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hf' : ∀ d ∈ s, f d ≤ k + 1 := fun d hd => hf d (Finset.mem_insert_of_mem hd)
      rcases ih hf' with ⟨hle, hmin, hex⟩
      rw [Finset.fold_insert ha]
      refine ⟨min_le_of_left_le (hf a (Finset.mem_insert_self _ _)), ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hds
        · exact min_le_left _ _
        · exact min_le_of_right_le (hmin d hds)
      · intro hlt
        rcases le_total (f a) (s.fold min (k + 1) f) with hle' | hge'
        · rw [min_eq_left hle'] at hlt ⊢
          exact ⟨a, Finset.mem_insert_self _ _, rfl⟩
        · rw [min_eq_right hge'] at hlt ⊢
          rcases hex hlt with ⟨d, hds, hfd⟩
          exact ⟨d, Finset.mem_insert_of_mem hds, hfd⟩
  unfold bfsDepth
  rcases hfold_spec (Finset.range (k + 1))
      (fun d => if v ∈ bfsReach F d then d else k + 1) (fun d hd => by
        rw [Finset.mem_range] at hd; split_ifs <;> omega) with ⟨_, hmin, hex⟩
  have hle_k : (Finset.range (k + 1)).fold min (k + 1)
      (fun d => if v ∈ bfsReach F d then d else k + 1) ≤ k := by
    have hm := hmin k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    simpa [hmem_k] using hm
  have hlt : (Finset.range (k + 1)).fold min (k + 1)
      (fun d => if v ∈ bfsReach F d then d else k + 1) < k + 1 := Nat.lt_succ_of_le hle_k
  rcases hex hlt with ⟨d, _, hfd⟩
  have hmem : v ∈ bfsReach F ((Finset.range (k + 1)).fold min (k + 1)
      (fun d => if v ∈ bfsReach F d then d else k + 1)) := by
    split_ifs at hfd with hv
    · rw [← hfd]; exact hv
    · omega
  refine ⟨hmem, hle_k, fun d hd hmem_d => ?_⟩
  have hm := hmin d (Finset.mem_range.mpr (by omega))
  simp only [hmem_d, ↓reduceIte] at hm
  omega

/-- For `v ≠ 0` in connected `F`, the set of neighbors of `v` in `bfsReach F (depth v - 1)`. -/
def bfsParentCandidates {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) (v : Fin (k + 1)) :
    Finset (Fin (k + 1)) :=
  (bfsReach F (bfsDepth F v - 1)).filter (fun u => s(u, v) ∈ F)

theorem bfsParentCandidates_nonempty {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hF : IsConnectedEdges F) {v : Fin (k + 1)} (hv : v ≠ 0) :
    (bfsParentCandidates F v).Nonempty := by
  rcases mem_bfsReach_bfsDepth hF v with ⟨hmem, _, hnot⟩
  have hne0 : bfsDepth F v ≠ 0 := fun h0 => hv ((bfsDepth_eq_zero_iff F v).mp h0)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hnot_m : v ∉ bfsReach F m := hnot m (by omega)
  rw [hm] at hmem
  rcases Finset.mem_union.mp hmem with hm0 | hm1
  · exact absurd hm0 hnot_m
  · rw [Finset.mem_filter] at hm1
    rcases hm1 with ⟨_, u, hu, he⟩
    refine ⟨u, Finset.mem_filter.mpr ⟨?_, he⟩⟩
    rwa [hm, Nat.succ_sub_one]

/-- Canonical BFS minimum parent for `v ≠ 0`. -/
def bfsParent {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))} (hF : IsConnectedEdges F)
    {v : Fin (k + 1)} (hv : v ≠ 0) : Fin (k + 1) :=
  (bfsParentCandidates F v).min' (bfsParentCandidates_nonempty hF hv)

/-- Canonical Penrose BFS spanning tree associated with connected `F ⊆ E_G`. -/
def penroseTree {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) : Finset (Sym2 (Fin (k + 1))) :=
  if hF : IsConnectedEdges F then
    (Finset.univ.filter (fun v : Fin (k + 1) => v ≠ 0)).image fun v =>
      if hv : v ≠ 0 then s(bfsParent hF hv, v) else s(0, 0)
  else ∅

theorem mem_penroseTree_iff {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hF : IsConnectedEdges F) {e : Sym2 (Fin (k + 1))} :
    e ∈ penroseTree F ↔
      ∃ (v : Fin (k + 1)) (hv : v ≠ 0), s(bfsParent hF hv, v) = e := by
  unfold penroseTree
  split_ifs
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨v, hv_mem, rfl⟩
    have hv : v ≠ 0 := (Finset.mem_filter.mp hv_mem).2
    refine ⟨v, hv, ?_⟩
    split_ifs
    · rfl
    · contradiction
  · rintro ⟨v, hv, rfl⟩
    refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    split_ifs
    · rfl
    · contradiction

theorem penroseTree_subset {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))} :
    penroseTree F ⊆ F := by
  by_cases hF : IsConnectedEdges F
  · intro e he
    rcases (mem_penroseTree_iff hF).mp he with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (bfsParentCandidates_nonempty hF hv))).2
  · unfold penroseTree
    split_ifs
    exact Finset.empty_subset F

private theorem depth_bfsParent_eq_pred {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hF : IsConnectedEdges F) {v : Fin (k + 1)} (hv : v ≠ 0) :
    bfsDepth F (bfsParent hF hv) = bfsDepth F v - 1 := by
  have hmem := Finset.min'_mem (bfsParentCandidates F v) (bfsParentCandidates_nonempty hF hv)
  have hu_reach : bfsParent hF hv ∈ bfsReach F (bfsDepth F v - 1) :=
    (Finset.mem_filter.mp hmem).1
  have hu_edge : s(bfsParent hF hv, v) ∈ F := (Finset.mem_filter.mp hmem).2
  have hle : bfsDepth F (bfsParent hF hv) ≤ bfsDepth F v - 1 := by
    by_contra hgt
    exact (mem_bfsReach_bfsDepth hF (bfsParent hF hv)).2.2 (bfsDepth F v - 1) (by omega) hu_reach
  have hge : bfsDepth F v - 1 ≤ bfsDepth F (bfsParent hF hv) := by
    have hreach_v : v ∈ bfsReach F (bfsDepth F (bfsParent hF hv) + 1) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ v, bfsParent hF hv, (mem_bfsReach_bfsDepth hF _).1, hu_edge⟩)
    by_contra hlt
    exact (mem_bfsReach_bfsDepth hF v).2.2 (bfsDepth F (bfsParent hF hv) + 1) (by omega) hreach_v
  exact le_antisymm hle hge

theorem penroseTree_connected {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hF : IsConnectedEdges F) : IsConnectedEdges (penroseTree F) := by
  intro v _
  have hby : ∀ d : ℕ, ∀ w : Fin (k + 1), bfsDepth F w = d →
      w ∈ bfsReach (penroseTree F) d := by
    intro d
    induction d with
    | zero =>
      intro w hw; rw [(bfsDepth_eq_zero_iff F w).mp hw]; exact zero_mem_bfsReach _ 0
    | succ d ih =>
      intro w hw
      have hw0 : w ≠ 0 := fun h0 => by have := (bfsDepth_eq_zero_iff F w).mpr h0; omega
      have hud : bfsDepth F (bfsParent hF hw0) = d := by
        rw [depth_bfsParent_eq_pred hF hw0, hw]; omega
      have he : s(bfsParent hF hw0, w) ∈ penroseTree F :=
        (mem_penroseTree_iff hF).mpr ⟨w, hw0, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, bfsParent hF hw0, ih _ hud, he⟩)
  exact bfsReach_mono_le (penroseTree F) (mem_bfsReach_bfsDepth hF v).2.1 (hby (bfsDepth F v) v rfl)

theorem penroseTree_card {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hF : IsConnectedEdges F) : (penroseTree F).card = k := by
  unfold penroseTree
  simp only [hF, ↓reduceDIte]
  let f : Fin (k + 1) → Sym2 (Fin (k + 1)) := fun v =>
    if hv : v ≠ 0 then s(bfsParent hF hv, v) else s(0, 0)
  have hinj : ∀ a ∈ Finset.univ.filter (fun v : Fin (k + 1) => v ≠ 0),
      ∀ b ∈ Finset.univ.filter (fun v : Fin (k + 1) => v ≠ 0), f a = f b → a = b := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have hb0 : b ≠ 0 := (Finset.mem_filter.mp hb).2
    dsimp [f] at hab
    simp only [ha0, hb0] at hab
    have hda : bfsDepth F (bfsParent hF ha0) < bfsDepth F a := by
      have hne0 : bfsDepth F a ≠ 0 := fun h0 => ha0 ((bfsDepth_eq_zero_iff F a).mp h0)
      rw [depth_bfsParent_eq_pred hF ha0]; omega
    have hdb : bfsDepth F (bfsParent hF hb0) < bfsDepth F b := by
      have hne0 : bfsDepth F b ≠ 0 := fun h0 => hb0 ((bfsDepth_eq_zero_iff F b).mp h0)
      rw [depth_bfsParent_eq_pred hF hb0]; omega
    rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨hp1, hp2⟩
    · rfl
    · have hc1 := congrArg (bfsDepth F) hp1
      have hc2 := congrArg (bfsDepth F) hp2
      omega
  rw [Finset.card_image_of_injOn hinj]
  have hfilt : Finset.univ.filter (fun v : Fin (k + 1) => v ≠ 0) = Finset.univ.erase 0 := by
    ext v; simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

theorem penroseTree_mem_spanningTrees {k : ℕ} {E_G F : Finset (Sym2 (Fin (k + 1)))}
    (hFE : F ⊆ E_G) (hF : IsConnectedEdges F) :
    penroseTree F ∈ spanningTrees E_G :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (penroseTree_subset.trans hFE),
    penroseTree_subset.trans hFE, penroseTree_connected hF, penroseTree_card hF⟩

private theorem penroseTree_depth_eq {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hF : IsConnectedEdges F) (v : Fin (k + 1)) :
    bfsDepth (penroseTree F) v = bfsDepth F v := by
  have hle1 : bfsDepth F v ≤ bfsDepth (penroseTree F) v := by
    by_contra hgt
    have hmem : v ∈ bfsReach F (bfsDepth (penroseTree F) v) :=
      bfsReach_subset_of_subset penroseTree_subset _ (mem_bfsReach_bfsDepth
        (penroseTree_connected hF) v).1
    exact (mem_bfsReach_bfsDepth hF v).2.2 _ (by omega) hmem
  have hle2 : bfsDepth (penroseTree F) v ≤ bfsDepth F v := by
    have hby : ∀ d : ℕ, ∀ w : Fin (k + 1), bfsDepth F w = d →
        w ∈ bfsReach (penroseTree F) d := by
      intro d
      induction d with
      | zero =>
        intro w hw; rw [(bfsDepth_eq_zero_iff F w).mp hw]; exact zero_mem_bfsReach _ 0
      | succ d ih =>
        intro w hw
        have hw0 : w ≠ 0 := fun h0 => by have := (bfsDepth_eq_zero_iff F w).mpr h0; omega
        have hud : bfsDepth F (bfsParent hF hw0) = d := by
          rw [depth_bfsParent_eq_pred hF hw0, hw]; omega
        have he : s(bfsParent hF hw0, w) ∈ penroseTree F :=
          (mem_penroseTree_iff hF).mpr ⟨w, hw0, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, bfsParent hF hw0, ih _ hud, he⟩)
    by_contra hgt
    exact (mem_bfsReach_bfsDepth (penroseTree_connected hF) v).2.2 (bfsDepth F v) (by omega)
      (hby (bfsDepth F v) v rfl)
  exact le_antisymm hle2 hle1

private theorem reach_penroseTree_eq {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hF : IsConnectedEdges F) (d : ℕ) :
    bfsReach (penroseTree F) d = bfsReach F d := by
  ext v
  constructor
  · exact fun hv => bfsReach_subset_of_subset penroseTree_subset d hv
  · intro hv
    have hdv : bfsDepth (penroseTree F) v ≤ d := by
      rw [penroseTree_depth_eq hF]
      by_contra hgt
      exact (mem_bfsReach_bfsDepth hF v).2.2 d (by omega) hv
    exact bfsReach_mono_le (penroseTree F) hdv
      (mem_bfsReach_bfsDepth (penroseTree_connected hF) v).1

/-- Penrose compatibility predicate of edge `e` relative to spanning tree `T` on `Fin (k + 1)`. -/
def PenroseCompat {k : ℕ} (T : Finset (Sym2 (Fin (k + 1)))) (e : Sym2 (Fin (k + 1))) : Prop :=
  if hT : IsConnectedEdges T then
    ∀ a b : Fin (k + 1), e = s(a, b) →
      (bfsDepth T a = bfsDepth T b) ∨
      (∃ hb : b ≠ 0, bfsDepth T b = bfsDepth T a + 1 ∧ bfsParent hT hb ≤ a) ∨
      (∃ ha : a ≠ 0, bfsDepth T a = bfsDepth T b + 1 ∧ bfsParent hT ha ≤ b)
  else False

instance {k : ℕ} (T : Finset (Sym2 (Fin (k + 1)))) (e : Sym2 (Fin (k + 1))) :
    Decidable (PenroseCompat T e) := by
  unfold PenroseCompat
  exact inferInstance

/-- Penrose maximal edge set compatible with spanning tree `T` inside `E_G`. -/
def penroseMax {k : ℕ} (E_G T : Finset (Sym2 (Fin (k + 1)))) : Finset (Sym2 (Fin (k + 1))) :=
  E_G.filter (PenroseCompat T)

private theorem penroseCompat_self {k : ℕ} {T : Finset (Sym2 (Fin (k + 1)))}
    (hT : IsConnectedEdges T) (hself : penroseTree T = T) :
    ∀ e ∈ T, PenroseCompat T e := by
  intro e he
  unfold PenroseCompat
  simp only [hT, ↓reduceDIte]
  intro a b hab
  subst hab
  by_cases ha : a = 0
  · subst ha
    have hb0 : b ≠ 0 := by
      intro hb; subst hb
      have he' : s((0 : Fin (k + 1)), (0 : Fin (k + 1))) ∈ penroseTree T := by rw [hself]; exact he
      rcases (mem_penroseTree_iff hT).mp he' with ⟨v, hv, hfv⟩
      rcases Sym2.eq_iff.mp hfv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hv rfl
    have hrb : b ∈ bfsReach T 1 := Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ b, 0, zero_mem_bfsReach T 0, he⟩)
    have hdb : bfsDepth T b = 1 := by
      have hne0 : bfsDepth T b ≠ 0 := fun h0 => hb0 ((bfsDepth_eq_zero_iff T b).mp h0)
      have hle : bfsDepth T b ≤ 1 := by
        by_contra hgt; exact (mem_bfsReach_bfsDepth hT b).2.2 1 (by omega) hrb
      omega
    have hda : bfsDepth T 0 = 0 := (bfsDepth_eq_zero_iff T 0).mpr rfl
    have hp0 : bfsParent hT hb0 = 0 := Fin.eq_of_val_eq (Nat.le_zero.mp
      (Finset.min'_le (bfsParentCandidates T b) 0
        (Finset.mem_filter.mpr ⟨by rw [hdb]; exact zero_mem_bfsReach T 0, he⟩)))
    right; left
    exact ⟨hb0, by omega, by rw [hp0]⟩
  · have hda : 0 < bfsDepth T a :=
      Nat.pos_of_ne_zero fun h0 => ha ((bfsDepth_eq_zero_iff T a).mp h0)
    by_cases hb : b = 0
    · subst hb
      have hdb : bfsDepth T 0 = 0 := (bfsDepth_eq_zero_iff T 0).mpr rfl
      have hra : a ∈ bfsReach T 1 := Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, 0, zero_mem_bfsReach T 0, Sym2.eq_swap ▸ he⟩)
      have hda1 : bfsDepth T a = 1 := by
        have hle : bfsDepth T a ≤ 1 := by
          by_contra hgt; exact (mem_bfsReach_bfsDepth hT a).2.2 1 (by omega) hra
        omega
      have hp0 : bfsParent hT ha = 0 := Fin.eq_of_val_eq (Nat.le_zero.mp
        (Finset.min'_le (bfsParentCandidates T a) 0
          (Finset.mem_filter.mpr ⟨by rw [hda1]; exact zero_mem_bfsReach T 0, Sym2.eq_swap ▸ he⟩)))
      right; right
      exact ⟨ha, by omega, by rw [hp0]⟩
    · have ha_tree : s(a, b) ∈ penroseTree T := by rw [hself]; exact he
      rcases (mem_penroseTree_iff hT).mp ha_tree with ⟨v, hv, hfv⟩
      rcases Sym2.eq_iff.mp hfv with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · right; left
        have hd_p := depth_bfsParent_eq_pred hT hv
        have hne0 : bfsDepth T v ≠ 0 := fun h0 => hv ((bfsDepth_eq_zero_iff T v).mp h0)
        exact ⟨hv, by rw [← hp, hd_p]; omega, by rw [← hp]⟩
      · right; right
        have hd_p := depth_bfsParent_eq_pred hT hv
        have hne0 : bfsDepth T v ≠ 0 := fun h0 => hv ((bfsDepth_eq_zero_iff T v).mp h0)
        exact ⟨hv, by rw [← hp, hd_p]; omega, by rw [← hp]⟩

private theorem reach_eq_of_interval {k : ℕ} {E_G T F : Finset (Sym2 (Fin (k + 1)))}
    (hT : IsConnectedEdges T) (hTF : T ⊆ F) (hFM : F ⊆ penroseMax E_G T) (d : ℕ) :
    bfsReach F d = bfsReach T d := by
  ext v
  constructor
  · intro hv
    induction d generalizing v with
    | zero => exact hv
    | succ d ih =>
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · exact Finset.mem_union_left _ (ih _ hv0)
      · rw [Finset.mem_filter] at hv1
        rcases hv1 with ⟨_, u, hu, he⟩
        have hu_T : u ∈ bfsReach T d := ih _ hu
        have hcomp : PenroseCompat T s(u, v) := (Finset.mem_filter.mp (hFM he)).2
        unfold PenroseCompat at hcomp
        simp only [hT, ↓reduceDIte] at hcomp
        have hdu : bfsDepth T u ≤ d := by
          by_contra hgt
          exact (mem_bfsReach_bfsDepth hT u).2.2 d (by omega) hu_T
        rcases hcomp u v rfl with hd_eq | ⟨_, hd_eq, _⟩ | ⟨_, hd_eq, _⟩
        · exact bfsReach_mono_le T (by omega : bfsDepth T v ≤ d + 1)
            (mem_bfsReach_bfsDepth hT v).1
        · exact bfsReach_mono_le T (by omega : bfsDepth T v ≤ d + 1)
            (mem_bfsReach_bfsDepth hT v).1
        · exact bfsReach_mono_le T (by omega : bfsDepth T v ≤ d + 1)
            (mem_bfsReach_bfsDepth hT v).1
  · exact fun hv => bfsReach_subset_of_subset hTF d hv

/-- **Penrose Interval Characterization**: A connected subgraph `F ⊆ E_G` maps to BFS spanning
tree `T` if and only if `T` is a fixed point of `penroseTree` and `T ⊆ F ⊆ penroseMax E_G T`. -/
theorem penroseTree_eq_iff {k : ℕ} {E_G T F : Finset (Sym2 (Fin (k + 1)))}
    (hFE : F ⊆ E_G) (hF : IsConnectedEdges F) (_hTE : T ⊆ E_G) (hT : IsConnectedEdges T) :
    penroseTree F = T ↔ penroseTree T = T ∧ T ⊆ F ∧ F ⊆ penroseMax E_G T := by
  constructor
  · rintro rfl
    have hparent_eq : ∀ {y : Fin (k + 1)} (hy : y ≠ 0),
        bfsParent (penroseTree_connected hF) hy = bfsParent hF hy := fun {y} hy => by
      have hcand : bfsParentCandidates (penroseTree F) y = {bfsParent hF hy} := by
        ext u
        simp only [bfsParentCandidates, Finset.mem_filter, Finset.mem_singleton]
        rw [penroseTree_depth_eq hF, reach_penroseTree_eq hF]
        constructor
        · rintro ⟨hu_r, he⟩
          rcases (mem_penroseTree_iff hF).mp he with ⟨w, hw, hfw⟩
          rcases Sym2.eq_iff.mp hfw with ⟨h1, rfl⟩ | ⟨h1, h2⟩
          · exact h1.symm
          · have hd_p := depth_bfsParent_eq_pred hF hw
            have hne0 : bfsDepth F w ≠ 0 := fun h0 => hw ((bfsDepth_eq_zero_iff F w).mp h0)
            have hw_r : w ∈ bfsReach F (bfsDepth F y - 1) := h2.symm ▸ hu_r
            have hu_d : bfsDepth F w ≤ bfsDepth F y - 1 := by
              by_contra hgt
              exact (mem_bfsReach_bfsDepth hF w).2.2 _ (by omega) hw_r
            -- Also `bfsParent hF hw = y`, so `bfsDepth F y = bfsDepth F w - 1` -> contradiction!
            have hpy : bfsParent hF hw = y := h1
            have hdy : bfsDepth F y = bfsDepth F w - 1 := by rw [← hpy, hd_p]
            omega
        · rintro rfl
          exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ (bfsParentCandidates_nonempty hF hy))).1,
            (mem_penroseTree_iff hF).mpr ⟨y, hy, rfl⟩⟩
      change (bfsParentCandidates (penroseTree F) y).min'
        (bfsParentCandidates_nonempty (penroseTree_connected hF) hy) = bfsParent hF hy
      simp_rw [hcand]
      exact Finset.min'_singleton _
    have hfix : penroseTree (penroseTree F) = penroseTree F := by
      ext e
      rw [mem_penroseTree_iff (penroseTree_connected hF), mem_penroseTree_iff hF]
      constructor <;> rintro ⟨v, hv, rfl⟩
      · exact ⟨v, hv, by rw [hparent_eq hv]⟩
      · exact ⟨v, hv, by rw [hparent_eq hv]⟩
    refine ⟨hfix, penroseTree_subset, fun e heF => Finset.mem_filter.mpr ⟨hFE heF, ?_⟩⟩
    unfold PenroseCompat
    split_ifs
    intro a b hab
    subst hab
    rw [penroseTree_depth_eq hF, penroseTree_depth_eq hF]
    have hcase : ∀ x y : Fin (k + 1), s(x, y) ∈ F → bfsDepth F y = bfsDepth F x + 1 →
        ∃ hy : y ≠ 0, bfsDepth F y = bfsDepth F x + 1 ∧
          bfsParent (penroseTree_connected hF) hy ≤ x := by
      intro x y hxy hdy
      have hy0 : y ≠ 0 := fun h0 => by have := (bfsDepth_eq_zero_iff F y).mpr h0; omega
      refine ⟨hy0, hdy, ?_⟩
      rw [hparent_eq hy0]
      exact Finset.min'_le (bfsParentCandidates F y) x (Finset.mem_filter.mpr ⟨by
        rw [show bfsDepth F y - 1 = bfsDepth F x by omega]
        exact (mem_bfsReach_bfsDepth hF x).1, hxy⟩)
    have hdiff : bfsDepth F a ≤ bfsDepth F b + 1 ∧ bfsDepth F b ≤ bfsDepth F a + 1 := by
      constructor
      · have hrb : a ∈ bfsReach F (bfsDepth F b + 1) := Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, (mem_bfsReach_bfsDepth hF b).1,
            Sym2.eq_swap ▸ heF⟩)
        by_contra hgt; exact (mem_bfsReach_bfsDepth hF a).2.2 _ (by omega) hrb
      · have hrb : b ∈ bfsReach F (bfsDepth F a + 1) := Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, (mem_bfsReach_bfsDepth hF a).1, heF⟩)
        by_contra hgt; exact (mem_bfsReach_bfsDepth hF b).2.2 _ (by omega) hrb
    rcases Nat.lt_trichotomy (bfsDepth F a) (bfsDepth F b) with hlt | heq | hgt
    · right; left; exact hcase a b heF (by omega)
    · left; exact heq
    · right; right; exact hcase b a (Sym2.eq_swap ▸ heF) (by omega)
  · rintro ⟨hfix, hTF, hFM⟩
    have hreach : ∀ d, bfsReach F d = bfsReach T d := fun d =>
      reach_eq_of_interval hT hTF hFM d
    have hdep : ∀ v, bfsDepth F v = bfsDepth T v := fun v => by
      unfold bfsDepth
      simp_rw [hreach]
    rw [← hfix]
    ext e
    rw [mem_penroseTree_iff hF, mem_penroseTree_iff hT]
    have hpar_eq : ∀ {v : Fin (k + 1)} (hv : v ≠ 0), bfsParent hF hv = bfsParent hT hv := by
      intro v hv
      have hcand : bfsParentCandidates T v ⊆ bfsParentCandidates F v := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_e⟩
        refine Finset.mem_filter.mpr ⟨?_, hTF hu_e⟩
        rwa [hdep, hreach]
      have hle1 : bfsParent hF hv ≤ bfsParent hT hv :=
        Finset.min'_le _ _ (hcand (Finset.min'_mem _ _))
      have hle2 : bfsParent hT hv ≤ bfsParent hF hv := by
        let u := bfsParent hF hv
        have hu_mem :=
          Finset.min'_mem (bfsParentCandidates F v) (bfsParentCandidates_nonempty hF hv)
        have hu_reach : u ∈ bfsReach T (bfsDepth T v - 1) := by
          rw [← hdep, ← hreach]
          exact (Finset.mem_filter.mp hu_mem).1
        have hu_edge : s(u, v) ∈ F := (Finset.mem_filter.mp hu_mem).2
        have hcompat : PenroseCompat T s(u, v) := (Finset.mem_filter.mp (hFM hu_edge)).2
        unfold PenroseCompat at hcompat
        simp only [hT, ↓reduceDIte] at hcompat
        have hv_pos : 0 < bfsDepth T v :=
          Nat.pos_of_ne_zero fun h0 => hv ((bfsDepth_eq_zero_iff T v).mp h0)
        have hdu_le : bfsDepth T u ≤ bfsDepth T v - 1 := by
          by_contra hgt
          exact (mem_bfsReach_bfsDepth hT u).2.2 (bfsDepth T v - 1) (by omega) hu_reach
        rcases hcompat u v rfl with hd_eq | ⟨hb, _, hpar⟩ | ⟨ha, hd_eq, _⟩
        · omega
        · exact hpar
        · omega
      exact le_antisymm hle1 hle2
    constructor <;> rintro ⟨v, hv, rfl⟩
    · exact ⟨v, hv, by rw [hpar_eq hv]⟩
    · exact ⟨v, hv, by rw [hpar_eq hv]⟩

theorem spanningTree_penroseTree_self {k : ℕ} {E_G T : Finset (Sym2 (Fin (k + 1)))}
    (hTE : IsSpanningTree E_G T) : penroseTree T = T :=
  Finset.eq_of_subset_of_card_le penroseTree_subset (by rw [penroseTree_card hTE.2.1, hTE.2.2])

/-! ### Boolean-Interval Cancellation and Penrose Tree-Graph Inequality -/

/-- Sign-reversing involution on Boolean intervals `{F ⊆ M | T ⊆ F}`:
`∑_{T ⊆ F ⊆ M} (-1)^|F|` vanishes unless `T = M`. -/
theorem sum_interval_neg_one_pow {α : Type*} [DecidableEq α] (T M : Finset α) (hTM : T ⊆ M) :
    (∑ F ∈ M.powerset.filter (fun F => T ⊆ F), (-1 : ℤ) ^ F.card) =
      if T = M then (-1 : ℤ) ^ T.card else 0 := by
  let iv := M.powerset.filter (fun F => T ⊆ F)
  by_cases heq : T = M
  · subst heq
    have hs : iv = {T} := by
      ext F
      simp only [iv, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2,
        fun h => by subst h; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    change (∑ F ∈ iv, (-1 : ℤ) ^ F.card) = if T = T then (-1 : ℤ) ^ T.card else 0
    rw [hs, Finset.sum_singleton]
    simp
  · simp only [heq, ↓reduceIte]
    have hdiff : (M \ T).Nonempty := Finset.sdiff_nonempty.mpr fun hsub => heq (hTM.antisymm hsub)
    obtain ⟨e₀, he₀⟩ := hdiff
    have he₀M : e₀ ∈ M := (Finset.mem_sdiff.mp he₀).1
    have he₀T : e₀ ∉ T := (Finset.mem_sdiff.mp he₀).2
    let ι : Finset α → Finset α := fun F => if e₀ ∈ F then F.erase e₀ else insert e₀ F
    have hι_mem : ∀ F ∈ iv, ι F ∈ iv := by
      intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFM_p, hTF⟩
      have hFM : F ⊆ M := Finset.mem_powerset.mp hFM_p
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · dsimp [ι]; split_ifs
        · exact (Finset.erase_subset e₀ F).trans hFM
        · exact Finset.insert_subset he₀M hFM
      · dsimp [ι]; split_ifs
        · exact fun x hx => Finset.mem_erase.mpr ⟨fun h => he₀T (h ▸ hx), hTF hx⟩
        · exact hTF.trans (Finset.subset_insert e₀ F)
    have hι_inv : ∀ F ∈ iv, ι (ι F) = F := by
      intro F _
      by_cases he : e₀ ∈ F
      · have hne : e₀ ∉ F.erase e₀ := Finset.notMem_erase _ _
        simp [ι, he, hne, Finset.insert_erase he]
      · have hin : e₀ ∈ insert e₀ F := Finset.mem_insert_self _ _
        simp [ι, he, hin, Finset.erase_insert he]
    have hι_neg : ∀ F ∈ iv, (-1 : ℤ) ^ (ι F).card = -((-1 : ℤ) ^ F.card) := by
      intro F _
      dsimp [ι]
      split_ifs with he
      · rw [Finset.card_erase_of_mem he]
        have hpos : 0 < F.card := Finset.card_pos.mpr ⟨e₀, he⟩
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm, Nat.succ_sub_one, pow_succ]; ring
      · rw [Finset.card_insert_of_notMem he, pow_succ]; ring
    have hsum : (∑ F ∈ iv, (-1 : ℤ) ^ (ι F).card) = ∑ F ∈ iv, (-1 : ℤ) ^ F.card :=
      Finset.sum_bij (fun F _ => ι F) hι_mem
        (fun F₁ h1 F₂ h2 h => by simpa [hι_inv F₁ h1, hι_inv F₂ h2] using congrArg ι h)
        (fun F hF => ⟨ι F, hι_mem F hF, hι_inv F hF⟩)
        (fun _ _ => rfl)
    have hneg_sum : (∑ F ∈ iv, (-1 : ℤ) ^ (ι F).card) = -∑ F ∈ iv, (-1 : ℤ) ^ F.card := by
      rw [Finset.sum_congr rfl hι_neg, Finset.sum_neg_distrib]
    linarith

/-- Compatibility indicator cancellation: `∑_{F ⊆ E} (-1)^|F| = 1` if `E = ∅`, else `0`. -/
theorem compatIndicator_eq_sum_powerset {α : Type*} [DecidableEq α] (E : Finset α) :
    (∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card) = if E = ∅ then 1 else 0 := by
  have heq : E.powerset = E.powerset.filter (fun F => (∅ : Finset α) ⊆ F) := by
    ext F; simp
  rw [heq, sum_interval_neg_one_pow ∅ E (Finset.empty_subset E)]
  by_cases hE : E = ∅
  · subst hE; simp
  · have hne : ¬ (∅ : Finset α) = E := fun h => hE h.symm
    simp [hE, hne]

/-- Exact Penrose spanning-tree reduction of the connected graph sum `ursellGraphSum E_G`. -/
theorem ursellGraphSum_eq_sum_penroseMax {k : ℕ} (E_G : Finset (Sym2 (Fin (k + 1)))) :
    ursellGraphSum E_G =
      ∑ T ∈ spanningTrees E_G, if T = penroseMax E_G T then (-1 : ℤ) ^ T.card else 0 := by
  unfold ursellGraphSum
  let S := E_G.powerset.filter IsConnectedEdges
  have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := S) (t := spanningTrees E_G)
    (g := penroseTree) (f := fun F => (-1 : ℤ) ^ F.card)
    (h := fun F hF => penroseTree_mem_spanningTrees
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) (Finset.mem_filter.mp hF).2)
  rw [← hfib_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rcases Finset.mem_filter.mp hT with ⟨_, hTE, hTc, hTcard⟩
  have hfix : penroseTree T = T := spanningTree_penroseTree_self ⟨hTE, hTc, hTcard⟩
  have hTM : T ⊆ penroseMax E_G T := fun e he =>
    Finset.mem_filter.mpr ⟨hTE he, penroseCompat_self hTc hfix e he⟩
  have hfib : S.filter (fun F => penroseTree F = T) =
      (penroseMax E_G T).powerset.filter (fun F => T ⊆ F) := by
    ext F
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hFE, hFc⟩, hpf⟩
      have hid := ((penroseTree_eq_iff hFE hFc hTE hTc).mp hpf).2
      exact ⟨hid.2, hid.1⟩
    · rintro ⟨hFM, hTF⟩
      have hFE : F ⊆ E_G := hFM.trans (Finset.filter_subset _ E_G)
      have hFc : IsConnectedEdges F := fun v hv =>
        bfsReach_subset_of_subset hTF k (hTc hv)
      exact ⟨⟨hFE, hFc⟩, (penroseTree_eq_iff hFE hFc hTE hTc).mpr ⟨hfix, hTF, hFM⟩⟩
  rw [hfib, sum_interval_neg_one_pow T (penroseMax E_G T) hTM]

/-- **Penrose Tree-Graph Inequality**: `|(ursellGraphSum E_G : ℝ)| ≤ (spanningTrees E_G).card`. -/
theorem ursellGraphSum_norm_le_spanningTrees {k : ℕ} (E_G : Finset (Sym2 (Fin (k + 1)))) :
    |(ursellGraphSum E_G : ℝ)| ≤ ((spanningTrees E_G).card : ℝ) := by
  rw [ursellGraphSum_eq_sum_penroseMax]
  push_cast
  calc
    |∑ T ∈ spanningTrees E_G,
        (if T = penroseMax E_G T then ((-1 : ℝ) ^ T.card) else 0)|
        ≤ ∑ T ∈ spanningTrees E_G,
            |if T = penroseMax E_G T then ((-1 : ℝ) ^ T.card) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ spanningTrees E_G, (1 : ℝ) := by
          refine Finset.sum_le_sum fun T _ => ?_
          split_ifs <;> simp
    _ = ((spanningTrees E_G).card : ℝ) := by simp

end

end BotgeAnalysisLean
