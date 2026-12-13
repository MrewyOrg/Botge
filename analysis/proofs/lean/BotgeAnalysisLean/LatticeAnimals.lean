/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.PlaquetteGirth

/-!
# Lattice Animals and Boundary-Anchored Polymer Sums

Establishes the Klarner / Euler-tour lattice animal bound and boundary-anchored geometric series
bounds on finite bounded-degree graphs and on the `D`-dimensional plaquette adjacency graph:
1. `IsConnectedOn`, `RootTree`, and `connected_card_le_four_mul_deg_pow`:
   connected subsets of size `n + 1` containing a fixed root `r` have cardinality `≤ (4 * Δ)^n`.
2. `boundary_anchored_sum_le_exp` and `boundary_anchored_plaq_sum_le`:
   geometric series bound over connected polymers anchored on boundary `B`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open scoped BigOperators

section LatticeAnimals

/-! ### Connected Subsets and Euler-Tour Animal Bound -/

/-- Connectivity of a finite vertex subset `S` along graph relation `adj`. -/
def IsConnectedOn {V : Type*} (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) u v

/-- Rooted finite spanning tree for DFS Euler-tour encoding. -/
inductive RootTree (V : Type*) where
  | node (val : V) (children : List (RootTree V))

/-- Root vertex of a `RootTree`. -/
def RootTree.val {V : Type*} : RootTree V → V
  | .node v _ => v

/-- Preorder vertex list of a `RootTree`. -/
def RootTree.toList {V : Type*} : RootTree V → List V
  | .node v cs => v :: (cs.flatMap RootTree.toList)

/-- Vertex finset of a `RootTree`. -/
def RootTree.nodes {V : Type*} [DecidableEq V] (t : RootTree V) : Finset V :=
  t.toList.toFinset

/-- Node count of a `RootTree`. -/
def RootTree.size {V : Type*} : RootTree V → ℕ
  | .node _ cs => 1 + (cs.map RootTree.size).sum

theorem RootTree.size_pos {V : Type*} (t : RootTree V) : 0 < t.size := by
  cases t; simp [RootTree.size]

theorem RootTree.val_mem_toList {V : Type*} (t : RootTree V) : t.val ∈ t.toList := by
  cases t; simp [RootTree.val, RootTree.toList]

theorem RootTree.val_mem_nodes {V : Type*} [DecidableEq V] (t : RootTree V) :
    t.val ∈ t.nodes :=
  List.mem_toFinset.mpr t.val_mem_toList

theorem RootTree.toList_length_eq_size {V : Type*} (t : RootTree V) :
    t.toList.length = t.size := by
  induction t using RootTree.rec
    (motive_2 := fun cs : List (RootTree V) =>
      (cs.flatMap RootTree.toList).length = (cs.map RootTree.size).sum) with
  | node v cs ih => simp [RootTree.toList, RootTree.size, ih, Nat.add_comm]
  | nil => simp
  | cons c cs ihc ihcs => simp [ihc, ihcs]

/-- Edge-valid `RootTree`: every child `c` satisfies `c.val ≠ t.val ∧ adj t.val c.val`. -/
def RootTree.EdgeValid {V : Type*} (adj : V → V → Prop) : RootTree V → Prop
  | .node v cs => ∀ c ∈ cs, c.val ≠ v ∧ adj v c.val ∧ c.EdgeValid adj

private theorem list_flatMap_toFinset_eq_foldr {V : Type*} [DecidableEq V]
    (cs : List (RootTree V)) :
    (cs.flatMap RootTree.toList).toFinset = cs.foldr (fun c s => c.nodes ∪ s) ∅ := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    ext x
    simp only [List.flatMap_cons, List.toFinset_append, Finset.mem_union, List.foldr_cons,
      RootTree.nodes, ih]

private def reachSet {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (S : Finset V) (r : V) : ℕ → Finset V
  | 0 => if r ∈ S then {r} else ∅
  | d + 1 => reachSet adj S r d ∪ S.filter fun v => ∃ u ∈ reachSet adj S r d, adj u v

private theorem reachSet_subset {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (S : Finset V) (r : V) (d : ℕ) : reachSet adj S r d ⊆ S := by
  induction d with
  | zero =>
    unfold reachSet
    split_ifs with h
    · exact Finset.singleton_subset_iff.mpr h
    · exact Finset.empty_subset S
  | succ d ih =>
    rw [reachSet]
    exact Finset.union_subset ih (Finset.filter_subset _ S)

private theorem reachSet_mono {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (S : Finset V) (r : V) {a b : ℕ} (hab : a ≤ b) :
    reachSet adj S r a ⊆ reachSet adj S r b := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [reachSet]
    exact ih.trans Finset.subset_union_left

private theorem mem_reachSet_of_connected {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    {v : V} (hv : v ∈ S) : ∃ d ≤ S.card, v ∈ reachSet adj S r d := by
  have hex : ∃ d : ℕ, v ∈ reachSet adj S r d := by
    have hrt := hconn r hr v hv
    induction hrt with
    | refl => exact ⟨0, by simp [reachSet, hr]⟩
    | @tail a b _ hab ih =>
      rcases ih hab.1 with ⟨d, hd⟩
      refine ⟨d + 1, Finset.mem_union_right _ ?_⟩
      exact Finset.mem_filter.mpr ⟨hab.2.1, a, hd, hab.2.2⟩
  rcases hex with ⟨d, hd⟩
  have hsat : ∃ m ≤ S.card, reachSet adj S r m = reachSet adj S r (m + 1) := by
    by_contra hno
    push Not at hno
    have hcard : ∀ m ≤ S.card + 1, m ≤ (reachSet adj S r m).card := by
      intro m hm
      induction m with
      | zero => simp [reachSet, hr]
      | succ m ih =>
        have ih' := ih (Nat.le_of_succ_le hm)
        have hstrict : reachSet adj S r m ⊂ reachSet adj S r (m + 1) :=
          lt_of_le_of_ne (reachSet_mono adj S r (Nat.le_succ m)) (hno m (Nat.lt_succ_iff.mp hm))
        have hlt := Finset.card_lt_card hstrict
        omega
    have hle := Finset.card_le_card (reachSet_subset adj S r (S.card + 1))
    have hge := hcard (S.card + 1) le_rfl
    omega
  rcases hsat with ⟨m, hm, heq⟩
  have hconst : ∀ t, reachSet adj S r (m + t) = reachSet adj S r m := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← add_assoc]
      have hsub : reachSet adj S r (m + t + 1) = reachSet adj S r (m + t) := by
        rw [reachSet, ih]; exact heq.symm
      rw [hsub, ih]
  by_cases hdm : d ≤ m
  · exact ⟨m, hm, reachSet_mono adj S r hdm hd⟩
  · have hm_lt : m ≤ d := by omega
    have : reachSet adj S r d = reachSet adj S r m := by
      rw [← Nat.add_sub_of_le hm_lt, hconst]
    exact ⟨m, hm, this ▸ hd⟩

private noncomputable def bfsDist {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (S : Finset V) (r v : V) : ℕ :=
  if h : ∃ d ≤ S.card, v ∈ reachSet adj S r d then Nat.find h else S.card + 1

private theorem bfsDist_le_iff {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r v : V} (hv : v ∈ S) (hr : r ∈ S)
    (hconn : IsConnectedOn adj S) (d : ℕ) :
    v ∈ reachSet adj S r d → bfsDist adj S r v ≤ d := by
  intro hd
  have hex := mem_reachSet_of_connected adj hr hconn hv
  simp only [bfsDist, hex, ↓reduceDIte]
  by_cases hdS : d ≤ S.card
  · exact Nat.find_le ⟨hdS, hd⟩
  · exact (Nat.find_spec hex).1.trans (by omega)

private theorem mem_reachSet_bfsDist {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r v : V} (hv : v ∈ S) (hr : r ∈ S)
    (hconn : IsConnectedOn adj S) :
    bfsDist adj S r v ≤ S.card ∧ v ∈ reachSet adj S r (bfsDist adj S r v) := by
  have hex := mem_reachSet_of_connected adj hr hconn hv
  simp only [bfsDist, hex, ↓reduceDIte]
  exact Nat.find_spec hex

private theorem exists_parent_bfs {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r v : V} (hv : v ∈ S) (hr : r ∈ S)
    (hconn : IsConnectedOn adj S) (hne : v ≠ r) :
    ∃ u ∈ S, u ≠ v ∧ adj u v ∧ bfsDist adj S r u < bfsDist adj S r v := by
  have hspec := mem_reachSet_bfsDist adj hv hr hconn
  set d := bfsDist adj S r v
  have hd0 : d ≠ 0 := by
    intro h0
    have hm := hspec.2
    rw [h0] at hm
    simp only [reachSet, hr, ↓reduceIte, Finset.mem_singleton] at hm
    exact hne hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  have hm := hspec.2
  rw [hk] at hm
  unfold reachSet at hm
  rcases Finset.mem_union.mp hm with hprev | hfilt
  · exfalso
    have hle := bfsDist_le_iff adj hv hr hconn k hprev
    omega
  · rcases Finset.mem_filter.mp hfilt with ⟨_, u, hu, hadj⟩
    have huS : u ∈ S := reachSet_subset adj S r k hu
    have hu_le : bfsDist adj S r u ≤ k := bfsDist_le_iff adj huS hr hconn k hu
    have huv : u ≠ v := fun heq => by subst heq; omega
    exact ⟨u, huS, huv, hadj, by omega⟩

private noncomputable def bfsParent {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    (v : V) : V :=
  if h : v ∈ S ∧ v ≠ r then (exists_parent_bfs adj h.1 hr hconn h.2).choose else r

private theorem bfsParent_spec {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    {S : Finset V} {r v : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S) (hv : v ∈ S)
    (hne : v ≠ r) :
    let u := bfsParent adj hr hconn v
    u ∈ S ∧ u ≠ v ∧ adj u v ∧ bfsDist adj S r u < bfsDist adj S r v := by
  unfold bfsParent
  split_ifs with h
  · exact (exists_parent_bfs adj h.1 hr hconn h.2).choose_spec
  · exact absurd ⟨hv, hne⟩ h

private noncomputable def buildBfsTreeAux {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    (v : V) (_hv : v ∈ S) : RootTree V :=
  let childSet := S.filter fun u => u ≠ r ∧ bfsParent adj hr hconn u = v
  let children := childSet.toList.attach.map fun ⟨u, hu⟩ =>
    have hu_filt : u ∈ childSet := Finset.mem_toList.mp hu
    have huS : u ∈ S := (Finset.mem_filter.mp hu_filt).1
    buildBfsTreeAux adj hr hconn u huS
  RootTree.node v children
termination_by S.card - bfsDist adj S r v
decreasing_by
  have hu_ne : u ≠ r := (Finset.mem_filter.mp hu_filt).2.1
  have hu_par : bfsParent adj hr hconn u = v := (Finset.mem_filter.mp hu_filt).2.2
  have hspec := bfsParent_spec adj hr hconn huS hu_ne
  rw [hu_par] at hspec
  have hle : bfsDist adj S r u ≤ S.card := (mem_reachSet_bfsDist adj huS hr hconn).1
  have _hlt : bfsDist adj S r v < bfsDist adj S r u := hspec.2.2.2
  omega

private theorem buildBfsTreeAux_val {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    (v : V) (hv : v ∈ S) : (buildBfsTreeAux adj hr hconn v hv).val = v := by
  rw [buildBfsTreeAux]; rfl

private theorem buildBfsTreeAux_edgeValid {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    (v : V) (hv : v ∈ S) : (buildBfsTreeAux adj hr hconn v hv).EdgeValid adj := by
  rw [buildBfsTreeAux]
  unfold RootTree.EdgeValid
  intro c hc
  rw [List.mem_map] at hc
  rcases hc with ⟨⟨u, hu⟩, _, rfl⟩
  have hu_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
  have huS := hu_filt.1
  have hspec := bfsParent_spec adj hr hconn huS hu_filt.2.1
  rw [hu_filt.2.2] at hspec
  refine ⟨?_, ?_, ?_⟩
  · rw [buildBfsTreeAux_val]; exact hspec.2.1.symm
  · rw [buildBfsTreeAux_val]; exact hspec.2.2.1
  · exact buildBfsTreeAux_edgeValid adj hr hconn u huS
termination_by S.card - bfsDist adj S r v
decreasing_by
  have hu_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
  have huS := hu_filt.1
  have hspec := bfsParent_spec adj hr hconn huS hu_filt.2.1
  rw [hu_filt.2.2] at hspec
  have hle := (mem_reachSet_bfsDist adj huS hr hconn).1
  have _hlt := hspec.2.2.2
  omega

private theorem buildBfsTreeAux_toList_prop {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    (v : V) (hv : v ∈ S) :
    ∀ w ∈ (buildBfsTreeAux adj hr hconn v hv).toList,
      w ∈ S ∧ (w = v ∨ (w ≠ r ∧ bfsDist adj S r v < bfsDist adj S r w)) := by
  intro w hw
  rw [buildBfsTreeAux] at hw
  simp only [RootTree.toList, List.mem_cons, List.mem_flatMap] at hw
  rcases hw with rfl | ⟨c, hc, hwc⟩
  · exact ⟨hv, Or.inl rfl⟩
  · rw [List.mem_map] at hc
    rcases hc with ⟨⟨u, hu⟩, _, rfl⟩
    have hu_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    have huS := hu_filt.1
    have hspec := bfsParent_spec adj hr hconn huS hu_filt.2.1
    rw [hu_filt.2.2] at hspec
    have ih := buildBfsTreeAux_toList_prop adj hr hconn u huS w hwc
    refine ⟨ih.1, Or.inr ⟨?_, ?_⟩⟩
    · rcases ih.2 with rfl | ⟨hne, _⟩
      · exact hu_filt.2.1
      · exact hne
    · rcases ih.2 with rfl | ⟨_, hlt⟩
      · exact hspec.2.2.2
      · exact hspec.2.2.2.trans hlt
termination_by S.card - bfsDist adj S r v
decreasing_by
  have hu_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
  have huS := hu_filt.1
  have hspec := bfsParent_spec adj hr hconn huS hu_filt.2.1
  rw [hu_filt.2.2] at hspec
  have hle := (mem_reachSet_bfsDist adj huS hr hconn).1
  have _hlt := hspec.2.2.2
  omega

private theorem buildBfsTreeAux_mem_toList_of_rt {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    {v w : V} (hv : v ∈ S)
    (hrt : Relation.ReflTransGen
      (fun a b => b ∈ S ∧ b ≠ r ∧ bfsParent adj hr hconn b = a) v w) :
    w ∈ (buildBfsTreeAux adj hr hconn v hv).toList := by
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rw [buildBfsTreeAux]; simp [RootTree.toList]
  | @head a b hab _ ih =>
    rw [buildBfsTreeAux]
    simp only [RootTree.toList, List.mem_cons, List.mem_flatMap]
    right
    refine ⟨buildBfsTreeAux adj hr hconn b hab.1, List.mem_map.mpr ?_, ih hab.1⟩
    exact ⟨⟨b, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hab.1, hab.2⟩)⟩,
      List.mem_attach _ _, rfl⟩

private theorem bfsParent_rt {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    (k : ℕ) : ∀ w ∈ S, bfsDist adj S r w ≤ k →
      Relation.ReflTransGen
        (fun a b => b ∈ S ∧ b ≠ r ∧ bfsParent adj hr hconn b = a) r w := by
  induction k with
  | zero =>
    intro w hw hle
    have h0 : bfsDist adj S r w = 0 := Nat.eq_zero_of_le_zero hle
    have hmem := (mem_reachSet_bfsDist adj hw hr hconn).2
    rw [h0] at hmem
    simp only [reachSet, hr, ↓reduceIte, Finset.mem_singleton] at hmem
    subst hmem; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro w hw hle
    by_cases hwr : w = r
    · subst hwr; exact Relation.ReflTransGen.refl
    · have hspec := bfsParent_spec adj hr hconn hw hwr
      have hparent_le : bfsDist adj S r (bfsParent adj hr hconn w) ≤ k := by
        have := hspec.2.2.2; omega
      exact Relation.ReflTransGen.tail (ih _ hspec.1 hparent_le) ⟨hw, hwr, rfl⟩

private theorem buildBfsTreeAux_parent_mem {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    (v : V) (hv : v ∈ S) {w : V} (hw : w ∈ (buildBfsTreeAux adj hr hconn v hv).toList)
    (hwn : w ≠ v) :
    w ≠ r ∧ bfsParent adj hr hconn w ∈ (buildBfsTreeAux adj hr hconn v hv).toList := by
  rw [buildBfsTreeAux] at hw
  simp only [RootTree.toList, List.mem_cons, List.mem_flatMap] at hw
  rcases hw with rfl | ⟨c, hc, hwc⟩
  · exact absurd rfl hwn
  · rw [List.mem_map] at hc
    rcases hc with ⟨⟨u, hu⟩, _, rfl⟩
    have hu_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    by_cases hwu : w = u
    · subst hwu
      refine ⟨hu_filt.2.1, ?_⟩
      rw [hu_filt.2.2, buildBfsTreeAux]
      simp [RootTree.toList]
    · have ih := buildBfsTreeAux_parent_mem adj hr hconn u hu_filt.1 hwc hwu
      refine ⟨ih.1, ?_⟩
      rw [buildBfsTreeAux]
      simp only [RootTree.toList, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨buildBfsTreeAux adj hr hconn u hu_filt.1,
        List.mem_map.mpr ⟨⟨u, hu⟩, List.mem_attach _ _, rfl⟩, ih.2⟩
termination_by S.card - bfsDist adj S r v
decreasing_by
  have hu_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
  have huS := hu_filt.1
  have hspec := bfsParent_spec adj hr hconn huS hu_filt.2.1
  rw [hu_filt.2.2] at hspec
  have hle := (mem_reachSet_bfsDist adj huS hr hconn).1
  have _hlt := hspec.2.2.2
  omega

private theorem buildBfsTreeAux_disj_of_ne {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    {v u₁ u₂ : V} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (h₁ : u₁ ≠ r) (h₂ : u₂ ≠ r)
    (hp₁ : bfsParent adj hr hconn u₁ = v) (hp₂ : bfsParent adj hr hconn u₂ = v)
    (hne : u₁ ≠ u₂) : ∀ k w, bfsDist adj S r w ≤ k →
      w ∈ (buildBfsTreeAux adj hr hconn u₁ hu₁).toList →
      w ∈ (buildBfsTreeAux adj hr hconn u₂ hu₂).toList → False := by
  intro k
  induction k with
  | zero =>
    intro w _ hw₁ _
    have hprop := buildBfsTreeAux_toList_prop adj hr hconn u₁ hu₁ w hw₁
    have hspec := bfsParent_spec adj hr hconn hu₁ h₁
    rcases hprop.2 with rfl | ⟨_, hlt⟩ <;> [have := hspec.2.2.2; have := hspec.2.2.2] <;> omega
  | succ k ih =>
    intro w _ hw₁ hw₂
    by_cases hwu₁ : w = u₁
    · subst hwu₁
      have hpm := buildBfsTreeAux_parent_mem adj hr hconn u₂ hu₂ hw₂ hne
      rw [hp₁] at hpm
      have hprop := buildBfsTreeAux_toList_prop adj hr hconn u₂ hu₂ v hpm.2
      have hspec₂ := bfsParent_spec adj hr hconn hu₂ h₂
      rw [hp₂] at hspec₂
      rcases hprop.2 with heq | ⟨_, hlt⟩
      · have := hspec₂.2.2.2; rw [heq] at this; omega
      · have := hspec₂.2.2.2; omega
    · by_cases hwu₂ : w = u₂
      · subst hwu₂
        have hpm := buildBfsTreeAux_parent_mem adj hr hconn u₁ hu₁ hw₁ hne.symm
        rw [hp₂] at hpm
        have hprop := buildBfsTreeAux_toList_prop adj hr hconn u₁ hu₁ v hpm.2
        have hspec₁ := bfsParent_spec adj hr hconn hu₁ h₁
        rw [hp₁] at hspec₁
        rcases hprop.2 with heq | ⟨_, hlt⟩
        · have := hspec₁.2.2.2; rw [heq] at this; omega
        · have := hspec₁.2.2.2; omega
      · have hm₁ := buildBfsTreeAux_parent_mem adj hr hconn u₁ hu₁ hw₁ hwu₁
        have hm₂ := buildBfsTreeAux_parent_mem adj hr hconn u₂ hu₂ hw₂ hwu₂
        have hwS := (buildBfsTreeAux_toList_prop adj hr hconn u₁ hu₁ w hw₁).1
        have hspecw := bfsParent_spec adj hr hconn hwS hm₁.1
        have hlt : bfsDist adj S r (bfsParent adj hr hconn w) ≤ k := by
          have := hspecw.2.2.2; omega
        exact ih _ hlt hm₁.2 hm₂.2

private theorem buildBfsTreeAux_toList_nodup {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S)
    (v : V) (hv : v ∈ S) : (buildBfsTreeAux adj hr hconn v hv).toList.Nodup := by
  rw [buildBfsTreeAux]
  unfold RootTree.toList
  rw [List.nodup_cons]
  constructor
  · intro hv_mem
    simp only [List.mem_flatMap] at hv_mem
    rcases hv_mem with ⟨_, hc, hvu⟩
    rw [List.mem_map] at hc
    rcases hc with ⟨⟨u, hu⟩, _, rfl⟩
    have hu_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    have hprop := buildBfsTreeAux_toList_prop adj hr hconn u hu_filt.1 v hvu
    have hspec := bfsParent_spec adj hr hconn hu_filt.1 hu_filt.2.1
    rw [hu_filt.2.2] at hspec
    rcases hprop.2 with heq | ⟨_, hlt⟩
    · rw [heq] at hspec; exact Nat.lt_irrefl _ hspec.2.2.2
    · exact Nat.lt_irrefl _ (hspec.2.2.2.trans hlt)
  · rw [List.nodup_flatMap]
    constructor
    · intro c hc
      rw [List.mem_map] at hc
      rcases hc with ⟨⟨u, hu⟩, _, rfl⟩
      exact buildBfsTreeAux_toList_nodup adj hr hconn u
        (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1
    · have hnodup_ch :
          ((S.filter fun u => u ≠ r ∧ bfsParent adj hr hconn u = v).toList.attach).Nodup :=
        List.nodup_attach.mpr (Finset.nodup_toList _)
      have hpw := hnodup_ch.pairwise_of_forall_ne fun _ _ _ _ hab => hab
      have hpw_map : List.Pairwise (fun c₁ c₂ : RootTree V =>
          List.Disjoint c₁.toList c₂.toList)
          ((S.filter fun u => u ≠ r ∧ bfsParent adj hr hconn u = v).toList.attach.map
            fun ⟨u, hu⟩ => buildBfsTreeAux adj hr hconn u
              (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1) := by
        rw [List.pairwise_map]
        refine hpw.imp ?_
        rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hne w hw₁ hw₂
        have hf₁ := Finset.mem_filter.mp (Finset.mem_toList.mp hu₁)
        have hf₂ := Finset.mem_filter.mp (Finset.mem_toList.mp hu₂)
        have hne' : u₁ ≠ u₂ := fun h => hne (Subtype.ext h)
        have hdist := (mem_reachSet_bfsDist adj
          (buildBfsTreeAux_toList_prop adj hr hconn u₁ hf₁.1 w hw₁).1 hr hconn).1
        exact buildBfsTreeAux_disj_of_ne adj hr hconn hf₁.1 hf₂.1 hf₁.2.1 hf₂.2.1 hf₁.2.2 hf₂.2.2
          hne' S.card w hdist hw₁ hw₂
      exact hpw_map.imp fun h => h
termination_by S.card - bfsDist adj S r v
decreasing_by
  have hu_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
  have huS := hu_filt.1
  have hspec := bfsParent_spec adj hr hconn huS hu_filt.2.1
  rw [hu_filt.2.2] at hspec
  have hle := (mem_reachSet_bfsDist adj huS hr hconn).1
  have _hlt := hspec.2.2.2
  omega

private theorem buildBfsTree_spec {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsConnectedOn adj S) :
    let t := buildBfsTreeAux adj hr hconn r hr
    t.val = r ∧ t.nodes = S ∧ t.size = S.card ∧ t.EdgeValid adj := by
  let t := buildBfsTreeAux adj hr hconn r hr
  have hval : t.val = r := buildBfsTreeAux_val adj hr hconn r hr
  have hev : t.EdgeValid adj := buildBfsTreeAux_edgeValid adj hr hconn r hr
  have hnod : t.toList.Nodup := buildBfsTreeAux_toList_nodup adj hr hconn r hr
  have hnodes : t.nodes = S := by
    ext w
    rw [RootTree.nodes, List.mem_toFinset]
    constructor
    · intro hw; exact (buildBfsTreeAux_toList_prop adj hr hconn r hr w hw).1
    · intro hwS
      have hrt := bfsParent_rt adj hr hconn S.card w hwS
        (mem_reachSet_bfsDist adj hwS hr hconn).1
      exact buildBfsTreeAux_mem_toList_of_rt adj hr hconn hr hrt
  have hsize : t.size = S.card := by
    rw [← RootTree.toList_length_eq_size, ← List.toFinset_card_of_nodup hnod]
    exact congrArg Finset.card hnodes
  exact ⟨hval, hnodes, hsize, hev⟩

/-! ### Euler-Tour Encoding & Decoding -/

private def encodeTree {V : Type*} {Δ : ℕ} (nbrIdx : V → V → Fin Δ) :
    RootTree V → List Bool × List (Fin Δ)
  | .node v cs => encodeChildren v cs
where
  encodeChildren (v : V) : List (RootTree V) → List Bool × List (Fin Δ)
    | [] => ([], [])
    | c :: cs =>
      let (b1, d1) := encodeTree nbrIdx c
      let (b2, d2) := encodeChildren v cs
      (true :: (b1 ++ false :: b2), nbrIdx v c.val :: (d1 ++ d2))

private theorem encodeTree_len {V : Type*} {Δ : ℕ} (nbrIdx : V → V → Fin Δ) (t : RootTree V) :
    (encodeTree nbrIdx t).1.length = 2 * (t.size - 1) ∧
      (encodeTree nbrIdx t).2.length = t.size - 1 := by
  induction t using RootTree.rec
    (motive_2 := fun cs : List (RootTree V) => ∀ v : V,
      (encodeTree.encodeChildren nbrIdx v cs).1.length = 2 * (cs.map RootTree.size).sum ∧
      (encodeTree.encodeChildren nbrIdx v cs).2.length = (cs.map RootTree.size).sum) with
  | node v cs ih => simpa [encodeTree, RootTree.size] using ih v
  | nil => simp [encodeTree.encodeChildren]
  | cons c cs ihc ihcs =>
    rename_i v
    obtain ⟨hb1, hd1⟩ := ihc
    obtain ⟨hb2, hd2⟩ := ihcs v
    have hpos := c.size_pos
    simp only [encodeTree.encodeChildren, List.length_cons, List.length_append,
      List.map_cons, List.sum_cons]
    omega

private def decodeAux {V : Type*} [DecidableEq V] {Δ : ℕ} (nbr : V → Fin Δ → V) :
    V → List V → List Bool → List (Fin Δ) → Finset V → Finset V
  | _, _, [], _, acc => acc
  | cur, stk, true :: bs, d :: ds, acc =>
    let nxt := nbr cur d
    decodeAux nbr nxt (cur :: stk) bs ds (insert nxt acc)
  | _, cur' :: stk, false :: bs, ds, acc =>
    decodeAux nbr cur' stk bs ds acc
  | _, _, _, _, acc => acc

private theorem encodeTree_decodeAux {V : Type*} [DecidableEq V] {Δ : ℕ}
    (adj : V → V → Prop) (nbr : V → Fin Δ → V) (nbrIdx : V → V → Fin Δ)
    (hnbr : ∀ u v, v ≠ u → adj u v → nbr u (nbrIdx u v) = v)
    (t : RootTree V) (hev : t.EdgeValid adj) :
    ∀ stk restB restD acc,
      decodeAux nbr t.val stk ((encodeTree nbrIdx t).1 ++ restB)
        ((encodeTree nbrIdx t).2 ++ restD) (insert t.val acc) =
      decodeAux nbr t.val stk restB restD (acc ∪ t.nodes) := by
  induction t using RootTree.rec
    (motive_2 := fun cs : List (RootTree V) => ∀ v : V,
      (∀ c ∈ cs, c.val ≠ v ∧ adj v c.val ∧ c.EdgeValid adj) →
      ∀ stk restB restD acc,
        decodeAux nbr v stk ((encodeTree.encodeChildren nbrIdx v cs).1 ++ restB)
          ((encodeTree.encodeChildren nbrIdx v cs).2 ++ restD) acc =
        decodeAux nbr v stk restB restD
          (acc ∪ cs.foldr (fun c s => c.nodes ∪ s) ∅)) with
  | node v cs ih =>
    intro stk restB restD acc
    have hnodes : (RootTree.node v cs).nodes =
        insert v (cs.foldr (fun c s => c.nodes ∪ s) ∅) := by
      simp only [RootTree.nodes, RootTree.toList, List.toFinset_cons,
        list_flatMap_toFinset_eq_foldr]
    have hev' : ∀ c ∈ cs, c.val ≠ v ∧ adj v c.val ∧ c.EdgeValid adj := by
      unfold RootTree.EdgeValid at hev; exact hev
    have hih := ih v hev' stk restB restD (insert v acc)
    have hcup : insert v acc ∪ cs.foldr (fun c s => c.nodes ∪ s) ∅ =
        acc ∪ (RootTree.node v cs).nodes := by
      rw [hnodes]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    simpa [encodeTree, RootTree.val, hcup] using hih
  | nil => simp [encodeTree.encodeChildren]
  | cons c cs ihc ihcs =>
    rename_i v hcs stk restB restD acc
    have hc := hcs c List.mem_cons_self
    have hcs' : ∀ c' ∈ cs, c'.val ≠ v ∧ adj v c'.val ∧ c'.EdgeValid adj :=
      fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    simp only [encodeTree.encodeChildren, List.cons_append, List.append_assoc]
    dsimp only [decodeAux]
    rw [hnbr v c.val hc.1 hc.2.1]
    rw [ihc hc.2.2 (v :: stk) (false :: ((encodeTree.encodeChildren nbrIdx v cs).1 ++ restB))
      ((encodeTree.encodeChildren nbrIdx v cs).2 ++ restD) acc]
    dsimp only [decodeAux]
    rw [ihcs v hcs' stk restB restD (acc ∪ c.nodes)]
    have hunion : acc ∪ c.nodes ∪ cs.foldr (fun c' s => c'.nodes ∪ s) ∅ =
        acc ∪ (c :: cs).foldr (fun c' s => c'.nodes ∪ s) ∅ := by
      simp only [List.foldr_cons, Finset.union_assoc]
    rw [hunion]

open scoped Classical in
/-- Klarner / Euler-tour lattice animal bound: connected subsets of size `n + 1` containing a
fixed root `r` in a finite graph with max out-degree `≤ Δ` have cardinality `≤ (4 * Δ)^n`. -/
theorem connected_card_le_four_mul_deg_pow {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (Δ : ℕ) (hΔ : 0 < Δ)
    (h_deg : ∀ v : V, (Finset.univ.filter fun u : V => u ≠ v ∧ adj v u).card ≤ Δ)
    (r : V) (n : ℕ) :
    (Finset.univ.filter fun S : Finset V =>
        r ∈ S ∧ S.card = n + 1 ∧ IsConnectedOn adj S).card ≤
      (4 * Δ) ^ n := by
  let nbrList (v : V) : List V := (Finset.univ.filter fun u : V => u ≠ v ∧ adj v u).toList
  let nbrFun (v : V) (i : Fin Δ) : V := (nbrList v).getD i.1 v
  let nbrIdx (v u : V) : Fin Δ :=
    if h : (nbrList v).idxOf u < Δ then ⟨(nbrList v).idxOf u, h⟩ else ⟨0, hΔ⟩
  have hnbr : ∀ u v, v ≠ u → adj u v → nbrFun u (nbrIdx u v) = v := by
    intro u v hne hadj
    have hmem : v ∈ nbrList u :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadj⟩)
    have hidx_lt : (nbrList u).idxOf v < (nbrList u).length := List.idxOf_lt_length_iff.mpr hmem
    have hlen : (nbrList u).length ≤ Δ := by
      simpa [nbrList, Finset.length_toList] using h_deg u
    have hidx_Δ : (nbrList u).idxOf v < Δ := lt_of_lt_of_le hidx_lt hlen
    simp only [nbrFun, nbrIdx, hidx_Δ, ↓reduceDIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx_lt, Option.getD_some, List.getElem_idxOf]
  let dec (p : (Fin (2 * n) → Bool) × (Fin n → Fin Δ)) : Finset V :=
    decodeAux nbrFun r [] (List.ofFn p.1) (List.ofFn p.2) {r}
  have hsub : (Finset.univ.filter fun S : Finset V =>
      r ∈ S ∧ S.card = n + 1 ∧ IsConnectedOn adj S) ⊆ Finset.univ.image dec := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hr, hcard, hconn⟩
    let t := buildBfsTreeAux adj hr hconn r hr
    have hspec := buildBfsTree_spec adj hr hconn
    have hsz : t.size - 1 = n := by change (buildBfsTreeAux adj hr hconn r hr).size - 1 = n; omega
    obtain ⟨hb_len, hd_len⟩ := encodeTree_len nbrIdx t
    have hb' : (encodeTree nbrIdx t).1.length = 2 * n := by omega
    have hd' : (encodeTree nbrIdx t).2.length = n := by omega
    let bFn : Fin (2 * n) → Bool :=
      fun i => (encodeTree nbrIdx t).1[i.1]'(lt_of_lt_of_eq i.2 hb'.symm)
    let dFn : Fin n → Fin Δ :=
      fun i => (encodeTree nbrIdx t).2[i.1]'(lt_of_lt_of_eq i.2 hd'.symm)
    refine Finset.mem_image.mpr ⟨(bFn, dFn), Finset.mem_univ _, ?_⟩
    have hof1 : List.ofFn bFn = (encodeTree nbrIdx t).1 :=
      List.ext_get (by simp [hb']) fun i _ _ => by simp [bFn]
    have hof2 : List.ofFn dFn = (encodeTree nbrIdx t).2 :=
      List.ext_get (by simp [hd']) fun i _ _ => by simp [dFn]
    have hdec := encodeTree_decodeAux adj nbrFun nbrIdx hnbr t hspec.2.2.2 [] [] [] ∅
    have hrval : t.val = r := hspec.1
    rw [hrval] at hdec
    dsimp only [dec]
    rw [hof1, hof2]
    have h1 : decodeAux nbrFun r [] (encodeTree nbrIdx t).1 (encodeTree nbrIdx t).2 {r} =
        decodeAux nbrFun r [] ((encodeTree nbrIdx t).1 ++ [])
          ((encodeTree nbrIdx t).2 ++ []) (insert r ∅) := by
      simp only [List.append_nil]; rfl
    rw [h1, hdec]
    unfold decodeAux
    rw [Finset.empty_union, hspec.2.1]
  have hle1 := Finset.card_le_card hsub
  have hle2 : (Finset.univ.image dec).card ≤
      (Finset.univ : Finset ((Fin (2 * n) → Bool) × (Fin n → Fin Δ))).card := Finset.card_image_le
  have hcard_dom :
      (Finset.univ : Finset ((Fin (2 * n) → Bool) × (Fin n → Fin Δ))).card = (4 * Δ) ^ n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    rw [pow_mul]
    norm_num
    rw [mul_pow]
  exact hle1.trans (hle2.trans_eq hcard_dom)

/-! ### Boundary-Anchored Connected Polymer Sums -/

open scoped Classical in
/-- Geometric series bound over connected subsets anchored on boundary set `B`. -/
theorem boundary_anchored_sum_le_exp {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (Δ : ℕ) (hΔ : 0 < Δ)
    (h_deg : ∀ v : V, (Finset.univ.filter fun u : V => u ≠ v ∧ adj v u).card ≤ Δ)
    (B : Finset V) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : 4 * (Δ : ℝ) * q < 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset V =>
        S.Nonempty ∧ (S ∩ B).Nonempty ∧ IsConnectedOn adj S), q ^ S.card ≤
      (B.card : ℝ) * (q / (1 - 4 * (Δ : ℝ) * q)) := by
  let anchorFam := Finset.univ.filter fun S : Finset V =>
    S.Nonempty ∧ (S ∩ B).Nonempty ∧ IsConnectedOn adj S
  let slice (r : V) (n : ℕ) : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V => r ∈ S ∧ S.card = n + 1 ∧ IsConnectedOn adj S
  have hcov : anchorFam ⊆ B.biUnion fun r => (Finset.range (Fintype.card V)).biUnion (slice r) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hne, hinter, hconn⟩
    rcases hinter with ⟨r, hr⟩
    rw [Finset.mem_inter] at hr
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr hne
    have hcard_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
    refine Finset.mem_biUnion.mpr ⟨r, hr.2, Finset.mem_biUnion.mpr
      ⟨S.card - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hr.1, by omega, hconn⟩⟩⟩
  have hgeom : ∀ r : V, ∑ n ∈ Finset.range (Fintype.card V),
      ∑ S ∈ slice r n, q ^ S.card ≤ q / (1 - 4 * (Δ : ℝ) * q) := by
    intro r
    have hstep : ∀ n ∈ Finset.range (Fintype.card V),
        ∑ S ∈ slice r n, q ^ S.card ≤ q * (4 * (Δ : ℝ) * q) ^ n := by
      intro n _
      have heq : ∑ S ∈ slice r n, q ^ S.card = ((slice r n).card : ℝ) * q ^ (n + 1) := by
        rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2.2.1],
          Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      have hcard : ((slice r n).card : ℝ) ≤ (4 * (Δ : ℝ)) ^ n := by
        exact_mod_cast connected_card_le_four_mul_deg_pow adj Δ hΔ h_deg r n
      calc
        ((slice r n).card : ℝ) * q ^ (n + 1) ≤ (4 * (Δ : ℝ)) ^ n * q ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hcard (pow_nonneg hq0 _)
        _ = q * (4 * (Δ : ℝ) * q) ^ n := by
          rw [pow_succ, mul_pow]; ring
    have hr_nn : 0 ≤ 4 * (Δ : ℝ) * q := by positivity
    have h1r : 0 < 1 - 4 * (Δ : ℝ) * q := sub_pos.mpr hq1
    have hsum_g : ∑ n ∈ Finset.range (Fintype.card V), (4 * (Δ : ℝ) * q) ^ n ≤
        1 / (1 - 4 * (Δ : ℝ) * q) := by
      rw [geom_sum_eq (ne_of_lt hq1)]
      have heq : ((4 * (Δ : ℝ) * q) ^ Fintype.card V - 1) / (4 * (Δ : ℝ) * q - 1) =
          (1 - (4 * (Δ : ℝ) * q) ^ Fintype.card V) / (1 - 4 * (Δ : ℝ) * q) := by
        rw [← neg_div_neg_eq]
        congr 1 <;> ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (Fintype.card V)]) h1r.le
    calc
      ∑ n ∈ Finset.range (Fintype.card V), ∑ S ∈ slice r n, q ^ S.card
          ≤ ∑ n ∈ Finset.range (Fintype.card V), q * (4 * (Δ : ℝ) * q) ^ n :=
            Finset.sum_le_sum hstep
      _ = q * ∑ n ∈ Finset.range (Fintype.card V), (4 * (Δ : ℝ) * q) ^ n := by
            rw [← Finset.mul_sum]
      _ ≤ q * (1 / (1 - 4 * (Δ : ℝ) * q)) := mul_le_mul_of_nonneg_left hsum_g hq0
      _ = q / (1 - 4 * (Δ : ℝ) * q) := by ring
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun S : Finset V => q ^ S.card) hcov fun _ _ _ => pow_nonneg hq0 _
  have hdisj_slice : ∀ r : V, ∀ s : Finset ℕ,
      (∀ n ∈ s, ∀ m ∈ s, n ≠ m → Disjoint (slice r n) (slice r m)) := by
    intro r _ n _ m _ hnm
    rw [Finset.disjoint_left]
    intro S hSn hSm
    have h1 := (Finset.mem_filter.mp hSn).2.2.1
    have h2 := (Finset.mem_filter.mp hSm).2.2.1
    omega
  have hle_biUnion : ∀ (s : Finset V) (f : V → Finset (Finset V)),
      ∑ S ∈ s.biUnion f, q ^ S.card ≤ ∑ r ∈ s, ∑ S ∈ f r, q ^ S.card := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hsplit : (f a ∪ s.biUnion f) = (f a \ s.biUnion f) ∪ s.biUnion f :=
        Finset.sdiff_union_self_eq_union.symm
      rw [hsplit, Finset.sum_union disjoint_sdiff_self_left]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun S : Finset V => q ^ S.card)
        (Finset.sdiff_subset : f a \ s.biUnion f ⊆ f a) fun _ _ _ => pow_nonneg hq0 _
      linarith
  calc
    ∑ S ∈ anchorFam, q ^ S.card
        ≤ ∑ S ∈ B.biUnion (fun r => (Finset.range (Fintype.card V)).biUnion (slice r)),
            q ^ S.card := h1
    _ ≤ ∑ r ∈ B, ∑ S ∈ (Finset.range (Fintype.card V)).biUnion (slice r), q ^ S.card :=
          hle_biUnion B _
    _ = ∑ r ∈ B, ∑ n ∈ Finset.range (Fintype.card V), ∑ S ∈ slice r n, q ^ S.card := by
          refine Finset.sum_congr rfl fun r _ => ?_
          exact Finset.sum_biUnion fun n hn m hm hnm =>
            hdisj_slice r (Finset.range (Fintype.card V)) n hn m hm hnm
    _ ≤ ∑ _r ∈ B, q / (1 - 4 * (Δ : ℝ) * q) := Finset.sum_le_sum fun r _ => hgeom r
    _ = (B.card : ℝ) * (q / (1 - 4 * (Δ : ℝ) * q)) := by simp

open scoped Classical in
/-- Specialized boundary-anchored sum on the `D`-dimensional plaquette graph under the
strong-coupling condition `5 * plaqMaxDeg D * q ≤ 1`. -/
theorem boundary_anchored_plaq_sum_le {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D)
    [NeZeroL : ∀ μ, NeZero (L μ)] (B : Finset (PlaqD D L)) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : 5 * (plaqMaxDeg D : ℝ) * q ≤ 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (PlaqD D L) =>
        S.Nonempty ∧ (S ∩ B).Nonempty ∧ IsConnectedOn plaqSharesLink S), q ^ S.card ≤
      (B.card : ℝ) * (5 * q) := by
  have : ∀ μ, Nonempty (Fin (L μ)) := fun μ => Fin.pos_iff_nonempty.mp (NeZero.pos (L μ))
  have hΔpos : 0 < plaqMaxDeg D := by unfold plaqMaxDeg; omega
  have hdeg : ∀ p : PlaqD D L,
      (Finset.univ.filter fun q' : PlaqD D L => q' ≠ p ∧ plaqSharesLink p q').card ≤
        plaqMaxDeg D := fun p => plaq_neighbors_card_le hD p
  have hq1 : 4 * (plaqMaxDeg D : ℝ) * q < 1 := by
    have hΔposR : (0 : ℝ) < (plaqMaxDeg D : ℝ) := Nat.cast_pos.mpr hΔpos
    linarith [mul_nonneg hΔposR.le hq0]
  have hmain := boundary_anchored_sum_le_exp plaqSharesLink (plaqMaxDeg D) hΔpos hdeg B q hq0 hq1
  have hratio : q / (1 - 4 * (plaqMaxDeg D : ℝ) * q) ≤ 5 * q := by
    have hpos : 0 < 1 - 4 * (plaqMaxDeg D : ℝ) * q := sub_pos.mpr hq1
    rw [div_le_iff₀ hpos]
    nlinarith
  exact hmain.trans (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _))

end LatticeAnimals

end
end BotgeAnalysisLean
