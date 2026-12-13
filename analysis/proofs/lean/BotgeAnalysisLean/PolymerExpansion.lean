/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.PolymerCluster
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Kotecký–Preiss Convergence, Exponential Identity, and Cluster Decay

Completes the Kotecký–Preiss cluster expansion on top of `PolymerCluster.lean`:
1. Root-splitting spanning-tree factorization `treeWeightOn_le_kpTreeEnv` and pinned Ursell
   convergence `kotecky_preiss_pinned_bound` via `PenroseTree.ursellGraphSum_norm_le_spanningTrees`.
2. Combinatorial derivative identity relating `polyZCoeff` and `clusterTerm` via
   `compatIndicator_eq_sum_powerset`.
3. ODE proof of `polymerZ_eq_exp_clusterSum` and `polymerZ_pos` on `[0, 1]`.
4. Volume-uniform log-ratio bound `polymerZ_ratio_bound` and tilted exponential decay
   `kotecky_preiss_connected_decay`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open scoped BigOperators

section Expansion

variable {Γ : Type*}

/-! ### Spanning-Tree Root Splitting and Pinned Ursell Bound -/

/-- Tree compatibility predicate on a vertex subset `V ⊆ Fin M`. -/
def TreeCompatOn {M : ℕ} (incompat : Γ → Γ → Prop)
    (V : Finset (Fin M)) (v : V → Γ) (T : Finset (Sym2 (Fin M))) : Prop :=
  ∀ (a : Fin M) (ha : a ∈ V) (b : Fin M) (hb : b ∈ V),
    s(a, b) ∈ T → incompat (v ⟨a, ha⟩) (v ⟨b, hb⟩)

instance {M : ℕ} (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (V : Finset (Fin M)) (v : V → Γ) (T : Finset (Sym2 (Fin M))) :
    Decidable (TreeCompatOn incompat V v T) :=
  inferInstanceAs (Decidable (∀ (a : Fin M) (ha : a ∈ V) (b : Fin M) (hb : b ∈ V),
    s(a, b) ∈ T → incompat (v ⟨a, ha⟩) (v ⟨b, hb⟩)))

/-- Spanning-tree weight pinned at `r ∈ V` with color `γ₀`, summing over `V → Λ`. -/
noncomputable def treeWeightOn [DecidableEq Γ] (incompat : Γ → Γ → Prop)
    [DecidableRel incompat] (w : Γ → ℝ) (Λ : Finset Γ) {M : ℕ}
    (V : Finset (Fin M)) (r : Fin M) (γ₀ : Γ) : ℝ :=
  ∑ v : V → Λ, if hr : r ∈ V then
    (if (v ⟨r, hr⟩ : Γ) = γ₀ then
      (((treesOn V).filter (TreeCompatOn incompat V (fun x => (v x : Γ)))).card : ℝ) *
        ∏ x : V, |w (v x)|
    else 0)
  else 0

theorem treeWeightOn_nonneg [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℝ) (Λ : Finset Γ) {M : ℕ} (V : Finset (Fin M)) (r : Fin M) (γ₀ : Γ) :
    0 ≤ treeWeightOn incompat w Λ V r γ₀ := by
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  · exact le_rfl
  · exact le_rfl

/-- Unordered partition of `V'` into nonempty disjoint subsets. -/
def IsUnorderedPartition {α : Type*} [DecidableEq α] (V' : Finset α)
    (C : Finset (Finset α)) : Prop :=
  (∀ U ∈ C, U.Nonempty) ∧
    (∀ U₁ ∈ C, ∀ U₂ ∈ C, U₁ ≠ U₂ → Disjoint U₁ U₂) ∧
    (C.biUnion id = V')

instance {α : Type*} [DecidableEq α] (V' : Finset α) (C : Finset (Finset α)) :
    Decidable (IsUnorderedPartition V' C) :=
  inferInstanceAs (Decidable ((∀ U ∈ C, U.Nonempty) ∧
    (∀ U₁ ∈ C, ∀ U₂ ∈ C, U₁ ≠ U₂ → Disjoint U₁ U₂) ∧
    (C.biUnion id = V')))

theorem unordered_to_ordered_partition {α : Type*} [DecidableEq α] (V' : Finset α)
    (d : ℕ) (g : Finset (Finset α) → ℝ) :
    (d.factorial : ℝ) *
      ∑ C ∈ (V'.powerset.powerset.filter (IsUnorderedPartition V')).filter (fun C => C.card = d),
        g C =
      ∑ π ∈ (Finset.univ : Finset (Fin d → V'.powerset)).filter
          (fun π => IsOrderedPartition V' (fun j => (π j : Finset α))),
        g ((Finset.univ : Finset (Fin d)).image (fun j => (π j : Finset α))) := by
  let partSet := (V'.powerset.powerset.filter (IsUnorderedPartition V')).filter
    (fun C => C.card = d)
  let ordSet := (Finset.univ : Finset (Fin d → V'.powerset)).filter
    (fun π => IsOrderedPartition V' (fun j => (π j : Finset α)))
  let imgC (π : Fin d → V'.powerset) : Finset (Finset α) :=
    (Finset.univ : Finset (Fin d)).image (fun j => (π j : Finset α))
  have hmaps : ∀ π ∈ ordSet, imgC π ∈ partSet := by
    intro π hπ
    have hop := (Finset.mem_filter.mp hπ).2
    have hsub : ∀ j, (π j : Finset α) ⊆ V' := fun j => Finset.mem_powerset.mp (π j).2
    have hinj : Function.Injective (fun j => (π j : Finset α)) := by
      intro i j hij
      by_contra hne
      have hdisj := hop.2.1 i j hne
      rw [hij] at hdisj
      rcases hop.1 j with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hdisj hx hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ?_, ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨j, _, rfl⟩
      exact (π j).2
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨j, _, rfl⟩
      exact hop.1 j
    · intro U₁ h1 U₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      exact hop.2.1 i j (fun hij => hne (congrArg (fun x => (π x : Finset α)) hij))
    · ext x
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨U, hU, hxU⟩
        rcases Finset.mem_image.mp hU with ⟨j, _, rfl⟩
        exact hsub j hxU
      · intro hxV
        have hbi : x ∈ (Finset.univ : Finset (Fin d)).biUnion (fun j => (π j : Finset α)) := by
          rw [hop.2.2]; exact hxV
        rcases Finset.mem_biUnion.mp hbi with ⟨j, _, hj⟩
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
    · unfold imgC
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hCup := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
  have hCsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
  have hCcard := (Finset.mem_filter.mp hC).2
  let e : Fin d ≃ C := (Fintype.equivFinOfCardEq (by simp [hCcard])).symm
  let g_π : Equiv.Perm (Fin d) → (Fin d → V'.powerset) :=
    fun σ j => ⟨(e (σ j) : Finset α), hCsub (e (σ j)).2⟩
  have hfib : ∑ π ∈ ordSet.filter (fun π => imgC π = C), g (imgC π) =
      ∑ _σ : Equiv.Perm (Fin d), g C := by
    refine Finset.sum_bij'
      (fun π hπ =>
        have hop := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
        have himg : imgC π = C := (Finset.mem_filter.mp hπ).2
        have hmem_C : ∀ j, (π j : Finset α) ∈ C := fun j =>
          himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
        have hinj : Function.Injective (fun j => (π j : Finset α)) := by
          intro i j hij
          by_contra hne
          have hdisj := hop.2.1 i j hne
          rw [hij] at hdisj
          rcases hop.1 j with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisj hx hx
        Equiv.ofBijective (fun j => e.symm ⟨(π j : Finset α), hmem_C j⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j hij => hinj (by
              have := congrArg (fun x => (e x : Finset α)) hij
              simpa using this), rfl⟩))
      (fun σ _ => g_π σ) ?_ ?_ ?_ ?_ ?_
    · intro π _; exact Finset.mem_univ _
    · intro σ _
      have hg_inj : Function.Injective (fun j => (g_π σ j : Finset α)) :=
        fun i j hij => σ.injective (e.injective (Subtype.ext hij))
      have hg_img : imgC (g_π σ) = C := by
        apply Finset.eq_of_subset_of_card_le
        · intro U hU
          rcases Finset.mem_image.mp hU with ⟨j, _, rfl⟩
          exact (e (σ j)).2
        · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin, hCcard]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩⟩, hg_img⟩
      · intro j; exact hCup.1 _ (e (σ j)).2
      · intro i j hij; exact hCup.2.1 _ (e (σ i)).2 _ (e (σ j)).2 (fun heq => hij (hg_inj heq))
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          rw [← hCup.2.2]
          exact Finset.mem_biUnion.mpr ⟨_, (e (σ j)).2, hj⟩
        · intro hxV
          rw [← hCup.2.2] at hxV
          rcases Finset.mem_biUnion.mp hxV with ⟨U, hUC, hxU⟩
          refine ⟨σ.symm (e.symm ⟨U, hUC⟩), ?_⟩
          simpa [g_π] using hxU
    · intro π _
      ext j x
      simp [g_π]
    · intro σ _
      ext j
      simp [g_π]
    · intro π hπ
      rw [(Finset.mem_filter.mp hπ).2]
  rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (↑d.factorial : ℝ) (g C)]

/-- Root-splitting lemma: every spanning tree on `V` (`2 ≤ V.card`, `r ∈ V`) decomposes uniquely
into its child components on `V.erase r`, a unique root neighbor per component, and child trees. -/
theorem treesOn_root_split {M : ℕ} {V : Finset (Fin M)} {r : Fin M} (hr : r ∈ V)
    {T : Finset (Sym2 (Fin M))} (hT : IsTreeOn V T) :
    let V' := V.erase r
    let T' := T.filter (fun e => r ∉ e)
    let C := graphComponents V' T'
    IsUnorderedPartition V' C ∧
      (∀ U ∈ C, ∃! c ∈ U, s(r, c) ∈ T) ∧
      (∀ U ∈ C, IsTreeOn U (inducedEdges U T')) ∧
      T = C.biUnion (fun U => inducedEdges U T') ∪
        (V'.filter (fun c => s(r, c) ∈ T)).image (fun c => s(r, c)) := by
  classical
  intro V' T' C
  have hpart : IsUnorderedPartition V' C := by
    refine ⟨?_, ?_, ?_⟩
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨x, hxV, rfl⟩
      exact ⟨x, mem_compOf_self hxV⟩
    · intro U₁ h1 U₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact hne ((compOf_eq_of_mem hy1).symm.trans (compOf_eq_of_mem hy2))
    · ext x
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨U, hU, hxU⟩
        rcases Finset.mem_image.mp hU with ⟨y, _, rfl⟩
        exact compOf_subset hxU
      · intro hxV
        exact ⟨_, Finset.mem_image_of_mem _ hxV, mem_compOf_self hxV⟩
  let Nr := V'.filter (fun c => s(r, c) ∈ T)
  have hNr_meet : ∀ U ∈ C, (U ∩ Nr).Nonempty := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨x, hxV', rfl⟩
    have hxV : x ∈ V := Finset.erase_subset _ _ hxV'
    have hxr : x ∈ compOf V T r := by rw [isTreeOn_compOf_all hT hr]; exact hxV
    have hrt : Relation.ReflTransGen (compAdj V T) r x := (Finset.mem_filter.mp hxr).2
    have hstep : ∀ y ∈ V', Relation.ReflTransGen (compAdj V T) r y →
        ∃ c ∈ Nr, y ∈ compOf V' T' c := by
      intro y hyV' hry
      induction hry with
      | refl => exact absurd rfl (Finset.mem_erase.mp hyV').1
      | @tail u z hru huz ih =>
        have huzT : s(u, z) ∈ T := (Finset.mem_filter.mp huz).1
        have huz_nd : ¬ s(u, z).IsDiag := (Finset.mem_filter.mp huz).2.1
        have huz_ne : u ≠ z := fun h => huz_nd (Sym2.mk_isDiag_iff.mpr h)
        by_cases hur : u = r
        · subst hur
          refine ⟨z, Finset.mem_filter.mpr ⟨hyV', huzT⟩, mem_compOf_self hyV'⟩
        · have huV : u ∈ V := (Finset.mem_filter.mp huz).2.2 u (Sym2.mem_iff.mpr (Or.inl rfl))
          have huV' : u ∈ V' := Finset.mem_erase.mpr ⟨hur, huV⟩
          rcases ih huV' with ⟨c, hcNr, huc⟩
          have hz_not_r : z ≠ r := (Finset.mem_erase.mp hyV').1
          have hnot_in : r ∉ s(u, z) := by
            intro hmem
            rcases Sym2.mem_iff.mp hmem with h1 | h2
            · exact hur h1.symm
            · exact hz_not_r h2.symm
          have hadj' : compAdj V' T' u z := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨huzT, hnot_in⟩, huz_nd, fun w hw => by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
          exact ⟨c, hcNr, Finset.mem_filter.mpr
            ⟨hyV', (Finset.mem_filter.mp huc).2.tail hadj'⟩⟩
    rcases hstep x hxV' hrt with ⟨c, hcNr, hxc⟩
    have hc_in : c ∈ compOf V' T' x := compOf_symm hxc
    exact ⟨c, Finset.mem_inter.mpr ⟨hc_in, hcNr⟩⟩
  have hcomp_conn : ∀ U ∈ C, ∀ x ∈ U, compOf U (inducedEdges U T') x = U := by
    intro U hU x hxU
    rcases Finset.mem_image.mp hU with ⟨w, hwV', rfl⟩
    have hUeq : compOf V' T' x = compOf V' T' w := compOf_eq_of_mem hxU
    apply Finset.Subset.antisymm compOf_subset
    intro y hyU
    have hyx : y ∈ compOf V' T' x := hUeq.symm ▸ hyU
    have hrt := (Finset.mem_filter.mp hyx).2
    refine Finset.mem_filter.mpr ⟨hyU, ?_⟩
    clear hyU hyx
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hxa hab ih =>
      have haU : a ∈ compOf V' T' w := by
        rw [← hUeq]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hab).2.2 a (by simp [Sym2.mem_iff]), hxa⟩
      have hbU : b ∈ compOf V' T' w := by
        rw [← hUeq]
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hab).2.2 b (by simp [Sym2.mem_iff]), hxa.tail hab⟩
      rcases Finset.mem_filter.mp hab with ⟨habT', hnd, _⟩
      have hadjU : compAdj (compOf V' T' w) (inducedEdges (compOf V' T' w) T') a b :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨habT', hnd, fun z hz => by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩,
          hnd, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
      exact ih.tail hadjU
  have hU_edge_le : ∀ U ∈ C, U.card ≤ 1 + (inducedEdges U T').card := by
    intro U hU
    rcases hpart.1 U hU with ⟨x₀, hx₀⟩
    have hgc : graphComponents U (inducedEdges U T') = {U} := by
      unfold graphComponents
      ext S
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxU, rfl⟩; exact hcomp_conn U hU x hxU
      · intro hS; rw [hS]; exact ⟨x₀, hx₀, hcomp_conn U hU x₀ hx₀⟩
    have hle := card_le_graphComponents_add_edges U (inducedEdges U T')
    rw [hgc, Finset.card_singleton] at hle
    exact hle
  have hT'_sub : ∀ U ∈ C, inducedEdges U T' ⊆ T' := fun U _ => Finset.filter_subset _ T'
  have hT'_disj : ∀ U₁ ∈ C, ∀ U₂ ∈ C, U₁ ≠ U₂ →
      Disjoint (inducedEdges U₁ T') (inducedEdges U₂ T') := by
    intro U₁ h1 U₂ h2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ a b =>
    have ha1 := (Finset.mem_filter.mp he1).2.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
    have ha2 := (Finset.mem_filter.mp he2).2.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
    exact Finset.disjoint_left.mp (hpart.2.1 U₁ h1 U₂ h2 hne) ha1 ha2
  have hsum_U_edges : ∑ U ∈ C, (inducedEdges U T').card =
      (C.biUnion (fun U => inducedEdges U T')).card :=
    (Finset.card_biUnion (fun U₁ h1 U₂ h2 hne => hT'_disj U₁ h1 U₂ h2 hne)).symm
  have hbi_sub_T' : C.biUnion (fun U => inducedEdges U T') ⊆ T' :=
    Finset.biUnion_subset.mpr hT'_sub
  have hNr_img_eq : T = T' ∪ Nr.image (fun c => s(r, c)) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, T', Nr]
    constructor
    · intro heT
      by_cases hre : r ∈ e
      · right
        induction e using Sym2.ind with | _ a b =>
        have hnd : ¬ s(a, b).IsDiag := (mem_allEdgesOn_iff.mp (hT.1 heT)).1
        have hallV : ∀ z ∈ s(a, b), z ∈ V := (mem_allEdgesOn_iff.mp (hT.1 heT)).2
        have hne_ab : a ≠ b := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
        rcases Sym2.mem_iff.mp hre with rfl | rfl
        · refine ⟨b, ⟨Finset.mem_erase.mpr ⟨hne_ab.symm, hallV b (Sym2.mem_iff.mpr (Or.inr rfl))⟩,
            heT⟩, rfl⟩
        · refine ⟨a, ⟨Finset.mem_erase.mpr ⟨hne_ab, hallV a (Sym2.mem_iff.mpr (Or.inl rfl))⟩,
            by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩
      · exact Or.inl ⟨heT, hre⟩
    · rintro (⟨heT, _⟩ | ⟨c, ⟨_, hcT⟩, rfl⟩)
      · exact heT
      · exact hcT
  have hdisj_T'Nr : Disjoint T' (Nr.image fun c => s(r, c)) := by
    rw [Finset.disjoint_left]
    intro e heT' heNr
    rcases Finset.mem_image.mp heNr with ⟨c, _, rfl⟩
    exact (Finset.mem_filter.mp heT').2 (Sym2.mem_iff.mpr (Or.inl rfl))
  have hinj_Nr : Function.Injective (fun c => s(r, c)) := by
    intro c₁ c₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hT_card_split : T.card = T'.card + Nr.card := by
    rw [hNr_img_eq, Finset.card_union_of_disjoint hdisj_T'Nr,
      Finset.card_image_of_injective _ hinj_Nr]
  have hsum_V' : V'.card = ∑ U ∈ C, U.card := by
    have hbi_eq : (C.biUnion id).card = ∑ U ∈ C, U.card := by
      have h1 := Finset.card_biUnion (s := C) (t := id)
        (fun U₁ h1 U₂ h2 hne => hpart.2.1 U₁ h1 U₂ h2 hne)
      simpa using h1
    rw [← hpart.2.2]
    exact hbi_eq
  have hsum_Nr : Nr.card = ∑ U ∈ C, (U ∩ Nr).card := by
    have hNr_sub : Nr = C.biUnion (fun U => U ∩ Nr) := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hc
        have hcV' := (Finset.mem_filter.mp hc).1
        rw [← hpart.2.2] at hcV'
        rcases Finset.mem_biUnion.mp hcV' with ⟨U, hUC, hcU⟩
        exact ⟨U, hUC, hcU, hc⟩
      · rintro ⟨_, _, _, hc⟩; exact hc
    conv_lhs => rw [hNr_sub, Finset.card_biUnion
      (fun U₁ h1 U₂ h2 hne =>
        (hpart.2.1 U₁ h1 U₂ h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left)]
  have hV'_eq_T : V'.card = T.card := by
    have hV_er : V'.card + 1 = V.card := Finset.card_erase_add_one hr
    have hT_er := hT.2.2
    omega
  have h1_le_Nr : ∀ U ∈ C, 1 ≤ (U ∩ Nr).card := fun U hU => Finset.card_pos.mpr (hNr_meet U hU)
  have hineq1 : ∑ U ∈ C, U.card ≤ ∑ U ∈ C, (1 + (inducedEdges U T').card) :=
    Finset.sum_le_sum hU_edge_le
  have hineq2 : ∑ U ∈ C, (1 + (inducedEdges U T').card) =
      C.card + (C.biUnion (fun U => inducedEdges U T')).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_U_edges]
  have hineq3 : C.card ≤ Nr.card := by
    rw [hsum_Nr]
    calc C.card = ∑ _U ∈ C, 1 := by simp
      _ ≤ ∑ U ∈ C, (U ∩ Nr).card := Finset.sum_le_sum h1_le_Nr
  have hineq4 : (C.biUnion (fun U => inducedEdges U T')).card ≤ T'.card :=
    Finset.card_le_card hbi_sub_T'
  have hNr_eq_1 : ∀ U ∈ C, (U ∩ Nr).card = 1 := by
    intro U hU
    have hsum_eq : ∑ U ∈ C, 1 = ∑ U ∈ C, (U ∩ Nr).card := by
      have h1 : C.card = ∑ _U ∈ C, 1 := by simp
      linarith
    have hle_sum : ∀ U' ∈ C, 1 ≤ (U' ∩ Nr).card := h1_le_Nr
    by_contra hne
    have hgt : 1 < (U ∩ Nr).card := Nat.lt_of_le_of_ne (h1_le_Nr U hU) (Ne.symm hne)
    have : ∑ U' ∈ C, 1 < ∑ U' ∈ C, (U' ∩ Nr).card :=
      Finset.sum_lt_sum hle_sum ⟨U, hU, hgt⟩
    omega
  have hU_card_eq : ∀ U ∈ C, U.card = 1 + (inducedEdges U T').card := by
    intro U hU
    by_contra hne
    have hlt : U.card < 1 + (inducedEdges U T').card :=
      Nat.lt_of_le_of_ne (hU_edge_le U hU) hne
    have : ∑ U' ∈ C, U'.card < ∑ U' ∈ C, (1 + (inducedEdges U' T').card) :=
      Finset.sum_lt_sum hU_edge_le ⟨U, hU, hlt⟩
    omega
  have hbi_eq_T' : C.biUnion (fun U => inducedEdges U T') = T' :=
    Finset.eq_of_subset_of_card_le hbi_sub_T' (by omega)
  refine ⟨hpart, ?_, ?_, ?_⟩
  · intro U hU
    rcases Finset.card_eq_one.mp (hNr_eq_1 U hU) with ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · have hmem : c ∈ U ∩ Nr := hc ▸ Finset.mem_singleton_self c
      exact ⟨(Finset.mem_inter.mp hmem).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2⟩
    · intro y ⟨hyU, hyT⟩
      have hyV' : y ∈ V' := hpart.2.2 ▸ Finset.mem_biUnion.mpr ⟨U, hU, hyU⟩
      have hmem : y ∈ U ∩ Nr := Finset.mem_inter.mpr ⟨hyU, Finset.mem_filter.mpr ⟨hyV', hyT⟩⟩
      rw [hc, Finset.mem_singleton] at hmem
      exact hmem
  · intro U hU
    refine ⟨fun e he => mem_allEdgesOn_iff.mpr
      ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2⟩,
      ?_, by have := hU_card_eq U hU; omega⟩
    rcases hpart.1 U hU with ⟨x₀, hx₀⟩
    exact ⟨x₀, hx₀, hcomp_conn U hU x₀ hx₀⟩
  · rw [← hbi_eq_T'] at hNr_img_eq
    exact hNr_img_eq

theorem treesOn_root_join {M : ℕ} {V : Finset (Fin M)} {r : Fin M} (hr : r ∈ V)
    {C : Finset (Finset (Fin M))} (hC : IsUnorderedPartition (V.erase r) C)
    (c : Finset (Fin M) → Fin M) (hc : ∀ U ∈ C, c U ∈ U)
    (τ : Finset (Fin M) → Finset (Sym2 (Fin M))) (hτ : ∀ U ∈ C, IsTreeOn U (τ U)) :
    IsTreeOn V (C.biUnion τ ∪ C.image (fun U => s(r, c U))) := by
  classical
  let V' := V.erase r
  let T := C.biUnion τ ∪ C.image (fun U => s(r, c U))
  have hUV' : ∀ U ∈ C, U ⊆ V' := fun U hU => by
    change U ⊆ V.erase r
    rw [← hC.2.2]; exact Finset.subset_biUnion_of_mem id hU
  have hUV : ∀ U ∈ C, U ⊆ V := fun U hU => (hUV' U hU).trans (Finset.erase_subset _ _)
  have hτ_disj : ∀ U₁ ∈ C, ∀ U₂ ∈ C, U₁ ≠ U₂ → Disjoint (τ U₁) (τ U₂) := by
    intro U₁ h1 U₂ h2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ a b =>
    have ha1 := (mem_allEdgesOn_iff.mp ((hτ U₁ h1).1 he1)).2 a (Sym2.mem_iff.mpr (Or.inl rfl))
    have ha2 := (mem_allEdgesOn_iff.mp ((hτ U₂ h2).1 he2)).2 a (Sym2.mem_iff.mpr (Or.inl rfl))
    exact Finset.disjoint_left.mp (hC.2.1 U₁ h1 U₂ h2 hne) ha1 ha2
  have hdisj_r : Disjoint (C.biUnion τ) (C.image (fun U => s(r, c U))) := by
    rw [Finset.disjoint_left]
    intro e heτ heimg
    rcases Finset.mem_biUnion.mp heτ with ⟨U, hU, heU⟩
    rcases Finset.mem_image.mp heimg with ⟨U', _, rfl⟩
    have hrU := (mem_allEdgesOn_iff.mp ((hτ U hU).1 heU)).2 r (Sym2.mem_iff.mpr (Or.inl rfl))
    exact (Finset.mem_erase.mp (hUV' U hU hrU)).1 rfl
  have hinj_c : ∀ U₁ ∈ C, ∀ U₂ ∈ C, s(r, c U₁) = s(r, c U₂) → U₁ = U₂ := by
    intro U₁ h1 U₂ h2 heq
    have hc1r : c U₁ ≠ r := (Finset.mem_erase.mp (hUV' U₁ h1 (hc U₁ h1))).1
    have hceq : c U₁ = c U₂ := by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact absurd h2 hc1r
    by_contra hne
    exact Finset.disjoint_left.mp (hC.2.1 U₁ h1 U₂ h2 hne) (hc U₁ h1) (hceq ▸ hc U₂ h2)
  refine ⟨?_, ⟨r, hr, ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with heτ | heimg
    · rcases Finset.mem_biUnion.mp heτ with ⟨U, hU, heU⟩
      have hsub := mem_allEdgesOn_iff.mp ((hτ U hU).1 heU)
      exact mem_allEdgesOn_iff.mpr ⟨hsub.1, fun z hz => hUV U hU (hsub.2 z hz)⟩
    · rcases Finset.mem_image.mp heimg with ⟨U, hU, rfl⟩
      have hcr : c U ≠ r := (Finset.mem_erase.mp (hUV' U hU (hc U hU))).1
      exact mem_allEdgesOn_iff.mpr
        ⟨fun h => hcr.symm (Sym2.mk_isDiag_iff.mp h), fun z hz => by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hr; exact hUV U hU (hc U hU)]⟩
  · apply Finset.Subset.antisymm compOf_subset
    intro x hxV
    by_cases hxr : x = r
    · subst hxr; exact mem_compOf_self hr
    · have hxV' : x ∈ V' := Finset.mem_erase.mpr ⟨hxr, hxV⟩
      change x ∈ V.erase r at hxV'
      rw [← hC.2.2] at hxV'
      rcases Finset.mem_biUnion.mp hxV' with ⟨U, hU, hxU⟩
      have hcr : c U ≠ r := (Finset.mem_erase.mp (hUV' U hU (hc U hU))).1
      have hadj_rc : compAdj V T r (c U) := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU),
          fun h => hcr.symm (Sym2.mk_isDiag_iff.mp h),
          fun z hz => by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hr; exact hUV U hU (hc U hU)]⟩
      have hxc : x ∈ compOf U (τ U) (c U) := by
        rw [isTreeOn_compOf_all (hτ U hU) (hc U hU)]
        exact hxU
      have hmono : compOf U (τ U) (c U) ⊆ compOf V T (c U) := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyU, hrt⟩
        refine Finset.mem_filter.mpr ⟨hUV U hU hyU, ?_⟩
        clear hyU hy
        induction hrt with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih =>
          rcases Finset.mem_filter.mp hab with ⟨habτ, hnd, hall⟩
          exact ih.tail (Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U, hU, habτ⟩),
              hnd, fun z hz => hUV U hU (hall z hz)⟩)
      have hrt_cx : Relation.ReflTransGen (compAdj V T) (c U) x :=
        (Finset.mem_filter.mp (hmono hxc)).2
      exact Finset.mem_filter.mpr ⟨hxV, (Relation.ReflTransGen.single hadj_rc).trans hrt_cx⟩
  · have hTcard : T.card = (∑ U ∈ C, (τ U).card) + C.card := by
      rw [Finset.card_union_of_disjoint hdisj_r, Finset.card_biUnion hτ_disj,
        Finset.card_image_of_injOn (fun U₁ h1 U₂ h2 => hinj_c U₁ h1 U₂ h2)]
    have hV'card : V'.card = ∑ U ∈ C, U.card := by
      have hbi : (C.biUnion id).card = ∑ U ∈ C, U.card := by
        have h1 := Finset.card_biUnion (s := C) (t := id)
          (fun U₁ h1 U₂ h2 hne => hC.2.1 U₁ h1 U₂ h2 hne)
        simpa using h1
      change (V.erase r).card = ∑ U ∈ C, U.card
      rw [← hC.2.2]
      exact hbi
    have hsum_τ : (∑ U ∈ C, (τ U).card) + C.card = ∑ U ∈ C, ((τ U).card + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_eq : ∑ U ∈ C, ((τ U).card + 1) = ∑ U ∈ C, U.card :=
      Finset.sum_congr rfl fun U hU => (hτ U hU).2.2
    have hV_er : V'.card + 1 = V.card := Finset.card_erase_add_one hr
    dsimp only [T, V'] at *
    omega

theorem treeWeightOn_le_kpTreeEnv [DecidableEq Γ] (incompat : Γ → Γ → Prop)
    [DecidableRel incompat] (w : Γ → ℝ) (Λ : Finset Γ) :
    ∀ (m : ℕ) {M : ℕ} (V : Finset (Fin M)) (r : Fin M) (γ₀ : Γ),
      V.card = m + 1 → r ∈ V →
      treeWeightOn incompat w Λ V r γ₀ ≤
        ((m.factorial : ℝ)) * kpTreeEnv incompat w Λ m γ₀ := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M V r γ₀ hVcard hrV
    cases m with
    | zero =>
      rcases Finset.card_eq_one.mp hVcard with ⟨a, rfl⟩
      simp only [Finset.mem_singleton] at hrV
      subst hrV
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, kpTreeEnv]
      unfold treeWeightOn
      have htrees1 : treesOn ({r} : Finset (Fin M)) = {∅} := by
        ext T
        simp only [mem_treesOn_iff, Finset.mem_singleton]
        constructor
        · intro hT
          apply Finset.Subset.antisymm _ (Finset.empty_subset _)
          intro e he
          have he' := mem_allEdgesOn_iff.mp (hT.1 he)
          induction e using Sym2.ind with | _ a b =>
          have ha : a = r := Finset.mem_singleton.mp (he'.2 a (Sym2.mem_iff.mpr (Or.inl rfl)))
          have hb : b = r := Finset.mem_singleton.mp (he'.2 b (Sym2.mem_iff.mpr (Or.inr rfl)))
          exact absurd (Sym2.mk_isDiag_iff.mpr (ha.trans hb.symm)) he'.1
        · rintro rfl
          refine ⟨Finset.empty_subset _, ⟨r, Finset.mem_singleton_self r, ?_⟩, by simp⟩
          ext x
          simp only [compOf, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ Relation.ReflTransGen.refl⟩⟩
      have hbij : ∑ v : ({r} : Finset (Fin M)) → Λ, (if hr' : r ∈ ({r} : Finset (Fin M)) then
          (if (v ⟨r, hr'⟩ : Γ) = γ₀ then
            (((treesOn {r}).filter (TreeCompatOn incompat {r} (fun x => (v x : Γ)))).card : ℝ) *
              ∏ x : ({r} : Finset (Fin M)), |w (v x)|
          else 0) else 0) =
          ∑ γ' ∈ Λ, (if (γ' : Γ) = γ₀ then |w γ'| else 0) := by
        refine Finset.sum_bij'
          (fun v _ => (v ⟨r, Finset.mem_singleton_self r⟩ : Γ))
          (fun γ' hγ' => fun _ => ⟨γ', hγ'⟩) ?_ ?_ ?_ ?_ ?_
        · intro v _; exact (v ⟨r, Finset.mem_singleton_self r⟩).2
        · intro _ _; exact Finset.mem_univ _
        · intro v _
          ext x
          have hx : x.1 = r := Finset.mem_singleton.mp x.2
          have hxr : x = ⟨r, Finset.mem_singleton_self r⟩ := Subtype.ext hx
          rw [hxr]
        · intro _ _; rfl
        · intro v _
          have hr1 := Finset.mem_singleton_self r
          simp only [hr1, ↓reduceDIte]
          split_ifs with heq
          · rw [htrees1]
            have hfilt : (({∅} : Finset (Finset (Sym2 (Fin M)))).filter
                (TreeCompatOn incompat {r} (fun x => (v x : Γ)))).card = 1 := by
              have : ({∅} : Finset (Finset (Sym2 (Fin M)))).filter
                  (TreeCompatOn incompat {r} (fun x => (v x : Γ))) = {∅} := by
                ext T
                simp only [Finset.mem_filter, Finset.mem_singleton, TreeCompatOn]
                exact ⟨fun h => h.1, fun h => ⟨h, fun a _ b _ hs => by simp [h] at hs⟩⟩
              rw [this, Finset.card_singleton]
            rw [hfilt, Nat.cast_one, one_mul]
            rw [Finset.prod_eq_single ⟨r, hr1⟩ (fun x _ hx => absurd (Finset.mem_singleton.mp x.2 |>
              fun h => Subtype.ext h) hx) (fun h => absurd (Finset.mem_univ _) h)]
          · rfl
      rw [hbij]
      by_cases hγ₀ : γ₀ ∈ Λ
      · rw [Finset.sum_eq_single γ₀ (fun γ' _ hne => by simp [hne]) (fun h => absurd hγ₀ h)]
        simp
      · have h0 : ∑ γ' ∈ Λ, (if γ' = γ₀ then |w γ'| else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro γ' hγ'
          split_ifs with heq
          · exfalso; exact hγ₀ (heq ▸ hγ')
          · rfl
        rw [h0]
        exact abs_nonneg _
    | succ m =>
      by_cases hγ₀ : γ₀ ∈ Λ
      swap
      · unfold treeWeightOn
        have hzero : ∑ v : V → Λ, (if hr : r ∈ V then
            (if (v ⟨r, hr⟩ : Γ) = γ₀ then
              (((treesOn V).filter (TreeCompatOn incompat V (fun x => (v x : Γ)))).card : ℝ) *
                ∏ x : V, |w (v x)|
            else 0) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro v _
          simp only [hrV, ↓reduceDIte]
          split_ifs with heq
          · exact absurd (heq ▸ (v ⟨r, hrV⟩).2) hγ₀
          · rfl
        rw [hzero]
        exact mul_nonneg (Nat.cast_nonneg _) (kpTreeEnv_nonneg _ _ _ _ _)
      let V' := V.erase r
      have hV'card : V'.card = m + 1 := by
        have h1 := Finset.card_erase_add_one hrV
        change V'.card + 1 = V.card at h1
        omega
      let partAll := V'.powerset.powerset.filter (IsUnorderedPartition V')
      have htree_sum_le : ∀ (v : V → Λ), (v ⟨r, hrV⟩ : Γ) = γ₀ →
          (((treesOn V).filter (TreeCompatOn incompat V (fun x => (v x : Γ)))).card : ℝ) ≤
          ∑ C ∈ partAll, ∏ U ∈ C, ∑ c ∈ U,
            let vbar : Fin M → Γ := fun x => if hx : x ∈ V then (v ⟨x, hx⟩ : Γ) else γ₀
            if incompat γ₀ (vbar c) then
              (((treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))).card : ℝ)
            else 0 := by
        intro v hv_r
        let vbar : Fin M → Γ := fun x => if hx : x ∈ V then (v ⟨x, hx⟩ : Γ) else γ₀
        let validV := (treesOn V).filter (TreeCompatOn incompat V (fun x => (v x : Γ)))
        let splitC (T : Finset (Sym2 (Fin M))) : Finset (Finset (Fin M)) :=
          graphComponents V' (T.filter (fun e => r ∉ e))
        have hmaps : ∀ T ∈ validV, splitC T ∈ partAll := by
          intro T hT
          have hT_is := mem_treesOn_iff.mp (Finset.mem_filter.mp hT).1
          have hsp := (treesOn_root_split hrV hT_is).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun U hU => ?_, hsp⟩
          rw [Finset.mem_powerset]
          change U ⊆ V.erase r
          rw [← hsp.2.2]
          exact Finset.subset_biUnion_of_mem id hU
        suffices hnat : validV.card ≤ ∑ C ∈ partAll, ∏ U ∈ C, ∑ c ∈ U,
            if incompat γ₀ (vbar c) then
              ((treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))).card
            else 0 by
          have hcast := Nat.cast_le (α := ℝ).mpr hnat
          simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_ite, Nat.cast_zero] using hcast
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps (f := fun _ => 1)]
        refine Finset.sum_le_sum fun C hC => ?_
        have hC_up : IsUnorderedPartition V' C := (Finset.mem_filter.mp hC).2
        have hC_sub : ∀ U ∈ C, U ⊆ V := fun U hU =>
          (hC_up.2.2 ▸ Finset.subset_biUnion_of_mem id hU).trans (Finset.erase_subset _ _)
        let validC := validV.filter (fun T => splitC T = C)
        have hsum1 : ∑ _T ∈ validC, 1 = validC.card := by simp
        rw [hsum1]
        let prodC := Finset.pi C fun U =>
          (U.attach).filter (fun c => incompat γ₀ (vbar c.1)) ×ˢ
            (treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))
        let phi (T : Finset (Sym2 (Fin M))) (hT : T ∈ validC) (U : Finset (Fin M)) (hU : U ∈ C) :
            {c // c ∈ U} × Finset (Sym2 (Fin M)) :=
          let hT_is := mem_treesOn_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
          have hsplitT := (Finset.mem_filter.mp hT).2
          have hsp := treesOn_root_split hrV hT_is
          have hU' : U ∈ graphComponents (V.erase r) (T.filter (fun e => r ∉ e)) := by
            dsimp only [splitC, V'] at hsplitT
            rw [hsplitT]
            exact hU
          let ex := hsp.2.1 U hU'
          (⟨Classical.choose ex, (Classical.choose_spec ex).1.1⟩,
            inducedEdges U (T.filter (fun e => r ∉ e)))
        have hphi_mem : ∀ T (hT : T ∈ validC), (fun U hU => phi T hT U hU) ∈ prodC := by
          intro T hT
          rw [Finset.mem_pi]
          intro U hU
          have hT_v := Finset.mem_filter.mp (Finset.mem_filter.mp hT).1
          have hT_is := mem_treesOn_iff.mp hT_v.1
          have hsplitT := (Finset.mem_filter.mp hT).2
          have hsp := treesOn_root_split hrV hT_is
          have hU' : U ∈ graphComponents (V.erase r) (T.filter (fun e => r ∉ e)) := by
            dsimp only [splitC, V'] at hsplitT
            rw [hsplitT]
            exact hU
          have hspec := (Classical.choose_spec (hsp.2.1 U hU')).1
          have htau_is := hsp.2.2.1 U hU'
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩,
            Finset.mem_filter.mpr ⟨mem_treesOn_iff.mpr htau_is, ?_⟩⟩
          · have hcV : Classical.choose (hsp.2.1 U hU') ∈ V := hC_sub U hU hspec.1
            have hc_in := hT_v.2 r hrV (Classical.choose (hsp.2.1 U hU')) hcV hspec.2
            dsimp only [phi]
            simpa only [vbar, hrV, hcV, ↓reduceDIte, hv_r] using hc_in
          · intro a ha b hb hsab
            have hab_T : s(a, b) ∈ T :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hsab).1).1
            have haV := hC_sub U hU ha
            have hbV := hC_sub U hU hb
            have hab_in := hT_v.2 a haV b hbV hab_T
            simpa [vbar, haV, hbV] using hab_in
        have hphi_inj : ∀ T₁ h1 T₂ h2,
            (fun U hU => phi T₁ h1 U hU) = (fun U hU => phi T₂ h2 U hU) → T₁ = T₂ := by
          intro T₁ h1 T₂ h2 heq
          have hr_eq : ∀ T (hT : T ∈ validC),
              T = C.biUnion (fun U => if hU : U ∈ C then (phi T hT U hU).2 else ∅) ∪
                C.image (fun U => if hU : U ∈ C then s(r, (phi T hT U hU).1.1) else s(r, r)) := by
            intro T hT
            have hT_is := mem_treesOn_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
            have hsplitT := (Finset.mem_filter.mp hT).2
            have hsp := treesOn_root_split hrV hT_is
            conv_lhs => rw [hsp.2.2.2]
            congr 1
            · have hgr : graphComponents (V.erase r) (T.filter (fun e => r ∉ e)) = C := hsplitT
              conv_lhs => rw [hgr]
              refine Finset.biUnion_congr rfl fun U hU => ?_
              simp only [phi, hU, ↓reduceDIte]
            · ext e
              simp only [Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨c, ⟨hcV', hcT⟩, rfl⟩
                have hc_bi : c ∈ C.biUnion id := hC_up.2.2.symm ▸ hcV'
                rcases Finset.mem_biUnion.mp hc_bi with ⟨U, hUC, hcU⟩
                refine ⟨U, hUC, ?_⟩
                simp only [phi, hUC, ↓reduceDIte]
                have hU' : U ∈ graphComponents (V.erase r) (T.filter (fun e => r ∉ e)) := by
                  dsimp only [splitC, V'] at hsplitT
                  rw [hsplitT]
                  exact hUC
                have huniq := (Classical.choose_spec (hsp.2.1 U hU')).2 c ⟨hcU, hcT⟩
                rw [huniq]
              · rintro ⟨U, hUC, rfl⟩
                simp only [phi, hUC, ↓reduceDIte]
                have hU' : U ∈ graphComponents (V.erase r) (T.filter (fun e => r ∉ e)) := by
                  dsimp only [splitC, V'] at hsplitT
                  rw [hsplitT]
                  exact hUC
                have hspec := (Classical.choose_spec (hsp.2.1 U hU')).1
                have hcV' : Classical.choose (hsp.2.1 U hU') ∈ V' :=
                  hC_up.2.2 ▸ Finset.mem_biUnion.mpr ⟨U, hUC, hspec.1⟩
                exact ⟨_, ⟨hcV', hspec.2⟩, rfl⟩
          rw [hr_eq T₁ h1, hr_eq T₂ h2]
          congr 1
          · refine Finset.biUnion_congr rfl fun U hU => ?_
            simp only [hU, ↓reduceDIte]
            exact congrArg Prod.snd (congrFun (congrFun heq U) hU)
          · refine Finset.image_congr fun U hU => ?_
            simp only [Finset.mem_coe] at hU
            simp only [hU, ↓reduceDIte]
            exact congrArg (fun p => s(r, p.1.1)) (congrFun (congrFun heq U) hU)
        have hcard_le : validC.card ≤ prodC.card := by
          let enc (T : Finset (Sym2 (Fin M))) :
              ∀ U ∈ C, {c // c ∈ U} × Finset (Sym2 (Fin M)) := fun U hU =>
            if hT : T ∈ validC then phi T hT U hU else (⟨Classical.choose (hC_up.1 U hU),
              Classical.choose_spec (hC_up.1 U hU)⟩, ∅)
          refine Finset.card_le_card_of_injOn enc ?_ ?_
          · intro T hT
            simp only [Finset.mem_coe] at hT
            have h1 := hphi_mem T hT
            have : enc T = fun U hU => phi T hT U hU := by
              funext U hU; dsimp only [enc]; simp only [hT, ↓reduceDIte]
            rwa [this]
          · intro T₁ h1 T₂ h2 heq
            simp only [Finset.mem_coe] at h1 h2
            apply hphi_inj T₁ h1 T₂ h2
            funext U hU
            have h1e := congrFun (congrFun heq U) hU
            dsimp only [enc] at h1e
            simp only [h1, h2, ↓reduceDIte] at h1e
            exact h1e
        have hprod_card : prodC.card = ∏ U ∈ C,
            ((U.attach.filter (fun c => incompat γ₀ (vbar c.1))).card *
              ((treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))).card) := by
          rw [Finset.card_pi]
          refine Finset.prod_congr rfl fun U _ => Finset.card_product _ _
        have hprod_eq : prodC.card = ∏ U ∈ C, ∑ c ∈ U,
            if incompat γ₀ (vbar c) then
              ((treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))).card
            else 0 := by
          rw [hprod_card]
          refine Finset.prod_congr rfl fun U _ => ?_
          rw [Finset.card_filter, Finset.sum_attach U (fun c =>
            if incompat γ₀ (vbar c) then 1 else 0), Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> simp
        exact hcard_le.trans hprod_eq.le
      unfold treeWeightOn
      simp only [hrV, ↓reduceDIte]
      have hV_step : ∑ v : V → Λ, (if (v ⟨r, hrV⟩ : Γ) = γ₀ then
            (((treesOn V).filter (TreeCompatOn incompat V (fun x => (v x : Γ)))).card : ℝ) *
              ∏ x : V, |w (v x)| else 0) ≤
          ∑ C ∈ partAll, |w γ₀| * ∏ U ∈ C,
            ∑ c ∈ U, ∑ γ' ∈ Λ.filter (incompat γ₀), treeWeightOn incompat w Λ U c γ' := by
        have hstep1 : ∑ v : V → Λ, (if (v ⟨r, hrV⟩ : Γ) = γ₀ then
              (((treesOn V).filter (TreeCompatOn incompat V (fun x => (v x : Γ)))).card : ℝ) *
                ∏ x : V, |w (v x)| else 0) ≤
            ∑ C ∈ partAll, ∑ v : V → Λ, if (v ⟨r, hrV⟩ : Γ) = γ₀ then
              (∏ U ∈ C, ∑ c ∈ U,
                let vbar : Fin M → Γ := fun x => if hx : x ∈ V then (v ⟨x, hx⟩ : Γ) else γ₀
                if incompat γ₀ (vbar c) then
                  (((treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))).card : ℝ)
                else 0) * ∏ x : V, |w (v x)| else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with hv
          · rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (htree_sum_le v hv)
              (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          · simp
        refine hstep1.trans (Finset.sum_le_sum fun C hC => ?_)
        have hC_up : IsUnorderedPartition V' C := (Finset.mem_filter.mp hC).2
        have hC_sub : ∀ U ∈ C, U ⊆ V := fun U hU =>
          (hC_up.2.2 ▸ Finset.subset_biUnion_of_mem id hU).trans (Finset.erase_subset _ _)
        -- Factor sum over {v : V → Λ | v r = γ₀} into product over U ∈ C of sums over v_U : U → Λ
        let prodFn := ∀ U : C, (U.1 → Λ)
        let termC (U : Finset (Fin M)) (vU : U → Λ) : ℝ :=
          (∑ c ∈ U.attach,
            if incompat γ₀ (vU c : Γ) then
              (((treesOn U).filter (TreeCompatOn incompat U (fun x => (vU x : Γ)))).card : ℝ)
            else 0) * ∏ x : U, |w (vU x)|
        have hfin_bij : (∑ v : V → Λ, if (v ⟨r, hrV⟩ : Γ) = γ₀ then
              (∏ U ∈ C, ∑ c ∈ U,
                let vbar : Fin M → Γ := fun x => if hx : x ∈ V then (v ⟨x, hx⟩ : Γ) else γ₀
                if incompat γ₀ (vbar c) then
                  (((treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))).card : ℝ)
                else 0) * ∏ x : V, |w (v x)| else 0) =
            |w γ₀| * ∑ f : prodFn, ∏ U : C, termC U.1 (f U) := by
          let vFilter := (Finset.univ : Finset (V → Λ)).filter (fun v => (v ⟨r, hrV⟩ : Γ) = γ₀)
          rw [← Finset.sum_filter (p := fun v : V → Λ => (v ⟨r, hrV⟩ : Γ) = γ₀)]
          rw [Finset.mul_sum]
          have hbij : ∑ v ∈ vFilter,
              (∏ U ∈ C, ∑ c ∈ U,
                let vbar : Fin M → Γ := fun x => if hx : x ∈ V then (v ⟨x, hx⟩ : Γ) else γ₀
                if incompat γ₀ (vbar c) then
                  (((treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))).card : ℝ)
                else 0) * ∏ x : V, |w (v x)| =
              ∑ f : prodFn, |w γ₀| * ∏ U : C, termC U (f U) := by
            refine Finset.sum_bij'
              (fun v _ => fun U x => v ⟨x.1, hC_sub U.1 U.2 x.2⟩)
              (fun f _ => fun x =>
                if hxr : x.1 = r then ⟨γ₀, hγ₀⟩
                else
                  have ex : ∃ U ∈ C, x.1 ∈ U := Finset.mem_biUnion.mp
                    (hC_up.2.2 ▸ Finset.mem_erase.mpr ⟨hxr, x.2⟩)
                  f ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩
                    ⟨x.1, (Classical.choose_spec ex).2⟩) ?_ ?_ ?_ ?_ ?_
            · intro v _; exact Finset.mem_univ _
            · intro f _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [↓reduceDIte]
            · intro v hv
              have hv0 := (Finset.mem_filter.mp hv).2
              funext x
              rcases x with ⟨x, hxV⟩
              by_cases hxr : x = r
              · subst hxr
                simp only [↓reduceDIte]
                exact Subtype.ext hv0.symm
              · simp only [hxr, ↓reduceDIte]
            · intro f _
              funext ⟨U, hU⟩ ⟨x, hxU⟩
              have hxr : x ≠ r := (Finset.mem_erase.mp
                (hC_up.2.2 ▸ Finset.mem_biUnion.mpr ⟨U, hU, hxU⟩)).1
              simp only [hxr, ↓reduceDIte]
              have ex : ∃ U' ∈ C, x ∈ U' := ⟨U, hU, hxU⟩
              have hUeq : Classical.choose ex = U := by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hC_up.2.1 _ (Classical.choose_spec ex).1 U hU hne)
                  (Classical.choose_spec ex).2 hxU
              subst hUeq
              rfl
            · intro v hv
              have hv0 := (Finset.mem_filter.mp hv).2
              let g : prodFn := fun U x => v ⟨x.1, hC_sub U.1 U.2 x.2⟩
              have hprod_v : ∏ x : V, |w (v x)| =
                  |w γ₀| * ∏ U : C, ∏ x : U.1, |w (g U x)| := by
                have hsplit_r : ∏ x : V, |w (v x)| =
                    |w (v ⟨r, hrV⟩)| * ∏ x ∈ Finset.univ.erase ⟨r, hrV⟩, |w (v x)| :=
                  (Finset.mul_prod_erase Finset.univ (fun x : V => |w (v x)|)
                    (Finset.mem_univ _)).symm
                rw [hsplit_r, hv0]
                congr 1
                have hV'_prod : ∏ x ∈ Finset.univ.erase ⟨r, hrV⟩, |w (v x)| =
                    ∏ x ∈ V'.attach, |w (v ⟨x.1, Finset.erase_subset _ _ x.2⟩)| := by
                  refine Finset.prod_bij'
                    (fun x hx => ⟨x.1, Finset.mem_erase.mpr
                      ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩⟩)
                    (fun y _ => ⟨y.1, Finset.erase_subset _ _ y.2⟩) ?_ ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro y _; refine Finset.mem_erase.mpr
                      ⟨fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h),
                        Finset.mem_univ _⟩
                  · intro _ _; ext; rfl
                  · intro _ _; ext; rfl
                  · intro _ _; rfl
                have heq_w : ∏ x ∈ V'.attach, |w (v ⟨x.1, Finset.erase_subset _ _ x.2⟩)| =
                    ∏ x ∈ V'.attach, (if hx : x.1 ∈ V then |w (v ⟨x.1, hx⟩)| else 1) := by
                  refine Finset.prod_congr rfl fun x _ => ?_
                  simp only [Finset.erase_subset _ _ x.2, ↓reduceDIte]
                rw [hV'_prod, heq_w, Finset.prod_attach V' (fun x =>
                  if hx : x ∈ V then |w (v ⟨x, hx⟩)| else 1)]
                have hbi : ∏ x ∈ C.biUnion id,
                    (if hx : x ∈ V then |w (v ⟨x, hx⟩)| else 1) =
                    ∏ U ∈ C, ∏ x ∈ U, (if hx : x ∈ V then |w (v ⟨x, hx⟩)| else 1) :=
                  Finset.prod_biUnion (fun U₁ h1 U₂ h2 hne => hC_up.2.1 U₁ h1 U₂ h2 hne)
                rw [← hC_up.2.2, hbi, ← Finset.prod_coe_sort C]
                refine Finset.prod_congr rfl fun U _ => ?_
                rw [← Finset.prod_attach U.1]
                refine Finset.prod_congr rfl fun x _ => ?_
                have hxV := hC_sub U.1 U.2 x.2
                simp [hxV, g]
              rw [hprod_v]
              have hleft_prod : (∏ U ∈ C, ∑ c ∈ U,
                  let vbar : Fin M → Γ := fun x => if hx : x ∈ V then (v ⟨x, hx⟩ : Γ) else γ₀
                  if incompat γ₀ (vbar c) then
                    (((treesOn U).filter (TreeCompatOn incompat U (fun x => vbar x.1))).card : ℝ)
                  else 0) =
                  ∏ U : C, ∑ c ∈ U.1.attach,
                    if incompat γ₀ (g U c : Γ) then
                      (((treesOn U.1).filter
                        (TreeCompatOn incompat U.1 (fun x => (g U x : Γ)))).card : ℝ)
                    else 0 := by
                rw [← Finset.prod_coe_sort C]
                refine Finset.prod_congr rfl fun U _ => ?_
                rw [← Finset.sum_attach U.1]
                refine Finset.sum_congr rfl fun c _ => ?_
                have hcV := hC_sub U.1 U.2 c.2
                simp only [hcV, ↓reduceDIte, g]
                congr 1
                have hsub : (treesOn U.1).filter (TreeCompatOn incompat U.1 (fun x =>
                    if hx : x.1 ∈ V then (v ⟨x.1, hx⟩ : Γ) else γ₀)) =
                    (treesOn U.1).filter (TreeCompatOn incompat U.1
                      (fun x => (v ⟨x.1, hC_sub U.1 U.2 x.2⟩ : Γ))) := by
                  refine Finset.filter_congr fun T _ => ?_
                  refine forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
                  simp only [hC_sub U.1 U.2 ha, hC_sub U.1 U.2 hb, ↓reduceDIte]
                rw [hsub]
              rw [hleft_prod]
              dsimp only [termC]
              rw [← mul_assoc, mul_comm _ (|w γ₀|), mul_assoc, ← Finset.prod_mul_distrib]
          exact hbij
        rw [hfin_bij]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Fintype.prod_sum (fun (U : C) (vU : U.1 → Λ) => termC U.1 vU),
          Finset.prod_coe_sort C (fun U => ∑ vU : U → Λ, termC U vU)]
        refine Finset.prod_le_prod₀ (fun U _ => Finset.sum_nonneg fun vU _ =>
          mul_nonneg (Finset.sum_nonneg fun c _ => by split_ifs <;> positivity)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _)) fun U hU => ?_
        have hsum_comm : ∑ vU : U → Λ, termC U vU =
            ∑ c ∈ U.attach, ∑ vU : U → Λ,
              (if incompat γ₀ (vU c : Γ) then
                (((treesOn U).filter (TreeCompatOn incompat U (fun x => (vU x : Γ)))).card : ℝ)
              else 0) * ∏ x : U, |w (vU x)| := by
          dsimp only [termC]
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
        rw [hsum_comm, ← Finset.sum_attach U (fun c =>
          ∑ γ' ∈ Λ.filter (incompat γ₀), treeWeightOn incompat w Λ U c γ')]
        refine Finset.sum_le_sum fun c _ => ?_
        have hfib_γ : ∀ vU : U → Λ, (vU c : Γ) ∈ Λ := fun vU => (vU c).2
        rw [← Finset.sum_fiberwise_of_maps_to (fun vU _ => hfib_γ vU)
          (t := Λ) (s := Finset.univ)]
        have hsub_sum : ∑ γ' ∈ Λ, ∑ vU ∈ (Finset.univ : Finset (U → Λ)).filter
            (fun vU => (vU c : Γ) = γ'),
            (if incompat γ₀ (vU c : Γ) then
              (((treesOn U).filter (TreeCompatOn incompat U (fun x => (vU x : Γ)))).card : ℝ)
            else 0) * ∏ x : U, |w (vU x)| =
            ∑ γ' ∈ Λ.filter (incompat γ₀), treeWeightOn incompat w Λ U c.1 γ' := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun γ' _ => ?_
          unfold treeWeightOn
          simp only [c.2, ↓reduceDIte]
          rw [← Finset.sum_filter]
          by_cases hinc : incompat γ₀ γ'
          · simp only [hinc, ↓reduceIte]
            refine Finset.sum_congr rfl fun vU hvU => ?_
            have hveq : (vU c : Γ) = γ' := (Finset.mem_filter.mp hvU).2
            simp [hveq, hinc]
          · simp only [hinc, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro vU hvU
            have hveq : (vU c : Γ) = γ' := (Finset.mem_filter.mp hvU).2
            simp [hveq, hinc]
        exact hsub_sum.le
      refine hV_step.trans ?_
      let f_size (k : ℕ) : ℝ := ∑ γ' ∈ Λ.filter (incompat γ₀), kpTreeEnv incompat w Λ (k - 1) γ'
      -- Split partAll by cardinality d ∈ Icc 1 (m + 1) cleanly!
      have hU_ind : ∀ C ∈ partAll, ∀ U ∈ C,
          ∑ c ∈ U, ∑ γ' ∈ Λ.filter (incompat γ₀), treeWeightOn incompat w Λ U c γ' ≤
          ((U.card.factorial : ℝ)) * f_size U.card := by
        intro C hC U hU
        have hC_up := (Finset.mem_filter.mp hC).2
        have hUne := hC_up.1 U hU
        have hUV' : U ⊆ V' := hC_up.2.2 ▸ Finset.subset_biUnion_of_mem id hU
        have hUcard_pos : 1 ≤ U.card := Finset.card_pos.mpr hUne
        have hUcard_le : U.card ≤ m + 1 := hV'card ▸ Finset.card_le_card hUV'
        have hrec : ∀ c ∈ U,
            ∑ γ' ∈ Λ.filter (incompat γ₀), treeWeightOn incompat w Λ U c γ' ≤
            ((U.card - 1).factorial : ℝ) * f_size U.card := by
          intro c hc
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun γ' _ => ?_
          exact ih (U.card - 1) (by omega) U c γ' (by omega) hc
        calc
          ∑ c ∈ U, ∑ γ' ∈ Λ.filter (incompat γ₀), treeWeightOn incompat w Λ U c γ'
              ≤ ∑ _c ∈ U, ((U.card - 1).factorial : ℝ) * f_size U.card := Finset.sum_le_sum hrec
          _ = (U.card : ℝ) * ((U.card - 1).factorial : ℝ) * f_size U.card := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ = (U.card.factorial : ℝ) * f_size U.card := by
              congr 1
              have hfac : U.card * (U.card - 1).factorial = U.card.factorial :=
                Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hUcard_pos)
              exact_mod_cast hfac
      have hC_le : ∑ C ∈ partAll, |w γ₀| * ∏ U ∈ C,
            ∑ c ∈ U, ∑ γ' ∈ Λ.filter (incompat γ₀), treeWeightOn incompat w Λ U c γ' ≤
          |w γ₀| * ∑ C ∈ partAll, ∏ U ∈ C, (U.card.factorial : ℝ) * f_size U.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine Finset.prod_le_prod₀ (fun U _ => ?_) (fun U hU => hU_ind C hC U hU)
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          treeWeightOn_nonneg incompat w Λ U _ _
      refine hC_le.trans ?_
      have hpart_fib : partAll = (Finset.Icc 1 (m + 1)).biUnion
          (fun d => partAll.filter (fun C => C.card = d)) := by
        ext C
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hC
          have hC_up := (Finset.mem_filter.mp hC).2
          have hne_V' : V'.Nonempty := Finset.card_pos.mp (by omega)
          rcases hne_V' with ⟨x₀, hx₀⟩
          rw [← hC_up.2.2] at hx₀
          rcases Finset.mem_biUnion.mp hx₀ with ⟨U₀, hU₀, _⟩
          have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨U₀, hU₀⟩
          have hC_le_V' : C.card ≤ m + 1 := by
            have hsum_V' : V'.card = ∑ U ∈ C, U.card := by
              have hbi : (C.biUnion id).card = ∑ U ∈ C, U.card :=
                Finset.card_biUnion (s := C) (t := id)
                  (fun U₁ h1 U₂ h2 hne => hC_up.2.1 U₁ h1 U₂ h2 hne)
              rw [← hC_up.2.2]
              exact hbi
            have hsum_1 : ∑ _U ∈ C, 1 ≤ ∑ U ∈ C, U.card :=
              Finset.sum_le_sum fun U hU => Finset.card_pos.mpr (hC_up.1 U hU)
            simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_1
            omega
          exact ⟨C.card, ⟨hC_pos, hC_le_V'⟩, ⟨hC, rfl⟩⟩
        · rintro ⟨_, _, hC, _⟩; exact hC
      rw [hpart_fib, Finset.sum_biUnion]
      swap
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro C h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [kpTreeEnv, mul_left_comm ((m + 1).factorial : ℝ) |w γ₀| _]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      have hd_pos : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      have hunord := unordered_to_ordered_partition V' d
        (fun C => ∏ U ∈ C, (U.card.factorial : ℝ) * f_size U.card)
      have hord_prod : ∑ π ∈ (Finset.univ : Finset (Fin d → V'.powerset)).filter
            (fun π => IsOrderedPartition V' (fun j => (π j : Finset (Fin M)))),
            ∏ U ∈ (Finset.univ : Finset (Fin d)).image (fun j => (π j : Finset (Fin M))),
              (U.card.factorial : ℝ) * f_size U.card =
          ∑ π ∈ (Finset.univ : Finset (Fin d → V'.powerset)).filter
            (fun π => IsOrderedPartition V' (fun j => (π j : Finset (Fin M)))),
            ∏ j : Fin d, ((π j : Finset (Fin M)).card.factorial : ℝ) *
              f_size (π j : Finset (Fin M)).card := by
        refine Finset.sum_congr rfl fun π hπ => ?_
        have hop := (Finset.mem_filter.mp hπ).2
        have hinj : Function.Injective (fun j => (π j : Finset (Fin M))) := by
          intro i j hij
          by_contra hne
          rcases hop.1 j with ⟨x, hx⟩
          have hdisj := hop.2.1 i j hne
          rw [hij] at hdisj
          exact Finset.disjoint_left.mp hdisj hx hx
        exact Finset.prod_image (fun i _ j _ hij => hinj hij)
      rw [hord_prod, ordered_partition_sum_eq d V' f_size, hV'card] at hunord
      have heq_pi : ∑ s ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (m + 1 + 1))).filter
            (fun s => (∀ j, 1 ≤ s j ∧ s j ≤ m + 1) ∧ ∑ j, s j = m + 1),
            ∏ j : Fin d, f_size (s j) =
          ∑ s ∈ ((Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (m + 1))).filter
            (fun s => ∑ j, s j = m + 1)).attach,
            ∏ j : Fin d, ∑ γ' ∈ Λ.filter (incompat γ₀),
              kpTreeEnv incompat w Λ (s.1 j - 1) γ' := by
        rw [Finset.sum_attach
          ((Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (m + 1))).filter
            (fun s => ∑ j, s j = m + 1))
          (fun s => ∏ j : Fin d, f_size (s j))]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext s
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨_, h1, hsum⟩; exact ⟨h1, hsum⟩
        · rintro ⟨h1, hsum⟩; exact ⟨fun j => by have := (h1 j).2; omega, h1, hsum⟩
      have hdiv : ∑ C ∈ partAll.filter (fun C => C.card = d),
            ∏ U ∈ C, (U.card.factorial : ℝ) * f_size U.card =
          ((m + 1).factorial : ℝ) * ((1 / (d.factorial : ℝ)) *
            ∑ s ∈ ((Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (m + 1))).filter
              (fun s => ∑ j, s j = m + 1)).attach,
              ∏ j : Fin d, ∑ γ' ∈ Λ.filter (incompat γ₀),
                kpTreeEnv incompat w Λ (s.1 j - 1) γ') := by
        change (d.factorial : ℝ) *
            ∑ C ∈ partAll.filter (fun C => C.card = d),
              ∏ U ∈ C, (U.card.factorial : ℝ) * f_size U.card =
            ((m + 1).factorial : ℝ) * _ at hunord
        rw [← heq_pi, mul_left_comm ((m + 1).factorial : ℝ) (1 / (d.factorial : ℝ)) _, ← hunord]
        field_simp [hd_pos.ne']
      exact hdiv.le

/-- **Kotecký–Preiss Pinned Ursell Bound**: under `∑_{γ' ≁ γ} |w γ'| exp(a γ') ≤ a γ`,
the pinned Ursell series converges absolutely and is bounded by `|w γ₀| exp(a γ₀)`. -/
theorem kotecky_preiss_pinned_bound [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a)
    (w a : Γ → ℝ) (Λ : Finset Γ)
    (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ)
    {γ₀ : Γ} (hγ₀ : γ₀ ∈ Λ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / (k.factorial : ℝ)) *
      ∑ v : Fin (k + 1) → Λ,
        (if (v 0 : Γ) = γ₀ then
          |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
        else 0) ≤
      |w γ₀| * Real.exp (a γ₀) := by
  classical
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  | succ K =>
    have hterm : ∀ k : ℕ, (1 / (k.factorial : ℝ)) *
        ∑ v : Fin (k + 1) → Λ,
          (if (v 0 : Γ) = γ₀ then
            |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
          else 0) ≤
        kpTreeEnv incompat w Λ k γ₀ := by
      intro k
      have hpen : ∑ v : Fin (k + 1) → Λ,
          (if (v 0 : Γ) = γ₀ then
            |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
          else 0) ≤
          treeWeightOn incompat w Λ (Finset.univ : Finset (Fin (k + 1))) 0 γ₀ := by
        unfold treeWeightOn
        simp only [Finset.mem_univ, ↓reduceDIte]
        let U0 := (Finset.univ : Finset (Fin (k + 1)))
        let e : U0 ≃ Fin (k + 1) := Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
        have hbij : ∑ v : (U0 → Λ),
            (if (v ⟨0, Finset.mem_univ 0⟩ : Γ) = γ₀ then
              (((treesOn U0).filter
                (TreeCompatOn incompat U0 (fun x => (v x : Γ)))).card : ℝ) *
                ∏ x, |w (v x)|
            else 0) =
            ∑ v : Fin (k + 1) → Λ,
              (if (v 0 : Γ) = γ₀ then
                (((treesOn U0).filter
                  (TreeCompatOn incompat U0 (fun x => (v x.1 : Γ)))).card : ℝ) *
                  ∏ i : Fin (k + 1), |w (v i)|
              else 0) := by
          refine Finset.sum_bij'
            (fun v _ => v ∘ e.symm)
            (fun v _ => v ∘ e) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _; exact Finset.mem_univ _
          · intro v _; ext x; simp [e]
          · intro v _; ext i; simp [e]
          · intro v _
            have h0 : (v ⟨0, Finset.mem_univ 0⟩ : Γ) = (v (e.symm 0) : Γ) := rfl
            simp only [Function.comp_apply, e]
            have hprod : ∏ x : U0, |w (v x)| =
                ∏ i : Fin (k + 1), |w (v (e.symm i))| :=
              (Fintype.prod_equiv e.symm _ _ fun _ => rfl).symm
            rw [hprod]
            rfl
        rw [hbij]
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with hv
        · refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          have hpen_v := ursellGraphSum_norm_le_spanningTrees
            (incompatEdgeGraph incompat (fun i => (v i : Γ)))
          have hsub_tr : spanningTrees (incompatEdgeGraph incompat (fun i => (v i : Γ))) ⊆
              (treesOn (Finset.univ : Finset (Fin (k + 1)))).filter
                (TreeCompatOn incompat Finset.univ (fun x => (v x.1 : Γ))) := by
            intro T hT
            have hsp := (Finset.mem_filter.mp hT).2
            refine Finset.mem_filter.mpr ⟨mem_treesOn_iff.mpr
              (isTreeOn_of_isSpanningTree
                (incompatEdgeGraph_loopFree incompat (fun i => (v i : Γ))) hsp), ?_⟩
            intro a _ b _ hsab
            have hmem := hsp.1 hsab
            exact ((mem_incompatEdgeGraph_iff h_symm _).mp hmem).2
          exact hpen_v.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_tr))
        · exact le_rfl
      have htree_le := treeWeightOn_le_kpTreeEnv incompat w Λ k
        (Finset.univ : Finset (Fin (k + 1))) 0 γ₀
        (by simp [Finset.card_univ, Fintype.card_fin]) (Finset.mem_univ 0)
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc
        (1 / (k.factorial : ℝ)) * ∑ v : Fin (k + 1) → Λ, _
            ≤ (1 / (k.factorial : ℝ)) *
                ((k.factorial : ℝ) * kpTreeEnv incompat w Λ k γ₀) :=
              mul_le_mul_of_nonneg_left (hpen.trans htree_le) (by positivity)
        _ = kpTreeEnv incompat w Λ k γ₀ := by field_simp [hfac_pos.ne']
    exact (Finset.sum_le_sum fun k _ => hterm k).trans
      (sum_kpTreeEnv_le_exp incompat w a Λ ha_nonneg h_kp K γ₀ hγ₀)

theorem clusterTerm_summable
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a)
    (w a : Γ → ℝ) (Λ : Finset Γ)
    (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ) :
    Summable (fun k => ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k|) ∧
      Summable (fun k => |clusterTerm incompat w Λ k|) ∧
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k| ≤
        ∑ γ ∈ Λ, |w γ| * Real.exp (a γ)) := by
  classical
  have hbound : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k| ≤
        ∑ γ ∈ Λ, |w γ| * Real.exp (a γ) := by
    intro K
    have hstep : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k| ≤
        ∑ γ₀ ∈ Λ, (1 / (k.factorial : ℝ)) *
          ∑ v : Fin (k + 1) → Λ,
            (if (v 0 : Γ) = γ₀ then
              |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
            else 0) := by
      intro k
      unfold clusterTerm
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (((k + 1).factorial : ℕ) : ℝ)), ← mul_assoc]
      have halg : ((k + 1 : ℕ) : ℝ) * (1 / (((k + 1).factorial : ℕ) : ℝ)) =
          1 / (k.factorial : ℝ) := by
        rw [hfac]; field_simp [hk1.ne', hkf.ne']
      rw [halg, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        |∑ v : Fin (k + 1) → Λ, ursellCoeff incompat (fun i => (v i : Γ)) *
            ∏ i : Fin (k + 1), w (v i)|
            ≤ ∑ v : Fin (k + 1) → Λ, |ursellCoeff incompat (fun i => (v i : Γ)) *
                ∏ i : Fin (k + 1), w (v i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v : Fin (k + 1) → Λ, |ursellCoeff incompat (fun i => (v i : Γ))| *
              ∏ i : Fin (k + 1), |w (v i)| := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [abs_mul, Finset.abs_prod]
        _ = ∑ γ₀ ∈ Λ, ∑ v : Fin (k + 1) → Λ,
              (if (v 0 : Γ) = γ₀ then
                |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
              else 0) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun v _ => (v 0).2) (t := Λ) (s := Finset.univ)]
            refine Finset.sum_congr rfl fun γ₀ _ => ?_
            rw [← Finset.sum_filter]
    calc
      ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k|
          ≤ ∑ k ∈ Finset.range K, ∑ γ₀ ∈ Λ, (1 / (k.factorial : ℝ)) *
              ∑ v : Fin (k + 1) → Λ,
                (if (v 0 : Γ) = γ₀ then
                  |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
                else 0) := Finset.sum_le_sum fun k _ => hstep k
      _ = ∑ γ₀ ∈ Λ, ∑ k ∈ Finset.range K, (1 / (k.factorial : ℝ)) *
              ∑ v : Fin (k + 1) → Λ,
                (if (v 0 : Γ) = γ₀ then
                  |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
                else 0) := Finset.sum_comm
      _ ≤ ∑ γ₀ ∈ Λ, |w γ₀| * Real.exp (a γ₀) :=
            Finset.sum_le_sum fun γ₀ hγ₀ =>
              kotecky_preiss_pinned_bound incompat h_symm w a Λ ha_nonneg h_kp hγ₀ K
  have hs1 : Summable (fun k => ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k|) :=
    summable_of_sum_range_le (fun k => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hbound
  have hs2 : Summable (fun k => |clusterTerm incompat w Λ k|) :=
    hs1.of_nonneg_of_le (fun _ => abs_nonneg _) fun k =>
      le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Nat.succ_pos k)
  exact ⟨hs1, hs2, hs1.tsum_le_of_sum_range_le hbound⟩

end Expansion

end
end BotgeAnalysisLean

