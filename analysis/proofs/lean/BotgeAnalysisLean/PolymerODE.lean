/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.PolymerExpansion
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Cluster Exponential Identity, Log-Ratio Bound, and Tilted Cluster Decay

Completes the analytical polymer expansion toolkit on top of `PolymerExpansion.lean`:
1. Root-independence equivalence `isConnectedEdges_iff_compOf` for finite graphs on `Fin (k + 1)`.
2. Connected-component edge partition identity `powerset_neg_one_pow_split` and combinatorial
   derivative identity `polyZCoeff_deriv_identity`.
3. Elementary ODE proof of `polymerZ_eq_exp_clusterSum` and `polymerZ_pos` on `[0, 1]`.
4. Volume-uniform log-ratio bound `polymerZ_ratio_bound` (`Equiv.swap 0 i` coordinate symmetry)
   and tilted exponential decay `kotecky_preiss_connected_decay`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open scoped BigOperators

section ClusterODE

/-! ### Connectivity Equivalence and Permutation Invariance -/

theorem bfsReach_stabilizes_univ {k : ℕ} (F : Finset (Sym2 (Fin (k + 1)))) :
    bfsReach F k = bfsReach F (k + 1) := by
  by_contra hne
  have hstrict : ∀ d ≤ k, bfsReach F d ≠ bfsReach F (d + 1) := by
    intro d hd heq
    have hconst : ∀ m, bfsReach F (d + m) = bfsReach F d := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have had : d + (m + 1) = (d + m) + 1 := by omega
        rw [had, bfsReach, ih]
        exact heq.symm
    have he1 : bfsReach F k = bfsReach F d := by
      have hk : d + (k - d) = k := by omega
      conv_lhs => arg 2; rw [← hk]
      exact hconst (k - d)
    have he2 : bfsReach F (k + 1) = bfsReach F d := by
      have hk1 : d + (k + 1 - d) = k + 1 := by omega
      conv_lhs => arg 2; rw [← hk1]
      exact hconst (k + 1 - d)
    exact hne (he1.trans he2.symm)
  have hcard : ∀ d ≤ k + 1, d + 1 ≤ (bfsReach F d).card := by
    intro d hd
    induction d with
    | zero => simp [bfsReach]
    | succ d ih =>
      have hss : bfsReach F d ⊂ bfsReach F (d + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨bfsReach_mono F d, hstrict d (by omega)⟩
      have hlt := Finset.card_lt_card hss
      have := ih (Nat.le_of_succ_le hd)
      omega
  have hle := Finset.card_le_univ (bfsReach F (k + 1))
  rw [Fintype.card_fin] at hle
  have hbig := hcard (k + 1) le_rfl
  omega

theorem isConnectedEdges_iff_compOf {k : ℕ} {F : Finset (Sym2 (Fin (k + 1)))}
    (hloop : IsLoopFree F) :
    IsConnectedEdges F ↔ compOf (Finset.univ : Finset (Fin (k + 1))) F 0 = Finset.univ := by
  classical
  constructor
  · intro hc
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hreach : ∀ d (y : Fin (k + 1)), y ∈ bfsReach F d →
        y ∈ compOf (Finset.univ : Finset (Fin (k + 1))) F 0 := by
      intro d y hy
      induction d generalizing y with
      | zero =>
        simp only [bfsReach, Finset.mem_singleton] at hy
        subst hy
        exact mem_compOf_self (Finset.mem_univ _)
      | succ d ih =>
        rcases Finset.mem_union.mp hy with hy0 | hy1
        · exact ih y hy0
        · rcases Finset.mem_filter.mp hy1 with ⟨_, u, hu, he⟩
          have hu_rt := (Finset.mem_filter.mp (ih u hu)).2
          have hadj : compAdj Finset.univ F u y := Finset.mem_filter.mpr
            ⟨he, hloop _ he, fun _ _ => Finset.mem_univ _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_rt.tail hadj⟩
    exact hreach k x (hc (Finset.mem_univ x))
  · intro hcomp x _
    have hmem : x ∈ compOf (Finset.univ : Finset (Fin (k + 1))) F 0 := by
      rw [hcomp]; exact Finset.mem_univ x
    have hrt : Relation.ReflTransGen (compAdj Finset.univ F) 0 x :=
      (Finset.mem_filter.mp hmem).2
    induction hrt with
    | refl => exact zero_mem_bfsReach F k
    | @tail u y h0u huy ih =>
      rw [bfsReach_stabilizes_univ F]
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u,
          ih (Finset.mem_univ u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0u⟩),
          (Finset.mem_filter.mp huy).1⟩)

theorem compOf_univ_eq_univ_of_mem {M : ℕ} {V : Finset (Fin M)} {F : Finset (Sym2 (Fin M))}
    {r s : Fin M} (hs : s ∈ V) (hcomp : compOf V F r = V) :
    compOf V F s = V := by
  have hsr : s ∈ compOf V F r := hcomp.symm ▸ hs
  rw [compOf_eq_of_mem hsr, hcomp]

theorem ursellGraphSum_perm_eq {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (E_G : Finset (Sym2 (Fin (k + 1)))) (hloop : IsLoopFree E_G) :
    ursellGraphSum (E_G.image (Sym2.map σ)) = ursellGraphSum E_G := by
  classical
  let mapE (F : Finset (Sym2 (Fin (k + 1)))) : Finset (Sym2 (Fin (k + 1))) :=
    F.image (Sym2.map σ)
  let unmapE (F : Finset (Sym2 (Fin (k + 1)))) : Finset (Sym2 (Fin (k + 1))) :=
    F.image (Sym2.map σ.symm)
  have hmap_inv : ∀ F, unmapE (mapE F) = F := fun F => by
    ext e
    simp only [unmapE, mapE, Finset.mem_image]
    constructor
    · rintro ⟨e', ⟨e₁, he₁, rfl⟩, heq⟩
      have hsym : Sym2.map σ.symm (Sym2.map σ e₁) = e₁ := by
        induction e₁ using Sym2.ind with | _ a b => simp
      rw [hsym] at heq
      subst heq
      exact he₁
    · intro he
      refine ⟨Sym2.map σ e, ⟨e, he, rfl⟩, ?_⟩
      induction e using Sym2.ind with | _ a b => simp
  have hunmap_inv : ∀ F, mapE (unmapE F) = F := fun F => by
    ext e
    simp only [mapE, unmapE, Finset.mem_image]
    constructor
    · rintro ⟨e', ⟨e₁, he₁, rfl⟩, heq⟩
      have hsym : Sym2.map σ (Sym2.map σ.symm e₁) = e₁ := by
        induction e₁ using Sym2.ind with | _ a b => simp
      rw [hsym] at heq
      subst heq
      exact he₁
    · intro he
      refine ⟨Sym2.map σ.symm e, ⟨e, he, rfl⟩, ?_⟩
      induction e using Sym2.ind with | _ a b => simp
  have hloop_im : IsLoopFree (mapE E_G) := by
    intro e he hdiag
    rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩
    induction e₁ using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
    exact hloop s(a, b) he₁ (Sym2.mk_isDiag_iff.mpr (σ.injective hdiag))
  have hconn_map : ∀ F ⊆ E_G, IsConnectedEdges F → IsConnectedEdges (mapE F) := by
    intro F hFE hFc
    have hloopF : IsLoopFree F := fun e he => hloop e (hFE he)
    have hloopM : IsLoopFree (mapE F) := fun e he =>
      hloop_im e (Finset.image_subset_image hFE he)
    rw [isConnectedEdges_iff_compOf hloopM]
    have hcomp0 := (isConnectedEdges_iff_compOf hloopF).mp hFc
    have hmap_rt : ∀ a b : Fin (k + 1),
        Relation.ReflTransGen (compAdj Finset.univ F) a b →
        Relation.ReflTransGen (compAdj Finset.univ (mapE F)) (σ a) (σ b) := by
      intro a b hrt
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ huv ih =>
        have huvF := (Finset.mem_filter.mp huv).1
        have hnd := (Finset.mem_filter.mp huv).2.1
        have heM : s(σ u, σ v) ∈ mapE F :=
          Finset.mem_image.mpr ⟨s(u, v), huvF, rfl⟩
        have hndM : ¬ s(σ u, σ v).IsDiag := by
          rw [Sym2.mk_isDiag_iff]
          intro h
          exact hnd (Sym2.mk_isDiag_iff.mpr (σ.injective h))
        exact ih.tail (Finset.mem_filter.mpr ⟨heM, hndM, fun _ _ => Finset.mem_univ _⟩)
    have hcomp_sig0 : compOf Finset.univ (mapE F) (σ 0) = Finset.univ := by
      ext y
      simp only [Finset.mem_univ, iff_true, compOf, Finset.mem_filter, true_and]
      have hy_pre : σ.symm y ∈ compOf (Finset.univ : Finset (Fin (k + 1))) F 0 := by
        rw [hcomp0]; exact Finset.mem_univ _
      simpa using hmap_rt 0 (σ.symm y) (Finset.mem_filter.mp hy_pre).2
    exact compOf_univ_eq_univ_of_mem (Finset.mem_univ (0 : Fin (k + 1))) hcomp_sig0
  have hconn_unmap : ∀ F ⊆ mapE E_G, IsConnectedEdges F → IsConnectedEdges (unmapE F) := by
    intro F hFE hFc
    have hloopF : IsLoopFree F := fun e he => hloop_im e (hFE he)
    have hloopU : IsLoopFree (unmapE F) := by
      intro e he hdiag
      rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩
      induction e₁ using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
      exact hloopF s(a, b) he₁ (Sym2.mk_isDiag_iff.mpr (σ.symm.injective hdiag))
    rw [isConnectedEdges_iff_compOf hloopU]
    have hcomp0 := (isConnectedEdges_iff_compOf hloopF).mp hFc
    have hmap_rt : ∀ a b : Fin (k + 1),
        Relation.ReflTransGen (compAdj Finset.univ F) a b →
        Relation.ReflTransGen (compAdj Finset.univ (unmapE F)) (σ.symm a) (σ.symm b) := by
      intro a b hrt
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ huv ih =>
        have huvF := (Finset.mem_filter.mp huv).1
        have hnd := (Finset.mem_filter.mp huv).2.1
        have heU : s(σ.symm u, σ.symm v) ∈ unmapE F :=
          Finset.mem_image.mpr ⟨s(u, v), huvF, rfl⟩
        have hndU : ¬ s(σ.symm u, σ.symm v).IsDiag := by
          rw [Sym2.mk_isDiag_iff]
          intro h
          exact hnd (Sym2.mk_isDiag_iff.mpr (σ.symm.injective h))
        exact ih.tail (Finset.mem_filter.mpr ⟨heU, hndU, fun _ _ => Finset.mem_univ _⟩)
    have hcomp_sig0 : compOf Finset.univ (unmapE F) (σ.symm 0) = Finset.univ := by
      ext y
      simp only [Finset.mem_univ, iff_true, compOf, Finset.mem_filter, true_and]
      have hy_pre : σ y ∈ compOf (Finset.univ : Finset (Fin (k + 1))) F 0 := by
        rw [hcomp0]; exact Finset.mem_univ _
      simpa using hmap_rt 0 (σ y) (Finset.mem_filter.mp hy_pre).2
    exact compOf_univ_eq_univ_of_mem (Finset.mem_univ (0 : Fin (k + 1))) hcomp_sig0
  unfold ursellGraphSum
  refine Finset.sum_bij'
    (fun F _ => unmapE F)
    (fun F _ => mapE F) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFE, hFc⟩
    have hFE' := Finset.mem_powerset.mp hFE
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hconn_unmap F hFE' hFc⟩
    intro e he
    have hsub : unmapE F ⊆ unmapE (mapE E_G) := Finset.image_subset_image hFE'
    rw [hmap_inv] at hsub
    exact hsub he
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFE, hFc⟩
    have hFE' := Finset.mem_powerset.mp hFE
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hFE'),
      hconn_map F hFE' hFc⟩
  · intro F _; exact hunmap_inv F
  · intro F _; exact hmap_inv F
  · intro F _
    have hinj : Function.Injective (Sym2.map σ.symm) := fun e₁ e₂ heq => by
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [σ.symm.injective h1, σ.symm.injective h2]
      · rw [σ.symm.injective h1, σ.symm.injective h2, Sym2.eq_swap]
    rw [Finset.card_image_of_injective _ hinj]

theorem ursellCoeff_perm {Γ : Type*} {k : ℕ} (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a)
    (σ : Equiv.Perm (Fin (k + 1))) (v : Fin (k + 1) → Γ) :
    ursellCoeff incompat (v ∘ σ.symm) = ursellCoeff incompat v := by
  classical
  unfold ursellCoeff
  have himg : incompatEdgeGraph incompat (v ∘ σ.symm) =
      (incompatEdgeGraph incompat v).image (Sym2.map σ) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    rw [mem_incompatEdgeGraph_iff h_symm]
    constructor
    · rintro ⟨hab, hin⟩
      refine Finset.mem_image.mpr ⟨s(σ.symm a, σ.symm b), ?_, by simp⟩
      rw [mem_incompatEdgeGraph_iff h_symm]
      exact ⟨fun h => hab (σ.symm.injective h), hin⟩
    · rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨e₁, he₁, heq⟩
      induction e₁ using Sym2.ind with | _ c d =>
      rw [mem_incompatEdgeGraph_iff h_symm] at he₁
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h => he₁.1 (σ.injective h), by simpa using he₁.2⟩
      · exact ⟨fun h => he₁.1 (σ.injective h.symm), by simpa using h_symm _ _ he₁.2⟩
  rw [himg, ursellGraphSum_perm_eq σ _ (incompatEdgeGraph_loopFree incompat v)]

/-! ### Connected-Component Splitting and Combinatorial Derivative Identity -/

/-- Exact connected-component splitting of `∑_{F ⊆ E_G} (-1)^|F|` around root `0`. -/
theorem powerset_neg_one_pow_split {k : ℕ} (E_G : Finset (Sym2 (Fin (k + 1))))
    (hloop : IsLoopFree E_G) :
    (∑ F ∈ E_G.powerset, (-1 : ℤ) ^ F.card) =
      ∑ B ∈ (Finset.univ : Finset (Fin (k + 1))).powerset.filter (fun B => (0 : Fin (k + 1)) ∈ B),
        (∑ F1 ∈ (inducedEdges B E_G).powerset.filter (fun F1 => compOf B F1 0 = B),
          (-1 : ℤ) ^ F1.card) *
        (∑ F2 ∈ (inducedEdges (Finset.univ \ B) E_G).powerset, (-1 : ℤ) ^ F2.card) := by
  classical
  let univK := (Finset.univ : Finset (Fin (k + 1)))
  let rootSets := univK.powerset.filter (fun B => (0 : Fin (k + 1)) ∈ B)
  have hmaps : ∀ F ∈ E_G.powerset, compOf univK F 0 ∈ rootSets := fun F _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ _ => Finset.mem_univ _),
      mem_compOf_self (Finset.mem_univ 0)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun B hB => ?_
  have h0B : (0 : Fin (k + 1)) ∈ B := (Finset.mem_filter.mp hB).2
  let leftS := (inducedEdges B E_G).powerset.filter (fun F1 => compOf B F1 0 = B)
  let rightS := (inducedEdges (univK \ B) E_G).powerset
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun F _ => (inducedEdges B F, inducedEdges (univK \ B) F))
    (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    have hFE := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hB_eq : compOf univK F 0 = B := (Finset.mem_filter.mp hF).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
      Finset.mem_powerset.mpr ?_⟩
    · intro e he
      have := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hFE this.1, this.2⟩
    · apply Finset.Subset.antisymm compOf_subset
      intro y hyB
      have hy_rt : Relation.ReflTransGen (compAdj univK F) 0 y := by
        have hy_m : y ∈ compOf univK F 0 := hB_eq.symm ▸ hyB
        exact (Finset.mem_filter.mp hy_m).2
      refine Finset.mem_filter.mpr ⟨hyB, ?_⟩
      clear hyB
      induction hy_rt with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u z h0u huz ih =>
        have huB : u ∈ B := by
          rw [← hB_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0u⟩
        have hzB : z ∈ B := by
          rw [← hB_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0u.tail huz⟩
        have hmem_F := (Finset.mem_filter.mp huz).1
        have hnd := (Finset.mem_filter.mp huz).2.1
        have hadj_B : compAdj B (inducedEdges B F) u z := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hmem_F, hnd, fun w hw => by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩,
          hnd, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
        exact ih.tail hadj_B
    · intro e he
      have := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hFE this.1, this.2⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hp1_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
    have hp1_conn := (Finset.mem_filter.mp hp1).2
    have hp2_sub := Finset.mem_powerset.mp hp2
    have hp_sub : p.1 ∪ p.2 ⊆ E_G := Finset.union_subset
      (hp1_sub.trans (Finset.filter_subset _ _))
      (hp2_sub.trans (Finset.filter_subset _ _))
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hp_sub, ?_⟩
    apply Finset.Subset.antisymm
    · intro y hy
      have hrt := (Finset.mem_filter.mp hy).2
      clear hy
      induction hrt with
      | refl => exact h0B
      | @tail u z _ huz ih =>
        have huz_mem := (Finset.mem_filter.mp huz).1
        rcases Finset.mem_union.mp huz_mem with h1 | h2
        · exact (Finset.mem_filter.mp (hp1_sub h1)).2.2 z (Sym2.mem_iff.mpr (Or.inr rfl))
        · exfalso
          have hu_notB := (Finset.mem_sdiff.mp
            ((Finset.mem_filter.mp (hp2_sub h2)).2.2 u (Sym2.mem_iff.mpr (Or.inl rfl)))).2
          exact hu_notB ih
    · intro y hyB
      have hy_rt : Relation.ReflTransGen (compAdj B p.1) 0 y := by
        have hy_m : y ∈ compOf B p.1 0 := hp1_conn.symm ▸ hyB
        exact (Finset.mem_filter.mp hy_m).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      clear hyB
      induction hy_rt with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ huv ih =>
        rcases Finset.mem_filter.mp huv with ⟨hup1, hnd, _⟩
        exact ih.tail (Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ hup1, hnd, fun _ _ => Finset.mem_univ _⟩)
  · intro F hF
    have hFE := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hB_eq : compOf univK F 0 = B := (Finset.mem_filter.mp hF).2
    ext e
    simp only [Finset.mem_union, inducedEdges, Finset.mem_filter]
    constructor
    · rintro (⟨heF, _⟩ | ⟨heF, _⟩) <;> exact heF
    · intro heF
      induction e using Sym2.ind with | _ a b =>
      have hnd : ¬ s(a, b).IsDiag := hloop _ (hFE heF)
      by_cases haB : a ∈ B
      · left
        have hbB : b ∈ B := by
          rw [← hB_eq]
          have ha_rt : Relation.ReflTransGen (compAdj univK F) 0 a :=
            (Finset.mem_filter.mp (hB_eq.symm ▸ haB)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_rt.tail
            (Finset.mem_filter.mpr ⟨heF, hnd, fun _ _ => Finset.mem_univ _⟩)⟩
        exact ⟨heF, hnd, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
      · right
        have hbB : b ∉ B := fun hb_in => by
          have hb_rt : Relation.ReflTransGen (compAdj univK F) 0 b :=
            (Finset.mem_filter.mp (hB_eq.symm ▸ hb_in)).2
          have ha_in : a ∈ B := by
            rw [← hB_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_rt.tail
              (Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap],
                fun h => hnd (Sym2.mk_isDiag_iff.mpr (Sym2.mk_isDiag_iff.mp h).symm),
                fun _ _ => Finset.mem_univ _⟩)⟩
          exact haB ha_in
        exact ⟨heF, hnd, fun z hz => by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hp1_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
    have hp2_sub := Finset.mem_powerset.mp hp2
    ext1
    · ext e
      simp only [inducedEdges, Finset.mem_filter]
      constructor
      · rintro ⟨h12, _, hall⟩
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h1
        · exfalso
          induction e using Sym2.ind with | _ a b =>
          have ha1 := (Finset.mem_filter.mp (hp2_sub h2)).2.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
          exact (Finset.mem_sdiff.mp ha1).2 (hall a (Sym2.mem_iff.mpr (Or.inl rfl)))
      · intro h1
        have := Finset.mem_filter.mp (hp1_sub h1)
        exact ⟨Finset.mem_union_left _ h1, this.2⟩
    · ext e
      simp only [inducedEdges, Finset.mem_filter]
      constructor
      · rintro ⟨h12, _, hall⟩
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exfalso
          induction e using Sym2.ind with | _ a b =>
          have ha1 := (Finset.mem_filter.mp (hp1_sub h1)).2.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
          exact (Finset.mem_sdiff.mp (hall a (Sym2.mem_iff.mpr (Or.inl rfl)))).2 ha1
        · exact h2
      · intro h2
        have := Finset.mem_filter.mp (hp2_sub h2)
        exact ⟨Finset.mem_union_right _ h2, this.2⟩
  · intro F hF
    have hFE := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hB_eq : compOf univK F 0 = B := (Finset.mem_filter.mp hF).2
    have hdisj : Disjoint (inducedEdges B F) (inducedEdges (univK \ B) F) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with | _ a b =>
      have haB := (Finset.mem_filter.mp he1).2.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
      have haB' := (Finset.mem_filter.mp he2).2.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
      exact (Finset.mem_sdiff.mp haB').2 haB
    have hunion : F = inducedEdges B F ∪ inducedEdges (univK \ B) F := by
      ext e
      simp only [Finset.mem_union, inducedEdges, Finset.mem_filter]
      constructor
      · intro heF
        induction e using Sym2.ind with | _ a b =>
        have hnd : ¬ s(a, b).IsDiag := hloop _ (hFE heF)
        by_cases haB : a ∈ B
        · left
          have hbB : b ∈ B := by
            rw [← hB_eq]
            have ha_rt := (Finset.mem_filter.mp (hB_eq.symm ▸ haB)).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_rt.tail
              (Finset.mem_filter.mpr ⟨heF, hnd, fun _ _ => Finset.mem_univ _⟩)⟩
          exact ⟨heF, hnd, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
        · right
          have hbB : b ∉ B := fun hb_in => by
            have hb_rt := (Finset.mem_filter.mp (hB_eq.symm ▸ hb_in)).2
            have ha_in : a ∈ B := by
              rw [← hB_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_rt.tail
                (Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap],
                  fun h => hnd (Sym2.mk_isDiag_iff.mpr (Sym2.mk_isDiag_iff.mp h).symm),
                  fun _ _ => Finset.mem_univ _⟩)⟩
            exact haB ha_in
          exact ⟨heF, hnd, fun z hz => by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩⟩
      · rintro (⟨heF, _⟩ | ⟨heF, _⟩) <;> exact heF
    conv_lhs => rw [hunion, Finset.card_union_of_disjoint hdisj, pow_add]

theorem polyZCoeff_deriv_identity {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a) (h_refl : ∀ γ, incompat γ γ)
    (w : Γ → ℝ) (Λ : Finset Γ) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) * polyZCoeff incompat w Λ (N + 1) =
      ∑ k ∈ Finset.range (N + 1),
        (((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) *
          polyZCoeff incompat w Λ (N - k) := by
  classical
  have hN_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  suffices hmul : (N.factorial : ℝ) * (((N + 1 : ℕ) : ℝ) * polyZCoeff incompat w Λ (N + 1)) =
      (N.factorial : ℝ) * ∑ k ∈ Finset.range (N + 1),
        (((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) * polyZCoeff incompat w Λ (N - k) by
    exact mul_left_cancel₀ hN_pos.ne' hmul
  have hlhs_eq : (N.factorial : ℝ) * (((N + 1 : ℕ) : ℝ) * polyZCoeff incompat w Λ (N + 1)) =
      ∑ v : Fin (N + 1) → Λ,
        (∏ i : Fin (N + 1), w (v i)) *
          ((∑ F ∈ (incompatEdgeGraph incompat (fun i => (v i : Γ))).powerset,
            (-1 : ℤ) ^ F.card : ℤ) : ℝ) := by
    have hfac : (N.factorial : ℝ) * ((N + 1 : ℕ) : ℝ) = ((N + 1).factorial : ℝ) := by
      exact_mod_cast (mul_comm (N + 1) N.factorial).symm ▸ (Nat.factorial_succ N).symm
    rw [← mul_assoc, hfac]
    rw [← sum_compatTuple_eq_factorial_mul_polyZCoeff incompat h_refl w Λ (N + 1)]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hct : IsCompatTuple incompat (fun i => (v i : Γ))
    · have hem : incompatEdgeGraph incompat (fun i => (v i : Γ)) = ∅ :=
        (incompatEdgeGraph_eq_empty_iff h_symm _).mpr hct
      rw [compatIndicator_eq_sum_powerset]
      simp [hct, hem]
    · have hne : incompatEdgeGraph incompat (fun i => (v i : Γ)) ≠ ∅ :=
        fun h => hct ((incompatEdgeGraph_eq_empty_iff h_symm _).mp h)
      rw [compatIndicator_eq_sum_powerset]
      simp [hct, hne]
  rw [hlhs_eq]
  -- Split the `E_G` powerset sum on each `v` using `powerset_neg_one_pow_split`
  let rootSets := ((Finset.univ : Finset (Fin (N + 1))).powerset.filter
    (fun B => (0 : Fin (N + 1)) ∈ B))
  have hlhs_split : ∑ v : Fin (N + 1) → Λ, (∏ i : Fin (N + 1), w (v i)) *
      ((∑ F ∈ (incompatEdgeGraph incompat (fun i => (v i : Γ))).powerset,
        (-1 : ℤ) ^ F.card : ℤ) : ℝ) =
      ∑ B ∈ rootSets, ∑ v : Fin (N + 1) → Λ, (∏ i : Fin (N + 1), w (v i)) *
        (((∑ F1 ∈ (inducedEdges B (incompatEdgeGraph incompat (fun i => (v i : Γ)))).powerset.filter
            (fun F1 => compOf B F1 0 = B), (-1 : ℤ) ^ F1.card : ℤ) : ℝ) *
          ((∑ F2 ∈ (inducedEdges (Finset.univ \ B)
            (incompatEdgeGraph incompat (fun i => (v i : Γ)))).powerset,
            (-1 : ℤ) ^ F2.card : ℤ) : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact_mod_cast powerset_neg_one_pow_split
      (incompatEdgeGraph incompat (fun i => (v i : Γ))) (incompatEdgeGraph_loopFree _ _)
  rw [hlhs_split]
  -- Group `rootSets` by cardinality `k + 1` (`k ∈ Finset.range (N + 1)`)
  have hfib_root : rootSets = (Finset.range (N + 1)).biUnion
      (fun k => rootSets.filter (fun B => B.card = k + 1)) := by
    ext B
    simp only [rootSets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨_, h0B⟩
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨0, h0B⟩
      have hle : B.card ≤ N + 1 := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ B
      exact ⟨B.card - 1, by omega, ⟨⟨fun _ _ => Finset.mem_univ _, h0B⟩, by omega⟩⟩
    · rintro ⟨k, _, ⟨⟨h1, h2⟩, _⟩⟩
      exact ⟨h1, h2⟩
  rw [hfib_root, Finset.sum_biUnion]
  swap
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro B h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < N + 1 := Finset.mem_range.mp hk
  let Bk := rootSets.filter (fun B => B.card = k + 1)
  have hBk_card : Bk.card = Nat.choose N k := by
    let eraseZero (B : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) := B.erase 0
    have hbij_ch : Bk.card =
        (((Finset.univ : Finset (Fin (N + 1))).erase 0).powersetCard k).card := by
      refine Finset.card_bij (fun B _ => B.erase 0) ?_ ?_ ?_
      · intro B hB
        have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
        have hc := (Finset.mem_filter.mp hB).2
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
        have := Finset.card_erase_add_one h0
        omega
      · intro B₁ h1 B₂ h2 heq
        have h01 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have h02 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        rw [← Finset.insert_erase h01, ← Finset.insert_erase h02, heq]
      · intro S hS
        have hsub := (Finset.mem_powersetCard.mp hS).1
        have hsc := (Finset.mem_powersetCard.mp hS).2
        have h0n : (0 : Fin (N + 1)) ∉ S := fun h0 => (Finset.mem_erase.mp (hsub h0)).1 rfl
        refine ⟨insert 0 S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (fun _ _ => Finset.mem_univ _), Finset.mem_insert_self _ _⟩,
          by rw [Finset.card_insert_of_notMem h0n, hsc]⟩, Finset.erase_insert h0n⟩
    rw [hbij_ch, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  -- Evaluate each fixed `B ∈ Bk` cleanly
  have hB_val : ∀ B ∈ Bk,
      (∑ v : Fin (N + 1) → Λ, (∏ i : Fin (N + 1), w (v i)) *
        (((∑ F1 ∈ (inducedEdges B (incompatEdgeGraph incompat (fun i => (v i : Γ)))).powerset.filter
            (fun F1 => compOf B F1 0 = B), (-1 : ℤ) ^ F1.card : ℤ) : ℝ) *
          ((∑ F2 ∈ (inducedEdges (Finset.univ \ B)
            (incompatEdgeGraph incompat (fun i => (v i : Γ)))).powerset,
            (-1 : ℤ) ^ F2.card : ℤ) : ℝ))) =
      (((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) * (k.factorial : ℝ) *
        (((N - k).factorial : ℝ) * polyZCoeff incompat w Λ (N - k)) := by
    intro B hB
    have h0B : (0 : Fin (N + 1)) ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
    have hBc : B.card = k + 1 := (Finset.mem_filter.mp hB).2
    have hBc_c : (Finset.univ \ B).card = N - k := by
      have hsub : B ⊆ Finset.univ := Finset.subset_univ B
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hBc]
      omega
    -- Build `eB : Fin (k + 1) ≃ B` with `0 ↦ ⟨0, h0B⟩` and `eC : Fin (N - k) ≃ Finset.univ \ B`
    let B' := B.erase 0
    have hB'c : B'.card = k := by
      have h1 := Finset.card_erase_add_one h0B
      change B'.card + 1 = B.card at h1
      omega
    let eB' : Fin k ≃ B' := (Fintype.equivFinOfCardEq (by simp [hB'c])).symm
    let eB : Fin (k + 1) ≃ B := Equiv.ofBijective
      (fun i => Fin.cases ⟨0, h0B⟩ (fun j => ⟨(eB' j).1, Finset.erase_subset _ _ (eB' j).2⟩) i)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ heq => by
        cases i₁ using Fin.cases with
        | zero =>
          cases i₂ using Fin.cases with
          | zero => rfl
          | succ j₂ =>
            exfalso
            have hmem := (eB' j₂).2
            have hval := congrArg Subtype.val heq
            exact (Finset.mem_erase.mp hmem).1 hval.symm
        | succ j₁ =>
          cases i₂ using Fin.cases with
          | zero =>
            exfalso
            have hmem := (eB' j₁).2
            have hval := congrArg Subtype.val heq
            exact (Finset.mem_erase.mp hmem).1 hval
          | succ j₂ =>
            simp only [Fin.cases_succ] at heq
            congr 1
            exact eB'.injective (Subtype.ext (Subtype.mk.inj heq)), by
        simp [Fintype.card_fin, hBc]⟩)
    have heB0 : (eB 0 : Fin (N + 1)) = 0 := rfl
    let eC : Fin (N - k) ≃ ↥(Finset.univ \ B) :=
      (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe]; exact hBc_c)).symm
    -- Split `v : Fin (N + 1) → Λ` into `(u : Fin (k + 1) → Λ) × (v' : Fin (N - k) → Λ)`
    let splitV (v : Fin (N + 1) → Λ) : (Fin (k + 1) → Λ) × (Fin (N - k) → Λ) :=
      (fun i => v (eB i).1, fun j => v (eC j).1)
    let joinV (p : (Fin (k + 1) → Λ) × (Fin (N - k) → Λ)) : Fin (N + 1) → Λ := fun x =>
      if hx : x ∈ B then p.1 (eB.symm ⟨x, hx⟩)
      else p.2 (eC.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)
    have hsplit_bij : ∑ v : Fin (N + 1) → Λ, (∏ i : Fin (N + 1), w (v i)) *
        (((∑ F1 ∈ (inducedEdges B (incompatEdgeGraph incompat (fun i => (v i : Γ)))).powerset.filter
            (fun F1 => compOf B F1 0 = B), (-1 : ℤ) ^ F1.card : ℤ) : ℝ) *
          ((∑ F2 ∈ (inducedEdges (Finset.univ \ B)
            (incompatEdgeGraph incompat (fun i => (v i : Γ)))).powerset,
            (-1 : ℤ) ^ F2.card : ℤ) : ℝ)) =
        ∑ p : (Fin (k + 1) → Λ) × (Fin (N - k) → Λ),
          ((∏ i : Fin (k + 1), w (p.1 i)) *
            ursellCoeff incompat (fun i => (p.1 i : Γ))) *
          ((∏ j : Fin (N - k), w (p.2 j)) *
            if IsCompatTuple incompat (fun j => (p.2 j : Γ)) then (1 : ℝ) else 0) := by
      refine Finset.sum_bij' (fun v _ => splitV v) (fun p _ => joinV p) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; exact Finset.mem_univ _
      · intro v _
        funext x
        dsimp only [joinV, splitV]
        split_ifs with hx
        · exact congrArg v (congrArg Subtype.val (Equiv.apply_symm_apply eB ⟨x, hx⟩))
        · exact congrArg v (congrArg Subtype.val
            (Equiv.apply_symm_apply eC ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩))
      · intro p _
        ext1
        · funext i
          simp only [splitV, joinV, (eB i).2, ↓reduceDIte]
          exact congrArg p.1 (eB.symm_apply_eq.mpr rfl)
        · funext j
          have hj_not : (eC j).1 ∉ B := (Finset.mem_sdiff.mp (eC j).2).2
          simp only [splitV, joinV, hj_not, ↓reduceDIte]
          exact congrArg p.2 (eC.symm_apply_eq.mpr rfl)
      · intro v _
        let u : Fin (k + 1) → Λ := fun i => v (eB i).1
        let v' : Fin (N - k) → Λ := fun j => v (eC j).1
        have hprod_v : ∏ i : Fin (N + 1), w (v i) =
            (∏ i : Fin (k + 1), w (u i)) * (∏ j : Fin (N - k), w (v' j)) := by
          have hdisj_BC : Disjoint B (Finset.univ \ B) := disjoint_sdiff_self_right
          have hunion_BC : B ∪ (Finset.univ \ B) = Finset.univ := by
            ext x; simp
          have h1 : ∏ i : Fin (N + 1), w (v i) =
              (∏ x ∈ B, w (v x)) * (∏ x ∈ Finset.univ \ B, w (v x)) := by
            rw [← Finset.prod_union hdisj_BC, hunion_BC]
          rw [h1]
          congr 1
          · rw [← Finset.prod_coe_sort B]
            exact (Fintype.prod_equiv eB (fun i => w (u i)) (fun x => w (v x.1)) fun _ => rfl).symm
          · rw [← Finset.prod_coe_sort (Finset.univ \ B)]
            exact (Fintype.prod_equiv eC (fun j => w (v' j)) (fun x => w (v x.1)) fun _ => rfl).symm
        have hursell_eq :
            ((∑ F1 ∈
                (inducedEdges B (incompatEdgeGraph incompat (fun i => (v i : Γ)))).powerset.filter
                  (fun F1 => compOf B F1 0 = B),
              (-1 : ℤ) ^ F1.card : ℤ) : ℝ) =
              ursellCoeff incompat (fun i => (u i : Γ)) := by
          congr 1
          unfold ursellGraphSum
          refine Finset.sum_bij'
            (fun F1 _ => F1.image fun e =>
              Sym2.map (fun x : Fin (N + 1) => if hx : x ∈ B then eB.symm ⟨x, hx⟩ else 0) e)
            (fun F1' _ => F1'.image (Sym2.map fun i => (eB i).1)) ?_ ?_ ?_ ?_ ?_
          · intro F1 hF1
            rcases Finset.mem_filter.mp hF1 with ⟨hsub, hconn⟩
            have hsub' := Finset.mem_powerset.mp hsub
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
            · intro e' he'
              rcases Finset.mem_image.mp he' with ⟨e, heF1, rfl⟩
              have he_ind := Finset.mem_filter.mp (hsub' heF1)
              induction e using Sym2.ind with | _ a b =>
              have haB := he_ind.2.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
              have hbB := he_ind.2.2 b (Sym2.mem_iff.mpr (Or.inr rfl))
              simp only [Sym2.map_mk, haB, hbB, ↓reduceDIte]
              rw [mem_incompatEdgeGraph_iff h_symm]
              have h_ab := (mem_incompatEdgeGraph_iff h_symm _).mp he_ind.1
              refine ⟨fun heq => h_ab.1 (by
                have hval := congrArg (fun i => (eB i).1) heq
                simpa using hval), ?_⟩
              simpa [u] using h_ab.2
            · have hloopF1 : IsLoopFree (F1.image fun e =>
                  Sym2.map (fun x => if hx : x ∈ B then eB.symm ⟨x, hx⟩ else 0) e) := by
                intro e' he' hdiag
                rcases Finset.mem_image.mp he' with ⟨e, heF1, rfl⟩
                have he_ind := Finset.mem_filter.mp (hsub' heF1)
                induction e using Sym2.ind with | _ a b =>
                have haB := he_ind.2.2 a (Sym2.mem_iff.mpr (Or.inl rfl))
                have hbB := he_ind.2.2 b (Sym2.mem_iff.mpr (Or.inr rfl))
                simp only [Sym2.map_mk, haB, hbB, ↓reduceDIte, Sym2.mk_isDiag_iff] at hdiag
                have hval := congrArg (fun i => (eB i).1) hdiag
                simp only [Equiv.apply_symm_apply] at hval
                exact he_ind.2.1 (Sym2.mk_isDiag_iff.mpr hval)
              rw [isConnectedEdges_iff_compOf hloopF1]
              ext i
              simp only [Finset.mem_univ, iff_true, compOf, Finset.mem_filter, true_and]
              have hi_B : (eB i).1 ∈ compOf B F1 0 := by rw [hconn]; exact (eB i).2
              have hrt := (Finset.mem_filter.mp hi_B).2
              have hmap_rt : ∀ a b : Fin (N + 1), a ∈ B → b ∈ B →
                  Relation.ReflTransGen (compAdj B F1) a b →
                  Relation.ReflTransGen (compAdj Finset.univ (F1.image fun e =>
                    Sym2.map (fun x => if hx : x ∈ B then eB.symm ⟨x, hx⟩ else 0) e))
                    (if ha : a ∈ B then eB.symm ⟨a, ha⟩ else 0)
                    (if hb : b ∈ B then eB.symm ⟨b, hb⟩ else 0) := by
                intro a b _ _ hrt'
                induction hrt' with
                | refl => exact Relation.ReflTransGen.refl
                | @tail c d h0c hcd ih =>
                  have hcB : c ∈ B :=
                    (Finset.mem_filter.mp hcd).2.2 c (Sym2.mem_iff.mpr (Or.inl rfl))
                  have hdB : d ∈ B :=
                    (Finset.mem_filter.mp hcd).2.2 d (Sym2.mem_iff.mpr (Or.inr rfl))
                  have hcdF := (Finset.mem_filter.mp hcd).1
                  have hnd := (Finset.mem_filter.mp hcd).2.1
                  have heM : s(eB.symm ⟨c, hcB⟩, eB.symm ⟨d, hdB⟩) ∈
                      F1.image (fun e => Sym2.map
                        (fun x => if hx : x ∈ B then eB.symm ⟨x, hx⟩ else 0) e) := by
                    refine Finset.mem_image.mpr ⟨s(c, d), hcdF, ?_⟩
                    simp [hcB, hdB]
                  have hndM : ¬ s(eB.symm ⟨c, hcB⟩, eB.symm ⟨d, hdB⟩).IsDiag := by
                    rw [Sym2.mk_isDiag_iff]
                    intro h
                    have := congrArg (fun j => (eB j).1) h
                    simp only [Equiv.apply_symm_apply] at this
                    exact hnd (Sym2.mk_isDiag_iff.mpr this)
                  simp only [hcB, ↓reduceDIte] at ih
                  simp only [hdB, ↓reduceDIte]
                  exact (ih trivial).tail
                    (Finset.mem_filter.mpr ⟨heM, hndM, fun _ _ => Finset.mem_univ _⟩)
              have h0_eq : eB.symm ⟨0, h0B⟩ = 0 := eB.symm_apply_eq.mpr rfl
              have hres := hmap_rt 0 (eB i).1 h0B (eB i).2 hrt
              simpa [h0B, (eB i).2, h0_eq] using hres
          · intro F1' hF1'
            rcases Finset.mem_filter.mp hF1' with ⟨hsub, hconn⟩
            have hsub' := Finset.mem_powerset.mp hsub
            have hloopF1' : IsLoopFree F1' :=
              fun e he => incompatEdgeGraph_loopFree _ _ e (hsub' he)
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
            · intro e he
              rcases Finset.mem_image.mp he with ⟨e', heF1', rfl⟩
              have he_in := hsub' heF1'
              induction e' using Sym2.ind with | _ i j =>
              rw [mem_incompatEdgeGraph_iff h_symm] at he_in
              simp only [Sym2.map_mk]
              refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
              · rw [mem_incompatEdgeGraph_iff h_symm]
                exact ⟨fun h => he_in.1 (eB.injective (Subtype.ext h)), he_in.2⟩
              · rw [Sym2.mk_isDiag_iff]
                intro h
                exact he_in.1 (eB.injective (Subtype.ext h))
              · intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact (eB _).2
            · apply Finset.Subset.antisymm compOf_subset
              intro y hyB
              have hi_rt := (Finset.mem_filter.mp ((isConnectedEdges_iff_compOf hloopF1').mp hconn ▸
                Finset.mem_univ (eB.symm ⟨y, hyB⟩))).2
              refine Finset.mem_filter.mpr ⟨hyB, ?_⟩
              have hmap_rt : ∀ i j : Fin (k + 1),
                  Relation.ReflTransGen (compAdj Finset.univ F1') i j →
                  Relation.ReflTransGen (compAdj B (F1'.image (Sym2.map fun m => (eB m).1)))
                    (eB i).1 (eB j).1 := by
                intro i j hrt
                induction hrt with
                | refl => exact Relation.ReflTransGen.refl
                | @tail a b _ hab ih =>
                  have habF := (Finset.mem_filter.mp hab).1
                  have hnd := (Finset.mem_filter.mp hab).2.1
                  exact ih.tail (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s(a, b), habF, rfl⟩,
                    by rw [Sym2.mk_isDiag_iff]; intro h
                       exact hnd (Sym2.mk_isDiag_iff.mpr (eB.injective (Subtype.ext h))),
                    fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact (eB _).2⟩)
              have hres := hmap_rt 0 (eB.symm ⟨y, hyB⟩) hi_rt
              simpa [heB0] using hres
          · intro F1 hF1
            have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF1).1
            ext e
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨e', ⟨e₁, he₁, rfl⟩, rfl⟩
              have h1 := (Finset.mem_filter.mp (hsub he₁)).2.2
              induction e₁ using Sym2.ind with | _ a b =>
              have ha := h1 a (Sym2.mem_iff.mpr (Or.inl rfl))
              have hb := h1 b (Sym2.mem_iff.mpr (Or.inr rfl))
              simpa [ha, hb] using he₁
            · intro heF1
              have h1 := (Finset.mem_filter.mp (hsub heF1)).2.2
              induction e using Sym2.ind with | _ a b =>
              have ha := h1 a (Sym2.mem_iff.mpr (Or.inl rfl))
              have hb := h1 b (Sym2.mem_iff.mpr (Or.inr rfl))
              refine ⟨_, ⟨s(a, b), heF1, rfl⟩, by simp [ha, hb]⟩
          · intro F1' _
            ext e'
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨e, ⟨e₁, he₁, rfl⟩, rfl⟩
              induction e₁ using Sym2.ind with | _ i j =>
              simpa [(eB i).2, (eB j).2] using he₁
            · intro he'
              induction e' using Sym2.ind with | _ i j =>
              refine ⟨_, ⟨s(i, j), he', rfl⟩, by simp [(eB i).2, (eB j).2]⟩
          · intro F1 hF1
            have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF1).1
            have hinj : Set.InjOn
                (Sym2.map fun x : Fin (N + 1) => if hx : x ∈ B then eB.symm ⟨x, hx⟩ else 0) F1 := by
              intro e₁ he1 e₂ he2 heq
              have h1 := (Finset.mem_filter.mp (hsub he1)).2.2
              have h2 := (Finset.mem_filter.mp (hsub he2)).2.2
              induction e₁ using Sym2.ind with | _ a b =>
              induction e₂ using Sym2.ind with | _ c d =>
              have ha := h1 a (Sym2.mem_iff.mpr (Or.inl rfl))
              have hb := h1 b (Sym2.mem_iff.mpr (Or.inr rfl))
              have hc := h2 c (Sym2.mem_iff.mpr (Or.inl rfl))
              have hd := h2 d (Sym2.mem_iff.mpr (Or.inr rfl))
              simp only [Sym2.map_mk, ha, hb, hc, hd, ↓reduceDIte, Sym2.eq_iff] at heq
              rcases heq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
              · have hac' : a = c := by simpa using congrArg (fun i => (eB i).1) hac
                have hbd' : b = d := by simpa using congrArg (fun i => (eB i).1) hbd
                rw [hac', hbd']
              · have had' : a = d := by simpa using congrArg (fun i => (eB i).1) had
                have hbc' : b = c := by simpa using congrArg (fun i => (eB i).1) hbc
                rw [had', hbc', Sym2.eq_swap]
            rw [Finset.card_image_of_injOn hinj]
        have hcompat_eq :
            ((∑ F2 ∈ (inducedEdges (Finset.univ \ B)
              (incompatEdgeGraph incompat (fun i => (v i : Γ)))).powerset,
              (-1 : ℤ) ^ F2.card : ℤ) : ℝ) =
              if IsCompatTuple incompat (fun j => (v' j : Γ)) then (1 : ℝ) else 0 := by
          rw [compatIndicator_eq_sum_powerset]
          have hiff : inducedEdges (Finset.univ \ B)
              (incompatEdgeGraph incompat (fun i => (v i : Γ))) = ∅ ↔
              IsCompatTuple incompat (fun j => (v' j : Γ)) := by
            constructor
            · intro hem i j hij hin
              have hiB : (eC i).1 ∈ Finset.univ \ B := (eC i).2
              have hjB : (eC j).1 ∈ Finset.univ \ B := (eC j).2
              have hne : (eC i).1 ≠ (eC j).1 := fun h => hij (eC.injective (Subtype.ext h))
              have hmem : s((eC i).1, (eC j).1) ∈ inducedEdges (Finset.univ \ B)
                  (incompatEdgeGraph incompat (fun i => (v i : Γ))) := by
                refine Finset.mem_filter.mpr ⟨(mem_incompatEdgeGraph_iff h_symm _).mpr ⟨hne, hin⟩,
                  fun h => hne (Sym2.mk_isDiag_iff.mp h), fun z hz => by
                    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
              rw [hem] at hmem
              exact Finset.notMem_empty _ hmem
            · intro hc
              ext e
              induction e using Sym2.ind with | _ a b =>
              simp only [Finset.notMem_empty, iff_false, inducedEdges, Finset.mem_filter]
              rintro ⟨heg, hnd, hall⟩
              have ha := hall a (Sym2.mem_iff.mpr (Or.inl rfl))
              have hb := hall b (Sym2.mem_iff.mpr (Or.inr rfl))
              have heg' := (mem_incompatEdgeGraph_iff h_symm _).mp heg
              have hne : eC.symm ⟨a, ha⟩ ≠ eC.symm ⟨b, hb⟩ := fun h => by
                have h1 := congrArg (fun j => (eC j).1) h
                simp only [Equiv.apply_symm_apply] at h1
                exact heg'.1 h1
              exact hc (eC.symm ⟨a, ha⟩) (eC.symm ⟨b, hb⟩) hne (by simpa [v'] using heg'.2)
          by_cases hct : IsCompatTuple incompat (fun j => (v' j : Γ))
          · simp [hct, hiff.mpr hct]
          · have hne : inducedEdges (Finset.univ \ B)
                (incompatEdgeGraph incompat (fun i => (v i : Γ))) ≠ ∅ :=
              fun h => hct (hiff.mp h)
            simp [hct, hne]
        rw [hprod_v, hursell_eq, hcompat_eq]
        ring
    rw [hsplit_bij, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum Finset.univ Finset.univ
      (fun p1 : Fin (k + 1) → Λ =>
        (∏ i : Fin (k + 1), w (p1 i)) * ursellCoeff incompat (fun i => (p1 i : Γ)))
      (fun p2 : Fin (N - k) → Λ =>
        (∏ j : Fin (N - k), w (p2 j)) *
          if IsCompatTuple incompat (fun j => (p2 j : Γ)) then (1 : ℝ) else 0)]
    have hL : (∑ p1 : Fin (k + 1) → Λ,
        (∏ i : Fin (k + 1), w (p1 i)) * ursellCoeff incompat (fun i => (p1 i : Γ))) =
        (((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) * (k.factorial : ℝ) := by
      unfold clusterTerm
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hcomm : (∑ p1 : Fin (k + 1) → Λ,
          (∏ i, w (p1 i)) * ursellCoeff incompat (fun i => (p1 i : Γ))) =
          ∑ p1 : Fin (k + 1) → Λ,
            ursellCoeff incompat (fun i => (p1 i : Γ)) * ∏ i, w (p1 i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, hfac]
      field_simp [hk1.ne', hkf.ne']
    have hR : (∑ p2 : Fin (N - k) → Λ, (∏ j : Fin (N - k), w (p2 j)) *
        if IsCompatTuple incompat (fun j => (p2 j : Γ)) then (1 : ℝ) else 0) =
        ((N - k).factorial : ℝ) * polyZCoeff incompat w Λ (N - k) := by
      rw [← sum_compatTuple_eq_factorial_mul_polyZCoeff incompat h_refl w Λ (N - k)]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      split_ifs <;> simp
    rw [hL, hR]
  rw [Finset.sum_congr rfl hB_val, Finset.sum_const, hBk_card, nsmul_eq_mul]
  have hch : (Nat.choose N k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
      (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ hk_lt)
  calc
    (Nat.choose N k : ℝ) * ((((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) * (k.factorial : ℝ) *
        (((N - k).factorial : ℝ) * polyZCoeff incompat w Λ (N - k)))
        = ((Nat.choose N k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ)) *
            ((((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) *
              polyZCoeff incompat w Λ (N - k)) := by
          ring
    _ = (N.factorial : ℝ) *
          ((((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) * polyZCoeff incompat w Λ (N - k)) := by
          rw [hch]

/-! ### Exponential Cluster Formula, Log-Ratio Bound, and Tilted Decay -/

private theorem finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  let := Classical.decEq α
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hsplit : (t a ∪ s.biUnion t) = (t a \ s.biUnion t) ∪ s.biUnion t :=
      Finset.sdiff_union_self_eq_union.symm
    have hle : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [hsplit, Finset.sum_union disjoint_sdiff_self_left]
      linarith [Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset : t a \ s.biUnion t ⊆ t a) fun x _ _ => hf x]
    linarith

private theorem continuous_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hcont : Continuous fun x => f a x + ∑ i ∈ s, f i x :=
      (hf a (Finset.mem_insert_self _ _)).add (ih hf')
    simpa [Finset.sum_insert ha] using hcont

theorem polymerZ_eq_exp_clusterSum {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a)
    (h_refl : ∀ γ, incompat γ γ)
    (w a : Γ → ℝ) (Λ : Finset Γ)
    (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp : ∀ γ ∈ Λ,
      ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ) :
    polymerZ incompat w Λ = Real.exp (∑' k : ℕ, clusterTerm incompat w Λ k) := by
  classical
  have hsum := clusterTerm_summable incompat h_symm w a Λ ha_nonneg h_kp
  have hsum_deriv : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k| :=
    hsum.1
  have hsum_c : Summable fun k : ℕ => |clusterTerm incompat w Λ k| := hsum.2.1
  let Z_poly : ℝ → ℝ := fun t =>
    ∑ m ∈ Finset.range (Λ.card + 1), polyZCoeff incompat w Λ m * t ^ m
  let C_fn : ℝ → ℝ := fun t => ∑' k : ℕ, clusterTerm incompat w Λ k * t ^ (k + 1)
  let C'_fn : ℝ → ℝ := fun t =>
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k * t ^ k
  have hZ_cont : Continuous Z_poly :=
    continuous_finset_sum_real _ _ fun m _ => continuous_const.mul (continuous_pow m)
  have hC_cont : ContinuousOn C_fn (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun k => |clusterTerm incompat w Λ k|)
      (fun k => (continuous_const.mul (continuous_pow (k + 1))).continuousOn) hsum_c ?_
    intro k x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))
  have hC_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt C_fn (C'_fn t) t := by
    intro t ht
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun k z => clusterTerm incompat w Λ k * z ^ (k + 1))
      (g' := fun k y => clusterTerm incompat w Λ k * (((k + 1 : ℕ) : ℝ) * y ^ (k + 1 - 1)))
      hsum_deriv isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => (hasDerivAt_pow (k + 1) y).const_mul (clusterTerm incompat w Λ k))
      (fun k y hy => by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.add_sub_cancel,
          abs_of_nonneg (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        have hy1 : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        calc
          |clusterTerm incompat w Λ k| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
              ≤ |clusterTerm incompat w Λ k| * (((k + 1 : ℕ) : ℝ) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy1)
                    (Nat.cast_nonneg _)) (abs_nonneg _)
          _ = ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k| := by ring)
      (y₀ := (0 : ℝ)) (by norm_num)
      (by simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, summable_zero]) ht
    refine hd.congr_deriv ?_
    refine tsum_congr fun k => ?_
    simp only [Nat.add_sub_cancel]; ring
  have hZ_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt Z_poly (Z_poly t * C'_fn t) t := by
    intro t ht
    let dZ : ℝ := ∑ m ∈ Finset.range Λ.card,
      ((m + 1 : ℕ) : ℝ) * polyZCoeff incompat w Λ (m + 1) * t ^ m
    have hZ_split : Z_poly = fun z => polyZCoeff incompat w Λ 0 +
        ∑ m ∈ Finset.range Λ.card, polyZCoeff incompat w Λ (m + 1) * z ^ (m + 1) := by
      ext z; simp only [Z_poly, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    have hderiv_raw : HasDerivAt Z_poly dZ t := by
      rw [hZ_split]
      have h0 : HasDerivAt (fun _ : ℝ => polyZCoeff incompat w Λ 0) 0 t := hasDerivAt_const t _
      have hsum_d : HasDerivAt (fun z : ℝ => ∑ m ∈ Finset.range Λ.card,
          polyZCoeff incompat w Λ (m + 1) * z ^ (m + 1)) dZ t := by
        simpa only [Finset.sum_fn] using HasDerivAt.sum fun m _ => by
          convert (hasDerivAt_pow (m + 1) t).const_mul (polyZCoeff incompat w Λ (m + 1)) using 1
          simp only [Nat.add_sub_cancel]; ring
      convert h0.add hsum_d using 1; ring
    have hdZ_eq : dZ = Z_poly t * C'_fn t := by
      let fseq : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k * t ^ k
      let gseq : ℕ → ℝ := fun m => polyZCoeff incompat w Λ m * t ^ m
      have hf_norm : Summable fun k => ‖fseq k‖ := by
        refine hsum_deriv.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
        dsimp only [fseq]
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_pow]
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht1))
          (Nat.cast_nonneg _)
      have hg_supp : ∀ m ∉ Finset.range (Λ.card + 1), gseq m = 0 := by
        intro m hm; simp only [Finset.mem_range, not_lt] at hm
        simp [gseq, polyZCoeff_eq_zero_of_lt incompat w Λ hm]
      have hg_norm : Summable fun m => ‖gseq m‖ :=
        summable_of_ne_finset_zero (s := Finset.range (Λ.card + 1)) fun m hm => by
          rw [hg_supp m hm, norm_zero]
      have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
      have htsum_g : (∑' m : ℕ, gseq m) = Z_poly t := tsum_eq_sum hg_supp
      change C'_fn t * (∑' m : ℕ, gseq m) = _ at hcauchy
      rw [htsum_g, mul_comm] at hcauchy
      have hanti : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), fseq k * gseq (N - k) =
          ((N + 1 : ℕ) : ℝ) * polyZCoeff incompat w Λ (N + 1) * t ^ N := by
        intro N
        calc
          ∑ k ∈ Finset.range (N + 1), fseq k * gseq (N - k)
              = ∑ k ∈ Finset.range (N + 1),
                  ((((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) *
                    polyZCoeff incompat w Λ (N - k)) * t ^ N := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hpow : t ^ k * t ^ (N - k) = t ^ N := by
                  rw [← pow_add, Nat.add_sub_of_le hle]
                dsimp only [fseq, gseq]
                calc
                  (((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k * t ^ k) *
                      (polyZCoeff incompat w Λ (N - k) * t ^ (N - k))
                      = ((((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) *
                          polyZCoeff incompat w Λ (N - k)) * (t ^ k * t ^ (N - k)) := by ring
                  _ = _ := by rw [hpow]
          _ = (∑ k ∈ Finset.range (N + 1),
                  (((k + 1 : ℕ) : ℝ) * clusterTerm incompat w Λ k) *
                    polyZCoeff incompat w Λ (N - k)) * t ^ N := by rw [← Finset.sum_mul]
          _ = ((N + 1 : ℕ) : ℝ) * polyZCoeff incompat w Λ (N + 1) * t ^ N := by
                rw [← polyZCoeff_deriv_identity incompat h_symm h_refl w Λ N]
      rw [hcauchy]; simp_rw [hanti]
      refine (tsum_eq_sum (s := Finset.range Λ.card) fun N hN => ?_).symm
      simp only [Finset.mem_range, not_lt] at hN
      simp [polyZCoeff_eq_zero_of_lt incompat w Λ (Nat.lt_succ_of_le hN)]
    rw [← hdZ_eq]; exact hderiv_raw
  let g : ℝ → ℝ := fun t => Z_poly t * Real.exp (-C_fn t)
  have hg_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht; convert (hZ_deriv t ht).mul ((hC_deriv t ht).neg.exp) using 1; ring
  have hg_const : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, g t = g 0 := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hg_deriv x hx).deriv) ht (by norm_num)
  have hg0 : g 0 = 1 := by
    have hZ0 : Z_poly 0 = 1 := by
      simp only [Z_poly]; rw [Finset.sum_range_succ', polyZCoeff_zero, pow_zero, mul_one]
      simp [zero_pow]
    have hC0 : C_fn 0 = 0 := by simp [C_fn, zero_pow]
    simp [g, hZ0, hC0]
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    hZ_cont.continuousOn.mul (Real.continuous_exp.comp_continuousOn hC_cont.neg)
  let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo (-1 : ℝ) 1 := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    constructor <;> dsimp only [seq] <;> linarith
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhdsWithin (1 : ℝ) (Set.Icc (-1 : ℝ) 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ⟨(hseq_mem n).1.le, (hseq_mem n).2.le⟩⟩
    have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub hinv
  have hg_lim : Filter.Tendsto (fun n : ℕ => g (seq n)) Filter.atTop (nhds (g 1)) :=
    (hg_cont 1 (by constructor <;> norm_num)).tendsto.comp hseq_tend
  have hg_seq_one : (fun n : ℕ => g (seq n)) = fun _ => 1 := by
    ext n; rw [hg_const (seq n) (hseq_mem n), hg0]
  have hg1 : g 1 = 1 := by
    rw [hg_seq_one] at hg_lim
    exact tendsto_nhds_unique hg_lim tendsto_const_nhds
  have hZ1 : Z_poly 1 = polymerZ incompat w Λ := by
    simpa [Z_poly] using (polymerZ_scaled_eq_sum incompat w Λ 1).symm
  have hC1 : C_fn 1 = ∑' k : ℕ, clusterTerm incompat w Λ k := by simp [C_fn]
  calc
    polymerZ incompat w Λ = Z_poly 1 := hZ1.symm
    _ = (Z_poly 1 * Real.exp (-C_fn 1)) * Real.exp (C_fn 1) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = g 1 * Real.exp (C_fn 1) := rfl
    _ = Real.exp (∑' k : ℕ, clusterTerm incompat w Λ k) := by rw [hg1, one_mul, hC1]

theorem polymerZ_pos {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a)
    (h_refl : ∀ γ, incompat γ γ)
    (w a : Γ → ℝ) (Λ : Finset Γ)
    (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp : ∀ γ ∈ Λ,
      ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ) :
    0 < polymerZ incompat w Λ := by
  rw [polymerZ_eq_exp_clusterSum incompat h_symm h_refl w a Λ ha_nonneg h_kp]
  exact Real.exp_pos _

theorem polymerZ_log_bound {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a)
    (h_refl : ∀ γ, incompat γ γ)
    (w a : Γ → ℝ) (Λ : Finset Γ)
    (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp : ∀ γ ∈ Λ,
      ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ) :
    |Real.log (polymerZ incompat w Λ)| ≤ ∑ γ ∈ Λ, |w γ| * Real.exp (a γ) := by
  have hsum := clusterTerm_summable incompat h_symm w a Λ ha_nonneg h_kp
  rw [polymerZ_eq_exp_clusterSum incompat h_symm h_refl w a Λ ha_nonneg h_kp, Real.log_exp]
  have habs_norm : Summable fun k : ℕ => ‖clusterTerm incompat w Λ k‖ := by
    simpa only [Real.norm_eq_abs] using hsum.2.1
  have habs := norm_tsum_le_tsum_norm habs_norm
  simp only [Real.norm_eq_abs] at habs
  have hle : ∑' k : ℕ, |clusterTerm incompat w Λ k| ≤
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * |clusterTerm incompat w Λ k| :=
    hsum.2.1.tsum_le_tsum (fun k => le_mul_of_one_le_left (abs_nonneg _)
      (by exact_mod_cast Nat.succ_pos k)) hsum.1
  exact habs.trans (hle.trans hsum.2.2)

private theorem pinned_exists_le_kp {Γ : Type*} (incompat : Γ → Γ → Prop)
    [DecidableRel incompat] (h_symm : ∀ a b, incompat a b → incompat b a)
    (w a : Γ → ℝ) (Λ : Finset Γ) (P : Γ → Prop) [DecidablePred P]
    (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ)
    (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / (((k + 1).factorial : ℕ) : ℝ)) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, P (v i)),
          |ursellCoeff incompat (fun j => (v j : Γ))| * ∏ j : Fin (k + 1), |w (v j)| ≤
      ∑ γ₀ ∈ Λ.filter P, |w γ₀| * Real.exp (a γ₀) := by
  classical
  have hstep : ∀ k : ℕ,
      (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, P (v i)),
            |ursellCoeff incompat (fun j => (v j : Γ))| * ∏ j : Fin (k + 1), |w (v j)| ≤
        ∑ γ₀ ∈ Λ.filter P, (1 / (k.factorial : ℝ)) *
          ∑ v : Fin (k + 1) → Λ,
            (if (v 0 : Γ) = γ₀ then
              |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
            else 0) := by
    intro k
    let termFn : (Fin (k + 1) → Λ) → ℝ := fun v =>
      |ursellCoeff incompat (fun j => (v j : Γ))| * ∏ j : Fin (k + 1), |w (v j)|
    have hcoord : ∀ i : Fin (k + 1),
        (∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => P (v i)), termFn v) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => P (v 0)), termFn v := by
      intro i
      let σ := Equiv.swap (0 : Fin (k + 1)) i
      refine Finset.sum_nbij' (fun v => v ∘ σ) (fun v => v ∘ σ)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [σ] using (Finset.mem_filter.mp hv).2⟩)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [σ] using (Finset.mem_filter.mp hv).2⟩)
        (fun v _ => by ext j; simp [σ]) (fun v _ => by ext j; simp [σ])
        (fun v _ => by
          have hu := ursellCoeff_perm incompat h_symm σ (fun j => (v j : Γ))
          rw [Equiv.symm_swap] at hu
          have hu' : ursellCoeff incompat (fun j => (v (σ j) : Γ)) =
              ursellCoeff incompat (fun j => (v j : Γ)) := hu
          have hp : ∏ j : Fin (k + 1), |w (v (σ j))| = ∏ j : Fin (k + 1), |w (v j)| :=
            Fintype.prod_equiv σ _ _ fun _ => rfl
          dsimp only [Function.comp_apply, termFn]; rw [hu', hp])
    have hunion : (Finset.univ.filter fun v : Fin (k + 1) → Λ => ∃ i, P (v i)) ⊆
        Finset.univ.biUnion fun i : Fin (k + 1) =>
          Finset.univ.filter fun v : Fin (k + 1) → Λ => P (v i) := by
      intro v hv; rcases (Finset.mem_filter.mp hv).2 with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have halg : (1 / (((k + 1).factorial : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
        1 / (k.factorial : ℝ) := by rw [hfac]; field_simp [hk1.ne', hkf.ne']
    have hnonneg : ∀ v : Fin (k + 1) → Λ, 0 ≤ termFn v :=
      fun _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    have hfib : ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => P (v 0)), termFn v =
        ∑ γ₀ ∈ Λ.filter P, ∑ v : Fin (k + 1) → Λ,
          (if (v 0 : Γ) = γ₀ then termFn v else 0) := by
      rw [Finset.sum_filter]
      have hfib1 : (∑ γ₀ ∈ Λ, ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => (v 0 : Γ) = γ₀),
          (if P (v 0) then termFn v else 0)) =
          ∑ v : Fin (k + 1) → Λ, (if P (v 0) then termFn v else 0) :=
        Finset.sum_fiberwise_of_maps_to (fun v _ => (v 0).2) _
      rw [← hfib1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ₀ hγ₀ => ?_
      split_ifs with hP
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases heq : (v 0 : Γ) = γ₀
        · simp only [heq, hP, ↓reduceIte]
        · simp only [heq, ↓reduceIte]
      · exact Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2, hP]
    calc
      (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, P (v i)), termFn v
          ≤ (1 / (((k + 1).factorial : ℕ) : ℝ)) *
              ∑ v ∈ Finset.univ.biUnion (fun i : Fin (k + 1) =>
                Finset.univ.filter fun v : Fin (k + 1) → Λ => P (v i)), termFn v :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => hnonneg _) (by positivity)
      _ ≤ (1 / (((k + 1).factorial : ℕ) : ℝ)) *
              ∑ i : Fin (k + 1),
                ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => P (v i)), termFn v :=
            mul_le_mul_of_nonneg_left (finset_sum_biUnion_le _ _ _ hnonneg) (by positivity)
      _ = (1 / (((k + 1).factorial : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) *
              ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => P (v 0)), termFn v) := by
            rw [Finset.sum_congr rfl fun i _ => hcoord i, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ = (1 / (k.factorial : ℝ)) *
            ∑ γ₀ ∈ Λ.filter P, ∑ v : Fin (k + 1) → Λ,
              (if (v 0 : Γ) = γ₀ then termFn v else 0) := by
            rw [← mul_assoc, halg, hfib]
      _ = ∑ γ₀ ∈ Λ.filter P, (1 / (k.factorial : ℝ)) *
            ∑ v : Fin (k + 1) → Λ, (if (v 0 : Γ) = γ₀ then termFn v else 0) := by
            rw [Finset.mul_sum]
  calc
    ∑ k ∈ Finset.range K, (1 / (((k + 1).factorial : ℕ) : ℝ)) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, P (v i)),
          |ursellCoeff incompat (fun j => (v j : Γ))| * ∏ j : Fin (k + 1), |w (v j)|
        ≤ ∑ k ∈ Finset.range K, ∑ γ₀ ∈ Λ.filter P, (1 / (k.factorial : ℝ)) *
            ∑ v : Fin (k + 1) → Λ,
              (if (v 0 : Γ) = γ₀ then
                |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
              else 0) := Finset.sum_le_sum fun k _ => hstep k
    _ = ∑ γ₀ ∈ Λ.filter P, ∑ k ∈ Finset.range K, (1 / (k.factorial : ℝ)) *
            ∑ v : Fin (k + 1) → Λ,
              (if (v 0 : Γ) = γ₀ then
                |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
              else 0) := Finset.sum_comm
    _ ≤ ∑ γ₀ ∈ Λ.filter P, |w γ₀| * Real.exp (a γ₀) :=
          Finset.sum_le_sum fun γ₀ hγ₀ =>
            kotecky_preiss_pinned_bound incompat h_symm w a Λ ha_nonneg h_kp
              (Finset.mem_filter.mp hγ₀).1 K

theorem polymerZ_ratio_bound {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a)
    (h_refl : ∀ γ, incompat γ γ)
    (w a : Γ → ℝ) (B Λ : Finset Γ) (hBΛ : B ⊆ Λ)
    (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp : ∀ γ ∈ Λ,
      ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ) :
    |Real.log (polymerZ incompat w Λ / polymerZ incompat w B)| ≤
      ∑ γ ∈ Λ \ B, |w γ| * Real.exp (a γ) := by
  classical
  have haB : ∀ γ ∈ B, 0 ≤ a γ := fun γ hγ => ha_nonneg γ (hBΛ hγ)
  have hkpB : ∀ γ ∈ B, ∑ γ' ∈ B.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ := fun γ hγ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hBΛ)
      fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_kp γ (hBΛ hγ))
  have hsumΛ := clusterTerm_summable incompat h_symm w a Λ ha_nonneg h_kp
  have hsumB := clusterTerm_summable incompat h_symm w a B haB hkpB
  rw [Real.log_div (polymerZ_pos incompat h_symm h_refl w a Λ ha_nonneg h_kp).ne'
    (polymerZ_pos incompat h_symm h_refl w a B haB hkpB).ne',
    polymerZ_eq_exp_clusterSum incompat h_symm h_refl w a Λ ha_nonneg h_kp,
    polymerZ_eq_exp_clusterSum incompat h_symm h_refl w a B haB hkpB,
    Real.log_exp, Real.log_exp, ← hsumΛ.2.1.of_abs.tsum_sub hsumB.2.1.of_abs]
  have hboundK : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, |clusterTerm incompat w Λ k - clusterTerm incompat w B k| ≤
        ∑ γ₀ ∈ Λ \ B, |w γ₀| * Real.exp (a γ₀) := by
    intro K
    have hstep : ∀ k : ℕ, |clusterTerm incompat w Λ k - clusterTerm incompat w B k| ≤
        (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, (v i : Γ) ∉ B),
            |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)| := by
      intro k
      have hB_eq : (∑ u : Fin (k + 1) → B,
          ursellCoeff incompat (fun i => (u i : Γ)) * ∏ i : Fin (k + 1), w (u i)) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∀ i, (v i : Γ) ∈ B),
            ursellCoeff incompat (fun i => (v i : Γ)) * ∏ i : Fin (k + 1), w (v i) := by
        by_cases hBne : B.Nonempty
        · let d0 : B := ⟨hBne.choose, hBne.choose_spec⟩
          let inj : (Fin (k + 1) → B) → (Fin (k + 1) → Λ) := fun u i => ⟨(u i : Γ), hBΛ (u i).2⟩
          refine Finset.sum_nbij' inj
            (fun v i => if h : ∀ j, (v j : Γ) ∈ B then ⟨(v i : Γ), h i⟩ else d0)
            (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (u i).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun u _ => by ext i; simp [inj])
            (fun v hv => by
              have hvB : ∀ j, (v j : Γ) ∈ B := (Finset.mem_filter.mp hv).2
              ext i; simp [inj, hvB])
            (fun _ _ => rfl)
        · have : IsEmpty (Fin (k + 1) → B) := ⟨fun f => hBne ⟨(f 0).1, (f 0).2⟩⟩
          have hf_empty :
              (Finset.univ.filter fun v : Fin (k + 1) → Λ => ∀ i, (v i : Γ) ∈ B) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _ h; exact hBne ⟨(v 0 : Γ), h 0⟩
          simp [hf_empty]
      unfold clusterTerm
      have hdiff :
          (1 / (((k + 1).factorial : ℕ) : ℝ)) *
            (∑ v : Fin (k + 1) → Λ,
              ursellCoeff incompat (fun i => (v i : Γ)) * ∏ i : Fin (k + 1), w (v i)) -
          (1 / (((k + 1).factorial : ℕ) : ℝ)) *
            (∑ u : Fin (k + 1) → B,
              ursellCoeff incompat (fun i => (u i : Γ)) * ∏ i : Fin (k + 1), w (u i)) =
          (1 / (((k + 1).factorial : ℕ) : ℝ)) *
            ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, (v i : Γ) ∉ B),
              ursellCoeff incompat (fun i => (v i : Γ)) * ∏ i : Fin (k + 1), w (v i) := by
        rw [← mul_sub, hB_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun v : Fin (k + 1) → Λ => ∀ i, (v i : Γ) ∈ B)]
        have hnot : (Finset.univ.filter fun v : Fin (k + 1) → Λ => ¬ ∀ i, (v i : Γ) ∈ B) =
            Finset.univ.filter fun v : Fin (k + 1) → Λ => ∃ i, (v i : Γ) ∉ B := by ext v; simp
        rw [hnot]; ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun v _ => ?_)) (by positivity)
      rw [abs_mul, Finset.abs_prod]
    have hfilt : Λ.filter (fun γ => γ ∉ B) = Λ \ B := by ext γ; simp [Finset.mem_sdiff]
    calc
      ∑ k ∈ Finset.range K, |clusterTerm incompat w Λ k - clusterTerm incompat w B k|
          ≤ ∑ k ∈ Finset.range K, (1 / (((k + 1).factorial : ℕ) : ℝ)) *
              ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, (v i : Γ) ∉ B),
                |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)| :=
            Finset.sum_le_sum fun k _ => hstep k
      _ ≤ ∑ γ₀ ∈ Λ.filter (fun γ => γ ∉ B), |w γ₀| * Real.exp (a γ₀) :=
            pinned_exists_le_kp incompat h_symm w a Λ (fun γ => γ ∉ B) ha_nonneg h_kp K
      _ = ∑ γ₀ ∈ Λ \ B, |w γ₀| * Real.exp (a γ₀) := by rw [hfilt]
  have hsum_diff : Summable fun k : ℕ =>
      |clusterTerm incompat w Λ k - clusterTerm incompat w B k| :=
    (hsumΛ.2.1.of_abs.sub hsumB.2.1.of_abs).abs
  have habs_norm : Summable fun k : ℕ =>
      ‖clusterTerm incompat w Λ k - clusterTerm incompat w B k‖ := by
    simpa only [Real.norm_eq_abs] using hsum_diff
  have habs := norm_tsum_le_tsum_norm habs_norm
  simp only [Real.norm_eq_abs] at habs
  exact habs.trans (hsum_diff.tsum_le_of_sum_range_le hboundK)

theorem kotecky_preiss_connected_decay {Γ : Type*}
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (h_symm : ∀ a b, incompat a b → incompat b a)
    (w a size : Γ → ℝ) (Λ : Finset Γ) (c D_min : ℝ)
    (hitsA : Γ → Prop) [DecidablePred hitsA]
    (hc : 0 ≤ c) (ha_nonneg : ∀ γ ∈ Λ, 0 ≤ a γ)
    (h_kp_tilt : ∀ γ ∈ Λ,
      ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ' + c * size γ') ≤ a γ) :
    (Summable fun k : ℕ => (1 / (((k + 1).factorial : ℕ) : ℝ)) *
      ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ =>
        (∃ i, hitsA (v i)) ∧ D_min ≤ ∑ i, size (v i)),
        |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|) ∧
    (∑' k : ℕ, (1 / (((k + 1).factorial : ℕ) : ℝ)) *
      ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ =>
        (∃ i, hitsA (v i)) ∧ D_min ≤ ∑ i, size (v i)),
        |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)| ≤
      Real.exp (-c * D_min) *
        ∑ γ ∈ Λ.filter hitsA, |w γ| * Real.exp (a γ + c * size γ)) := by
  classical
  let w_tilt : Γ → ℝ := fun γ => |w γ| * Real.exp (c * size γ)
  have h_kp_w : ∀ γ ∈ Λ,
      ∑ γ' ∈ Λ.filter (incompat γ), |w_tilt γ'| * Real.exp (a γ') ≤ a γ := by
    intro γ hγ
    refine (Finset.sum_congr rfl fun γ' _ => ?_).trans_le (h_kp_tilt γ hγ)
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le), mul_assoc,
      ← Real.exp_add, add_comm (c * size γ')]
  let term : ℕ → ℝ := fun k => (1 / (((k + 1).factorial : ℕ) : ℝ)) *
    ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ =>
      (∃ i, hitsA (v i)) ∧ D_min ≤ ∑ i, size (v i)),
      |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)|
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K, term k ≤
      Real.exp (-c * D_min) *
        ∑ γ ∈ Λ.filter hitsA, |w γ| * Real.exp (a γ + c * size γ) := by
    intro K
    have hstep : ∀ k : ℕ, term k ≤ Real.exp (-c * D_min) *
        ((1 / (((k + 1).factorial : ℕ) : ℝ)) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, hitsA (v i)),
            |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w_tilt (v i)|) := by
      intro k
      have hw_tilt : ∀ v : Fin (k + 1) → Λ, D_min ≤ (∑ i, size (v i)) →
          ∏ i : Fin (k + 1), |w (v i)| ≤
            Real.exp (-c * D_min) * ∏ i : Fin (k + 1), |w_tilt (v i)| := by
        intro v hD
        have hexp : 1 ≤ Real.exp (c * ((∑ i, size (v i)) - D_min)) :=
          Real.one_le_exp (mul_nonneg hc (sub_nonneg.mpr hD))
        have hprod : ∏ i : Fin (k + 1), |w_tilt (v i)| =
            (∏ i : Fin (k + 1), |w (v i)|) * Real.exp (c * ∑ i, size (v i)) := by
          simp only [w_tilt, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
            Finset.prod_mul_distrib, Real.exp_sum, Finset.mul_sum]
        rw [hprod]
        calc
          ∏ i : Fin (k + 1), |w (v i)|
              ≤ (∏ i : Fin (k + 1), |w (v i)|) * Real.exp (c * ((∑ i, size (v i)) - D_min)) :=
                le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => abs_nonneg _) hexp
          _ = Real.exp (-c * D_min) *
                ((∏ i : Fin (k + 1), |w (v i)|) * Real.exp (c * ∑ i, size (v i))) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hsub : (Finset.univ.filter fun v : Fin (k + 1) → Λ =>
          (∃ i, hitsA (v i)) ∧ D_min ≤ ∑ i, size (v i)) ⊆
          Finset.univ.filter fun v : Fin (k + 1) → Λ => ∃ i, hitsA (v i) := fun v hv =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.1⟩
      calc
        term k ≤ (1 / (((k + 1).factorial : ℕ) : ℝ)) *
            ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ =>
              (∃ i, hitsA (v i)) ∧ D_min ≤ ∑ i, size (v i)),
              Real.exp (-c * D_min) *
                (|ursellCoeff incompat (fun i => (v i : Γ))| *
                  ∏ i : Fin (k + 1), |w_tilt (v i)|) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => by
                have h := mul_le_mul_of_nonneg_left (hw_tilt v (Finset.mem_filter.mp hv).2.2)
                  (abs_nonneg (ursellCoeff incompat (fun i => (v i : Γ))))
                linarith) (by positivity)
        _ = Real.exp (-c * D_min) * ((1 / (((k + 1).factorial : ℕ) : ℝ)) *
              ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ =>
                (∃ i, hitsA (v i)) ∧ D_min ≤ ∑ i, size (v i)),
                |ursellCoeff incompat (fun i => (v i : Γ))| *
                  ∏ i : Fin (k + 1), |w_tilt (v i)|) := by
              rw [← Finset.mul_sum]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
              (by positivity)) (Real.exp_pos _).le
    calc
      ∑ k ∈ Finset.range K, term k
          ≤ ∑ k ∈ Finset.range K, Real.exp (-c * D_min) *
              ((1 / (((k + 1).factorial : ℕ) : ℝ)) *
                ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, hitsA (v i)),
                  |ursellCoeff incompat (fun i => (v i : Γ))| *
                    ∏ i : Fin (k + 1), |w_tilt (v i)|) := Finset.sum_le_sum fun k _ => hstep k
      _ = Real.exp (-c * D_min) *
            ∑ k ∈ Finset.range K, (1 / (((k + 1).factorial : ℕ) : ℝ)) *
              ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ => ∃ i, hitsA (v i)),
                |ursellCoeff incompat (fun i => (v i : Γ))| *
                  ∏ i : Fin (k + 1), |w_tilt (v i)| := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (-c * D_min) * ∑ γ ∈ Λ.filter hitsA, |w_tilt γ| * Real.exp (a γ) :=
            mul_le_mul_of_nonneg_left (pinned_exists_le_kp incompat h_symm w_tilt a Λ hitsA
              ha_nonneg h_kp_w K) (Real.exp_pos _).le
      _ = Real.exp (-c * D_min) *
            ∑ γ ∈ Λ.filter hitsA, |w γ| * Real.exp (a γ + c * size γ) := by
            congr 1; refine Finset.sum_congr rfl fun γ _ => ?_
            simp [w_tilt, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
              mul_assoc, ← Real.exp_add, add_comm]
  have hs : Summable term := summable_of_sum_range_le
    (fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)))
    hbound
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩

end ClusterODE

end
end BotgeAnalysisLean
