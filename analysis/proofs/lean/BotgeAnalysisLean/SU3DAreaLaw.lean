/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3DSliceArea

/-!
# D-Dimensional `SU(3)` Area Law and Strong-Coupling String Tension (`thm:su3d-area-law`)

Derives the strong-coupling Wilson-loop and Polyakov-loop area laws in `D ≥ 3` dimensions from the
`ℤ₃` center-slice minimal-area and boundary-anchored polymer bounds (`SU3DSliceArea.lean`):
1. Polymer-splitting area-law bound `su3d_obs_area_law_core` combining `su3d_allow_sum_eq_polymerZ`,
   `polymerZ_ratio_bound`, `boundary_closed_polymers_sum_le`, `link_neighborhood_polymers_sum_le`,
   and `sum_anchored_le_prod_conn`.
2. Planar `R × T` Wilson-loop area law `su3d_wilson_loop_area_law` and Creutz effective
   string-tension lower bound `su3d_effective_string_tension_lower_bound`.
3. Polyakov-loop two-point correlator area law `su3d_polyakov_correlator_area_law`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory Filter

/-! ### Boundary-Anchored Polymer Splitting Core Bound -/

open scoped Classical in
/-- Generic strong-coupling expectation bound for any bounded gauge-link observable depending only
on `E_W` whose plaquette-expansion terms require at least `A_min` plaquettes. -/
theorem su3d_obs_area_law_core {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D) (hL : ∀ α, 3 ≤ L α)
    (E_W : Finset (LinkD D L)) (obs : LinkConfigD D L → ℝ) (hobs_cont : Continuous obs)
    (hobs_le : ∀ U, |obs U| ≤ 1)
    (hobs_supp : ∀ U V : LinkConfigD D L, (∀ e ∈ E_W, U e = V e) → obs U = obs V)
    {β : ℝ} (hβ : 0 ≤ β)
    (hstrong : 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1)
    (A_min : ℕ)
    (hmin_area : ∀ P : Finset (PlaqD D L),
      (∫ U : LinkConfigD D L, obs U * (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p))
        ∂linkHaarD D L) ≠ 0 → A_min ≤ P.card) :
    let B_W : Finset (PlaqD D L) := E_W.biUnion linkPlaqs
    |(∫ U : LinkConfigD D L, obs U * Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
        su3dPartitionZ (D := D) (L := L) β| ≤
      Real.exp ((3 / 4 : ℝ) * (B_W.card : ℝ)) *
        Real.exp (-su3dStringTensionLB D β * (A_min : ℝ)) := by
  intro B_W
  have hL2 : ∀ α, 2 ≤ L α := fun α => by have := hL α; omega
  have hΔge12 : 12 ≤ plaqMaxDeg D := by unfold plaqMaxDeg; omega
  have hΔpos : (0 : ℝ) < (plaqMaxDeg D : ℝ) := by exact_mod_cast (by omega : 0 < plaqMaxDeg D)
  have heta0 : 0 ≤ su3dEta β := su3dEta_nonneg hβ
  have hkp : 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β ≤ 1 := by
    have h1 : 0 ≤ (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β :=
      mul_nonneg (mul_nonneg hΔpos.le (Real.exp_pos _).le) heta0
    nlinarith
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hZpow_pos : 0 < su3PlaqZ β ^ Fintype.card (PlaqD D L) := pow_pos hz_pos _
  have hnorm_eq :
      (∫ U : LinkConfigD D L, obs U * Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
        su3dPartitionZ (D := D) (L := L) β =
      ((∫ U : LinkConfigD D L, obs U *
          Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
          su3PlaqZ β ^ Fintype.card (PlaqD D L)) /
        ((∫ U : LinkConfigD D L,
          Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
          su3PlaqZ β ^ Fintype.card (PlaqD D L)) := by
    unfold su3dPartitionZ
    have h1 : ∀ U : LinkConfigD D L,
        obs U * Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) =
          Real.exp (β * (Fintype.card (PlaqD D L) : ℝ)) *
            (obs U * Real.exp (-wilsonActionD β U)) := fun U => by
      rw [Real.exp_add]; ring
    have h2 : ∀ U : LinkConfigD D L,
        Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) =
          Real.exp (β * (Fintype.card (PlaqD D L) : ℝ)) *
            Real.exp (-wilsonActionD β U) := fun U => by
      rw [Real.exp_add]; ring
    simp_rw [h1, h2, integral_const_mul]
    field_simp [(Real.exp_pos _).ne', hZpow_pos.ne']
  rw [hnorm_eq]
  have hexp_prod : ∀ U : LinkConfigD D L,
      obs U * Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) /
        su3PlaqZ β ^ Fintype.card (PlaqD D L) =
      ∑ P ∈ (Finset.univ : Finset (PlaqD D L)).powerset,
        obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) := fun U => by
    have hact : -wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ) =
        ∑ p : PlaqD D L, (β / 3) * (plaquetteD U p).mat.trace.re := by
      unfold wilsonActionD
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    have hdec : Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) /
        su3PlaqZ β ^ Fintype.card (PlaqD D L) =
        ∑ P ∈ (Finset.univ : Finset (PlaqD D L)).powerset,
          ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) := by
      rw [hact, Real.exp_sum, ← Finset.card_univ (α := PlaqD D L),
        ← Finset.prod_const (b := su3PlaqZ β) (s := Finset.univ), ← Finset.prod_div_distrib]
      have h1add : ∀ p : PlaqD D L,
          Real.exp ((β / 3) * (plaquetteD U p).mat.trace.re) / su3PlaqZ β =
            1 + su3dPlaqFluct β (plaquetteD U p) := fun p => by
        unfold su3dPlaqFluct su3HaarPlaqWeight; ring
      simp_rw [h1add, Finset.prod_one_add]
    rw [mul_div_assoc, hdec, Finset.mul_sum]
  have hint_P : ∀ P : Finset (PlaqD D L),
      Integrable (fun U : LinkConfigD D L =>
        obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) (linkHaarD D L) := fun P =>
    (hobs_cont.mul (continuous_finsetProd P fun p _ =>
      (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnum_sum :
      ((∫ U : LinkConfigD D L, obs U *
          Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
        su3PlaqZ β ^ Fintype.card (PlaqD D L)) =
      ∑ P ∈ (Finset.univ : Finset (PlaqD D L)).powerset,
        ∫ U : LinkConfigD D L,
          obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L := by
    rw [← integral_div, integral_congr_ae (ae_of_all _ fun U => hexp_prod U),
      integral_finsetSum _ fun P _ => hint_P P]
  let pinPart : Finset (PlaqD D L) → Finset (PlaqD D L) := fun P =>
    P.filter fun p => ∃ q ∈ compIn P p, q ∈ B_W
  have hdisj_in_out : ∀ P : Finset (PlaqD D L),
      Disjoint (E_W ∪ (pinPart P).biUnion plaqLinks) ((P \ pinPart P).biUnion plaqLinks) := by
    intro P
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_biUnion.mp he2 with ⟨p, hp_out, hep⟩
    rcases Finset.mem_sdiff.mp hp_out with ⟨hpP, hp_not⟩
    rcases Finset.mem_union.mp he1 with heW | heIn
    · apply hp_not
      refine Finset.mem_filter.mpr ⟨hpP, p, mem_compIn_iff.mpr ⟨hpP, .refl⟩, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨e, heW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep⟩⟩
    · rcases Finset.mem_biUnion.mp heIn with ⟨p₁, hp₁_in, hep₁⟩
      rcases Finset.mem_filter.mp hp₁_in with ⟨hp₁P, q, hqp₁, hqB⟩
      have hsh : plaqSharesLink p₁ p := ⟨e, Finset.mem_inter.mpr ⟨hep₁, hep⟩⟩
      have hp_comp : q ∈ compIn P p := by
        have h1 : Relation.ReflTransGen (restrictPlaqRel P) p₁ q := (mem_compIn_iff.mp hqp₁).2
        have hp_to_p1 : Relation.ReflTransGen (restrictPlaqRel P) p p₁ :=
          Relation.ReflTransGen.single ⟨hpP, hp₁P, plaqSharesLink_symm hsh⟩
        exact mem_compIn_iff.mpr ⟨(mem_compIn_iff.mp hqp₁).1, hp_to_p1.trans h1⟩
      exact hp_not (Finset.mem_filter.mpr ⟨hpP, q, hp_comp, hqB⟩)
  have hfact_P : ∀ P : Finset (PlaqD D L),
      (∫ U : LinkConfigD D L, obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) =
      (∫ U : LinkConfigD D L,
          obs U * ∏ p ∈ pinPart P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) *
        ∫ U : LinkConfigD D L,
          ∏ p ∈ P \ pinPart P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L := by
    intro P
    have hsplit_prod : ∀ U : LinkConfigD D L,
        obs U * (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) =
          (obs U * ∏ p ∈ pinPart P, su3dPlaqFluct β (plaquetteD U p)) *
            ∏ p ∈ P \ pinPart P, su3dPlaqFluct β (plaquetteD U p) := fun U => by
      have hsub := Finset.filter_subset (fun p => ∃ q ∈ compIn P p, q ∈ B_W) P
      rw [mul_assoc, ← Finset.prod_sdiff hsub, mul_comm (∏ p ∈ P \ pinPart P, _)]
    simp_rw [hsplit_prod]
    let E1 := E_W ∪ (pinPart P).biUnion plaqLinks
    refine integral_linkHaarD_mul_of_disjoint_support E1 _ _ ?_ ?_ ?_ ?_
    · exact hobs_cont.mul (continuous_finsetProd (pinPart P) fun p _ =>
        (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p))
    · exact continuous_finsetProd (P \ pinPart P) fun p _ =>
        (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p)
    · intro U V hUV
      rw [hobs_supp U V fun e he => hUV e (Finset.mem_union_left _ he)]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [plaquetteD_eq_of_links_eq fun e he =>
        hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))]
    · intro U V hUV
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [plaquetteD_eq_of_links_eq fun e he => ?_]
      exact hUV e (Finset.disjoint_right.mp (hdisj_in_out P) (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))
  let famIn : Finset (Finset (PlaqD D L)) :=
    (Finset.univ : Finset (Finset (PlaqD D L))).filter fun P => IsAnchoredAt P B_W
  let famOut : Finset (PlaqD D L) → Finset (Finset (PlaqD D L)) := fun P₁ =>
    (Finset.univ : Finset (Finset (PlaqD D L))).filter fun P₂ =>
      NoDanglingLinks P₂ ∧ Disjoint (P₂.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)
  have hsum_split :
      (∑ P ∈ (Finset.univ : Finset (PlaqD D L)).powerset,
        ∫ U : LinkConfigD D L, obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) =
      ∑ P₁ ∈ famIn,
        (∫ U : LinkConfigD D L,
            obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) *
          ∑ P₂ ∈ famOut P₁,
            ∫ U : LinkConfigD D L, ∏ p ∈ P₂, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L := by
    let powFiltered := (Finset.univ : Finset (PlaqD D L)).powerset.filter
      fun P => NoDanglingLinks (P \ pinPart P)
    have hdrop :
        (∑ P ∈ (Finset.univ : Finset (PlaqD D L)).powerset,
          ∫ U : LinkConfigD D L,
            obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) =
        ∑ P ∈ powFiltered,
          ∫ U : LinkConfigD D L,
            obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun P _ hPn => ?_
      have hnd : ¬ NoDanglingLinks (P \ pinPart P) := fun hc =>
        hPn (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hc⟩)
      rw [hfact_P P, su3d_integral_eq_zero_of_dangling hL2 β hnd, mul_zero]
    rw [hdrop]
    simp_rw [Finset.mul_sum]
    refine .trans ?_ (Finset.sum_sigma' (s := famIn) (t := famOut)
      (f := fun P₁ P₂ =>
        (∫ U : LinkConfigD D L,
            obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) *
          ∫ U : LinkConfigD D L, ∏ p ∈ P₂, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L)).symm
    refine Finset.sum_bij (fun P _ => ⟨pinPart P, P \ pinPart P⟩) ?_ ?_ ?_ ?_
    · intro P hP
      have hnd : NoDanglingLinks (P \ pinPart P) := (Finset.mem_filter.mp hP).2
      have hanc : IsAnchoredAt (pinPart P) B_W := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_hpP, q, hqp, hqB⟩
        rcases mem_compIn_iff.mp hqp with ⟨hqP, hconn⟩
        refine ⟨q, mem_compIn_iff.mpr ⟨Finset.mem_filter.mpr
          ⟨hqP, q, mem_compIn_iff.mpr ⟨hqP, .refl⟩, hqB⟩, ?_⟩, hqB⟩
        clear hqp
        have : ∀ {a : PlaqD D L}, Relation.ReflTransGen (restrictPlaqRel P) p a →
            Relation.ReflTransGen (restrictPlaqRel (pinPart P)) p a := by
          intro a hpa
          induction hpa with
          | refl => exact .refl
          | @tail x y hpx hxy ih =>
            have hx_in : x ∈ pinPart P := by
              have hxq : Relation.ReflTransGen (restrictPlaqRel P) x q :=
                (relP_symm hpx).trans hconn
              exact Finset.mem_filter.mpr ⟨hxy.1, q, mem_compIn_iff.mpr ⟨hqP, hxq⟩, hqB⟩
            have hy_in : y ∈ pinPart P := by
              have hyq : Relation.ReflTransGen (restrictPlaqRel P) y q :=
                (relP_symm (hpx.tail hxy)).trans hconn
              exact Finset.mem_filter.mpr ⟨hxy.2.1, q, mem_compIn_iff.mpr ⟨hqP, hyq⟩, hqB⟩
            exact ih.tail ⟨hx_in, hy_in, hxy.2.2⟩
        exact this hconn
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd, (hdisj_in_out P).symm⟩⟩
    · intro P₁ _ P₂ _ heq
      have hf1 : pinPart P₁ ∪ (P₁ \ pinPart P₁) = P₁ :=
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hf2 : pinPart P₂ ∪ (P₂ \ pinPart P₂) = P₂ :=
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have h1 : pinPart P₁ = pinPart P₂ := congrArg Sigma.fst heq
      have h2 : P₁ \ pinPart P₁ = P₂ \ pinPart P₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
      rw [← hf1, ← hf2, h2, h1]
    · intro ⟨P₁, P₂⟩ hmem
      rcases Finset.mem_sigma.mp hmem with ⟨h1, h2⟩
      have hanc : IsAnchoredAt P₁ B_W := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp h2).2 with ⟨hnd, hdisj⟩
      have hP12_disj : Disjoint P₁ P₂ := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.card_pos.mp (by rw [plaqLinks_card_eq_four hL2 p]; norm_num) with ⟨e, he⟩
        exact Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨p, hp2, he⟩)
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp1, he⟩))
      have hpin_eq : pinPart (P₁ ∪ P₂) = P₁ := by
        ext p
        simp only [pinPart, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hp1 | hp2, q, hqp, hqB⟩
          · exact hp1
          · exfalso
            have hconn := (mem_compIn_iff.mp hqp).2
            have hstay : ∀ {a : PlaqD D L},
                Relation.ReflTransGen (restrictPlaqRel (P₁ ∪ P₂)) p a → a ∈ P₂ := by
              intro a hpa
              induction hpa with
              | refl => exact hp2
              | @tail x y _ hxy hx2 =>
                rcases Finset.mem_union.mp hxy.2.1 with hy1 | hy2
                · exfalso
                  rcases hxy.2.2 with ⟨e, he⟩
                  rw [Finset.mem_inter] at he
                  exact Finset.disjoint_left.mp hdisj
                    (Finset.mem_biUnion.mpr ⟨x, hx2, he.1⟩)
                    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy1, he.2⟩))
                · exact hy2
            have hq2 := hstay hconn
            rcases Finset.mem_biUnion.mp hqB with ⟨e, heW, heq⟩
            rw [linkPlaqs, Finset.mem_filter] at heq
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_biUnion.mpr ⟨q, hq2, heq.2⟩) (Finset.mem_union_left _ heW)
        · intro hp1
          refine ⟨Or.inl hp1, ?_⟩
          rcases hanc p hp1 with ⟨q, hqp, hqB⟩
          refine ⟨q, mem_compIn_iff.mpr
            ⟨Finset.mem_union_left _ (mem_compIn_iff.mp hqp).1, ?_⟩, hqB⟩
          have hconn := (mem_compIn_iff.mp hqp).2
          clear hqp hqB
          induction hconn with
          | refl => exact .refl
          | tail _ h ih =>
            exact ih.tail ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
      have hsdiff_eq : (P₁ ∪ P₂) \ pinPart (P₁ ∪ P₂) = P₂ := by
        rw [hpin_eq, Finset.union_sdiff_cancel_left hP12_disj]
      refine ⟨P₁ ∪ P₂, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by rw [hsdiff_eq]; exact hnd⟩, ?_⟩
      exact Sigma.ext hpin_eq (heq_of_eq hsdiff_eq)
    · intro P _
      exact hfact_P P
  let Λ : Finset (ClosedPolymerD D L) := closedPolymers D L
  let w := su3dPolymerActivity (D := D) (L := L) β
  let a : ClosedPolymerD D L → ℝ := fun C => (1 / 2 : ℝ) * (C.1.card : ℝ)
  have ha_nn : ∀ C ∈ Λ, 0 ≤ a C := fun C _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hkp' : ∀ C ∈ Λ, ∑ Q ∈ Λ.filter (plaqPolyIncompat (D := D) (L := L) C),
      |w Q| * Real.exp (a Q) ≤ a C := su3d_kotecky_preiss hD hL hβ hkp
  have hΛ_pos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
    plaqPolyIncompat_refl w a Λ ha_nn hkp'
  have hZ_eq : (∫ U : LinkConfigD D L,
      Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
      su3PlaqZ β ^ Fintype.card (PlaqD D L) =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ :=
    su3d_partition_eq_polymerZ hL2 β
  have hfamOut_eq : ∀ P₁ : Finset (PlaqD D L),
      (∑ P₂ ∈ famOut P₁,
        ∫ U : LinkConfigD D L, ∏ p ∈ P₂, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) w
        (Λ.filter fun C => Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)) := by
    intro P₁
    let Allow : Finset (PlaqD D L) :=
      Finset.univ.filter fun p => Disjoint (plaqLinks p) (E_W ∪ P₁.biUnion plaqLinks)
    have hfam_eq : famOut P₁ = Allow.powerset.filter NoDanglingLinks := by
      ext P₂
      simp only [famOut, Allow, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset, Finset.subset_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, h1⟩
        exact Finset.disjoint_left.mpr fun e he heU =>
          Finset.disjoint_left.mp h2 (Finset.mem_biUnion.mpr ⟨p, hp, he⟩) heU
      · rintro ⟨h1, h2⟩
        refine ⟨h2, Finset.disjoint_left.mpr fun e he2 heU => ?_⟩
        rcases Finset.mem_biUnion.mp he2 with ⟨p, hpP, hep⟩
        exact Finset.disjoint_left.mp (h1 hpP) hep heU
    have hΛ_eq : (Λ.filter fun C =>
          Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)) =
        Λ.filter fun C => C.1 ⊆ Allow := by
      ext C
      simp only [Allow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff]
      constructor
      · rintro ⟨hCm, hdisj⟩
        refine ⟨hCm, fun p hp => ?_⟩
        exact Finset.disjoint_left.mpr fun e he heU =>
          Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨p, hp, he⟩) heU
      · rintro ⟨hCm, hsub⟩
        refine ⟨hCm, Finset.disjoint_left.mpr fun e heC heU => ?_⟩
        rcases Finset.mem_biUnion.mp heC with ⟨p, hpC, hep⟩
        have hdp : Disjoint (plaqLinks p) (E_W ∪ P₁.biUnion plaqLinks) := hsub hpC
        exact Finset.disjoint_left.mp hdp hep heU
    rw [hfam_eq, hΛ_eq]
    exact su3d_allow_sum_eq_polymerZ Allow β
  have hratio_bd : ∀ P₁ : Finset (PlaqD D L),
      polymerZ (plaqPolyIncompat (D := D) (L := L)) w
          (Λ.filter fun C => Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)) /
        polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ ≤
      Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ) + (1 / 2 : ℝ) * (P₁.card : ℝ)) := by
    intro P₁
    let Λ₁ := Λ.filter fun C => Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)
    have hsub₁ : Λ₁ ⊆ Λ := Finset.filter_subset _ _
    have ha₁ : ∀ C ∈ Λ₁, 0 ≤ a C := fun C hC => ha_nn C (hsub₁ hC)
    have hkp₁ : ∀ C ∈ Λ₁, ∑ Q ∈ Λ₁.filter (plaqPolyIncompat (D := D) (L := L) C),
        |w Q| * Real.exp (a Q) ≤ a C := fun C hC =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub₁)
        fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hkp' C (hsub₁ hC))
    have hΛ₁_pos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
      plaqPolyIncompat_refl w a Λ₁ ha₁ hkp₁
    have hlog := polymerZ_ratio_bound (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
      plaqPolyIncompat_refl w a Λ₁ Λ hsub₁ ha_nn hkp'
    have hlog_le : Real.log (polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₁ /
          polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ) ≤
        ∑ C ∈ Λ \ Λ₁, |w C| * Real.exp (a C) := by
      have hinv : Real.log (polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₁ /
            polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ) =
          -Real.log (polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ /
            polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₁) := by
        rw [Real.log_div hΛ₁_pos.ne' hΛ_pos.ne', Real.log_div hΛ_pos.ne' hΛ₁_pos.ne']
        ring
      rw [hinv]
      exact (neg_le_abs _).trans hlog
    have hdiff_sub : Λ \ Λ₁ ⊆
        (Λ.filter fun C => ∃ p ∈ C.1, p ∈ B_W) ∪
          (Λ.filter fun C => ∃ p ∈ P₁, ∃ r ∈ C.1, plaqSharesLink p r) := by
      intro C hC
      rcases Finset.mem_sdiff.mp hC with ⟨hCm, hCn⟩
      have hndisj : ¬ Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks) := fun h =>
        hCn (Finset.mem_filter.mpr ⟨hCm, h⟩)
      rw [Finset.disjoint_left] at hndisj
      push Not at hndisj
      rcases hndisj with ⟨e, heC, heU⟩
      rcases Finset.mem_biUnion.mp heC with ⟨r, hrC, her⟩
      rcases Finset.mem_union.mp heU with heW | heP
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hCm, r, hrC, ?_⟩)
        exact Finset.mem_biUnion.mpr ⟨e, heW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, her⟩⟩
      · rcases Finset.mem_biUnion.mp heP with ⟨p, hpP, hep⟩
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hCm, p, hpP, r, hrC, ⟨e, Finset.mem_inter.mpr ⟨hep, her⟩⟩⟩)
    let qKP : ℝ := su3dEta β * Real.exp (1 / 2)
    have hqKP0 : 0 ≤ qKP := mul_nonneg heta0 (Real.exp_pos _).le
    have hqKP_cond : 5 * (plaqMaxDeg D : ℝ) * qKP ≤ 1 := by dsimp [qKP]; linarith
    have hterm_le : ∀ C : ClosedPolymerD D L, |w C| * Real.exp (a C) ≤ qKP ^ C.1.card := fun C => by
      have hexp : Real.exp (a C) = Real.exp (1 / 2) ^ C.1.card := by
        dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp, mul_pow]
      exact mul_le_mul_of_nonneg_right (abs_su3dPolymerActivity_le hβ C)
        (pow_nonneg (Real.exp_pos _).le _)
    have hB_bd : ∑ C ∈ Λ.filter (fun C => ∃ p ∈ C.1, p ∈ B_W), qKP ^ C.1.card ≤
        (1 / 2 : ℝ) * (B_W.card : ℝ) := by
      have h1 := boundary_closed_polymers_sum_le hD hL B_W qKP hqKP0 hqKP_cond
      have h2 : (1024 / 625 : ℝ) * qKP ≤ 1 / 2 := by
        have h3 : qKP ≤ 1 / 60 := by
          have : (60 : ℝ) ≤ 5 * (plaqMaxDeg D : ℝ) := by
            have : (12 : ℝ) ≤ (plaqMaxDeg D : ℝ) := by exact_mod_cast hΔge12
            linarith
          nlinarith [hqKP0, hqKP_cond]
        linarith
      exact h1.trans (by
        rw [mul_comm (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hP_bd : ∑ C ∈ Λ.filter (fun C => ∃ p ∈ P₁, ∃ r ∈ C.1, plaqSharesLink p r),
        qKP ^ C.1.card ≤ (1 / 2 : ℝ) * (P₁.card : ℝ) :=
      link_neighborhood_polymers_sum_le hD hL P₁ qKP hqKP0 hqKP_cond
    have hsum_diff : ∑ C ∈ Λ \ Λ₁, |w C| * Real.exp (a C) ≤
        (1 / 2 : ℝ) * (B_W.card : ℝ) + (1 / 2 : ℝ) * (P₁.card : ℝ) := by
      calc
        ∑ C ∈ Λ \ Λ₁, |w C| * Real.exp (a C)
            ≤ ∑ C ∈ Λ \ Λ₁, qKP ^ C.1.card := Finset.sum_le_sum fun C _ => hterm_le C
        _ ≤ ∑ C ∈ (Λ.filter fun C => ∃ p ∈ C.1, p ∈ B_W) ∪
              (Λ.filter fun C => ∃ p ∈ P₁, ∃ r ∈ C.1, plaqSharesLink p r), qKP ^ C.1.card :=
              Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub fun _ _ _ => pow_nonneg hqKP0 _
        _ ≤ (∑ C ∈ Λ.filter fun C => ∃ p ∈ C.1, p ∈ B_W, qKP ^ C.1.card) +
              ∑ C ∈ Λ.filter fun C => ∃ p ∈ P₁, ∃ r ∈ C.1, plaqSharesLink p r,
                qKP ^ C.1.card := by
              let S₁ := Λ.filter fun C => ∃ p ∈ C.1, p ∈ B_W
              let S₂ := Λ.filter fun C => ∃ p ∈ P₁, ∃ r ∈ C.1, plaqSharesLink p r
              calc
                ∑ C ∈ S₁ ∪ S₂, qKP ^ C.1.card
                    ≤ ∑ C ∈ S₁ ∪ S₂,
                        ((if C ∈ S₁ then qKP ^ C.1.card else 0) +
                          if C ∈ S₂ then qKP ^ C.1.card else 0) := by
                      refine Finset.sum_le_sum fun C hC => ?_
                      rcases Finset.mem_union.mp hC with h1 | h2
                      · simp only [h1, ↓reduceIte]
                        by_cases h2' : C ∈ S₂ <;> simp only [h2', ↓reduceIte]
                        · exact le_add_of_nonneg_right (pow_nonneg hqKP0 _)
                        · exact (add_zero _).ge
                      · simp only [h2, ↓reduceIte]
                        by_cases h1' : C ∈ S₁ <;> simp only [h1', ↓reduceIte]
                        · exact le_add_of_nonneg_left (pow_nonneg hqKP0 _)
                        · exact (zero_add _).ge
                _ = (∑ C ∈ S₁, qKP ^ C.1.card) + ∑ C ∈ S₂, qKP ^ C.1.card := by
                      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
                        Finset.inter_eq_right.mpr Finset.subset_union_left,
                        Finset.inter_eq_right.mpr Finset.subset_union_right]
        _ ≤ (1 / 2 : ℝ) * (B_W.card : ℝ) + (1 / 2 : ℝ) * (P₁.card : ℝ) := add_le_add hB_bd hP_bd
    rw [← Real.exp_log (div_pos hΛ₁_pos hΛ_pos)]
    exact Real.exp_le_exp.mpr (hlog_le.trans hsum_diff)
  have h_in_abs : ∀ P₁ : Finset (PlaqD D L),
      |∫ U : LinkConfigD D L, obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L| ≤
        if A_min ≤ P₁.card then su3dEta β ^ P₁.card else 0 := by
    intro P₁
    by_cases hA : A_min ≤ P₁.card
    · simp only [hA, ↓reduceIte]
      have hint : Integrable (fun U : LinkConfigD D L =>
          obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p)) (linkHaarD D L) := hint_P P₁
      have h1 : |∫ U : LinkConfigD D L,
            obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L| ≤
          ∫ U : LinkConfigD D L,
            |obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p)| ∂linkHaarD D L := by
        calc
          _ = ‖∫ U : LinkConfigD D L,
                obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ U : LinkConfigD D L,
                ‖obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p)‖ ∂linkHaarD D L :=
              norm_integral_le_integral_norm _
          _ = ∫ U : LinkConfigD D L,
                |obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p)| ∂linkHaarD D L := by
              simp_rw [Real.norm_eq_abs]
      have hpt : ∀ U : LinkConfigD D L,
          |obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p)| ≤ su3dEta β ^ P₁.card := fun U => by
        rw [abs_mul, Finset.abs_prod]
        calc
          |obs U| * ∏ p ∈ P₁, |su3dPlaqFluct β (plaquetteD U p)|
              ≤ 1 * ∏ p ∈ P₁, su3dEta β :=
                mul_le_mul (hobs_le U)
                  (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                    fun p _ => abs_su3dPlaqFluct_le hβ _)
                  (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
          _ = su3dEta β ^ P₁.card := by simp
      exact h1.trans ((integral_mono hint.abs (integrable_const _) hpt).trans_eq (by simp))
    · simp only [hA, ↓reduceIte]
      have hz : (∫ U : LinkConfigD D L,
          obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) = 0 := by
        by_contra hne0
        exact hA (hmin_area P₁ hne0)
      rw [hz, abs_zero]
  let u : ℝ := 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β
  let q₀ : ℝ := 1 / (8 * (plaqMaxDeg D : ℝ))
  have hu0 : 0 ≤ u := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΔpos.le)
    (Real.exp_pos _).le) heta0
  have hq₀0 : 0 ≤ q₀ := by positivity
  have hu_pow : u ^ A_min ≤ Real.exp (-su3dStringTensionLB D β * (A_min : ℝ)) := by
    by_cases hu_pos : 0 < u
    · unfold su3dStringTensionLB
      change u ^ A_min ≤ Real.exp (- -Real.log u * (A_min : ℝ))
      rw [neg_neg, ← Real.rpow_natCast u A_min, Real.rpow_def_of_pos hu_pos, mul_comm]
    · have hu_eq0 : u = 0 := le_antisymm (not_lt.mp hu_pos) hu0
      have hstr : su3dStringTensionLB D β = 0 := by
        unfold su3dStringTensionLB
        change -Real.log u = 0
        rw [hu_eq0, Real.log_zero, neg_zero]
      rw [hu_eq0, hstr, neg_zero, zero_mul, Real.exp_zero]
      rcases Nat.eq_zero_or_pos A_min with rfl | hApos
      · simp
      · rw [zero_pow hApos.ne']; norm_num
  have hdeg4 : 4 * (plaqMaxDeg D : ℝ) * q₀ = 1 / 2 := by
    dsimp [q₀]; field_simp [hΔpos.ne']; ring
  have hdeg_lt : 4 * (plaqMaxDeg D : ℝ) * q₀ < 1 := by linarith
  have hfam_sum_bd :
      ∑ P₁ ∈ famIn, q₀ ^ P₁.card ≤ Real.exp ((1 / (4 * (plaqMaxDeg D : ℝ))) * (B_W.card : ℝ)) := by
    have hs := sum_anchored_le_prod_conn hD hL B_W q₀ hq₀0 hdeg_lt
    have hq_sim : q₀ / (1 - 4 * (plaqMaxDeg D : ℝ) * q₀) = 1 / (4 * (plaqMaxDeg D : ℝ)) := by
      rw [hdeg4]; dsimp [q₀]; field_simp [hΔpos.ne']; ring
    rw [hq_sim] at hs
    have hprod_le : ∏ _r ∈ B_W, (1 + 1 / (4 * (plaqMaxDeg D : ℝ))) ≤
        Real.exp ((1 / (4 * (plaqMaxDeg D : ℝ))) * (B_W.card : ℝ)) := by
      rw [Finset.prod_const]
      calc
        (1 + 1 / (4 * (plaqMaxDeg D : ℝ))) ^ B_W.card
            ≤ Real.exp (1 / (4 * (plaqMaxDeg D : ℝ))) ^ B_W.card :=
              pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
        _ = Real.exp ((B_W.card : ℝ) * (1 / (4 * (plaqMaxDeg D : ℝ)))) := by
              rw [← Real.exp_nat_mul]
        _ = Real.exp ((1 / (4 * (plaqMaxDeg D : ℝ))) * (B_W.card : ℝ)) := by ring_nf
    exact hs.trans hprod_le
  rw [hnum_sum, hsum_split, hZ_eq, abs_div, abs_of_pos hΛ_pos]
  calc
    |∑ P₁ ∈ famIn,
        ((∫ U : LinkConfigD D L,
            obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) *
          ∑ P₂ ∈ famOut P₁,
            ∫ U : LinkConfigD D L, ∏ p ∈ P₂, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L)| /
        polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ
        = |∑ P₁ ∈ famIn,
            (∫ U : LinkConfigD D L,
                obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) *
              (polymerZ (plaqPolyIncompat (D := D) (L := L)) w
                  (Λ.filter fun C =>
                    Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)) /
                polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ)| := by
          nth_rw 1 [← abs_of_pos hΛ_pos]
          rw [← abs_div]
          congr 1
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun P₁ _ => ?_
          rw [hfamOut_eq P₁, mul_div_assoc]
    _ ≤ ∑ P₁ ∈ famIn,
          |(∫ U : LinkConfigD D L,
              obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) *
            (polymerZ (plaqPolyIncompat (D := D) (L := L)) w
                (Λ.filter fun C => Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)) /
              polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ P₁ ∈ famIn,
          (Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ)) *
              Real.exp (-su3dStringTensionLB D β * (A_min : ℝ))) *
            q₀ ^ P₁.card := by
          refine Finset.sum_le_sum fun P₁ _ => ?_
          rw [abs_mul]
          have hrat : |polymerZ (plaqPolyIncompat (D := D) (L := L)) w
                (Λ.filter fun C => Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)) /
              polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ| ≤
              Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ) + (1 / 2 : ℝ) * (P₁.card : ℝ)) := by
            let Λ₁ := Λ.filter fun C =>
              Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)
            have hsub₁ : Λ₁ ⊆ Λ := Finset.filter_subset _ _
            have hΛ₁_pos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L))
              plaqPolyIncompat_symm plaqPolyIncompat_refl w a Λ₁
              (fun C hC => ha_nn C (hsub₁ hC))
              (fun C hC => (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset_filter _ hsub₁)
                fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
                (hkp' C (hsub₁ hC)))
            rw [abs_of_pos (div_pos hΛ₁_pos hΛ_pos)]
            exact hratio_bd P₁
          by_cases hA : A_min ≤ P₁.card
          · have h1 := h_in_abs P₁
            simp only [hA, ↓reduceIte] at h1
            calc
              |∫ U : LinkConfigD D L,
                  obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L| *
                |polymerZ (plaqPolyIncompat (D := D) (L := L)) w
                    (Λ.filter fun C =>
                      Disjoint (C.1.biUnion plaqLinks) (E_W ∪ P₁.biUnion plaqLinks)) /
                  polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ|
                  ≤ su3dEta β ^ P₁.card *
                      Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ) + (1 / 2 : ℝ) * (P₁.card : ℝ)) :=
                    mul_le_mul h1 hrat (abs_nonneg _) (pow_nonneg heta0 _)
              _ = Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ)) *
                    ((Real.exp (1 / 2) * su3dEta β) ^ P₁.card) := by
                    rw [Real.exp_add, mul_pow]
                    have hexp_p : Real.exp ((1 / 2 : ℝ) * (P₁.card : ℝ)) =
                        Real.exp (1 / 2) ^ P₁.card := by
                      rw [← Real.exp_nat_mul]; congr 1; ring
                    rw [hexp_p]; ring
              _ = Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ)) * (u ^ P₁.card * q₀ ^ P₁.card) := by
                    rw [← mul_pow]
                    congr 2
                    dsimp [u, q₀]
                    field_simp [hΔpos.ne']
              _ ≤ Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ)) * (u ^ A_min * q₀ ^ P₁.card) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
                      (pow_nonneg hq₀0 _)) (Real.exp_pos _).le
                    exact pow_le_pow_of_le_one hu0 hstrong.le hA
              _ ≤ (Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ)) *
                    Real.exp (-su3dStringTensionLB D β * (A_min : ℝ))) * q₀ ^ P₁.card := by
                    rw [mul_assoc]
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_pow
                      (pow_nonneg hq₀0 _)) (Real.exp_pos _).le
          · have h1 := h_in_abs P₁
            simp only [hA, ↓reduceIte] at h1
            have hz0 : |∫ U : LinkConfigD D L,
                obs U * ∏ p ∈ P₁, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L| = 0 :=
              le_antisymm h1 (abs_nonneg _)
            rw [hz0, zero_mul]
            exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (pow_nonneg hq₀0 _)
    _ = (Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ)) *
          Real.exp (-su3dStringTensionLB D β * (A_min : ℝ))) * ∑ P₁ ∈ famIn, q₀ ^ P₁.card := by
          rw [← Finset.mul_sum]
    _ ≤ (Real.exp ((1 / 2 : ℝ) * (B_W.card : ℝ)) *
          Real.exp (-su3dStringTensionLB D β * (A_min : ℝ))) *
          Real.exp ((1 / (4 * (plaqMaxDeg D : ℝ))) * (B_W.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hfam_sum_bd
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ ≤ Real.exp ((3 / 4 : ℝ) * (B_W.card : ℝ)) *
          Real.exp (-su3dStringTensionLB D β * (A_min : ℝ)) := by
          rw [mul_right_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          have h14 : (1 / (4 * (plaqMaxDeg D : ℝ))) ≤ (1 / 4 : ℝ) := by
            have : (12 : ℝ) ≤ (plaqMaxDeg D : ℝ) := by exact_mod_cast hΔge12
            rw [div_le_iff₀ (by linarith)]
            linarith
          nlinarith [show (0 : ℝ) ≤ (B_W.card : ℝ) from Nat.cast_nonneg _]

/-! ### Wilson-Loop and Polyakov-Loop Area Laws (`thm:su3d-area-law`) -/

open scoped Classical in
/-- Link support set of the planar `R × T` Wilson loop `rectWilsonLoopD hD x₀ R T`. -/
noncomputable def rectWilsonLoopLinks {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L)
    (R T : ℕ) : Finset (LinkD D L) :=
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  ((Finset.range R).image fun j => (shiftSite x₀ d1 j, d1)) ∪
    ((Finset.range T).image fun i => (shiftSite (shiftSite x₀ d1 R) d0 i, d0)) ∪
    ((Finset.range R).image fun j => (shiftSite (shiftSite x₀ d0 T) d1 j, d1)) ∪
    ((Finset.range T).image fun i => (shiftSite x₀ d0 i, d0))

open scoped Classical in
theorem rectWilsonLoopLinks_card_le {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L)
    (R T : ℕ) : (rectWilsonLoopLinks hD x₀ R T).card ≤ 2 * (R + T) := by
  unfold rectWilsonLoopLinks
  dsimp only
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  have h1 := Finset.card_union_le
    (((Finset.range R).image fun j => (shiftSite x₀ d1 j, d1)) ∪
      ((Finset.range T).image fun i => (shiftSite (shiftSite x₀ d1 R) d0 i, d0)) ∪
      ((Finset.range R).image fun j => (shiftSite (shiftSite x₀ d0 T) d1 j, d1)))
    ((Finset.range T).image fun i => (shiftSite x₀ d0 i, d0))
  have h2 := Finset.card_union_le
    (((Finset.range R).image fun j => (shiftSite x₀ d1 j, d1)) ∪
      ((Finset.range T).image fun i => (shiftSite (shiftSite x₀ d1 R) d0 i, d0)))
    ((Finset.range R).image fun j => (shiftSite (shiftSite x₀ d0 T) d1 j, d1))
  have h3 := Finset.card_union_le
    ((Finset.range R).image fun j => (shiftSite x₀ d1 j, d1))
    ((Finset.range T).image fun i => (shiftSite (shiftSite x₀ d1 R) d0 i, d0))
  have hr1 : ((Finset.range R).image fun j => (shiftSite x₀ d1 j, d1)).card ≤ R :=
    Finset.card_image_le.trans (by simp)
  have ht1 : ((Finset.range T).image fun i =>
      (shiftSite (shiftSite x₀ d1 R) d0 i, d0)).card ≤ T :=
    Finset.card_image_le.trans (by simp)
  have hr2 : ((Finset.range R).image fun j =>
      (shiftSite (shiftSite x₀ d0 T) d1 j, d1)).card ≤ R :=
    Finset.card_image_le.trans (by simp)
  have ht2 : ((Finset.range T).image fun i => (shiftSite x₀ d0 i, d0)).card ≤ T :=
    Finset.card_image_le.trans (by simp)
  linarith

open scoped Classical in
theorem rectWilsonLoopD_eq_of_links_eq {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L)
    (R T : ℕ) {U V : LinkConfigD D L}
    (hUV : ∀ e ∈ rectWilsonLoopLinks hD x₀ R T, U e = V e) :
    rectWilsonLoopD hD x₀ R T U = rectWilsonLoopD hD x₀ R T V := by
  have hl : ∀ (x : SiteD D L) (μ : Fin D) (k : ℕ),
      (∀ i : Fin k, U (shiftSite x μ i.1, μ) = V (shiftSite x μ i.1, μ)) →
      lineHolonomyD U x μ k = lineHolonomyD V x μ k := fun x μ k hk => by
    unfold lineHolonomyD
    exact congrArg List.prod (congrArg List.ofFn (funext hk))
  unfold rectWilsonLoopLinks at hUV
  unfold rectWilsonLoopD
  dsimp only at hUV ⊢
  have h1 := hl x₀ ⟨1, by omega⟩ R fun i => hUV _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩))))
  have h2 := hl (shiftSite x₀ ⟨1, by omega⟩ R) ⟨0, by omega⟩ T fun i => hUV _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩))))
  have h3 := hl (shiftSite x₀ ⟨0, by omega⟩ T) ⟨1, by omega⟩ R fun i => hUV _
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩)))
  have h4 := hl x₀ ⟨0, by omega⟩ T fun i => hUV _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩))
  rw [h1, h2, h3, h4]

/-- Strong-coupling `SU(3)` Wilson-loop area law (`D ≥ 3`, `L α ≥ 3`): for any `R × T`
rectangular loop with `R ≤ L₁`, `2 T ≤ L₀` and `8 · Δ_D · exp(1/2) · η(β) < 1`,
`|⟨(1/3) Re Tr W(R,T)⟩_β| ≤ exp(3 D (R + T)) * exp(-su3dStringTensionLB D β * (R * T))`. -/
theorem su3d_wilson_loop_area_law {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D) (hL : ∀ α, 3 ≤ L α)
    (x₀ : SiteD D L) (R T : ℕ) (hR : R ≤ L ⟨1, by omega⟩) (hT : 2 * T ≤ L ⟨0, by omega⟩)
    {β : ℝ} (hβ : 0 ≤ β)
    (hstrong : 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1) :
    |(∫ U : LinkConfigD D L,
        (1 / 3 : ℝ) * (rectWilsonLoopD (by omega) x₀ R T U).mat.trace.re *
          Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
        su3dPartitionZ (D := D) (L := L) β| ≤
      Real.exp (3 * (D : ℝ) * ((R + T : ℕ) : ℝ)) *
        Real.exp (-su3dStringTensionLB D β * ((R * T : ℕ) : ℝ)) := by
  have hD2 : 2 ≤ D := by omega
  let obs : LinkConfigD D L → ℝ := fun U =>
    (1 / 3 : ℝ) * (rectWilsonLoopD hD2 x₀ R T U).mat.trace.re
  have hobs_cont : Continuous obs := by
    unfold obs rectWilsonLoopD
    exact continuous_const.mul (Complex.continuous_re.comp (SU3.continuous_trace.comp
      ((((continuous_lineHolonomyD x₀ _ R).mul (continuous_lineHolonomyD _ _ T)).mul
        (continuous_inv.comp (continuous_lineHolonomyD _ _ R))).mul
        (continuous_inv.comp (continuous_lineHolonomyD x₀ _ T)))))
  have hobs_le : ∀ U : LinkConfigD D L, |obs U| ≤ 1 := fun U => by
    dsimp [obs]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith [(rectWilsonLoopD hD2 x₀ R T U).abs_trace_re_le_three_d]
  have hobs_supp : ∀ U V : LinkConfigD D L,
      (∀ e ∈ rectWilsonLoopLinks hD2 x₀ R T, U e = V e) → obs U = obs V := fun U V h => by
    dsimp [obs]
    rw [rectWilsonLoopD_eq_of_links_eq hD2 x₀ R T h]
  have hmin : ∀ P : Finset (PlaqD D L),
      (∫ U : LinkConfigD D L,
        obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) ≠ 0 →
      R * T ≤ P.card := fun P hne => by
    refine su3d_wilson_loop_minimal_area hD2 x₀ R T hR hT β P fun hzero => hne ?_
    have heq : (fun U : LinkConfigD D L => obs U * ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) =
        fun U => (1 / 3 : ℝ) * ((rectWilsonLoopD hD2 x₀ R T U).mat.trace.re *
          ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) := funext fun U => by dsimp [obs]; ring
    rw [heq, integral_const_mul, hzero, mul_zero]
  have hcore := su3d_obs_area_law_core hD hL (rectWilsonLoopLinks hD2 x₀ R T) obs hobs_cont
    hobs_le hobs_supp hβ hstrong (R * T) hmin
  let B_W := (rectWilsonLoopLinks hD2 x₀ R T).biUnion linkPlaqs
  have hB_card : B_W.card ≤ 4 * (D - 1) * (R + T) := by
    have hc1 : B_W.card ≤ ∑ _e ∈ rectWilsonLoopLinks hD2 x₀ R T, 2 * (D - 1) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => linkPlaqs_card_le e)
    have hc2 : ∑ _e ∈ rectWilsonLoopLinks hD2 x₀ R T, 2 * (D - 1) =
        (rectWilsonLoopLinks hD2 x₀ R T).card * (2 * (D - 1)) := by simp
    have hc3 := rectWilsonLoopLinks_card_le hD2 x₀ R T
    calc
      B_W.card ≤ (rectWilsonLoopLinks hD2 x₀ R T).card * (2 * (D - 1)) := hc1.trans_eq hc2
      _ ≤ 2 * (R + T) * (2 * (D - 1)) := Nat.mul_le_mul_right _ hc3
      _ = 4 * (D - 1) * (R + T) := by ring
  have hperim : (3 / 4 : ℝ) * (B_W.card : ℝ) ≤ 3 * (D : ℝ) * ((R + T : ℕ) : ℝ) := by
    have hBr : (B_W.card : ℝ) ≤ 4 * ((D : ℝ) - 1) * ((R + T : ℕ) : ℝ) := by
      have : (B_W.card : ℝ) ≤ ((4 * (D - 1) * (R + T) : ℕ) : ℝ) := by exact_mod_cast hB_card
      push_cast [show 1 ≤ D by omega] at this
      simpa [Nat.cast_add] using this
    nlinarith [show (0 : ℝ) ≤ ((R + T : ℕ) : ℝ) from Nat.cast_nonneg _]
  exact hcore.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hperim)
    (Real.exp_pos _).le)

/-- Creutz effective-string-tension lower bound from `su3d_wilson_loop_area_law`: for `0 < R`,
`0 < T`, and non-vanishing Wilson loop expectation `W_exp`,
`su3dStringTensionLB D β - 3 D (R + T) / (R T) ≤ -log |W_exp| / (R T)`. -/
theorem su3d_effective_string_tension_lower_bound {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D)
    (hL : ∀ α, 3 ≤ L α) (x₀ : SiteD D L) {R T : ℕ} (hR0 : 0 < R) (hT0 : 0 < T)
    (hR : R ≤ L ⟨1, by omega⟩) (hT : 2 * T ≤ L ⟨0, by omega⟩)
    {β : ℝ} (hβ : 0 ≤ β)
    (hstrong : 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1)
    (hne : (∫ U : LinkConfigD D L,
        (1 / 3 : ℝ) * (rectWilsonLoopD (by omega) x₀ R T U).mat.trace.re *
          Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
        su3dPartitionZ (D := D) (L := L) β ≠ 0) :
    let W_exp := (∫ U : LinkConfigD D L,
        (1 / 3 : ℝ) * (rectWilsonLoopD (by omega) x₀ R T U).mat.trace.re *
          Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
        su3dPartitionZ (D := D) (L := L) β
    su3dStringTensionLB D β -
        3 * (D : ℝ) * ((R + T : ℕ) : ℝ) / ((R * T : ℕ) : ℝ) ≤
      -Real.log |W_exp| / ((R * T : ℕ) : ℝ) := by
  intro W_exp
  have harea := su3d_wilson_loop_area_law hD hL x₀ R T hR hT hβ hstrong
  have hpos : 0 < |W_exp| := abs_pos.mpr hne
  have hlog : Real.log |W_exp| ≤
      3 * (D : ℝ) * ((R + T : ℕ) : ℝ) - su3dStringTensionLB D β * ((R * T : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hpos harea
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
    linarith
  have hRT : (0 : ℝ) < ((R * T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hR0 hT0)
  rw [le_div_iff₀ hRT, sub_mul, div_mul_cancel₀ _ hRT.ne']
  linarith

open scoped Classical in
/-- Link support set of the Polyakov-loop two-point correlator at separation `R` along `e₁`. -/
noncomputable def polyakovCorrLinks {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L)
    (R : ℕ) : Finset (LinkD D L) :=
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  ((Finset.range (L d0)).image fun i => (shiftSite x₀ d0 i, d0)) ∪
    ((Finset.range (L d0)).image fun i => (shiftSite (shiftSite x₀ d1 R) d0 i, d0))

/-- Normalized real Polyakov-loop two-point correlator observable. -/
noncomputable def polyakovCorrObs {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L)
    (R : ℕ) (U : LinkConfigD D L) : ℝ :=
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  (1 / 9 : ℝ) * ((polyakovD x₀ d0 U).mat.trace *
    star ((polyakovD (shiftSite x₀ d1 R) d0 U).mat.trace)).re

/-- Strong-coupling `SU(3)` Polyakov-loop correlator area law (`D ≥ 3`, `L α ≥ 3`): for `2 R ≤ L₁`
and `8 · Δ_D · exp(1/2) · η(β) < 1`, the normalized two-point correlator decays as
`exp(-su3dStringTensionLB D β * (R * L₀))` up to the temporal perimeter factor `exp(3 D L₀)`. -/
theorem su3d_polyakov_correlator_area_law {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D)
    (hL : ∀ α, 3 ≤ L α) (x₀ : SiteD D L) (R : ℕ) (hR : 2 * R ≤ L ⟨1, by omega⟩)
    {β : ℝ} (hβ : 0 ≤ β)
    (hstrong : 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1) :
    |(∫ U : LinkConfigD D L,
        polyakovCorrObs (by omega) x₀ R U * Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
        su3dPartitionZ (D := D) (L := L) β| ≤
      Real.exp (3 * (D : ℝ) * (L ⟨0, by omega⟩ : ℝ)) *
        Real.exp (-su3dStringTensionLB D β * ((R * L ⟨0, by omega⟩ : ℕ) : ℝ)) := by
  have hD2 : 2 ≤ D := by omega
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  have hobs_cont : Continuous (polyakovCorrObs (L := L) hD2 x₀ R) := by
    unfold polyakovCorrObs polyakovD
    exact continuous_const.mul (Complex.continuous_re.comp
      ((SU3.continuous_trace.comp (continuous_lineHolonomyD x₀ d0 (L d0))).mul
        (continuous_star.comp (SU3.continuous_trace.comp
          (continuous_lineHolonomyD (shiftSite x₀ d1 R) d0 (L d0))))))
  have hobs_le : ∀ U : LinkConfigD D L, |polyakovCorrObs hD2 x₀ R U| ≤ 1 := fun U => by
    unfold polyakovCorrObs
    dsimp only
    have hnorm : ‖((polyakovD x₀ d0 U).mat.trace *
        star (polyakovD (shiftSite x₀ d1 R) d0 U).mat.trace)‖ ≤ 9 := by
      rw [norm_mul, norm_star]
      have h1 := (polyakovD x₀ d0 U).norm_trace_le_three
      have h2 := (polyakovD (shiftSite x₀ d1 R) d0 U).norm_trace_le_three
      nlinarith [norm_nonneg (polyakovD x₀ d0 U).mat.trace,
        norm_nonneg (polyakovD (shiftSite x₀ d1 R) d0 U).mat.trace]
    have hre : |((polyakovD x₀ d0 U).mat.trace *
        star (polyakovD (shiftSite x₀ d1 R) d0 U).mat.trace).re| ≤ 9 :=
      (Complex.abs_re_le_norm _).trans hnorm
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)]
    linarith
  have hobs_supp : ∀ U V : LinkConfigD D L,
      (∀ e ∈ polyakovCorrLinks hD2 x₀ R, U e = V e) →
      polyakovCorrObs hD2 x₀ R U = polyakovCorrObs hD2 x₀ R V := fun U V hUV => by
    have hl : ∀ x : SiteD D L,
        (∀ i : Fin (L d0), U (shiftSite x d0 i.1, d0) = V (shiftSite x d0 i.1, d0)) →
        polyakovD x d0 U = polyakovD x d0 V := fun x hx => by
      unfold polyakovD lineHolonomyD
      exact congrArg List.prod (congrArg List.ofFn (funext hx))
    unfold polyakovCorrLinks at hUV
    unfold polyakovCorrObs
    dsimp only at hUV ⊢
    have hp1 := hl x₀ fun i => hUV _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩))
    have hp2 := hl (shiftSite x₀ d1 R) fun i => hUV _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩))
    rw [hp1, hp2]
  have hmin : ∀ P : Finset (PlaqD D L),
      (∫ U : LinkConfigD D L, polyakovCorrObs hD2 x₀ R U *
        ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) ∂linkHaarD D L) ≠ 0 →
      R * L d0 ≤ P.card := fun P hne => by
    refine su3d_polyakov_minimal_area hD2 x₀ R hR β P fun hzero => hne ?_
    have heq : (fun U : LinkConfigD D L => polyakovCorrObs hD2 x₀ R U *
          ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) =
        fun U => (1 / 9 : ℝ) * (((polyakovD x₀ d0 U).mat.trace *
            star (polyakovD (shiftSite x₀ d1 R) d0 U).mat.trace).re *
          ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) := funext fun U => by
      unfold polyakovCorrObs; dsimp only; ring
    rw [heq, integral_const_mul, hzero, mul_zero]
  have hcore := su3d_obs_area_law_core hD hL (polyakovCorrLinks hD2 x₀ R)
    (polyakovCorrObs hD2 x₀ R) hobs_cont hobs_le hobs_supp hβ hstrong (R * L d0) hmin
  let B_P := (polyakovCorrLinks hD2 x₀ R).biUnion linkPlaqs
  have hE_card : (polyakovCorrLinks hD2 x₀ R).card ≤ 2 * L d0 := by
    unfold polyakovCorrLinks
    dsimp only
    refine (Finset.card_union_le _ _).trans ?_
    have c1 : ((Finset.range (L d0)).image fun i => (shiftSite x₀ d0 i, d0)).card ≤ L d0 :=
      Finset.card_image_le.trans (by simp)
    have c2 : ((Finset.range (L d0)).image fun i =>
        (shiftSite (shiftSite x₀ d1 R) d0 i, d0)).card ≤ L d0 :=
      Finset.card_image_le.trans (by simp)
    linarith
  have hB_card : B_P.card ≤ 4 * (D - 1) * L d0 := by
    have hc1 : B_P.card ≤ ∑ _e ∈ polyakovCorrLinks hD2 x₀ R, 2 * (D - 1) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => linkPlaqs_card_le e)
    have hc2 : ∑ _e ∈ polyakovCorrLinks hD2 x₀ R, 2 * (D - 1) =
        (polyakovCorrLinks hD2 x₀ R).card * (2 * (D - 1)) := by simp
    calc
      B_P.card ≤ (polyakovCorrLinks hD2 x₀ R).card * (2 * (D - 1)) := hc1.trans_eq hc2
      _ ≤ 2 * L d0 * (2 * (D - 1)) := Nat.mul_le_mul_right _ hE_card
      _ = 4 * (D - 1) * L d0 := by ring
  have hperim : (3 / 4 : ℝ) * (B_P.card : ℝ) ≤ 3 * (D : ℝ) * (L d0 : ℝ) := by
    have hBr : (B_P.card : ℝ) ≤ 4 * ((D : ℝ) - 1) * (L d0 : ℝ) := by
      have : (B_P.card : ℝ) ≤ ((4 * (D - 1) * L d0 : ℕ) : ℝ) := by exact_mod_cast hB_card
      push_cast [show 1 ≤ D by omega] at this
      simpa [Nat.cast_add] using this
    nlinarith [show (0 : ℝ) ≤ (L d0 : ℝ) from Nat.cast_nonneg _]
  exact hcore.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hperim)
    (Real.exp_pos _).le)

end

end BotgeAnalysisLean
