/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3DPolymer

/-!
# `ℤ₃` Center-Slice Minimal-Area Bounds and Boundary-Anchored Polymer Counting

Foundation for the `D ≥ 3` strong-coupling Wilson-loop and Polyakov-loop area laws:
1. Canonical strong-coupling string-tension lower bound `su3dStringTensionLB`, positivity on
   `0 < β` in `8 * plaqMaxDeg D * exp(1/2) * su3dEta β < 1`, and divergence `→ +∞` as `β → 0⁺`.
2. `ℤ₃` center-slice shift `sliceSheetAct` and connected-component minimal-area theorems
   `su3d_wilson_loop_minimal_area` (`R * T ≤ P.card`) and `su3d_polyakov_minimal_area`
   (`R * L₀ ≤ P.card`).
3. Boundary-anchored polymer-set enumeration bound `sum_anchored_le_prod_conn`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory Filter

/-! ### Strong-Coupling String Tension Lower Bound and Asymptotics -/

/-- Strong-coupling lower bound on the `D`-dimensional `SU(3)` string tension (`D ≥ 3`):
`σ_sc(D, β) = -log (8 · plaqMaxDeg D · exp(1/2) · su3dEta β)`. -/
noncomputable def su3dStringTensionLB (D : ℕ) (β : ℝ) : ℝ :=
  -Real.log (8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β)

theorem su3dEta_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < su3dEta β := by
  unfold su3dEta
  have hz : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hcosh : su3PlaqZ β ≤ Real.cosh β := su3PlaqZ_le_cosh β
  have hlt : Real.cosh β < Real.exp β := by
    rw [Real.cosh_eq]
    have hem : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hzu : su3PlaqZ β < Real.exp β := hcosh.trans_lt hlt
  rw [sub_pos, one_lt_div hz]
  exact hzu

theorem su3dEta_le_exp_sub_one (β : ℝ) : su3dEta β ≤ Real.exp β - 1 := by
  unfold su3dEta
  have h1 : 1 ≤ su3PlaqZ β := one_le_su3dPlaqZ β
  exact sub_le_sub_right (div_le_self (Real.exp_pos β).le h1) 1

theorem su3dStringTensionLB_pos {D : ℕ} (hD : 2 ≤ D) {β : ℝ} (hβ : 0 < β)
    (hstrong : 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1) :
    0 < su3dStringTensionLB D β := by
  unfold su3dStringTensionLB
  have hΔ : (0 : ℝ) < (plaqMaxDeg D : ℝ) := by
    unfold plaqMaxDeg
    have : 0 < 4 * (2 * D - 3) := by omega
    exact Nat.cast_pos.mpr this
  have harg_pos : 0 < 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β :=
    mul_pos (mul_pos (mul_pos (by norm_num) hΔ) (Real.exp_pos _)) (su3dEta_pos_of_pos hβ)
  rw [neg_pos]
  exact Real.log_neg harg_pos hstrong

/-- Strong-coupling asymptotic divergence: `su3dStringTensionLB D β → +∞` as `β → 0⁺` for
every `D ≥ 2`. -/
theorem tendsto_su3dStringTensionLB_atTop {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (su3dStringTensionLB D) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hΔ : (0 : ℝ) < (plaqMaxDeg D : ℝ) := by
    unfold plaqMaxDeg
    have : 0 < 4 * (2 * D - 3) := by omega
    exact Nat.cast_pos.mpr this
  rw [Filter.tendsto_atTop]
  intro M
  let c : ℝ := 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2)
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) hΔ) (Real.exp_pos _)
  let δ : ℝ := Real.log (1 + Real.exp (-M) / c)
  have hδ : 0 < δ := Real.log_pos (by linarith [div_pos (Real.exp_pos (-M)) hc])
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with β hβ_ball hβ_pos
  have hβ_gt : (0 : ℝ) < β := hβ_pos
  have hβ_lt : β < δ := by
    have hb := Metric.mem_ball.mp hβ_ball
    rw [Real.dist_eq, sub_zero, abs_of_pos hβ_gt] at hb
    exact hb
  have heta_pos : 0 < su3dEta β := su3dEta_pos_of_pos hβ_gt
  have heta_lt : su3dEta β < Real.exp (-M) / c := by
    have hexp : Real.exp β < 1 + Real.exp (-M) / c := by
      have h1 := Real.exp_lt_exp.mpr hβ_lt
      have harg : 0 < 1 + Real.exp (-M) / c := by positivity
      rwa [show Real.exp δ = 1 + Real.exp (-M) / c from Real.exp_log harg] at h1
    exact (su3dEta_le_exp_sub_one β).trans_lt (by linarith)
  have hprod_lt : c * su3dEta β < Real.exp (-M) := by
    calc
      c * su3dEta β < c * (Real.exp (-M) / c) := mul_lt_mul_of_pos_left heta_lt hc
      _ = Real.exp (-M) := mul_div_cancel₀ _ hc.ne'
  have hprod_pos : 0 < c * su3dEta β := mul_pos hc heta_pos
  have hlog : Real.log (c * su3dEta β) < -M := by
    rw [← Real.log_exp (-M)]
    exact Real.log_lt_log hprod_pos hprod_lt
  unfold su3dStringTensionLB
  change M ≤ -Real.log (c * su3dEta β)
  linarith

/-! ### `ℤ₃` Center-Slice Transformation and Minimal-Area Theorems -/

private theorem z3_root : ∃ ω : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  refine ⟨Complex.exp (2 * Real.pi / 3 * Complex.I), ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have hmul : (3 : ℕ) * (2 * Real.pi / 3 * Complex.I) = (2 * Real.pi) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_two_pi_mul_I]
  · intro heq
    have hre := congrArg Complex.re heq
    rw [show (2 * Real.pi / 3 * Complex.I : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring] at hre
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hsub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith

private theorem su3CenterElem_plaquette_cancel_right {ω : ℂ} (hω : ω ^ 3 = 1)
    (A B C D : SU3) :
    A * (su3CenterElem hω * B) * C⁻¹ * (su3CenterElem hω * D)⁻¹ = A * B * C⁻¹ * D⁻¹ := by
  have h1 : A * (su3CenterElem hω * B) = su3CenterElem hω * (A * B) := by
    rw [← mul_assoc, ← su3CenterElem_comm hω A, mul_assoc]
  have hinv_comm : ∀ U : SU3, (su3CenterElem hω)⁻¹ * U = U * (su3CenterElem hω)⁻¹ := fun U => by
    have h := congrArg Inv.inv (su3CenterElem_comm hω U⁻¹)
    simpa [_root_.mul_inv_rev] using h.symm
  have h2 : (su3CenterElem hω * D)⁻¹ = (su3CenterElem hω)⁻¹ * D⁻¹ := by
    rw [_root_.mul_inv_rev, hinv_comm]
  have h3 : C⁻¹ * ((su3CenterElem hω)⁻¹ * D⁻¹) = (su3CenterElem hω)⁻¹ * (C⁻¹ * D⁻¹) := by
    rw [← mul_assoc, ← hinv_comm, mul_assoc]
  have h4 : (A * B) * (su3CenterElem hω)⁻¹ = (su3CenterElem hω)⁻¹ * (A * B) := (hinv_comm _).symm
  rw [h1, h2]
  calc
    su3CenterElem hω * (A * B) * C⁻¹ * ((su3CenterElem hω)⁻¹ * D⁻¹)
        = su3CenterElem hω * (A * B) * (C⁻¹ * ((su3CenterElem hω)⁻¹ * D⁻¹)) := by
          simp only [mul_assoc]
    _ = su3CenterElem hω * (A * B) * ((su3CenterElem hω)⁻¹ * (C⁻¹ * D⁻¹)) := by rw [h3]
    _ = su3CenterElem hω * ((A * B) * (su3CenterElem hω)⁻¹) * (C⁻¹ * D⁻¹) := by
          simp only [mul_assoc]
    _ = su3CenterElem hω * ((su3CenterElem hω)⁻¹ * (A * B)) * (C⁻¹ * D⁻¹) := by rw [h4]
    _ = A * B * C⁻¹ * D⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left]

theorem continuous_lineHolonomyD {D : ℕ} {L : Fin D → ℕ}
    (x : SiteD D L) (μ : Fin D) (k : ℕ) :
    Continuous (fun U : LinkConfigD D L => lineHolonomyD U x μ k) := by
  unfold lineHolonomyD
  induction k with
  | zero => simp [continuous_const]
  | succ k ih =>
    have heq : (fun U : LinkConfigD D L =>
        (List.ofFn fun i : Fin (k + 1) => U (shiftSite x μ i.1, μ)).prod) =
        fun U => (List.ofFn fun i : Fin k => U (shiftSite x μ i.1, μ)).prod *
          U (shiftSite x μ k, μ) := by
      funext U
      rw [List.ofFn_succ', List.prod_concat]
      rfl
    rw [heq]
    exact ih.mul (continuous_apply (shiftSite x μ k, μ))

private theorem shiftSite_coord_inj {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D)
    {i j : ℕ} (hi : i < L μ) (hj : j < L μ)
    (heq : shiftSite x μ i μ = shiftSite x μ j μ) : i = j := by
  have hmod := congrArg Fin.val heq
  simp only [shiftSite_apply_same] at hmod
  have hx := (x μ).2
  have hmod_val : ∀ m : ℕ, m < L μ →
      ((x μ).1 + m) % L μ =
        if (x μ).1 + m < L μ then (x μ).1 + m else (x μ).1 + m - L μ := fun m hm => by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega : L μ ≤ (x μ).1 + m)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod_val i hi, hmod_val j hj] at hmod
  split_ifs at hmod <;> omega

/-- `ℤ₃` center-slice shift multiplying `μ`-links `(x, μ)` with `x μ = s` and `x ∈ S` by
`su3CenterElem hω`. -/
noncomputable def sliceSheetAct {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (μ : Fin D) (s : Fin (L μ)) (S : Finset (SiteD D L))
    (U : LinkConfigD D L) : LinkConfigD D L :=
  fun e => if e.2 = μ ∧ e.1 μ = s ∧ e.1 ∈ S then su3CenterElem hω * U e else U e

private theorem continuous_sliceSheetAct {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (μ : Fin D) (s : Fin (L μ)) (S : Finset (SiteD D L)) :
    Continuous (sliceSheetAct (D := D) (L := L) hω μ s S) := by
  refine continuous_pi fun e => ?_
  unfold sliceSheetAct
  by_cases h : e.2 = μ ∧ e.1 μ = s ∧ e.1 ∈ S
  · simp only [h]
    exact continuous_const.mul (continuous_apply e)
  · simp only [h, ↓reduceIte]
    exact continuous_apply e

private theorem measurePreserving_sliceSheetAct {D : ℕ} {L : Fin D → ℕ} {ω : ℂ}
    (hω : ω ^ 3 = 1) (μ : Fin D) (s : Fin (L μ)) (S : Finset (SiteD D L)) :
    MeasurePreserving (sliceSheetAct (D := D) (L := L) hω μ s S)
      (linkHaarD D L) (linkHaarD D L) := by
  let φ : LinkD D L → SU3 → SU3 := fun e x =>
    if e.2 = μ ∧ e.1 μ = s ∧ e.1 ∈ S then su3CenterElem hω * x else x
  have hφ : ∀ e, MeasurePreserving (φ e) su3Haar su3Haar := fun e => by
    by_cases h : e.2 = μ ∧ e.1 μ = s ∧ e.1 ∈ S
    · simpa [φ, h] using measurePreserving_su3Haar_mul_left (su3CenterElem hω)
    · simp only [φ, h, ↓reduceIte]
      change MeasurePreserving id su3Haar su3Haar
      exact MeasurePreserving.id su3Haar
  have hm : Measurable (sliceSheetAct (D := D) (L := L) hω μ s S) :=
    (continuous_sliceSheetAct hω μ s S).measurable
  refine ⟨hm, (Measure.pi_eq fun E hE => ?_).symm⟩
  unfold linkHaarD
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
  have hpre : sliceSheetAct hω μ s S ⁻¹' Set.univ.pi E = Set.univ.pi fun e => φ e ⁻¹' E e := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    rfl
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun e _ => (hφ e).measure_preimage (hE e).nullMeasurableSet

/-- Slice plaquette predicate: `p` touches the `μ = s` slice iff `p.1 μ = s` and one of its
directions is `μ`. -/
private def isSlicePlaq {D : ℕ} {L : Fin D → ℕ} (μ : Fin D) (s : Fin (L μ))
    (p : PlaqD D L) : Prop :=
  p.1 μ = s ∧ (p.2.1.1 = μ ∨ p.2.1.2 = μ)

private def sliceOtherDir {D : ℕ} {L : Fin D → ℕ} (μ : Fin D) (p : PlaqD D L) : Fin D :=
  if p.2.1.1 = μ then p.2.1.2 else p.2.1.1

private theorem plaquetteD_sliceSheetAct_eq_of {D : ℕ} {L : Fin D → ℕ} {ω : ℂ}
    (hω : ω ^ 3 = 1) (μ : Fin D) (s : Fin (L μ)) (S : Finset (SiteD D L))
    (U : LinkConfigD D L) (p : PlaqD D L)
    (hclosed : isSlicePlaq μ s p → (p.1 ∈ S ↔ stepSucc p.1 (sliceOtherDir μ p) ∈ S)) :
    plaquetteD (sliceSheetAct hω μ s S U) p = plaquetteD U p := by
  rcases p with ⟨x, ⟨⟨α, γ⟩, hαγ⟩⟩
  have hne : α ≠ γ := Fin.ne_of_lt hαγ
  unfold plaquetteD sliceSheetAct
  dsimp only
  by_cases hα : α = μ
  · subst hα
    have hstep_s : stepSucc x γ α = x α := stepSucc_apply_ne x hne
    simp only [hne.symm, false_and, ↓reduceIte, hstep_s, true_and]
    by_cases hxs : x α = s
    · have hiff := hclosed ⟨hxs, Or.inl rfl⟩
      dsimp only [sliceOtherDir] at hiff
      simp only [↓reduceIte, hxs, true_and] at hiff ⊢
      by_cases hxS : x ∈ S
      · have h2S : stepSucc x γ ∈ S := hiff.mp hxS
        simp only [hxS, ↓reduceIte, h2S]
        exact su3CenterElem_plaquette_cancel hω _ _ _ _
      · have h2S : stepSucc x γ ∉ S := fun h => hxS (hiff.mpr h)
        simp only [hxS, ↓reduceIte, h2S]
    · simp only [hxs, false_and, ↓reduceIte]
  · by_cases hγ : γ = μ
    · subst hγ
      have hstep_s : stepSucc x α γ = x γ := stepSucc_apply_ne x hne.symm
      simp only [hα, false_and, ↓reduceIte, hstep_s, true_and]
      by_cases hxs : x γ = s
      · have hiff := hclosed ⟨hxs, Or.inr rfl⟩
        dsimp only [sliceOtherDir] at hiff
        simp only [hα, ↓reduceIte, hxs, true_and] at hiff ⊢
        by_cases hxS : x ∈ S
        · have h2S : stepSucc x α ∈ S := hiff.mp hxS
          simp only [h2S, ↓reduceIte, hxS]
          exact su3CenterElem_plaquette_cancel_right hω _ _ _ _
        · have h2S : stepSucc x α ∉ S := fun h => hxS (hiff.mpr h)
          simp only [h2S, ↓reduceIte, hxS]
      · simp only [hxs, false_and, ↓reduceIte]
    · simp only [hα, false_and, ↓reduceIte, hγ]

private def sliceRel {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (μ : Fin D) (s : Fin (L μ)) (u v : SiteD D L) : Prop :=
  ∃ p ∈ P, isSlicePlaq μ s p ∧
    ((u = p.1 ∧ v = stepSucc p.1 (sliceOtherDir μ p)) ∨
      (v = p.1 ∧ u = stepSucc p.1 (sliceOtherDir μ p)))

open scoped Classical in
private noncomputable def sliceComp {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (μ : Fin D) (s : Fin (L μ)) (u : SiteD D L) : Finset (SiteD D L) :=
  Finset.univ.filter fun v => Relation.ReflTransGen (sliceRel P μ s) u v

open scoped Classical in
private theorem mem_sliceComp_iff {D : ℕ} {L : Fin D → ℕ} {P : Finset (PlaqD D L)}
    {μ : Fin D} {s : Fin (L μ)} {u v : SiteD D L} :
    v ∈ sliceComp P μ s u ↔ Relation.ReflTransGen (sliceRel P μ s) u v := by
  simp [sliceComp]

open scoped Classical in
private theorem mem_sliceComp_self {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (μ : Fin D) (s : Fin (L μ)) (u : SiteD D L) : u ∈ sliceComp P μ s u :=
  mem_sliceComp_iff.mpr .refl

open scoped Classical in
private theorem sliceComp_closed {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (μ : Fin D) (s : Fin (L μ)) (u : SiteD D L) :
    ∀ p ∈ P, isSlicePlaq μ s p →
      (p.1 ∈ sliceComp P μ s u ↔ stepSucc p.1 (sliceOtherDir μ p) ∈ sliceComp P μ s u) := by
  intro p hp hsp
  simp only [mem_sliceComp_iff]
  constructor
  · intro h1
    exact h1.tail ⟨p, hp, hsp, Or.inl ⟨rfl, rfl⟩⟩
  · intro h2
    exact h2.tail ⟨p, hp, hsp, Or.inr ⟨rfl, rfl⟩⟩

private theorem lineHolonomyD_sliceSheetAct_of_eq {D : ℕ} {L : Fin D → ℕ} {ω : ℂ}
    (hω : ω ^ 3 = 1) (x : SiteD D L) (μ : Fin D) (s : Fin (L μ))
    (S : Finset (SiteD D L)) (k : ℕ) (hk : k ≤ L μ) (U : LinkConfigD D L)
    (hs : ∃ i : Fin k, shiftSite x μ i.1 μ = s)
    (huniq_in : ∀ i : Fin k, shiftSite x μ i.1 μ = s → shiftSite x μ i.1 ∈ S) :
    lineHolonomyD (sliceSheetAct hω μ s S U) x μ k =
      su3CenterElem hω * lineHolonomyD U x μ k := by
  have huniq : ∀ i j : Fin k, shiftSite x μ i.1 μ = shiftSite x μ j.1 μ → i = j := fun i j hij =>
    Fin.ext (shiftSite_coord_inj x μ (lt_of_lt_of_le i.2 hk) (lt_of_lt_of_le j.2 hk) hij)
  rcases hs with ⟨i₀, hi₀⟩
  have hi₀_S : shiftSite x μ i₀.1 ∈ S := huniq_in i₀ hi₀
  have hprod : ∀ (m : ℕ) (hm : m ≤ k),
      (List.ofFn fun i : Fin m =>
        sliceSheetAct hω μ s S U (shiftSite x μ i.1, μ)).prod =
      (if i₀.1 < m then su3CenterElem hω else 1) *
        (List.ofFn fun i : Fin m => U (shiftSite x μ i.1, μ)).prod := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
      have ih' := ih (Nat.le_of_lt hm)
      simp only [Fin.val_castSucc, Fin.val_last] at ih' ⊢
      rw [ih']
      by_cases him : i₀.1 < m
      · have him1 : i₀.1 < m + 1 := by omega
        have hne_idx : (⟨m, hm⟩ : Fin k) ≠ i₀ := fun heq => by
          have := congrArg Fin.val heq; simp at this; omega
        have hne_s : shiftSite x μ m μ ≠ s := fun heq =>
          hne_idx (huniq ⟨m, hm⟩ i₀ (heq.trans hi₀.symm))
        simp only [him, ↓reduceIte, him1, sliceSheetAct, true_and, hne_s, false_and, mul_assoc]
      · by_cases heq_m : i₀.1 = m
        · have him1 : i₀.1 < m + 1 := by omega
          have heq_s : shiftSite x μ m μ = s := by rw [← heq_m]; exact hi₀
          have heq_S : shiftSite x μ m ∈ S := by rw [← heq_m]; exact hi₀_S
          simp only [him, ↓reduceIte, one_mul, him1, sliceSheetAct, true_and, heq_s, heq_S]
          rw [← mul_assoc, ← su3CenterElem_comm hω (List.ofFn _).prod, mul_assoc]
        · have hnot1 : ¬(i₀.1 < m + 1) := by omega
          have hne_idx : (⟨m, hm⟩ : Fin k) ≠ i₀ := fun heq => by
            have := congrArg Fin.val heq; simp at this; exact heq_m this.symm
          have hne_s : shiftSite x μ m μ ≠ s := fun heq =>
            hne_idx (huniq ⟨m, hm⟩ i₀ (heq.trans hi₀.symm))
          simp only [him, ↓reduceIte, one_mul, hnot1, sliceSheetAct, true_and, hne_s, false_and]
  have hfin := hprod k le_rfl
  simpa [lineHolonomyD, i₀.2] using hfin

private theorem lineHolonomyD_sliceSheetAct_of_disjoint {D : ℕ} {L : Fin D → ℕ} {ω : ℂ}
    (hω : ω ^ 3 = 1) (x : SiteD D L) (μ : Fin D) (s : Fin (L μ))
    (S : Finset (SiteD D L)) (k : ℕ) (U : LinkConfigD D L)
    (hdisj : ∀ i : Fin k, ¬ (shiftSite x μ i.1 μ = s ∧ shiftSite x μ i.1 ∈ S)) :
    lineHolonomyD (sliceSheetAct hω μ s S U) x μ k = lineHolonomyD U x μ k := by
  unfold lineHolonomyD
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  have hi := hdisj i
  simp [sliceSheetAct, hi]

private theorem lineHolonomyD_sliceSheetAct_of_ne_dir {D : ℕ} {L : Fin D → ℕ} {ω : ℂ}
    (hω : ω ^ 3 = 1) (x : SiteD D L) {μ ν : Fin D} (hνμ : ν ≠ μ)
    (s : Fin (L μ)) (S : Finset (SiteD D L)) (k : ℕ) (U : LinkConfigD D L) :
    lineHolonomyD (sliceSheetAct hω μ s S U) x ν k = lineHolonomyD U x ν k := by
  unfold lineHolonomyD
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [sliceSheetAct, hνμ]

/-- Periodic lattice circle ball of radius `k`: `inCircBall n k a b` holds iff `b` is within
`k` cyclic steps of `a` modulo `n`. -/
private def inCircBall (n k : ℕ) (a b : Fin n) : Prop :=
  ∃ i ≤ k, b.1 = (a.1 + i) % n ∨ a.1 = (b.1 + i) % n

private theorem inCircBall_symm {n k : ℕ} {a b : Fin n} (h : inCircBall n k a b) :
    inCircBall n k b a := by
  rcases h with ⟨i, hi, h1 | h2⟩
  · exact ⟨i, hi, Or.inr h1⟩
  · exact ⟨i, hi, Or.inl h2⟩

private theorem inCircBall_step {n : ℕ} (hn : 0 < n) {k : ℕ} {a b c : Fin n}
    (hbc : c = b ∨ c = finWrapSucc b ∨ b = finWrapSucc c) (hb : inCircBall n k a b) :
    inCircBall n (k + 1) a c := by
  rcases hb with ⟨i, hik, h | h⟩
  · rcases hbc with hbc | hbc | hbc
    · exact ⟨i, by omega, Or.inl (hbc ▸ h)⟩
    · refine ⟨i + 1, by omega, Or.inl ?_⟩
      have hc : c.1 = (b.1 + 1) % n := congrArg Fin.val hbc
      rw [hc, Nat.add_mod, h, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
    · by_cases hi0 : i = 0
      · subst hi0
        have hb_val : b.1 = (c.1 + 1) % n := congrArg Fin.val hbc
        rw [h, Nat.add_zero, Nat.mod_eq_of_lt a.2] at hb_val
        exact ⟨1, by omega, Or.inr hb_val⟩
      · refine ⟨i - 1, by omega, Or.inl ?_⟩
        have hb_val : b.1 = (c.1 + 1) % n := congrArg Fin.val hbc
        have h1 : (c.1 + 1) % n = (a.1 + i) % n := hb_val ▸ h
        have hi1 : i = (i - 1) + 1 := by omega
        rw [hi1, ← Nat.add_assoc] at h1
        have h2 : ((c.1 + 1) + (n - 1)) % n = ((a.1 + (i - 1) + 1) + (n - 1)) % n := by
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        have hc_eq : ((c.1 + 1) + (n - 1)) % n = c.1 := by
          rw [show (c.1 + 1) + (n - 1) = c.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt c.2]
        have ha_eq : ((a.1 + (i - 1) + 1) + (n - 1)) % n = (a.1 + (i - 1)) % n := by
          rw [show a.1 + (i - 1) + 1 + (n - 1) = (a.1 + (i - 1)) + n by omega, Nat.add_mod_right]
        exact hc_eq.symm.trans (h2.trans ha_eq)
  · rcases hbc with hbc | hbc | hbc
    · exact ⟨i, by omega, Or.inr (hbc ▸ h)⟩
    · by_cases hi0 : i = 0
      · subst hi0
        have hc_val : c.1 = (b.1 + 1) % n := congrArg Fin.val hbc
        have ha_eq : a.1 = b.1 := by simpa [Nat.mod_eq_of_lt b.2] using h
        rw [← ha_eq] at hc_val
        exact ⟨1, by omega, Or.inl hc_val⟩
      · refine ⟨i - 1, by omega, Or.inr ?_⟩
        have hc_val : c.1 = (b.1 + 1) % n := congrArg Fin.val hbc
        have hi1 : i = (i - 1) + 1 := by omega
        have ha_eq : a.1 = ((b.1 + 1) + (i - 1)) % n := by
          rw [h, hi1]; congr 1; omega
        have h_rhs : (c.1 + (i - 1)) % n = ((b.1 + 1) + (i - 1)) % n := by
          rw [hc_val, Nat.mod_add_mod]
        exact ha_eq.trans h_rhs.symm
    · refine ⟨i + 1, by omega, Or.inr ?_⟩
      have hb_val : b.1 = (c.1 + 1) % n := congrArg Fin.val hbc
      rw [h, hb_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega

private theorem not_inCircBall_shift {n T k : ℕ} (hn : 2 * T ≤ n) (hk : k < T)
    (a b : Fin n) (hb : b.1 = (a.1 + T) % n) : ¬ inCircBall n k a b := by
  rintro ⟨i, hik, h1 | h2⟩
  · have hmod : (a.1 + T) % n = (a.1 + i) % n := hb.symm.trans h1
    have hlt_a : a.1 < n := a.2
    have h1n : ∀ m : ℕ, m < n → (a.1 + m) % n =
        if a.1 + m < n then a.1 + m else a.1 + m - n := fun m hm => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a.1 + m)]
        exact Nat.mod_eq_of_lt (by omega)
    rw [h1n T (by omega), h1n i (by omega)] at hmod
    split_ifs at hmod <;> omega
  · have hcomb : a.1 % n = (a.1 + (T + i)) % n := by
      conv_lhs => rw [Nat.mod_eq_of_lt a.2, h2, hb]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hlt_a : a.1 < n := a.2
    have hTi : 0 < T + i ∧ T + i < n := ⟨by omega, by omega⟩
    have h1n : (a.1 + (T + i)) % n =
        if a.1 + (T + i) < n then a.1 + (T + i) else a.1 + (T + i) - n := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a.1 + (T + i))]
        exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt a.2, h1n] at hcomb
    split_ifs at hcomb <;> omega

open scoped Classical in
private noncomputable def slicePlaqs {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (μ : Fin D) (s : Fin (L μ)) : Finset (PlaqD D L) :=
  P.filter (isSlicePlaq μ s)

private inductive SliceWalk {D : ℕ} {L : Fin D → ℕ} (S : Finset (PlaqD D L))
    (μ : Fin D) (s : Fin (L μ)) : SiteD D L → SiteD D L → List (SiteD D L) → Prop where
  | nil (x : SiteD D L) : SliceWalk S μ s x x []
  | cons {x y z : SiteD D L} {l : List (SiteD D L)} :
      sliceRel S μ s x y → SliceWalk S μ s y z l → SliceWalk S μ s x z (y :: l)

private theorem reflTransGen_sliceRel_to_walk {D : ℕ} {L : Fin D → ℕ}
    {S : Finset (PlaqD D L)} {μ : Fin D} {s : Fin (L μ)} {u v : SiteD D L}
    (h : Relation.ReflTransGen (sliceRel S μ s) u v) :
    ∃ l, SliceWalk S μ s u v l := by
  induction h with
  | refl => exact ⟨[], SliceWalk.nil u⟩
  | @tail a b _ hab ih =>
    rcases ih with ⟨l, hl⟩
    have hconcat : ∀ {x y z : SiteD D L} {l : List (SiteD D L)},
        SliceWalk S μ s x y l → sliceRel S μ s y z →
        ∃ l', SliceWalk S μ s x z l' := by
      intro x y z l hx hy
      induction hx with
      | nil _ => exact ⟨[z], SliceWalk.cons hy (SliceWalk.nil z)⟩
      | cons hstep _ ih2 =>
        rcases ih2 hy with ⟨l', hl'⟩
        exact ⟨_, SliceWalk.cons hstep hl'⟩
    exact hconcat hl hab

open scoped Classical in
private theorem sliceWalk_tail_split {D : ℕ} {L : Fin D → ℕ} (S : Finset (PlaqD D L))
    (μ : Fin D) (s : Fin (L μ)) (p₀ : PlaqD D L) (a v : SiteD D L)
    (l : List (SiteD D L)) (hw : SliceWalk S μ s a v l) :
    Relation.ReflTransGen (sliceRel (S.erase p₀) μ s) a v ∨
      ∃ b, (b = p₀.1 ∨ b = stepSucc p₀.1 (sliceOtherDir μ p₀)) ∧
        Relation.ReflTransGen (sliceRel (S.erase p₀) μ s) b v := by
  induction hw with
  | nil _ => exact Or.inl .refl
  | @cons x y z l hxy hyz ih =>
    rcases ih with hyz_e | ⟨b, hb, hbz⟩
    · by_cases hx_erase : sliceRel (S.erase p₀) μ s x y
      · exact Or.inl (Relation.ReflTransGen.head hx_erase hyz_e)
      · rcases hxy with ⟨p, hpS, hsp, hpair⟩
        have hpeq : p = p₀ := by
          by_contra hne
          exact hx_erase ⟨p, Finset.mem_erase.mpr ⟨hne, hpS⟩, hsp, hpair⟩
        subst hpeq
        refine Or.inr ⟨y, ?_, hyz_e⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rfl
        · left; rfl
    · exact Or.inr ⟨b, hb, hbz⟩

open scoped Classical in
private theorem sliceWalk_inCircBall {D : ℕ} {L : Fin D → ℕ} (μ ν : Fin D) (s : Fin (L μ))
    (n : ℕ) (S : Finset (PlaqD D L)) (hn : S.card ≤ n)
    {u v : SiteD D L} (hreach : Relation.ReflTransGen (sliceRel S μ s) u v) :
    inCircBall (L ν) n (u ν) (v ν) := by
  induction n generalizing S u v with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hn)
    subst hS0
    obtain ⟨l, hl⟩ := reflTransGen_sliceRel_to_walk hreach
    cases hl with
    | nil _ => exact ⟨0, le_rfl, Or.inl (by simp [Nat.mod_eq_of_lt (u ν).2])⟩
    | cons hxy _ =>
      rcases hxy with ⟨p, hp, _⟩
      exact absurd hp (Finset.notMem_empty p)
  | succ n ih =>
    have hν_pos : 0 < L ν := lt_of_le_of_lt (Nat.zero_le _) (u ν).2
    obtain ⟨l, hl⟩ := reflTransGen_sliceRel_to_walk hreach
    cases hl with
    | nil _ => exact ⟨0, Nat.zero_le _, Or.inl (by simp [Nat.mod_eq_of_lt (u ν).2])⟩
    | @cons _ y _ l' hxy hyz =>
      rcases hxy with ⟨p₀, hp₀S, _, hpair₀⟩
      have hcard_er : (S.erase p₀).card ≤ n := by
        have hc := Finset.card_erase_lt_of_mem hp₀S
        omega
      have hpair_step : ∀ {a b : SiteD D L},
          (a = p₀.1 ∨ a = stepSucc p₀.1 (sliceOtherDir μ p₀)) →
          (b = p₀.1 ∨ b = stepSucc p₀.1 (sliceOtherDir μ p₀)) →
          a ν = b ν ∨ a ν = finWrapSucc (b ν) ∨ b ν = finWrapSucc (a ν) := by
        intro a b ha hb
        by_cases hδν : sliceOtherDir μ p₀ = ν
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · left; rfl
          · right; right; subst hδν; simp [stepSucc_apply_same]
          · right; left; subst hδν; simp [stepSucc_apply_same]
          · left; rfl
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · left; rfl
          · left; symm; simp [stepSucc_apply_ne _ (Ne.symm hδν)]
          · left; simp [stepSucc_apply_ne _ (Ne.symm hδν)]
          · left; rfl
      have hu_mem : u = p₀.1 ∨ u = stepSucc p₀.1 (sliceOtherDir μ p₀) := by
        rcases hpair₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases sliceWalk_tail_split S μ s p₀ y v l' hyz with hyz_e | ⟨b, hb, hbz⟩
      · have hy_mem : y = p₀.1 ∨ y = stepSucc p₀.1 (sliceOtherDir μ p₀) := by
          rcases hpair₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hvy := inCircBall_symm (ih (S.erase p₀) hcard_er hyz_e)
        exact inCircBall_symm (inCircBall_step hν_pos (hpair_step hu_mem hy_mem) hvy)
      · have hvb := inCircBall_symm (ih (S.erase p₀) hcard_er hbz)
        exact inCircBall_symm (inCircBall_step hν_pos (hpair_step hu_mem hb) hvb)

open scoped Classical in
private theorem slicePlaqs_card_ge_dist {D : ℕ} {L : Fin D → ℕ}
    (P : Finset (PlaqD D L)) (μ ν : Fin D) (s : Fin (L μ))
    {u v : SiteD D L} (hreach : Relation.ReflTransGen (sliceRel P μ s) u v)
    (T : ℕ) (hT : 2 * T ≤ L ν) (hv : (v ν).1 = ((u ν).1 + T) % L ν) :
    T ≤ (slicePlaqs P μ s).card := by
  have hreachQ : Relation.ReflTransGen (sliceRel (slicePlaqs P μ s) μ s) u v := by
    clear hv
    induction hreach with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      rcases hab with ⟨p, hp, hsp, hpair⟩
      exact ih.tail ⟨p, Finset.mem_filter.mpr ⟨hp, hsp⟩, hsp, hpair⟩
  have hball := sliceWalk_inCircBall μ ν s (slicePlaqs P μ s).card (slicePlaqs P μ s)
    le_rfl hreachQ
  by_contra hlt
  push Not at hlt
  exact not_inCircBall_shift hT hlt (u ν) (v ν) hv hball

/-- Minimal-area theorem for the `R × T` Wilson loop: any plaquette subset `P` with non-vanishing
coupling to `(1/3) Re Tr W(R, T)` contains at least `R * T` plaquettes (`R ≤ L₁`, `2 T ≤ L₀`). -/
theorem su3d_wilson_loop_minimal_area {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D)
    (x₀ : SiteD D L) (R T : ℕ)
    (hR : R ≤ L ⟨1, by omega⟩) (hT : 2 * T ≤ L ⟨0, by omega⟩)
    (β : ℝ) (P : Finset (PlaqD D L))
    (hne : (∫ U : LinkConfigD D L,
      (rectWilsonLoopD hD x₀ R T U).mat.trace.re *
        (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) ≠ 0) :
    R * T ≤ P.card := by
  classical
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  have hd01 : d0 ≠ d1 := by simp [d0, d1, Fin.ext_iff]
  have hslice_col : ∀ r₀ : Fin R,
      T ≤ (slicePlaqs P d1 (shiftSite x₀ d1 r₀.1 d1)).card := by
    intro r₀
    let b₀ : Fin (L d1) := shiftSite x₀ d1 r₀.1 d1
    let v_bot : SiteD D L := shiftSite x₀ d1 r₀.1
    let v_top : SiteD D L := shiftSite (shiftSite x₀ d0 T) d1 r₀.1
    let S : Finset (SiteD D L) := sliceComp P d1 b₀ v_bot
    by_contra hlt
    push Not at hlt
    have hv_not : v_top ∉ S := by
      intro hmem
      have hreach : Relation.ReflTransGen (sliceRel P d1 b₀) v_bot v_top :=
        mem_sliceComp_iff.mp hmem
      have hv_mod : (v_top d0).1 = ((v_bot d0).1 + T) % L d0 := by
        have h1 : v_bot d0 = x₀ d0 := by simp [v_bot, shiftSite_apply_ne _ hd01]
        have h2 : v_top d0 = (shiftSite x₀ d0 T) d0 := by simp [v_top, shiftSite_apply_ne _ hd01]
        rw [h1, h2, shiftSite_apply_same]
      have hge := slicePlaqs_card_ge_dist P d1 d0 b₀ hreach T hT hv_mod
      exact absurd hge (Nat.not_le.mpr hlt)
    obtain ⟨ω, hω, hωne⟩ := z3_root
    have hmp := measurePreserving_sliceSheetAct (D := D) (L := L) hω d1 b₀ S
    have h_fluct_inv : ∀ U : LinkConfigD D L,
        (∏ p ∈ P, su3dPlaqFluct β (plaquetteD (sliceSheetAct hω d1 b₀ S U) p)) =
          ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) := fun U =>
      Finset.prod_congr rfl fun p hp => congrArg (su3dPlaqFluct β)
        (plaquetteD_sliceSheetAct_eq_of hω d1 b₀ S U p (sliceComp_closed P d1 b₀ v_bot p hp))
    have h_w_mul : ∀ U : LinkConfigD D L,
        rectWilsonLoopD hD x₀ R T (sliceSheetAct hω d1 b₀ S U) =
          su3CenterElem hω * rectWilsonLoopD hD x₀ R T U := fun U => by
      have hbot : lineHolonomyD (sliceSheetAct hω d1 b₀ S U) x₀ d1 R =
          su3CenterElem hω * lineHolonomyD U x₀ d1 R := by
        refine lineHolonomyD_sliceSheetAct_of_eq hω x₀ d1 b₀ S R hR U ⟨r₀, rfl⟩ ?_
        intro i hi
        have heq_idx : i = r₀ := Fin.ext (shiftSite_coord_inj x₀ d1 (lt_of_lt_of_le i.2 hR)
          (lt_of_lt_of_le r₀.2 hR) hi)
        subst heq_idx
        exact mem_sliceComp_self P d1 b₀ v_bot
      have htop : lineHolonomyD (sliceSheetAct hω d1 b₀ S U) (shiftSite x₀ d0 T) d1 R =
          lineHolonomyD U (shiftSite x₀ d0 T) d1 R := by
        refine lineHolonomyD_sliceSheetAct_of_disjoint hω _ d1 b₀ S R U fun i ⟨hi_eq, hiS⟩ => ?_
        have hi' : shiftSite x₀ d1 i.1 d1 = shiftSite x₀ d1 r₀.1 d1 := by
          apply Fin.ext
          have h1 := congrArg Fin.val hi_eq
          rw [shiftSite_apply_same, shiftSite_apply_ne x₀ hd01.symm T] at h1
          simpa [b₀, shiftSite_apply_same] using h1
        have heq_idx : i = r₀ := Fin.ext (shiftSite_coord_inj x₀ d1 (lt_of_lt_of_le i.2 hR)
          (lt_of_lt_of_le r₀.2 hR) hi')
        subst heq_idx
        exact hv_not hiS
      have hright := lineHolonomyD_sliceSheetAct_of_ne_dir hω (shiftSite x₀ d1 R)
        hd01 b₀ S T U
      have hleft := lineHolonomyD_sliceSheetAct_of_ne_dir hω x₀ hd01 b₀ S T U
      unfold rectWilsonLoopD
      change lineHolonomyD (sliceSheetAct hω d1 b₀ S U) x₀ d1 R *
          lineHolonomyD (sliceSheetAct hω d1 b₀ S U) (shiftSite x₀ d1 R) d0 T *
          (lineHolonomyD (sliceSheetAct hω d1 b₀ S U) (shiftSite x₀ d0 T) d1 R)⁻¹ *
          (lineHolonomyD (sliceSheetAct hω d1 b₀ S U) x₀ d0 T)⁻¹ =
        su3CenterElem hω * (lineHolonomyD U x₀ d1 R *
          lineHolonomyD U (shiftSite x₀ d1 R) d0 T *
          (lineHolonomyD U (shiftSite x₀ d0 T) d1 R)⁻¹ *
          (lineHolonomyD U x₀ d0 T)⁻¹)
      rw [hbot, htop, hright, hleft]
      simp only [mul_assoc]
    have hc_cont : Continuous (fun U : LinkConfigD D L =>
        (rectWilsonLoopD hD x₀ R T U).mat.trace *
          ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ)) := by
      have hw : Continuous (fun U : LinkConfigD D L => rectWilsonLoopD hD x₀ R T U) := by
        unfold rectWilsonLoopD
        exact (((continuous_lineHolonomyD x₀ _ R).mul
          (continuous_lineHolonomyD _ _ T)).mul
          (continuous_inv.comp (continuous_lineHolonomyD _ _ R))).mul
          (continuous_inv.comp (continuous_lineHolonomyD x₀ _ T))
      have hp : Continuous (fun U : LinkConfigD D L =>
          ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) :=
        continuous_finsetProd P fun p _ =>
          (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p)
      exact (SU3.continuous_trace.comp hw).mul (Complex.continuous_ofReal.comp hp)
    have hc_int : Integrable (fun U : LinkConfigD D L =>
        (rectWilsonLoopD hD x₀ R T U).mat.trace *
          ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ)) (linkHaarD D L) :=
      hc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_shift :
        (∫ U : LinkConfigD D L,
          (rectWilsonLoopD hD x₀ R T U).mat.trace *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L) =
        ω * ∫ U : LinkConfigD D L,
          (rectWilsonLoopD hD x₀ R T U).mat.trace *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L := by
      have h1 : (∫ U : LinkConfigD D L,
          (rectWilsonLoopD hD x₀ R T U).mat.trace *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L) =
          ∫ U : LinkConfigD D L,
            (rectWilsonLoopD hD x₀ R T (sliceSheetAct hω d1 b₀ S U)).mat.trace *
              ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD (sliceSheetAct hω d1 b₀ S U) p) :
                ℝ) : ℂ) ∂linkHaarD D L := by
        conv_lhs =>
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (hmp.map_eq.symm ▸ hc_int.aestronglyMeasurable)]
      have hpt : ∀ U : LinkConfigD D L,
          (rectWilsonLoopD hD x₀ R T (sliceSheetAct hω d1 b₀ S U)).mat.trace *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD (sliceSheetAct hω d1 b₀ S U) p) : ℝ) : ℂ) =
          ω * ((rectWilsonLoopD hD x₀ R T U).mat.trace *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ)) := fun U => by
        rw [h_w_mul, h_fluct_inv, su3CenterElem_trace]; ring
      conv_lhs => rw [h1]
      simp_rw [hpt, integral_const_mul]
    have hzero_mul : (1 - ω) * ∫ U : LinkConfigD D L,
        (rectWilsonLoopD hD x₀ R T U).mat.trace *
          ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact h_shift
    have hc_zero :
        (∫ U : LinkConfigD D L,
          (rectWilsonLoopD hD x₀ R T U).mat.trace *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L) = 0 :=
      (mul_eq_zero.mp hzero_mul).resolve_left (sub_ne_zero.mpr hωne.symm)
    have hre :
        (∫ U : LinkConfigD D L,
          (rectWilsonLoopD hD x₀ R T U).mat.trace.re *
            (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) =
        (∫ U : LinkConfigD D L,
          (rectWilsonLoopD hD x₀ R T U).mat.trace *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L).re := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc_int]
      refine integral_congr_ae (ae_of_all _ fun U => ?_)
      dsimp only
      conv_rhs =>
        rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
    exact hne (by rw [hre, hc_zero, Complex.zero_re])
  have hinj : ∀ r₁ r₂ : Fin R,
      shiftSite x₀ d1 r₁.1 d1 = shiftSite x₀ d1 r₂.1 d1 → r₁ = r₂ := fun r₁ r₂ heq =>
    Fin.ext (shiftSite_coord_inj x₀ d1 (lt_of_lt_of_le r₁.2 hR) (lt_of_lt_of_le r₂.2 hR) heq)
  have hdisj : ∀ r₁ ∈ (Finset.univ : Finset (Fin R)), ∀ r₂ ∈ (Finset.univ : Finset (Fin R)),
      r₁ ≠ r₂ → Disjoint (slicePlaqs P d1 (shiftSite x₀ d1 r₁.1 d1))
        (slicePlaqs P d1 (shiftSite x₀ d1 r₂.1 d1)) := by
    intro r₁ _ r₂ _ hne_r
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne_r (hinj r₁ r₂
      ((Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1))
  have hsub : Finset.univ.biUnion (fun r : Fin R => slicePlaqs P d1 (shiftSite x₀ d1 r.1 d1)) ⊆ P :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  calc
    R * T = ∑ _r : Fin R, T := by simp
    _ ≤ ∑ r : Fin R, (slicePlaqs P d1 (shiftSite x₀ d1 r.1 d1)).card :=
          Finset.sum_le_sum fun r _ => hslice_col r
    _ = (Finset.univ.biUnion (fun r : Fin R =>
          slicePlaqs P d1 (shiftSite x₀ d1 r.1 d1))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ P.card := Finset.card_le_card hsub

/-- Minimal-area theorem for the Polyakov-loop correlator: any plaquette subset `P` with
non-vanishing coupling to `Tr P(x₀) · conj(Tr P(x₀ + R e₁))` contains at least `R * L₀`
plaquettes (`2 R ≤ L₁`). -/
theorem su3d_polyakov_minimal_area {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D)
    (x₀ : SiteD D L) (R : ℕ) (hR : 2 * R ≤ L ⟨1, by omega⟩)
    (β : ℝ) (P : Finset (PlaqD D L))
    (hne : (∫ U : LinkConfigD D L,
      ((polyakovD x₀ ⟨0, by omega⟩ U).mat.trace *
          star (polyakovD (shiftSite x₀ ⟨1, by omega⟩ R) ⟨0, by omega⟩ U).mat.trace).re *
        (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) ≠ 0) :
    R * L ⟨0, by omega⟩ ≤ P.card := by
  classical
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  have hd01 : d0 ≠ d1 := by simp [d0, d1, Fin.ext_iff]
  have hL0_pos : 0 < L d0 := lt_of_le_of_lt (Nat.zero_le _) (x₀ d0).2
  have hslice_time : ∀ a₀ : Fin (L d0), R ≤ (slicePlaqs P d0 a₀).card := by
    intro a₀
    let k₀ : ℕ := (a₀.1 + L d0 - (x₀ d0).1) % L d0
    have hk₀ : k₀ < L d0 := Nat.mod_lt _ hL0_pos
    let x₁ : SiteD D L := shiftSite x₀ d1 R
    let w₀ : SiteD D L := shiftSite x₀ d0 k₀
    let w₁ : SiteD D L := shiftSite x₁ d0 k₀
    have hw₀_d0 : w₀ d0 = a₀ := by
      apply Fin.ext
      rw [shiftSite_apply_same, Nat.add_mod_mod]
      have hx := (x₀ d0).2
      have ha := a₀.2
      rw [show (x₀ d0).1 + (a₀.1 + L d0 - (x₀ d0).1) = a₀.1 + L d0 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt ha]
    have hw₁_d0 : w₁ d0 = a₀ := by
      apply Fin.ext
      rw [shiftSite_apply_same, show x₁ d0 = x₀ d0 from shiftSite_apply_ne x₀ hd01 R,
        ← shiftSite_apply_same x₀ d0 k₀]
      exact congrArg Fin.val hw₀_d0
    let S : Finset (SiteD D L) := sliceComp P d0 a₀ w₀
    by_contra hlt
    push Not at hlt
    have hw₁_not : w₁ ∉ S := by
      intro hmem
      have hreach : Relation.ReflTransGen (sliceRel P d0 a₀) w₀ w₁ :=
        mem_sliceComp_iff.mp hmem
      have hw_mod : (w₁ d1).1 = ((w₀ d1).1 + R) % L d1 := by
        have h1 : w₀ d1 = x₀ d1 := shiftSite_apply_ne x₀ hd01.symm k₀
        have h2 : w₁ d1 = x₁ d1 := shiftSite_apply_ne x₁ hd01.symm k₀
        rw [h1, h2, show x₁ d1 = (shiftSite x₀ d1 R) d1 from rfl, shiftSite_apply_same]
      have hge := slicePlaqs_card_ge_dist P d0 d1 a₀ hreach R hR hw_mod
      exact absurd hge (Nat.not_le.mpr hlt)
    obtain ⟨ω, hω, hωne⟩ := z3_root
    have hmp := measurePreserving_sliceSheetAct (D := D) (L := L) hω d0 a₀ S
    have h_fluct_inv : ∀ U : LinkConfigD D L,
        (∏ p ∈ P, su3dPlaqFluct β (plaquetteD (sliceSheetAct hω d0 a₀ S U) p)) =
          ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) := fun U =>
      Finset.prod_congr rfl fun p hp => congrArg (su3dPlaqFluct β)
        (plaquetteD_sliceSheetAct_eq_of hω d0 a₀ S U p (sliceComp_closed P d0 a₀ w₀ p hp))
    have h_p0 : ∀ U : LinkConfigD D L,
        polyakovD x₀ d0 (sliceSheetAct hω d0 a₀ S U) =
          su3CenterElem hω * polyakovD x₀ d0 U := fun U => by
      refine lineHolonomyD_sliceSheetAct_of_eq hω x₀ d0 a₀ S (L d0) le_rfl U ⟨⟨k₀, hk₀⟩, hw₀_d0⟩ ?_
      intro i hi
      have heq_idx : i = ⟨k₀, hk₀⟩ := Fin.ext (shiftSite_coord_inj x₀ d0 i.2 hk₀
        (hi.trans hw₀_d0.symm))
      subst heq_idx
      exact mem_sliceComp_self P d0 a₀ w₀
    have h_p1 : ∀ U : LinkConfigD D L,
        polyakovD x₁ d0 (sliceSheetAct hω d0 a₀ S U) = polyakovD x₁ d0 U := fun U => by
      refine lineHolonomyD_sliceSheetAct_of_disjoint hω x₁ d0 a₀ S (L d0) U fun i ⟨hi_eq, hiS⟩ => ?_
      have heq_idx : i = ⟨k₀, hk₀⟩ := Fin.ext (shiftSite_coord_inj x₁ d0 i.2 hk₀
        (hi_eq.trans hw₁_d0.symm))
      subst heq_idx
      exact hw₁_not hiS
    have hc_cont : Continuous (fun U : LinkConfigD D L =>
        ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
          ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ)) := by
      have hp0 : Continuous (fun U : LinkConfigD D L => (polyakovD x₀ d0 U).mat.trace) :=
        SU3.continuous_trace.comp (continuous_lineHolonomyD x₀ d0 (L d0))
      have hp1 : Continuous (fun U : LinkConfigD D L => star (polyakovD x₁ d0 U).mat.trace) :=
        continuous_star.comp (SU3.continuous_trace.comp (continuous_lineHolonomyD x₁ d0 (L d0)))
      have hpf : Continuous (fun U : LinkConfigD D L =>
          ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) :=
        continuous_finsetProd P fun p _ =>
          (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p)
      exact (hp0.mul hp1).mul (Complex.continuous_ofReal.comp hpf)
    have hc_int : Integrable (fun U : LinkConfigD D L =>
        ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
          ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ)) (linkHaarD D L) :=
      hc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_shift :
        (∫ U : LinkConfigD D L,
          ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L) =
        ω * ∫ U : LinkConfigD D L,
          ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L := by
      have h1 :
          (∫ U : LinkConfigD D L,
            ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
              ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L) =
          ∫ U : LinkConfigD D L,
            ((polyakovD x₀ d0 (sliceSheetAct hω d0 a₀ S U)).mat.trace *
              star (polyakovD x₁ d0 (sliceSheetAct hω d0 a₀ S U)).mat.trace) *
              ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD (sliceSheetAct hω d0 a₀ S U) p) :
                ℝ) : ℂ) ∂linkHaarD D L := by
        conv_lhs =>
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (hmp.map_eq.symm ▸ hc_int.aestronglyMeasurable)]
      have hpt : ∀ U : LinkConfigD D L,
          ((polyakovD x₀ d0 (sliceSheetAct hω d0 a₀ S U)).mat.trace *
            star (polyakovD x₁ d0 (sliceSheetAct hω d0 a₀ S U)).mat.trace) *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD (sliceSheetAct hω d0 a₀ S U) p) : ℝ) : ℂ) =
          ω * (((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ)) := fun U => by
        rw [h_p0, h_p1, h_fluct_inv, su3CenterElem_trace]; ring
      conv_lhs => rw [h1]
      simp_rw [hpt, integral_const_mul]
    have hzero_mul : (1 - ω) * ∫ U : LinkConfigD D L,
        ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
          ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact h_shift
    have hc_zero :
        (∫ U : LinkConfigD D L,
          ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L) = 0 :=
      (mul_eq_zero.mp hzero_mul).resolve_left (sub_ne_zero.mpr hωne.symm)
    have hre :
        (∫ U : LinkConfigD D L,
          ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace).re *
            (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) =
        (∫ U : LinkConfigD D L,
          ((polyakovD x₀ d0 U).mat.trace * star (polyakovD x₁ d0 U).mat.trace) *
            ((∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) : ℝ) : ℂ) ∂linkHaarD D L).re := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc_int]
      refine integral_congr_ae (ae_of_all _ fun U => ?_)
      dsimp only
      conv_rhs =>
        rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
    exact hne (by rw [hre, hc_zero, Complex.zero_re])
  have hdisj : ∀ a₁ ∈ (Finset.univ : Finset (Fin (L d0))),
      ∀ a₂ ∈ (Finset.univ : Finset (Fin (L d0))),
      a₁ ≠ a₂ → Disjoint (slicePlaqs P d0 a₁) (slicePlaqs P d0 a₂) := by
    intro a₁ _ a₂ _ hne_a
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne_a ((Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1)
  have hsub : Finset.univ.biUnion (fun a₀ : Fin (L d0) => slicePlaqs P d0 a₀) ⊆ P :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  calc
    R * L d0 = ∑ _a₀ : Fin (L d0), R := by simp [Nat.mul_comm]
    _ ≤ ∑ a₀ : Fin (L d0), (slicePlaqs P d0 a₀).card :=
          Finset.sum_le_sum fun a₀ _ => hslice_time a₀
    _ = (Finset.univ.biUnion (fun a₀ : Fin (L d0) => slicePlaqs P d0 a₀)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ P.card := Finset.card_le_card hsub

/-! ### Boundary-Anchored Polymer Counting -/

open scoped Classical in
/-- Connected components of `P` all intersect boundary `B`. -/
def IsAnchoredAt {D : ℕ} {L : Fin D → ℕ} (P B : Finset (PlaqD D L)) : Prop :=
  ∀ p ∈ P, ∃ q ∈ compIn P p, q ∈ B

open scoped Classical in
theorem sum_anchored_le_prod_conn {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D)
    (hL : ∀ α, 3 ≤ L α) (B : Finset (PlaqD D L)) (q₀ : ℝ) (hq0 : 0 ≤ q₀)
    (hdeg : 4 * (plaqMaxDeg D : ℝ) * q₀ < 1) :
    ∑ P ∈ (Finset.univ : Finset (Finset (PlaqD D L))).filter (fun P => IsAnchoredAt P B),
        q₀ ^ P.card ≤
      ∏ _r ∈ B, (1 + q₀ / (1 - 4 * (plaqMaxDeg D : ℝ) * q₀)) := by
  have : ∀ μ, NeZero (L μ) := fun μ => ⟨by have := hL μ; omega⟩
  have hD2 : 2 ≤ D := by omega
  induction B using Finset.induction_on with
  | empty =>
    have hfilt : (Finset.univ : Finset (Finset (PlaqD D L))).filter
        (fun P => IsAnchoredAt P ∅) = {∅} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hanc
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases hanc p hp with ⟨q, _, hq⟩
        exact Finset.notMem_empty q hq
      · intro hP p hp
        subst hP
        exact absurd hp (Finset.notMem_empty p)
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero, Finset.prod_empty]
  | @insert r B hr ih =>
    let connAt : Finset (Finset (PlaqD D L)) :=
      insert ∅ (Finset.univ.filter fun C : Finset (PlaqD D L) =>
        1 ≤ C.card ∧ r ∈ C ∧ IsConnectedOn plaqSharesLink C)
    let fam : Finset (Finset (PlaqD D L)) :=
      (Finset.univ : Finset (Finset (PlaqD D L))).filter (fun P => IsAnchoredAt P (insert r B))
    let famB : Finset (Finset (PlaqD D L)) :=
      (Finset.univ : Finset (Finset (PlaqD D L))).filter (fun P => IsAnchoredAt P B)
    let f : Finset (PlaqD D L) → Finset (PlaqD D L) × Finset (PlaqD D L) := fun P =>
      let C := if r ∈ P then compIn P r else ∅
      (C, P \ C)
    have hf_mem : ∀ P ∈ fam, f P ∈ connAt ×ˢ famB := by
      intro P hP
      have hanc : IsAnchoredAt P (insert r B) := (Finset.mem_filter.mp hP).2
      dsimp only [f]
      by_cases hrP : r ∈ P
      · simp only [hrP, ↓reduceIte]
        have hC_conn : compIn P r ∈ connAt := by
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩)
          · exact Finset.card_pos.mpr ⟨r, mem_compIn_iff.mpr ⟨hrP, .refl⟩⟩
          · exact mem_compIn_iff.mpr ⟨hrP, .refl⟩
          · exact compIn_connected P r
        have hP'_anc : IsAnchoredAt (P \ compIn P r) B := by
          intro p hp
          rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpC⟩
          have hsub_comp : compIn P p ⊆ P \ compIn P r := by
            intro z hz
            rcases mem_compIn_iff.mp hz with ⟨hzP, hpz⟩
            refine Finset.mem_sdiff.mpr ⟨hzP, fun hzC => hpC ?_⟩
            rcases mem_compIn_iff.mp hzC with ⟨_, hrz⟩
            exact mem_compIn_iff.mpr ⟨hpP, hrz.trans (relP_symm hpz)⟩
          have hcomp_eq : compIn (P \ compIn P r) p = compIn P p := by
            ext z
            simp only [mem_compIn_iff]
            constructor
            · rintro ⟨hz, hpz⟩
              refine ⟨(Finset.mem_sdiff.mp hz).1, ?_⟩
              clear hz
              induction hpz with
              | refl => exact .refl
              | @tail a b _ hab ih2 =>
                exact ih2.tail ⟨(Finset.mem_sdiff.mp hab.1).1,
                  (Finset.mem_sdiff.mp hab.2.1).1, hab.2.2⟩
            · rintro ⟨hzP, hpz⟩
              refine ⟨hsub_comp (mem_compIn_iff.mpr ⟨hzP, hpz⟩), ?_⟩
              clear hzP
              induction hpz with
              | refl => exact .refl
              | @tail a b hpa hab ih2 =>
                have haP : a ∈ compIn P p := mem_compIn_iff.mpr ⟨hab.1, hpa⟩
                have hbP : b ∈ compIn P p := mem_compIn_iff.mpr ⟨hab.2.1, hpa.tail hab⟩
                exact ih2.tail ⟨hsub_comp haP, hsub_comp hbP, hab.2.2⟩
          rcases hanc p hpP with ⟨q, hqp, hq_in⟩
          rcases Finset.mem_insert.mp hq_in with hqr | hqB
          · subst hqr
            exact absurd (mem_compIn_iff.mpr ⟨hpP, relP_symm (mem_compIn_iff.mp hqp).2⟩) hpC
          · exact ⟨q, hcomp_eq ▸ hqp, hqB⟩
        exact Finset.mem_product.mpr ⟨hC_conn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'_anc⟩⟩
      · simp only [hrP, ↓reduceIte, Finset.sdiff_empty]
        have hP_anc : IsAnchoredAt P B := by
          intro p hp
          rcases hanc p hp with ⟨q, hqp, hq_in⟩
          rcases Finset.mem_insert.mp hq_in with rfl | hqB
          · exact absurd (mem_compIn_iff.mp hqp).1 hrP
          · exact ⟨q, hqp, hqB⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_anc⟩⟩
    have hf_inj : ∀ P₁ ∈ fam, ∀ P₂ ∈ fam, f P₁ = f P₂ → P₁ = P₂ := by
      intro P₁ _ P₂ _ heq
      dsimp only [f] at heq
      have h1 : (if r ∈ P₁ then compIn P₁ r else ∅) ⊆ P₁ := by
        split_ifs
        · exact Finset.filter_subset _ _
        · exact Finset.empty_subset _
      have h2 : (if r ∈ P₂ then compIn P₂ r else ∅) ⊆ P₂ := by
        split_ifs
        · exact Finset.filter_subset _ _
        · exact Finset.empty_subset _
      have hU1 : (if r ∈ P₁ then compIn P₁ r else ∅) ∪
          (P₁ \ if r ∈ P₁ then compIn P₁ r else ∅) = P₁ := Finset.union_sdiff_of_subset h1
      have hU2 : (if r ∈ P₂ then compIn P₂ r else ∅) ∪
          (P₂ \ if r ∈ P₂ then compIn P₂ r else ∅) = P₂ := Finset.union_sdiff_of_subset h2
      have hf1 := congrArg Prod.fst heq
      have hf2 := congrArg Prod.snd heq
      dsimp only at hf1 hf2
      rw [← hU1, hf2, hf1, hU2]
    have hpow : ∀ P ∈ fam, q₀ ^ P.card = q₀ ^ (f P).1.card * q₀ ^ (f P).2.card := by
      intro P _
      dsimp only [f]
      have hsub : (if r ∈ P then compIn P r else ∅) ⊆ P := by
        split_ifs
        · exact Finset.filter_subset _ _
        · exact Finset.empty_subset _
      have hcard : P.card = (if r ∈ P then compIn P r else ∅).card +
          (P \ if r ∈ P then compIn P r else ∅).card := by
        rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
      rw [hcard, pow_add]
    have hsum_le :
        ∑ P ∈ fam, q₀ ^ P.card ≤
          (∑ C ∈ connAt, q₀ ^ C.card) * (∑ P' ∈ famB, q₀ ^ P'.card) := by
      calc
        ∑ P ∈ fam, q₀ ^ P.card = ∑ P ∈ fam, q₀ ^ (f P).1.card * q₀ ^ (f P).2.card :=
          Finset.sum_congr rfl hpow
        _ = ∑ q ∈ fam.image f, q₀ ^ q.1.card * q₀ ^ q.2.card :=
              (Finset.sum_image (f := fun q : Finset (PlaqD D L) × Finset (PlaqD D L) =>
                q₀ ^ q.1.card * q₀ ^ q.2.card) (fun a ha b hb h => hf_inj a ha b hb h)).symm
        _ ≤ ∑ q ∈ connAt ×ˢ famB, q₀ ^ q.1.card * q₀ ^ q.2.card :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem)
                fun _ _ _ => mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _)
        _ = ∑ x ∈ connAt, ∑ y ∈ famB, q₀ ^ x.card * q₀ ^ y.card := by
              rw [Finset.sum_product]
        _ = (∑ C ∈ connAt, q₀ ^ C.card) * (∑ P' ∈ famB, q₀ ^ P'.card) :=
              (Finset.sum_mul_sum _ _ _ _).symm
    have hconn_bd : ∑ C ∈ connAt, q₀ ^ C.card ≤ 1 + q₀ / (1 - 4 * (plaqMaxDeg D : ℝ) * q₀) := by
      have hnot : ∅ ∉ Finset.univ.filter (fun C : Finset (PlaqD D L) =>
          1 ≤ C.card ∧ r ∈ C ∧ IsConnectedOn plaqSharesLink C) := by
        simp
      have hsub_r : (Finset.univ.filter fun C : Finset (PlaqD D L) =>
            1 ≤ C.card ∧ r ∈ C ∧ IsConnectedOn plaqSharesLink C) ⊆
          Finset.univ.filter fun S : Finset (PlaqD D L) =>
            0 + 1 ≤ S.card ∧ (S ∩ {r}).Nonempty ∧ IsConnectedOn plaqSharesLink S := by
        intro C hC
        rcases Finset.mem_filter.mp hC with ⟨_, h1, hrC, hconn⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1,
          ⟨r, Finset.mem_inter.mpr ⟨hrC, Finset.mem_singleton_self r⟩⟩, hconn⟩
      have hanc := boundary_anchored_plaq_sum_ge_le hD2 ({r} : Finset (PlaqD D L)) q₀ 0 hq0 hdeg
      have hr1 : ∑ C ∈ Finset.univ.filter (fun C : Finset (PlaqD D L) =>
            1 ≤ C.card ∧ r ∈ C ∧ IsConnectedOn plaqSharesLink C), q₀ ^ C.card ≤
          q₀ / (1 - 4 * (plaqMaxDeg D : ℝ) * q₀) := by
        calc
          _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (PlaqD D L) =>
                0 + 1 ≤ S.card ∧ (S ∩ {r}).Nonempty ∧ IsConnectedOn plaqSharesLink S),
              q₀ ^ S.card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => pow_nonneg hq0 _
          _ ≤ (({r} : Finset (PlaqD D L)).card : ℝ) *
                (q₀ * (4 * (plaqMaxDeg D : ℝ) * q₀) ^ 0 / (1 - 4 * (plaqMaxDeg D : ℝ) * q₀)) :=
            hanc
          _ = q₀ / (1 - 4 * (plaqMaxDeg D : ℝ) * q₀) := by simp
      rw [Finset.sum_insert hnot, Finset.card_empty, pow_zero]
      linarith
    rw [Finset.prod_insert hr]
    exact hsum_le.trans (mul_le_mul hconn_bd ih (Finset.sum_nonneg fun _ _ => pow_nonneg hq0 _)
      (by positivity))

end

end BotgeAnalysisLean
