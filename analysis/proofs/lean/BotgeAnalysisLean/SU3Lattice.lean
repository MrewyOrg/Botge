/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Haar

/-!
# Periodic 2D `SU(3)` Lattice Configurations, Haar Measures, and Time Reflection

Defines shared periodic lattice gauge spaces and normalized Haar product measures used across
Osterwalder–Schrader reflection positivity (`SU3OSReflection`) and end-to-end Migdal derivations:

1. `finWrapSucc` / `finWrapPred` modular indices on `Fin n` and cyclic Polyakov telescoping.
2. Spatial-slice Polyakov loops `slicePolyakov` and periodic slice gauge transformations
   `sliceGaugeAct` with Haar invariance `measurePreserving_sliceGaugeAct`.
3. `CylinderLinkConfig L T` (periodic in space, open in time) with Wilson action, gauge & `ℤ₃`
   center invariance, compact Borel topology, and Haar measure `cylinderHaar L T`.
4. `TorusLinkConfig L T` (periodic in both space and time) with gauge & `ℤ₃` center invariance and
   Haar measure `torusHaar L T`.
5. `SpherePlaquetteConfig A` (genus-0 sphere with `A - 1` independent plaquettes and Bianchi closing
   face) with conjugation invariance and Haar measure `sphereHaar A`.
6. `ReflectConfig L T` (`(2T + 2)`-slice cylinder with `2T + 1` plaquette rows split across the
   `t = 0` bond hyperplane) with time-reflection involution `reflectTheta`, reflection invariance
   of `reflectWilsonAction`, periodic gauge & `ℤ₃` center invariance, and `reflectHaar L T`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory TopologicalSpace

/-! ### Cyclic Modular Indexing and Spatial-Slice Polyakov Gauge Action -/

/-- Cyclic successor `(i + 1) mod n` on `Fin n`. -/
def finWrapSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n`. -/
def finWrapPred {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

theorem finWrapSucc_finWrapPred {n : ℕ} (i : Fin n) : finWrapSucc (finWrapPred i) = i := by
  apply Fin.ext
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  simp only [finWrapSucc, finWrapPred]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsub : i.1 + n - 1 + 1 = i.1 + n := by omega
  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem finWrapPred_finWrapSucc {n : ℕ} (i : Fin n) : finWrapPred (finWrapSucc i) = i := by
  apply Fin.ext
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  simp only [finWrapPred, finWrapSucc]
  have h1 : (i.1 + 1) % n + n - 1 = (i.1 + 1) % n + (n - 1) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : i.1 + 1 + (n - 1) = i.1 + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Spatial-slice Polyakov loop `∏_{r=0}^{L-1} s(r)`. -/
noncomputable def slicePolyakov {L : ℕ} (s : Fin L → SU3) : SU3 :=
  (List.ofFn s).prod

/-- Periodic spatial-slice gauge transformation `s(r) ↦ g(r) s(r) g(r + 1)⁻¹`. -/
noncomputable def sliceGaugeAct {L : ℕ} (g s : Fin L → SU3) : Fin L → SU3 :=
  fun r => g r * s r * (g (finWrapSucc r))⁻¹

theorem sliceGaugeAct_one {L : ℕ} (s : Fin L → SU3) :
    sliceGaugeAct (fun _ => 1) s = s := by
  funext r
  simp [sliceGaugeAct]

theorem sliceGaugeAct_comp {L : ℕ} (g₁ g₂ s : Fin L → SU3) :
    sliceGaugeAct g₁ (sliceGaugeAct g₂ s) = sliceGaugeAct (fun r => g₁ r * g₂ r) s := by
  funext r
  simp [sliceGaugeAct, _root_.mul_inv_rev, mul_assoc]

private theorem telescope_wrap_prefix {L : ℕ} (hL : 0 < L) (g u : Fin L → SU3)
    (k : ℕ) (hk : k < L) :
    (List.ofFn fun i : Fin k =>
        g ⟨i.1, by omega⟩ * u ⟨i.1, by omega⟩ * (g (finWrapSucc ⟨i.1, by omega⟩))⁻¹).prod =
      g ⟨0, hL⟩ * (List.ofFn fun i : Fin k => u ⟨i.1, by omega⟩).prod *
        (g ⟨k, hk⟩)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
    have hk_lt : k < L := by omega
    have ih' := ih hk_lt
    have hwrap : finWrapSucc ⟨k, hk_lt⟩ = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      simp [finWrapSucc, Nat.mod_eq_of_lt hk]
    have hleft :
        (List.ofFn fun i : Fin k =>
            g ⟨i.1, by omega⟩ * u ⟨i.1, by omega⟩ *
              (g (finWrapSucc ⟨i.1, by omega⟩))⁻¹).prod =
          (List.ofFn fun i : Fin k =>
            g ⟨i.castSucc.1, by omega⟩ * u ⟨i.castSucc.1, by omega⟩ *
              (g (finWrapSucc ⟨i.castSucc.1, by omega⟩))⁻¹).prod := rfl
    have hright :
        (List.ofFn fun i : Fin k => u ⟨i.1, by omega⟩).prod =
          (List.ofFn fun i : Fin k => u ⟨i.castSucc.1, by omega⟩).prod := rfl
    change (List.ofFn fun i : Fin k =>
        g ⟨i.castSucc.1, by omega⟩ * u ⟨i.castSucc.1, by omega⟩ *
          (g (finWrapSucc ⟨i.castSucc.1, by omega⟩))⁻¹).prod *
        (g ⟨(Fin.last k).1, by omega⟩ * u ⟨(Fin.last k).1, by omega⟩ *
          (g (finWrapSucc ⟨(Fin.last k).1, by omega⟩))⁻¹) =
      g ⟨0, hL⟩ * ((List.ofFn fun i : Fin k => u ⟨i.castSucc.1, by omega⟩).prod *
        u ⟨(Fin.last k).1, by omega⟩) * (g ⟨k + 1, hk⟩)⁻¹
    have hlast_idx : (⟨(Fin.last k).1, by omega⟩ : Fin L) = ⟨k, hk_lt⟩ := rfl
    rw [← hleft, ← hright, ih', hlast_idx, hwrap]
    simp only [mul_assoc, inv_mul_cancel_left]

theorem telescope_wrap_prod {L : ℕ} (hL : 0 < L) (g u : Fin L → SU3) :
    (List.ofFn fun r : Fin L => g r * u r * (g (finWrapSucc r))⁻¹).prod =
      g ⟨0, hL⟩ * (List.ofFn u).prod * (g ⟨0, hL⟩)⁻¹ := by
  rcases Nat.exists_eq_succ_of_ne_zero hL.ne' with ⟨L', rfl⟩
  rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
  have hpre := telescope_wrap_prefix hL g u L' (Nat.lt_succ_self L')
  have hwrap : finWrapSucc (Fin.last L') = ⟨0, hL⟩ := by
    apply Fin.ext
    simp [finWrapSucc, Fin.last]
  have hleft :
      (List.ofFn fun i : Fin L' =>
          g i.castSucc * u i.castSucc * (g (finWrapSucc i.castSucc))⁻¹).prod =
        (List.ofFn fun i : Fin L' =>
          g ⟨i.1, by omega⟩ * u ⟨i.1, by omega⟩ *
            (g (finWrapSucc ⟨i.1, by omega⟩))⁻¹).prod := rfl
  have hright :
      (List.ofFn fun i : Fin L' => u i.castSucc).prod =
        (List.ofFn fun i : Fin L' => u ⟨i.1, by omega⟩).prod := rfl
  rw [hleft, hright, hpre, hwrap]
  have hlast : (⟨L', Nat.lt_succ_self L'⟩ : Fin (L' + 1)) = Fin.last L' := rfl
  rw [hlast]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem slicePolyakov_gaugeAct {L : ℕ} (hL : 0 < L) (g s : Fin L → SU3) :
    slicePolyakov (sliceGaugeAct g s) =
      g ⟨0, hL⟩ * slicePolyakov s * (g ⟨0, hL⟩)⁻¹ :=
  telescope_wrap_prod hL g s

theorem continuous_sliceGaugeAct {L : ℕ} (g : Fin L → SU3) :
    Continuous (sliceGaugeAct g) :=
  continuous_pi fun r =>
    (continuous_const.mul (continuous_apply r)).mul continuous_const

private theorem measurePreserving_pi_row {L : ℕ} (φ : Fin L → SU3 → SU3)
    (hφ : ∀ r, MeasurePreserving (φ r) su3Haar su3Haar) :
    MeasurePreserving (fun u (r : Fin L) => φ r (u r)) (rowHaar L) (rowHaar L) where
  measurable := measurable_pi_iff.mpr fun r => (hφ r).measurable.comp (measurable_pi_apply r)
  map_eq := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hmeas : Measurable (fun (u : Fin L → SU3) (r : Fin L) => φ r (u r)) :=
      measurable_pi_iff.mpr fun r => (hφ r).measurable.comp (measurable_pi_apply r)
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun (u : Fin L → SU3) (r : Fin L) => φ r (u r)) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun r => φ r ⁻¹' s r := by
      ext u; simp [Set.mem_pi]
    unfold rowHaar
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun r _ => ?_
    exact (hφ r).measure_preimage (hs r).nullMeasurableSet

theorem measurePreserving_sliceGaugeAct (L : ℕ) (g : Fin L → SU3) :
    MeasurePreserving (sliceGaugeAct g) (rowHaar L) (rowHaar L) := by
  refine measurePreserving_pi_row (fun r x => g r * x * (g (finWrapSucc r))⁻¹) fun r => ?_
  exact (measurePreserving_su3Haar_mul_right (g (finWrapSucc r))⁻¹).comp
    (measurePreserving_su3Haar_mul_left (g r))

theorem measurePreserving_rowHaar_inv (L : ℕ) :
    MeasurePreserving (fun u : Fin L → SU3 => fun r => (u r)⁻¹) (rowHaar L) (rowHaar L) :=
  measurePreserving_pi_row (fun _ x => x⁻¹) fun _ => measurePreserving_su3Haar_inv

/-! ### Periodic Cylinder Configurations (`CylinderLinkConfig L T`) -/

/-- `L × T` cylinder link configuration: periodic in space (`Fin L`), open in time (`Fin T`). -/
structure CylinderLinkConfig (L T : ℕ) where
  /-- Horizontal spatial links `U^x(r, t)`. -/
  horiz : Fin L → Fin (T + 1) → SU3
  /-- Vertical temporal links `U^t(r, t)`. -/
  vert : Fin L → Fin T → SU3

@[ext]
theorem CylinderLinkConfig.ext {L T : ℕ} {U V : CylinderLinkConfig L T}
    (hh : U.horiz = V.horiz) (hv : U.vert = V.vert) : U = V := by
  cases U; cases V; simp only at hh hv; subst hh; subst hv; rfl

noncomputable instance {L T : ℕ} : One (CylinderLinkConfig L T) where
  one := ⟨fun _ _ => 1, fun _ _ => 1⟩

/-- Periodic cylinder gauge transformation `g : Fin L → Fin (T + 1) → SU3`. -/
abbrev CylinderGauge (L T : ℕ) : Type := Fin L → Fin (T + 1) → SU3

/-- Gauge transformation action on a cylinder link configuration. -/
noncomputable def cylinderGaugeAct {L T : ℕ} (g : CylinderGauge L T)
    (U : CylinderLinkConfig L T) : CylinderLinkConfig L T where
  horiz r t := g r t * U.horiz r t * (g (finWrapSucc r) t)⁻¹
  vert r t := g r t.castSucc * U.vert r t * (g r t.succ)⁻¹

/-- Elementary cylinder plaquette holonomy `U_p(r, t)`. -/
noncomputable def cylinderPlaquette {L T : ℕ} (U : CylinderLinkConfig L T)
    (r : Fin L) (t : Fin T) : SU3 :=
  U.horiz r t.castSucc * U.vert (finWrapSucc r) t *
    (U.horiz r t.succ)⁻¹ * (U.vert r t)⁻¹

theorem cylinderPlaquette_gaugeAct {L T : ℕ} (g : CylinderGauge L T)
    (U : CylinderLinkConfig L T) (r : Fin L) (t : Fin T) :
    cylinderPlaquette (cylinderGaugeAct g U) r t =
      g r t.castSucc * cylinderPlaquette U r t * (g r t.castSucc)⁻¹ := by
  unfold cylinderPlaquette cylinderGaugeAct
  dsimp only
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- Fundamental Wilson action on a cylinder `L × T`. -/
noncomputable def cylinderWilsonAction {L T : ℕ} (β : ℝ) (U : CylinderLinkConfig L T) : ℝ :=
  (β / 3) * ∑ r : Fin L, ∑ t : Fin T, (3 - (cylinderPlaquette U r t).mat.trace.re)

theorem cylinderWilsonAction_gauge_invariant {L T : ℕ} (β : ℝ) (g : CylinderGauge L T)
    (U : CylinderLinkConfig L T) :
    cylinderWilsonAction β (cylinderGaugeAct g U) = cylinderWilsonAction β U := by
  unfold cylinderWilsonAction
  refine congrArg ((β / 3) * ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_)
  refine congrArg (fun z : ℂ => 3 - z.re) ?_
  rw [cylinderPlaquette_gaugeAct, SU3.trace_conj]

theorem cylinderWilsonAction_nonneg {L T : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : CylinderLinkConfig L T) : 0 ≤ cylinderWilsonAction β U := by
  unfold cylinderWilsonAction
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => ?_
  linarith [(cylinderPlaquette U r t).trace_re_le_three]

/-- Spatial Polyakov loop at time slice `t` on a cylinder. -/
noncomputable def cylinderPolyakov {L T : ℕ} (U : CylinderLinkConfig L T)
    (t : Fin (T + 1)) : SU3 :=
  slicePolyakov fun r => U.horiz r t

theorem cylinderPolyakov_gaugeAct {L T : ℕ} (hL : 0 < L) (g : CylinderGauge L T)
    (U : CylinderLinkConfig L T) (t : Fin (T + 1)) :
    cylinderPolyakov (cylinderGaugeAct g U) t =
      g ⟨0, hL⟩ t * cylinderPolyakov U t * (g ⟨0, hL⟩ t)⁻¹ :=
  slicePolyakov_gaugeAct hL (fun r => g r t) (fun r => U.horiz r t)

/-- `ℤ₃` center shift on the `r = 0` spatial slice of a cylinder. -/
noncomputable def cylinderCenterAct {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : CylinderLinkConfig L T) : CylinderLinkConfig L T where
  horiz r t := if r.1 = 0 then su3CenterElem hω * U.horiz r t else U.horiz r t
  vert r t := U.vert r t

theorem cylinderCenterAct_plaquette {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : CylinderLinkConfig L T) (r : Fin L) (t : Fin T) :
    cylinderPlaquette (cylinderCenterAct hω U) r t = cylinderPlaquette U r t := by
  unfold cylinderPlaquette cylinderCenterAct
  dsimp only
  split_ifs with hr
  · have hcomm2 :
        (U.horiz r t.succ)⁻¹ * (su3CenterElem hω)⁻¹ =
          (su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹ := by
      have hc := su3CenterElem_comm hω (U.horiz r t.succ)
      simpa [_root_.mul_inv_rev] using congrArg (· ⁻¹) hc
    rw [_root_.mul_inv_rev, hcomm2]
    calc
      (su3CenterElem hω * U.horiz r t.castSucc) * U.vert (finWrapSucc r) t *
          ((su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹) * (U.vert r t)⁻¹
          = (U.horiz r t.castSucc * su3CenterElem hω) * U.vert (finWrapSucc r) t *
            ((su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹) * (U.vert r t)⁻¹ := by
            rw [su3CenterElem_comm hω]
      _ = U.horiz r t.castSucc * (su3CenterElem hω * U.vert (finWrapSucc r) t) *
            ((su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹) * (U.vert r t)⁻¹ := by
            simp only [mul_assoc]
      _ = U.horiz r t.castSucc * (U.vert (finWrapSucc r) t * su3CenterElem hω) *
            ((su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹) * (U.vert r t)⁻¹ := by
            rw [su3CenterElem_comm hω]
      _ = U.horiz r t.castSucc * U.vert (finWrapSucc r) t * (U.horiz r t.succ)⁻¹ *
            (U.vert r t)⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel_left]
  · rfl

theorem cylinderCenterAct_wilsonAction {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (β : ℝ)
    (U : CylinderLinkConfig L T) :
    cylinderWilsonAction β (cylinderCenterAct hω U) = cylinderWilsonAction β U := by
  unfold cylinderWilsonAction
  refine congrArg ((β / 3) * ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_)
  rw [cylinderCenterAct_plaquette]

theorem cylinderCenterAct_polyakov {L T : ℕ} (hL : 0 < L) {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : CylinderLinkConfig L T) (t : Fin (T + 1)) :
    cylinderPolyakov (cylinderCenterAct hω U) t =
      su3CenterElem hω * cylinderPolyakov U t := by
  rcases Nat.exists_eq_succ_of_ne_zero hL.ne' with ⟨L', rfl⟩
  unfold cylinderPolyakov slicePolyakov cylinderCenterAct
  rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
  have hhead : (0 : Fin (L' + 1)).1 = 0 := rfl
  simp only [hhead, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    mul_assoc]

/-- Product equivalence for `CylinderLinkConfig L T`. -/
def cylinderLinkEquiv (L T : ℕ) :
    CylinderLinkConfig L T ≃ (Fin L → Fin (T + 1) → SU3) × (Fin L → Fin T → SU3) where
  toFun U := (U.horiz, U.vert)
  invFun p := ⟨p.1, p.2⟩
  left_inv U := by cases U; rfl
  right_inv p := by cases p; rfl

noncomputable instance (L T : ℕ) : TopologicalSpace (CylinderLinkConfig L T) :=
  TopologicalSpace.induced (cylinderLinkEquiv L T) inferInstance

noncomputable instance (L T : ℕ) : MeasurableSpace (CylinderLinkConfig L T) :=
  borel (CylinderLinkConfig L T)

instance (L T : ℕ) : BorelSpace (CylinderLinkConfig L T) := ⟨rfl⟩

/-- Homeomorphism identifying `CylinderLinkConfig L T` with horizontal × vertical grids. -/
noncomputable def cylinderLinkHomeomorph (L T : ℕ) :
    CylinderLinkConfig L T ≃ₜ (Fin L → Fin (T + 1) → SU3) × (Fin L → Fin T → SU3) where
  toEquiv := cylinderLinkEquiv L T
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance (L T : ℕ) : T2Space (CylinderLinkConfig L T) :=
  (cylinderLinkHomeomorph L T).isEmbedding.t2Space

instance (L T : ℕ) : SecondCountableTopology (CylinderLinkConfig L T) :=
  (cylinderLinkHomeomorph L T).isInducing.secondCountableTopology

instance (L T : ℕ) : CompactSpace (CylinderLinkConfig L T) :=
  (cylinderLinkHomeomorph L T).symm.compactSpace

/-- Measurable equivalence for `CylinderLinkConfig L T`. -/
noncomputable def cylinderLinkMeasEquiv (L T : ℕ) :
    CylinderLinkConfig L T ≃ᵐ (Fin L → Fin (T + 1) → SU3) × (Fin L → Fin T → SU3) :=
  (cylinderLinkHomeomorph L T).toMeasurableEquiv

/-- Normalized product Haar measure on `CylinderLinkConfig L T`. -/
noncomputable def cylinderHaar (L T : ℕ) : Measure (CylinderLinkConfig L T) :=
  ((gridHaar L (T + 1)).prod (gridHaar L T)).map (cylinderLinkMeasEquiv L T).symm

instance (L T : ℕ) : IsProbabilityMeasure (cylinderHaar L T) :=
  (Measure.isProbabilityMeasure_map_iff
    (cylinderLinkMeasEquiv L T).symm.measurable.aemeasurable).mpr inferInstance

theorem continuous_cylinderPlaquette {L T : ℕ} (r : Fin L) (t : Fin T) :
    Continuous (fun U : CylinderLinkConfig L T => cylinderPlaquette U r t) := by
  have hc := (cylinderLinkHomeomorph L T).continuous
  have hh1 : Continuous (fun U : CylinderLinkConfig L T => U.horiz r t.castSucc) :=
    (continuous_apply t.castSucc).comp ((continuous_apply r).comp (continuous_fst.comp hc))
  have hh2 : Continuous (fun U : CylinderLinkConfig L T => U.horiz r t.succ) :=
    (continuous_apply t.succ).comp ((continuous_apply r).comp (continuous_fst.comp hc))
  have hv1 : Continuous (fun U : CylinderLinkConfig L T => U.vert (finWrapSucc r) t) :=
    (continuous_apply t).comp ((continuous_apply (finWrapSucc r)).comp (continuous_snd.comp hc))
  have hv2 : Continuous (fun U : CylinderLinkConfig L T => U.vert r t) :=
    (continuous_apply t).comp ((continuous_apply r).comp (continuous_snd.comp hc))
  exact ((hh1.mul hv1).mul hh2.inv).mul hv2.inv

theorem continuous_cylinderWilsonAction {L T : ℕ} (β : ℝ) :
    Continuous (cylinderWilsonAction (L := L) (T := T) β) :=
  continuous_const.mul (continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun t _ =>
    continuous_const.sub (Complex.continuous_re.comp
      (SU3.continuous_trace.comp (continuous_cylinderPlaquette r t))))

/-! ### Periodic Torus Configurations (`TorusLinkConfig L T`) -/

/-- `L × T` torus link configuration: doubly periodic in space (`Fin L`) and time (`Fin T`). -/
structure TorusLinkConfig (L T : ℕ) where
  /-- Horizontal spatial links `U^x(r, t)`. -/
  horiz : Fin L → Fin T → SU3
  /-- Vertical temporal links `U^t(r, t)`. -/
  vert : Fin L → Fin T → SU3

@[ext]
theorem TorusLinkConfig.ext {L T : ℕ} {U V : TorusLinkConfig L T}
    (hh : U.horiz = V.horiz) (hv : U.vert = V.vert) : U = V := by
  cases U; cases V; simp only at hh hv; subst hh; subst hv; rfl

noncomputable instance {L T : ℕ} : One (TorusLinkConfig L T) where
  one := ⟨fun _ _ => 1, fun _ _ => 1⟩

/-- Doubly periodic torus gauge transformation `g : Fin L → Fin T → SU3`. -/
abbrev TorusGauge (L T : ℕ) : Type := Fin L → Fin T → SU3

/-- Gauge transformation action on a torus link configuration. -/
noncomputable def torusGaugeAct {L T : ℕ} (g : TorusGauge L T)
    (U : TorusLinkConfig L T) : TorusLinkConfig L T where
  horiz r t := g r t * U.horiz r t * (g (finWrapSucc r) t)⁻¹
  vert r t := g r t * U.vert r t * (g r (finWrapSucc t))⁻¹

/-- Elementary torus plaquette holonomy `U_p(r, t)`. -/
noncomputable def torusPlaquette {L T : ℕ} (U : TorusLinkConfig L T)
    (r : Fin L) (t : Fin T) : SU3 :=
  U.horiz r t * U.vert (finWrapSucc r) t *
    (U.horiz r (finWrapSucc t))⁻¹ * (U.vert r t)⁻¹

theorem torusPlaquette_gaugeAct {L T : ℕ} (g : TorusGauge L T)
    (U : TorusLinkConfig L T) (r : Fin L) (t : Fin T) :
    torusPlaquette (torusGaugeAct g U) r t =
      g r t * torusPlaquette U r t * (g r t)⁻¹ := by
  unfold torusPlaquette torusGaugeAct
  dsimp only
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- Fundamental Wilson action on a torus `L × T`. -/
noncomputable def torusWilsonAction {L T : ℕ} (β : ℝ) (U : TorusLinkConfig L T) : ℝ :=
  (β / 3) * ∑ r : Fin L, ∑ t : Fin T, (3 - (torusPlaquette U r t).mat.trace.re)

theorem torusWilsonAction_gauge_invariant {L T : ℕ} (β : ℝ) (g : TorusGauge L T)
    (U : TorusLinkConfig L T) :
    torusWilsonAction β (torusGaugeAct g U) = torusWilsonAction β U := by
  unfold torusWilsonAction
  refine congrArg ((β / 3) * ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_)
  refine congrArg (fun z : ℂ => 3 - z.re) ?_
  rw [torusPlaquette_gaugeAct, SU3.trace_conj]

theorem torusWilsonAction_nonneg {L T : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : TorusLinkConfig L T) : 0 ≤ torusWilsonAction β U := by
  unfold torusWilsonAction
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => ?_
  linarith [(torusPlaquette U r t).trace_re_le_three]

/-- Spatial Polyakov loop at time slice `t` on a torus. -/
noncomputable def torusPolyakov {L T : ℕ} (U : TorusLinkConfig L T) (t : Fin T) : SU3 :=
  slicePolyakov fun r => U.horiz r t

theorem torusPolyakov_gaugeAct {L T : ℕ} (hL : 0 < L) (g : TorusGauge L T)
    (U : TorusLinkConfig L T) (t : Fin T) :
    torusPolyakov (torusGaugeAct g U) t =
      g ⟨0, hL⟩ t * torusPolyakov U t * (g ⟨0, hL⟩ t)⁻¹ :=
  slicePolyakov_gaugeAct hL (fun r => g r t) (fun r => U.horiz r t)

/-- `ℤ₃` center shift on the `r = 0` spatial slice of a torus. -/
noncomputable def torusCenterAct {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : TorusLinkConfig L T) : TorusLinkConfig L T where
  horiz r t := if r.1 = 0 then su3CenterElem hω * U.horiz r t else U.horiz r t
  vert r t := U.vert r t

theorem torusCenterAct_plaquette {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : TorusLinkConfig L T) (r : Fin L) (t : Fin T) :
    torusPlaquette (torusCenterAct hω U) r t = torusPlaquette U r t := by
  unfold torusPlaquette torusCenterAct
  dsimp only
  split_ifs with hr
  · have hcomm2 :
        (U.horiz r (finWrapSucc t))⁻¹ * (su3CenterElem hω)⁻¹ =
          (su3CenterElem hω)⁻¹ * (U.horiz r (finWrapSucc t))⁻¹ := by
      have hc := su3CenterElem_comm hω (U.horiz r (finWrapSucc t))
      simpa [_root_.mul_inv_rev] using congrArg (· ⁻¹) hc
    rw [_root_.mul_inv_rev, hcomm2]
    calc
      (su3CenterElem hω * U.horiz r t) * U.vert (finWrapSucc r) t *
          ((su3CenterElem hω)⁻¹ * (U.horiz r (finWrapSucc t))⁻¹) * (U.vert r t)⁻¹
          = (U.horiz r t * su3CenterElem hω) * U.vert (finWrapSucc r) t *
            ((su3CenterElem hω)⁻¹ * (U.horiz r (finWrapSucc t))⁻¹) * (U.vert r t)⁻¹ := by
            rw [su3CenterElem_comm hω]
      _ = U.horiz r t * (su3CenterElem hω * U.vert (finWrapSucc r) t) *
            ((su3CenterElem hω)⁻¹ * (U.horiz r (finWrapSucc t))⁻¹) * (U.vert r t)⁻¹ := by
            simp only [mul_assoc]
      _ = U.horiz r t * (U.vert (finWrapSucc r) t * su3CenterElem hω) *
            ((su3CenterElem hω)⁻¹ * (U.horiz r (finWrapSucc t))⁻¹) * (U.vert r t)⁻¹ := by
            rw [su3CenterElem_comm hω]
      _ = U.horiz r t * U.vert (finWrapSucc r) t * (U.horiz r (finWrapSucc t))⁻¹ *
            (U.vert r t)⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel_left]
  · rfl

theorem torusCenterAct_wilsonAction {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (β : ℝ)
    (U : TorusLinkConfig L T) :
    torusWilsonAction β (torusCenterAct hω U) = torusWilsonAction β U := by
  unfold torusWilsonAction
  refine congrArg ((β / 3) * ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_)
  rw [torusCenterAct_plaquette]

theorem torusCenterAct_polyakov {L T : ℕ} (hL : 0 < L) {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : TorusLinkConfig L T) (t : Fin T) :
    torusPolyakov (torusCenterAct hω U) t =
      su3CenterElem hω * torusPolyakov U t := by
  rcases Nat.exists_eq_succ_of_ne_zero hL.ne' with ⟨L', rfl⟩
  unfold torusPolyakov slicePolyakov torusCenterAct
  rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
  have hhead : (0 : Fin (L' + 1)).1 = 0 := rfl
  simp only [hhead, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    mul_assoc]

/-- Product equivalence for `TorusLinkConfig L T`. -/
def torusLinkEquiv (L T : ℕ) :
    TorusLinkConfig L T ≃ (Fin L → Fin T → SU3) × (Fin L → Fin T → SU3) where
  toFun U := (U.horiz, U.vert)
  invFun p := ⟨p.1, p.2⟩
  left_inv U := by cases U; rfl
  right_inv p := by cases p; rfl

noncomputable instance (L T : ℕ) : TopologicalSpace (TorusLinkConfig L T) :=
  TopologicalSpace.induced (torusLinkEquiv L T) inferInstance

noncomputable instance (L T : ℕ) : MeasurableSpace (TorusLinkConfig L T) :=
  borel (TorusLinkConfig L T)

instance (L T : ℕ) : BorelSpace (TorusLinkConfig L T) := ⟨rfl⟩

/-- Homeomorphism identifying `TorusLinkConfig L T` with horizontal × vertical grids. -/
noncomputable def torusLinkHomeomorph (L T : ℕ) :
    TorusLinkConfig L T ≃ₜ (Fin L → Fin T → SU3) × (Fin L → Fin T → SU3) where
  toEquiv := torusLinkEquiv L T
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance (L T : ℕ) : T2Space (TorusLinkConfig L T) :=
  (torusLinkHomeomorph L T).isEmbedding.t2Space

instance (L T : ℕ) : SecondCountableTopology (TorusLinkConfig L T) :=
  (torusLinkHomeomorph L T).isInducing.secondCountableTopology

instance (L T : ℕ) : CompactSpace (TorusLinkConfig L T) :=
  (torusLinkHomeomorph L T).symm.compactSpace

/-- Measurable equivalence for `TorusLinkConfig L T`. -/
noncomputable def torusLinkMeasEquiv (L T : ℕ) :
    TorusLinkConfig L T ≃ᵐ (Fin L → Fin T → SU3) × (Fin L → Fin T → SU3) :=
  (torusLinkHomeomorph L T).toMeasurableEquiv

/-- Normalized product Haar measure on `TorusLinkConfig L T`. -/
noncomputable def torusHaar (L T : ℕ) : Measure (TorusLinkConfig L T) :=
  ((gridHaar L T).prod (gridHaar L T)).map (torusLinkMeasEquiv L T).symm

instance (L T : ℕ) : IsProbabilityMeasure (torusHaar L T) :=
  (Measure.isProbabilityMeasure_map_iff
    (torusLinkMeasEquiv L T).symm.measurable.aemeasurable).mpr inferInstance

/-! ### Genus-0 Sphere Plaquette Configurations (`SpherePlaquetteConfig A`) -/

/-- Genus-0 sphere configuration with `A - 1` free faces and 1 Bianchi-constrained face. -/
structure SpherePlaquetteConfig (A : ℕ) where
  /-- Independent plaquettes `U_1, ..., U_{A - 1}`. -/
  free : Fin (A - 1) → SU3

@[ext]
theorem SpherePlaquetteConfig.ext {A : ℕ} {P Q : SpherePlaquetteConfig A}
    (h : P.free = Q.free) : P = Q := by
  cases P; cases Q; simp only at h; subst h; rfl

noncomputable instance {A : ℕ} : One (SpherePlaquetteConfig A) where
  one := ⟨fun _ => 1⟩

/-- Closing plaquette `U_A = (∏_{i=1}^{A-1} U_i)⁻¹` enforcing the spherical Bianchi identity. -/
noncomputable def closingPlaquette {A : ℕ} (P : SpherePlaquetteConfig A) : SU3 :=
  ((List.ofFn P.free).prod)⁻¹

/-- Indexed plaquettes on `S²` with `A ≥ 1` faces. -/
noncomputable def spherePlaquette {A : ℕ} (_hA : 1 ≤ A) (P : SpherePlaquetteConfig A)
    (i : Fin A) : SU3 :=
  if hi : i.1 < A - 1 then P.free ⟨i.1, hi⟩ else closingPlaquette P

theorem spherePlaquette_prod_eq_one {A : ℕ} (hA : 1 ≤ A) (P : SpherePlaquetteConfig A) :
    (List.ofFn (spherePlaquette hA P)).prod = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : A ≠ 0) with ⟨A', rfl⟩
  rw [List.ofFn_succ', List.prod_concat]
  have hsub :
      (List.ofFn fun i : Fin A' => spherePlaquette hA P i.castSucc) = List.ofFn P.free := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, spherePlaquette, Fin.val_castSucc]
      have hj : j < A'.succ - 1 := by simp only [List.length_ofFn] at hj2; omega
      rw [dite_eq_left_of_eq_true (eq_true hj)]
  have hlast : spherePlaquette hA P (Fin.last A') = closingPlaquette P := by
    simp [spherePlaquette, Fin.last]
  rw [hsub, hlast, closingPlaquette, mul_inv_cancel]

/-- Fundamental Wilson action on an `A`-plaquette sphere `S²`. -/
noncomputable def sphereWilsonAction {A : ℕ} (β : ℝ) (P : SpherePlaquetteConfig A) : ℝ :=
  if A = 0 then 0 else
    (β / 3) * ((∑ i : Fin (A - 1), (3 - (P.free i).mat.trace.re)) +
      (3 - (closingPlaquette P).mat.trace.re))

/-- Global conjugation action on a sphere plaquette configuration. -/
noncomputable def sphereConjAct {A : ℕ} (g : SU3) (P : SpherePlaquetteConfig A) :
    SpherePlaquetteConfig A where
  free i := g * P.free i * g⁻¹

private theorem list_prod_conj {α : Type*} [Group α] (g : α) (l : List α) :
    (l.map fun x => g * x * g⁻¹).prod = g * l.prod * g⁻¹ := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [mul_assoc, inv_mul_cancel_left]

theorem closingPlaquette_conjAct {A : ℕ} (g : SU3) (P : SpherePlaquetteConfig A) :
    closingPlaquette (sphereConjAct g P) = g * closingPlaquette P * g⁻¹ := by
  unfold closingPlaquette sphereConjAct
  have hmap : (List.ofFn fun i : Fin (A - 1) => g * P.free i * g⁻¹) =
      (List.ofFn P.free).map fun x => g * x * g⁻¹ := by
    rw [List.map_ofFn]; rfl
  rw [hmap, list_prod_conj, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc]

theorem sphereWilsonAction_conj_invariant {A : ℕ} (β : ℝ) (g : SU3)
    (P : SpherePlaquetteConfig A) :
    sphereWilsonAction β (sphereConjAct g P) = sphereWilsonAction β P := by
  unfold sphereWilsonAction
  split_ifs with h0
  · rfl
  · congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change 3 - (g * P.free i * g⁻¹).mat.trace.re = 3 - (P.free i).mat.trace.re
      rw [SU3.trace_conj]
    · rw [closingPlaquette_conjAct, SU3.trace_conj]

theorem sphereWilsonAction_nonneg {A : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (P : SpherePlaquetteConfig A) : 0 ≤ sphereWilsonAction β P := by
  unfold sphereWilsonAction
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun i _ => by linarith [(P.free i).trace_re_le_three]
    · linarith [(closingPlaquette P).trace_re_le_three]

/-- Coordinate equivalence for `SpherePlaquetteConfig A`. -/
def sphereConfigEquiv (A : ℕ) : SpherePlaquetteConfig A ≃ (Fin (A - 1) → SU3) where
  toFun P := P.free
  invFun f := ⟨f⟩
  left_inv P := by cases P; rfl
  right_inv _ := rfl

noncomputable instance (A : ℕ) : TopologicalSpace (SpherePlaquetteConfig A) :=
  TopologicalSpace.induced (sphereConfigEquiv A) inferInstance

noncomputable instance (A : ℕ) : MeasurableSpace (SpherePlaquetteConfig A) :=
  borel (SpherePlaquetteConfig A)

instance (A : ℕ) : BorelSpace (SpherePlaquetteConfig A) := ⟨rfl⟩

/-- Homeomorphism for `SpherePlaquetteConfig A`. -/
noncomputable def sphereConfigHomeomorph (A : ℕ) :
    SpherePlaquetteConfig A ≃ₜ (Fin (A - 1) → SU3) where
  toEquiv := sphereConfigEquiv A
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance (A : ℕ) : T2Space (SpherePlaquetteConfig A) :=
  (sphereConfigHomeomorph A).isEmbedding.t2Space

instance (A : ℕ) : SecondCountableTopology (SpherePlaquetteConfig A) :=
  (sphereConfigHomeomorph A).isInducing.secondCountableTopology

instance (A : ℕ) : CompactSpace (SpherePlaquetteConfig A) :=
  (sphereConfigHomeomorph A).symm.compactSpace

/-- Measurable equivalence for `SpherePlaquetteConfig A`. -/
noncomputable def sphereConfigMeasEquiv (A : ℕ) :
    SpherePlaquetteConfig A ≃ᵐ (Fin (A - 1) → SU3) :=
  (sphereConfigHomeomorph A).toMeasurableEquiv

/-- Normalized Haar measure on `SpherePlaquetteConfig A`. -/
noncomputable def sphereHaar (A : ℕ) : Measure (SpherePlaquetteConfig A) :=
  (rowHaar (A - 1)).map (sphereConfigMeasEquiv A).symm

instance (A : ℕ) : IsProbabilityMeasure (sphereHaar A) :=
  (Measure.isProbabilityMeasure_map_iff
    (sphereConfigMeasEquiv A).symm.measurable.aemeasurable).mpr inferInstance

/-! ### Time-Reflected `(2T + 2)`-Slice Cylinder (`ReflectConfig L T`) -/

/-- `(2T + 2)`-slice (`2T + 1` plaquette rows) periodic cylinder split across the `t = 0` bond
hyperplane into `neg`, `pos`, and crossing temporal links `cross`. -/
structure ReflectConfig (L T : ℕ) where
  /-- Negative-time half-cylinder (`t < 0` reflected to `[0, T]`). -/
  neg : CylinderLinkConfig L T
  /-- Positive-time half-cylinder (`t > 0` on `[0, T]`). -/
  pos : CylinderLinkConfig L T
  /-- Temporal links crossing the `t = 0` reflection hyperplane. -/
  cross : Fin L → SU3

@[ext]
theorem ReflectConfig.ext {L T : ℕ} {U V : ReflectConfig L T}
    (hn : U.neg = V.neg) (hp : U.pos = V.pos) (hc : U.cross = V.cross) : U = V := by
  cases U; cases V; simp only at hn hp hc; subst hn; subst hp; subst hc; rfl

noncomputable instance {L T : ℕ} : One (ReflectConfig L T) where
  one := ⟨1, 1, fun _ => 1⟩

/-- Crossing plaquette bridging `U.neg.horiz _ 0` and `U.pos.horiz _ 0` across `t = 0`. -/
noncomputable def reflectCrossPlaquette {L T : ℕ} (U : ReflectConfig L T) (r : Fin L) : SU3 :=
  U.neg.horiz r 0 * U.cross (finWrapSucc r) * (U.pos.horiz r 0)⁻¹ * (U.cross r)⁻¹

/-- Crossing Wilson action across the `t = 0` reflection hyperplane. -/
noncomputable def reflectCrossAction {L T : ℕ} (β : ℝ) (U : ReflectConfig L T) : ℝ :=
  (β / 3) * ∑ r : Fin L, (3 - (reflectCrossPlaquette U r).mat.trace.re)

/-- Full Wilson action on the `(2T + 2)`-slice (`2T + 1` plaquette layers) reflected cylinder. -/
noncomputable def reflectWilsonAction {L T : ℕ} (β : ℝ) (U : ReflectConfig L T) : ℝ :=
  cylinderWilsonAction β U.neg + cylinderWilsonAction β U.pos + reflectCrossAction β U

/-- Time-reflection involution `Θ` swapping `neg` and `pos` and inverting crossing links. -/
noncomputable def reflectTheta {L T : ℕ} (U : ReflectConfig L T) : ReflectConfig L T where
  neg := U.pos
  pos := U.neg
  cross r := (U.cross r)⁻¹

theorem reflectTheta_involutive {L T : ℕ} (U : ReflectConfig L T) :
    reflectTheta (reflectTheta U) = U := by
  apply ReflectConfig.ext <;> simp [reflectTheta]

theorem reflectTheta_pos {L T : ℕ} (U : ReflectConfig L T) :
    (reflectTheta U).pos = U.neg := rfl

theorem reflectTheta_neg {L T : ℕ} (U : ReflectConfig L T) :
    (reflectTheta U).neg = U.pos := rfl

theorem reflectCrossPlaquette_theta {L T : ℕ} (U : ReflectConfig L T) (r : Fin L) :
    reflectCrossPlaquette (reflectTheta U) r =
      (U.cross r)⁻¹ * (reflectCrossPlaquette U r)⁻¹ * U.cross r := by
  unfold reflectCrossPlaquette reflectTheta
  dsimp only
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem reflectCrossPlaquette_theta_trace_re {L T : ℕ} (U : ReflectConfig L T) (r : Fin L) :
    (reflectCrossPlaquette (reflectTheta U) r).mat.trace.re =
      (reflectCrossPlaquette U r).mat.trace.re := by
  have hconj : ((U.cross r)⁻¹ * (reflectCrossPlaquette U r)⁻¹ * U.cross r).mat.trace =
      ((reflectCrossPlaquette U r)⁻¹).mat.trace := by
    simpa [inv_inv] using SU3.trace_conj (U.cross r)⁻¹ (reflectCrossPlaquette U r)⁻¹
  rw [reflectCrossPlaquette_theta, hconj, SU3.trace_inv, Complex.star_def, Complex.conj_re]

theorem reflectWilsonAction_theta {L T : ℕ} (β : ℝ) (U : ReflectConfig L T) :
    reflectWilsonAction β (reflectTheta U) = reflectWilsonAction β U := by
  unfold reflectWilsonAction reflectCrossAction reflectTheta
  dsimp only
  have hcross :
      (∑ r : Fin L, (3 - (reflectCrossPlaquette (reflectTheta U) r).mat.trace.re)) =
        ∑ r : Fin L, (3 - (reflectCrossPlaquette U r).mat.trace.re) :=
    Finset.sum_congr rfl fun r _ =>
      congrArg (3 - ·) (reflectCrossPlaquette_theta_trace_re U r)
  change cylinderWilsonAction β U.pos + cylinderWilsonAction β U.neg +
      (β / 3) * ∑ r : Fin L, (3 - (reflectCrossPlaquette (reflectTheta U) r).mat.trace.re) =
    cylinderWilsonAction β U.neg + cylinderWilsonAction β U.pos +
      (β / 3) * ∑ r : Fin L, (3 - (reflectCrossPlaquette U r).mat.trace.re)
  rw [hcross]
  ring

theorem reflectWilsonAction_nonneg {L T : ℕ} {β : ℝ} (hβ : 0 ≤ β) (U : ReflectConfig L T) :
    0 ≤ reflectWilsonAction β U := by
  unfold reflectWilsonAction reflectCrossAction
  refine add_nonneg (add_nonneg (cylinderWilsonAction_nonneg hβ U.neg)
    (cylinderWilsonAction_nonneg hβ U.pos)) ?_
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
  linarith [(reflectCrossPlaquette U r).trace_re_le_three]

/-- Periodic gauge transformation on `ReflectConfig L T`. -/
noncomputable def reflectGaugeAct {L T : ℕ} (gNeg gPos : CylinderGauge L T)
    (U : ReflectConfig L T) : ReflectConfig L T where
  neg := cylinderGaugeAct gNeg U.neg
  pos := cylinderGaugeAct gPos U.pos
  cross r := gNeg r 0 * U.cross r * (gPos r 0)⁻¹

theorem reflectCrossPlaquette_gaugeAct {L T : ℕ} (gNeg gPos : CylinderGauge L T)
    (U : ReflectConfig L T) (r : Fin L) :
    reflectCrossPlaquette (reflectGaugeAct gNeg gPos U) r =
      gNeg r 0 * reflectCrossPlaquette U r * (gNeg r 0)⁻¹ := by
  unfold reflectCrossPlaquette reflectGaugeAct cylinderGaugeAct
  dsimp only
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem reflectWilsonAction_gauge_invariant {L T : ℕ} (β : ℝ)
    (gNeg gPos : CylinderGauge L T) (U : ReflectConfig L T) :
    reflectWilsonAction β (reflectGaugeAct gNeg gPos U) = reflectWilsonAction β U := by
  unfold reflectWilsonAction reflectCrossAction
  dsimp only [reflectGaugeAct]
  rw [cylinderWilsonAction_gauge_invariant, cylinderWilsonAction_gauge_invariant]
  refine congrArg
    (fun s : ℝ => cylinderWilsonAction β U.neg + cylinderWilsonAction β U.pos + (β / 3) * s)
    (Finset.sum_congr rfl fun r _ => ?_)
  refine congrArg (fun z : ℂ => 3 - z.re) ?_
  have hp := reflectCrossPlaquette_gaugeAct gNeg gPos U r
  dsimp only [reflectGaugeAct] at hp
  rw [hp, SU3.trace_conj]

/-- `ℤ₃` center shift on the `r = 0` spatial slice of a reflected cylinder. -/
noncomputable def reflectCenterAct {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : ReflectConfig L T) : ReflectConfig L T where
  neg := cylinderCenterAct hω U.neg
  pos := cylinderCenterAct hω U.pos
  cross := U.cross

theorem reflectCrossPlaquette_centerAct {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : ReflectConfig L T) (r : Fin L) :
    reflectCrossPlaquette (reflectCenterAct hω U) r = reflectCrossPlaquette U r := by
  unfold reflectCrossPlaquette reflectCenterAct cylinderCenterAct
  dsimp only
  split_ifs with hr
  · have hcomm2 :
        (U.pos.horiz r 0)⁻¹ * (su3CenterElem hω)⁻¹ =
          (su3CenterElem hω)⁻¹ * (U.pos.horiz r 0)⁻¹ := by
      have hc := su3CenterElem_comm hω (U.pos.horiz r 0)
      simpa [_root_.mul_inv_rev] using congrArg (· ⁻¹) hc
    rw [_root_.mul_inv_rev, hcomm2]
    calc
      (su3CenterElem hω * U.neg.horiz r 0) * U.cross (finWrapSucc r) *
          ((su3CenterElem hω)⁻¹ * (U.pos.horiz r 0)⁻¹) * (U.cross r)⁻¹
          = (U.neg.horiz r 0 * su3CenterElem hω) * U.cross (finWrapSucc r) *
            ((su3CenterElem hω)⁻¹ * (U.pos.horiz r 0)⁻¹) * (U.cross r)⁻¹ := by
            rw [su3CenterElem_comm hω]
      _ = U.neg.horiz r 0 * (su3CenterElem hω * U.cross (finWrapSucc r)) *
            ((su3CenterElem hω)⁻¹ * (U.pos.horiz r 0)⁻¹) * (U.cross r)⁻¹ := by
            simp only [mul_assoc]
      _ = U.neg.horiz r 0 * (U.cross (finWrapSucc r) * su3CenterElem hω) *
            ((su3CenterElem hω)⁻¹ * (U.pos.horiz r 0)⁻¹) * (U.cross r)⁻¹ := by
            rw [su3CenterElem_comm hω]
      _ = U.neg.horiz r 0 * U.cross (finWrapSucc r) * (U.pos.horiz r 0)⁻¹ *
            (U.cross r)⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel_left]
  · rfl

theorem reflectWilsonAction_centerAct {L T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (β : ℝ)
    (U : ReflectConfig L T) :
    reflectWilsonAction β (reflectCenterAct hω U) = reflectWilsonAction β U := by
  unfold reflectWilsonAction reflectCrossAction
  dsimp only [reflectCenterAct]
  rw [cylinderCenterAct_wilsonAction, cylinderCenterAct_wilsonAction]
  refine congrArg
    (fun s : ℝ => cylinderWilsonAction β U.neg + cylinderWilsonAction β U.pos + (β / 3) * s)
    (Finset.sum_congr rfl fun r _ => ?_)
  refine congrArg (fun W : SU3 => 3 - W.mat.trace.re) ?_
  exact reflectCrossPlaquette_centerAct hω U r

/-- Product equivalence for `ReflectConfig L T`. -/
def reflectConfigEquiv (L T : ℕ) :
    ReflectConfig L T ≃
      CylinderLinkConfig L T × (CylinderLinkConfig L T × (Fin L → SU3)) where
  toFun U := (U.neg, (U.pos, U.cross))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv U := by cases U; rfl
  right_inv p := by cases p; rfl

noncomputable instance (L T : ℕ) : TopologicalSpace (ReflectConfig L T) :=
  TopologicalSpace.induced (reflectConfigEquiv L T) inferInstance

noncomputable instance (L T : ℕ) : MeasurableSpace (ReflectConfig L T) :=
  borel (ReflectConfig L T)

instance (L T : ℕ) : BorelSpace (ReflectConfig L T) := ⟨rfl⟩

/-- Homeomorphism for `ReflectConfig L T`. -/
noncomputable def reflectConfigHomeomorph (L T : ℕ) :
    ReflectConfig L T ≃ₜ
      CylinderLinkConfig L T × (CylinderLinkConfig L T × (Fin L → SU3)) where
  toEquiv := reflectConfigEquiv L T
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance (L T : ℕ) : T2Space (ReflectConfig L T) :=
  (reflectConfigHomeomorph L T).isEmbedding.t2Space

instance (L T : ℕ) : SecondCountableTopology (ReflectConfig L T) :=
  (reflectConfigHomeomorph L T).isInducing.secondCountableTopology

instance (L T : ℕ) : CompactSpace (ReflectConfig L T) :=
  (reflectConfigHomeomorph L T).symm.compactSpace

/-- Measurable equivalence for `ReflectConfig L T`. -/
noncomputable def reflectConfigMeasEquiv (L T : ℕ) :
    ReflectConfig L T ≃ᵐ
      CylinderLinkConfig L T × (CylinderLinkConfig L T × (Fin L → SU3)) :=
  (reflectConfigHomeomorph L T).toMeasurableEquiv

/-- Normalized product Haar measure on `ReflectConfig L T`. -/
noncomputable def reflectHaar (L T : ℕ) : Measure (ReflectConfig L T) :=
  ((cylinderHaar L T).prod ((cylinderHaar L T).prod (rowHaar L))).map
    (reflectConfigMeasEquiv L T).symm

instance (L T : ℕ) : IsProbabilityMeasure (reflectHaar L T) :=
  (Measure.isProbabilityMeasure_map_iff
    (reflectConfigMeasEquiv L T).symm.measurable.aemeasurable).mpr inferInstance

theorem integral_reflectHaar {L T : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ReflectConfig L T → E) :
    ∫ U, f U ∂reflectHaar L T =
      ∫ p : CylinderLinkConfig L T × (CylinderLinkConfig L T × (Fin L → SU3)),
        f ⟨p.1, p.2.1, p.2.2⟩ ∂((cylinderHaar L T).prod ((cylinderHaar L T).prod (rowHaar L))) :=
  ((⟨(reflectConfigMeasEquiv L T).symm.measurable, rfl⟩ :
    MeasurePreserving (reflectConfigMeasEquiv L T).symm _ _).integral_comp
    (reflectConfigMeasEquiv L T).symm.measurableEmbedding f).symm

theorem continuous_reflectPos {L T : ℕ} :
    Continuous (fun U : ReflectConfig L T => U.pos) :=
  continuous_fst.comp (continuous_snd.comp (reflectConfigHomeomorph L T).continuous)

theorem continuous_reflectNeg {L T : ℕ} :
    Continuous (fun U : ReflectConfig L T => U.neg) :=
  continuous_fst.comp (reflectConfigHomeomorph L T).continuous

theorem continuous_reflectCrossPlaquette {L T : ℕ} (r : Fin L) :
    Continuous (fun U : ReflectConfig L T => reflectCrossPlaquette U r) := by
  have hc := (reflectConfigHomeomorph L T).continuous
  have hneg : Continuous (fun U : ReflectConfig L T => U.neg.horiz r 0) :=
    (continuous_apply 0).comp ((continuous_apply r).comp
      (continuous_fst.comp ((cylinderLinkHomeomorph L T).continuous.comp continuous_reflectNeg)))
  have hpos : Continuous (fun U : ReflectConfig L T => U.pos.horiz r 0) :=
    (continuous_apply 0).comp ((continuous_apply r).comp
      (continuous_fst.comp ((cylinderLinkHomeomorph L T).continuous.comp continuous_reflectPos)))
  have hcross1 : Continuous (fun U : ReflectConfig L T => U.cross (finWrapSucc r)) :=
    (continuous_apply (finWrapSucc r)).comp (continuous_snd.comp (continuous_snd.comp hc))
  have hcross2 : Continuous (fun U : ReflectConfig L T => U.cross r) :=
    (continuous_apply r).comp (continuous_snd.comp (continuous_snd.comp hc))
  exact ((hneg.mul hcross1).mul hpos.inv).mul hcross2.inv

theorem continuous_reflectCrossAction {L T : ℕ} (β : ℝ) :
    Continuous (reflectCrossAction (L := L) (T := T) β) :=
  continuous_const.mul (continuous_finsetSum _ fun r _ =>
    continuous_const.sub (Complex.continuous_re.comp
      (SU3.continuous_trace.comp (continuous_reflectCrossPlaquette r))))

theorem continuous_reflectWilsonAction {L T : ℕ} (β : ℝ) :
    Continuous (reflectWilsonAction (L := L) (T := T) β) :=
  ((continuous_cylinderWilsonAction β).comp continuous_reflectNeg).add
    ((continuous_cylinderWilsonAction β).comp continuous_reflectPos) |>.add
    (continuous_reflectCrossAction β)

end

end BotgeAnalysisLean
