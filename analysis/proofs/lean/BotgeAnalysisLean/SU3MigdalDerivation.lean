/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3MigdalChain
public import BotgeAnalysisLean.SU3MigdalTorus
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exact 2D `SU(3)` Lattice Haar Derivations via Transfer Diagonalization and Non-Abelian Stokes

Derives exact 2D `SU(3)` Yang–Mills partition functions and observables directly from lattice
Haar integrals using `su3SliceTransferKernel_spectral_expansion` and `su3IrrepMat`:
- `su3IterKernel_spectral_expansion`: `n`-step transfer kernel spectral sum.
- `su3HaarTorusZ_eq_migdal` / `su3HaarTorusWilsonZ_eq_migdal`: exact genus-1 torus `Z`.
- `su3HaarCylinderZ_eq_pow` / `su3HaarCylinder_polyakov_corr`: exact cylinder `Z` and correlator.
- `su3HaarTorusFundCorr_eq_su3TorusFundCorr`: exact torus Polyakov 2-point correlator (`0 ≤ R < T`).
- `su3HaarSphereZ_eq_migdal` / `su3HaarSphereWilsonZ_eq_migdal`: exact genus-0 sphere `Z`.
- `su3Haar_wilsonLoop_area_law_general`: general-irrep `(p, q)` open-lattice Wilson-loop area law.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped BigOperators

/-! ### Part 1: Iterated Transfer Kernel and Spectral Semigroup -/

/-- `n`-step iterated transfer kernel on periodic spatial slices `Fin L → SU3`. -/
noncomputable def su3IterKernel (L : ℕ) : ℕ → ℝ → (Fin L → SU3) → (Fin L → SU3) → ℝ
  | 0, _, _, _ => 1
  | 1, β, u, v => su3SliceTransferKernel β u v
  | n + 2, β, u, v =>
      ∫ w : Fin L → SU3,
        su3SliceTransferKernel β u w * su3IterKernel L (n + 1) β w v ∂rowHaar L

private theorem su3IterKernel_bound_and_cont (L : ℕ) (β : ℝ) :
    ∀ n : ℕ,
      (∀ u v : Fin L → SU3,
        0 ≤ su3IterKernel L n β u v ∧
          su3IterKernel L n β u v ≤ Real.exp (|β| * (L : ℝ)) ^ n) ∧
      Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => su3IterKernel L n β p.1 p.2) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun u v => ⟨zero_le_one, by simp [su3IterKernel]⟩, continuous_const⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨fun u v => ⟨(su3SliceTransferKernel_pos β u v).le, ?_⟩,
        continuous_su3SliceTransferKernel β⟩
      simpa [su3IterKernel] using su3SliceTransferKernel_le β u v
    | succ m =>
      obtain ⟨ih_bd, ih_cont⟩ := ih
      have hbd : ∀ u v w : Fin L → SU3,
          0 ≤ su3SliceTransferKernel β u w * su3IterKernel L (m + 1) β w v ∧
            su3SliceTransferKernel β u w * su3IterKernel L (m + 1) β w v ≤
              Real.exp (|β| * (L : ℝ)) ^ (m + 2) := by
        intro u v w
        have hk0 := (su3SliceTransferKernel_pos β u w).le
        have hk1 := su3SliceTransferKernel_le β u w
        obtain ⟨hi0, hi1⟩ := ih_bd w v
        refine ⟨mul_nonneg hk0 hi0, ?_⟩
        rw [pow_succ']
        exact mul_le_mul hk1 hi1 hi0 (Real.exp_pos _).le
      refine ⟨fun u v => ⟨integral_nonneg fun w => (hbd u v w).1, ?_⟩, ?_⟩
      · refine (integral_mono_of_nonneg (ae_of_all _ fun w => (hbd u v w).1)
          (integrable_const _) (ae_of_all _ fun w => (hbd u v w).2)).trans_eq ?_
        simp [integral_const]
      · refine continuous_of_dominated
          (fun p => ((continuous_su3SliceTransferKernel β).comp
            (continuous_const.prodMk continuous_id) |>.mul
              (ih_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
          (fun p => ae_of_all _ fun w => by
            rw [Real.norm_of_nonneg (hbd p.1 p.2 w).1]
            exact (hbd p.1 p.2 w).2)
          (integrable_const (Real.exp (|β| * (L : ℝ)) ^ (m + 2)))
          (ae_of_all _ fun w =>
            ((continuous_su3SliceTransferKernel β).comp
              (continuous_fst.prodMk continuous_const)).mul
              (ih_cont.comp (continuous_const.prodMk continuous_snd)))

theorem continuous_su3IterKernel (L n : ℕ) (β : ℝ) :
    Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => su3IterKernel L n β p.1 p.2) :=
  (su3IterKernel_bound_and_cont L β n).2

theorem su3IterKernel_nonneg (L n : ℕ) (β : ℝ) (u v : Fin L → SU3) :
    0 ≤ su3IterKernel L n β u v :=
  ((su3IterKernel_bound_and_cont L β n).1 u v).1

theorem su3IterKernel_le (L n : ℕ) (β : ℝ) (u v : Fin L → SU3) :
    su3IterKernel L n β u v ≤ Real.exp (|β| * (L : ℝ)) ^ n :=
  ((su3IterKernel_bound_and_cont L β n).1 u v).2

/-- Exact spectral expansion of the `n`-step transfer kernel for all `L ≥ 1`, `n ≥ 1`, `β : ℝ`. -/
theorem su3IterKernel_spectral_expansion {L : ℕ} (hL : 0 < L) :
    ∀ (n : ℕ), 0 < n → ∀ (β : ℝ) (u v : Fin L → SU3),
      (su3IterKernel L n β u v : ℂ) =
        ∑' r : ℕ × ℕ,
          (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * n) : ℝ) : ℂ) *
            su3MatChar r.1 r.2 (slicePolyakov u) *
            star (su3MatChar r.1 r.2 (slicePolyakov v)) := by
  intro n
  induction n with
  | zero => intro hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    cases n with
    | zero =>
      intro _ β u v
      simpa [su3IterKernel, mul_one] using su3SliceTransferKernel_spectral_expansion hL β u v
    | succ m =>
      intro _ β u v
      have ih_spec := ih (Nat.succ_pos m) β
      have hre_int : Integrable (fun w : Fin L → SU3 =>
          su3SliceTransferKernel β u w * su3IterKernel L (m + 1) β w v) (rowHaar L) :=
        (((continuous_su3SliceTransferKernel β).comp
          (continuous_const.prodMk continuous_id)).mul
          ((continuous_su3IterKernel L (m + 1) β).comp
            (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
      have hof : (su3IterKernel L (m + 2) β u v : ℂ) =
          ∫ w : Fin L → SU3,
            (su3SliceTransferKernel β u w : ℂ) * (su3IterKernel L (m + 1) β w v : ℂ)
            ∂rowHaar L := by
        have hdef : su3IterKernel L (m + 2) β u v =
            ∫ w : Fin L → SU3,
              su3SliceTransferKernel β u w * su3IterKernel L (m + 1) β w v ∂rowHaar L := rfl
        rw [hdef, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hre_int]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp [Complex.ofReal_mul]
      have hser : ∀ w : Fin L → SU3,
          (su3SliceTransferKernel β u w : ℂ) * (su3IterKernel L (m + 1) β w v : ℂ) =
            ∑' r : ℕ × ℕ,
              (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1)) : ℝ) : ℂ) *
                star (su3MatChar r.1 r.2 (slicePolyakov v)) *
                ((su3SliceTransferKernel β u w : ℂ) * su3MatChar r.1 r.2 (slicePolyakov w)) := by
        intro w
        rw [ih_spec w v, ← tsum_mul_left]
        refine tsum_congr fun r => ?_
        ring
      rw [hof]
      simp_rw [hser]
      let F : ℕ × ℕ → (Fin L → SU3) → ℂ := fun r w =>
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1)) : ℝ) : ℂ) *
          star (su3MatChar r.1 r.2 (slicePolyakov v)) *
          ((su3SliceTransferKernel β u w : ℂ) * su3MatChar r.1 r.2 (slicePolyakov w))
      let b : ℕ × ℕ → ℝ := fun r =>
        Real.exp (|β| * (L : ℝ)) *
          (|(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1))| * (irrepDim r.1 r.2 : ℝ) ^ 2)
      have hb : Summable b :=
        (summable_su3SliceKernel_bound (Nat.mul_pos hL (Nat.succ_pos m)) β).mul_left _
      have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) (rowHaar L) := fun r =>
        ((continuous_const.mul
          (((continuous_su3SliceTransferKernel β).comp
            (continuous_const.prodMk continuous_id) |> Complex.continuous_ofReal.comp).mul
            ((continuous_su3MatChar r.1 r.2).comp continuous_slicePolyakov)))).aestronglyMeasurable
      have hbd : ∀ r : ℕ × ℕ, ∀ w : Fin L → SU3, ‖F r w‖ ≤ b r := fun r w => by
        dsimp [F, b]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
          Complex.norm_real, Real.norm_of_nonneg (su3SliceTransferKernel_pos β u w).le]
        have hd1 := norm_su3MatChar_le r.1 r.2 (slicePolyakov v)
        have hd2 := norm_su3MatChar_le r.1 r.2 (slicePolyakov w)
        have hk := su3SliceTransferKernel_le β u w
        calc
          |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1))| *
              ‖su3MatChar r.1 r.2 (slicePolyakov v)‖ *
              (su3SliceTransferKernel β u w * ‖su3MatChar r.1 r.2 (slicePolyakov w)‖)
              ≤ |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1))| * (irrepDim r.1 r.2 : ℝ) *
                  (Real.exp (|β| * (L : ℝ)) * (irrepDim r.1 r.2 : ℝ)) := by
                    gcongr
                    exact mul_nonneg (su3SliceTransferKernel_pos β u w).le (norm_nonneg _)
          _ = Real.exp (|β| * (L : ℝ)) *
                (|(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1))| *
                  (irrepDim r.1 r.2 : ℝ) ^ 2) := by
                ring
      rw [integral_tsum_of_bound (rowHaar L) F b hb hmeas hbd]
      refine tsum_congr fun r => ?_
      dsimp [F]
      rw [integral_const_mul, su3SliceTransferKernel_polyakov_eig hL r.1 r.2 β u]
      have hmul_idx : L * (m + 1 + 1) = L * (m + 1) + L := by ring
      rw [hmul_idx, pow_add, Complex.ofReal_mul]
      ring

/-! ### Part 2: Measure Transpose and Product Disintegration Helpers -/

private theorem measurePreserving_pi_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ n : ℕ,
      MeasurePreserving
        (fun f : Fin n → A × B => (fun i => (f i).1, fun i => (f i).2))
        (Measure.pi fun _ : Fin n => μ.prod ν)
        ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν))
  | 0 => by
    have hmeas : Measurable
        (fun f : Fin 0 → A × B => (fun i => (f i).1, fun i => (f i).2)) :=
      (measurable_pi_iff.mpr fun i => i.elim0).prodMk (measurable_pi_iff.mpr fun i => i.elim0)
    refine ⟨hmeas, ?_⟩
    refine Measure.ext fun s _ => ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨⟨a0, b0⟩, hs⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨a, b⟩ => by
        have ha : a = a0 := funext fun i => i.elim0
        have hb : b = b0 := funext fun i => i.elim0
        subst ha hb; exact hs
      subst huniv
      simp [Measure.map_apply hmeas MeasurableSet.univ]
  | n + 1 => by
    have ih := measurePreserving_pi_prod μ ν n
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A × B) 0
    let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
    let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => B) 0
    have hmp0 : MeasurePreserving e0 (Measure.pi fun _ : Fin (n + 1) => μ.prod ν)
        ((μ.prod ν).prod (Measure.pi fun _ : Fin n => μ.prod ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ.prod ν) 0
    have hmpA : MeasurePreserving eA.symm
        (μ.prod (Measure.pi fun _ : Fin n => μ)) (Measure.pi fun _ : Fin (n + 1) => μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hmpB : MeasurePreserving eB.symm
        (ν.prod (Measure.pi fun _ : Fin n => ν)) (Measure.pi fun _ : Fin (n + 1) => ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
    have hstep1 := ((MeasurePreserving.id (μ.prod ν)).prod ih).comp hmp0
    let rot : (A × B) × ((Fin n → A) × (Fin n → B)) → (A × (Fin n → A)) × (B × (Fin n → B)) :=
      fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
    have hrot_mp : MeasurePreserving rot
        ((μ.prod ν).prod ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν)))
        ((μ.prod (Measure.pi fun _ : Fin n => μ)).prod
          (ν.prod (Measure.pi fun _ : Fin n => ν))) := by
      have ha1 := MeasureTheory.measurePreserving_prodAssoc μ ν
        ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν))
      have ha2 := (MeasurePreserving.id μ).prod
        ((MeasureTheory.measurePreserving_prodAssoc ν
          (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν)).symm)
      have hsw := (MeasurePreserving.id μ).prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := Measure.pi fun _ : Fin n => μ)).prod
          (MeasurePreserving.id (Measure.pi fun _ : Fin n => ν)))
      have ha2' := (MeasurePreserving.id μ).prod
        (MeasureTheory.measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => μ) ν
          (Measure.pi fun _ : Fin n => ν))
      have ha3 := (MeasureTheory.measurePreserving_prodAssoc μ
        (Measure.pi fun _ : Fin n => μ) (ν.prod (Measure.pi fun _ : Fin n => ν))).symm
      exact ha3.comp (ha2'.comp (hsw.comp (ha2.comp ha1)))
    have hstep3 := (hmpA.prod hmpB).comp (hrot_mp.comp hstep1)
    convert hstep3 using 1
    funext f
    apply Prod.ext <;> funext i
    · refine Fin.cases rfl (fun j => rfl) i
    · refine Fin.cases rfl (fun j => rfl) i

/-- Grid transposition `(Fin L → Fin T → SU3) ≃ᵐ (Fin T → Fin L → SU3)` preserving `gridHaar`. -/
def gridTransposeEquiv (L T : ℕ) :
    (Fin L → Fin T → SU3) ≃ᵐ (Fin T → Fin L → SU3) where
  toFun f t r := f r t
  invFun g r t := g t r
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun t =>
    measurable_pi_iff.mpr fun r => (measurable_pi_apply t).comp (measurable_pi_apply r)
  measurable_invFun := measurable_pi_iff.mpr fun r =>
    measurable_pi_iff.mpr fun t => (measurable_pi_apply r).comp (measurable_pi_apply t)

theorem measurePreserving_gridHaar_transpose (L : ℕ) :
    ∀ T : ℕ, MeasurePreserving (gridTransposeEquiv L T) (gridHaar L T) (gridHaar T L)
  | 0 => by
    refine ⟨(gridTransposeEquiv L 0).measurable, ?_⟩
    refine Measure.ext fun s _ => ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨g0, hs⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun g => by
        have hg : g = g0 := funext fun i => Fin.elim0 i
        subst hg; exact hs
      subst huniv
      simp [Measure.map_apply (gridTransposeEquiv L 0).measurable MeasurableSet.univ]
  | T + 1 => by
    have ih := measurePreserving_gridHaar_transpose L T
    let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => SU3) 0
    have hpi : MeasurePreserving (fun f (r : Fin L) => eR (f r))
        (gridHaar L (T + 1)) (Measure.pi fun _ : Fin L => su3Haar.prod (rowHaar T)) :=
      measurePreserving_pi _ _ fun _ => measurePreserving_piFinSuccAbove (fun _ => su3Haar) 0
    have hsplit := (measurePreserving_pi_prod su3Haar (rowHaar T) L).comp hpi
    have htr := ((MeasurePreserving.id (rowHaar L)).prod ih).comp hsplit
    have hrec : MeasurePreserving
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => Fin L → SU3) 0).symm ∘
          (Prod.map id (gridTransposeEquiv L T) ∘
            (fun f => (fun i => (f i).1, fun i => (f i).2)) ∘ fun f r => eR (f r)))
        (gridHaar L (T + 1)) (gridHaar (T + 1) L) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => rowHaar L) 0).symm.comp htr
    convert hrec using 1
    funext f
    funext t
    refine Fin.cases rfl (fun j => rfl) t

/-! ### Part 3: Periodic Torus and Cylinder Haar Partition Functions -/

/-- Genus-1 periodic torus Haar partition function `Z^{Haar}_{L×T}(β)` (unshifted Boltzmann). -/
noncomputable def su3HaarTorusZ (L T : ℕ) (β : ℝ) : ℝ :=
  ∫ U : TorusLinkConfig L T,
    Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T, (torusPlaquette U r t).mat.trace.re)
    ∂torusHaar L T

/-- Genus-1 periodic torus Haar partition function with Wilson action `exp(-S_W)`. -/
noncomputable def su3HaarTorusWilsonZ (L T : ℕ) (β : ℝ) : ℝ :=
  ∫ U : TorusLinkConfig L T, Real.exp (-torusWilsonAction β U) ∂torusHaar L T

theorem su3HaarTorusWilsonZ_eq_mul_torusZ (L T : ℕ) (β : ℝ) :
    su3HaarTorusWilsonZ L T β = Real.exp (-β * ((L * T : ℕ) : ℝ)) * su3HaarTorusZ L T β := by
  unfold su3HaarTorusWilsonZ su3HaarTorusZ
  have hshift : ∀ U : TorusLinkConfig L T,
      Real.exp (-torusWilsonAction β U) = Real.exp (-β * ((L * T : ℕ) : ℝ)) *
        Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T, (torusPlaquette U r t).mat.trace.re) := by
    intro U
    rw [← Real.exp_add]
    congr 1
    unfold torusWilsonAction
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  simp_rw [hshift, integral_const_mul]

private theorem continuous_torusPlaquette_local {L T : ℕ} (r : Fin L) (t : Fin T) :
    Continuous (fun U : TorusLinkConfig L T => torusPlaquette U r t) := by
  have hc := (torusLinkHomeomorph L T).continuous
  have hh1 : Continuous (fun U : TorusLinkConfig L T => U.horiz r t) :=
    (continuous_apply t).comp ((continuous_apply r).comp (continuous_fst.comp hc))
  have hh2 : Continuous (fun U : TorusLinkConfig L T => U.horiz r (finWrapSucc t)) :=
    (continuous_apply (finWrapSucc t)).comp ((continuous_apply r).comp (continuous_fst.comp hc))
  have hv1 : Continuous (fun U : TorusLinkConfig L T => U.vert (finWrapSucc r) t) :=
    (continuous_apply t).comp ((continuous_apply (finWrapSucc r)).comp (continuous_snd.comp hc))
  have hv2 : Continuous (fun U : TorusLinkConfig L T => U.vert r t) :=
    (continuous_apply t).comp ((continuous_apply r).comp (continuous_snd.comp hc))
  exact ((hh1.mul hv1).mul hh2.inv).mul hv2.inv

private theorem su3HaarPlaqWeight_torusPlaquette_eq {L T : ℕ} (β : ℝ)
    (h v : Fin L → Fin T → SU3) (r : Fin L) (t : Fin T) :
    su3HaarPlaqWeight β
        (sliceGaugeAct (fun s => (v s t)⁻¹) (fun s => h s t) r *
          (h r (finWrapSucc t))⁻¹) =
      su3HaarPlaqWeight β (torusPlaquette ⟨h, v⟩ r t) := by
  have hconj :
      sliceGaugeAct (fun s => (v s t)⁻¹) (fun s => h s t) r * (h r (finWrapSucc t))⁻¹ =
        (v r t)⁻¹ * torusPlaquette ⟨h, v⟩ r t * ((v r t)⁻¹)⁻¹ := by
    unfold sliceGaugeAct torusPlaquette
    dsimp only
    group
  rw [hconj]
  exact su3HaarPlaqWeight_conj β (v r t)⁻¹ (torusPlaquette ⟨h, v⟩ r t)

private theorem continuous_plaqWeight_slice {L : ℕ} (β : ℝ) {X : Type*} [TopologicalSpace X]
    {c u v : X → Fin L → SU3} (hc : Continuous c) (hu : Continuous u) (hv : Continuous v)
    (r : Fin L) :
    Continuous (fun x : X =>
      (su3HaarPlaqWeight β (sliceGaugeAct (fun s => (c x s)⁻¹) (u x) r * (v x r)⁻¹) : ℂ)) :=
  Complex.continuous_ofReal.comp ((continuous_su3HaarPlaqWeight β).comp
    (((((continuous_apply r).comp hc).inv.mul ((continuous_apply r).comp hu)).mul
      ((continuous_apply (finWrapSucc r)).comp hc).inv.inv).mul
      ((continuous_apply r).comp hv).inv))

private theorem continuous_sliceKernel_complex {L : ℕ} (β : ℝ) :
    Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) => (su3SliceTransferKernel β p.1 p.2 : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_su3SliceTransferKernel β)

/-- Disintegrate any horizontal torus observable against vertical Haar links into a temporal product
of slice transfer kernels `su3SliceTransferKernel β (u t) (u (finWrapSucc t))`. -/
theorem integral_torusHaar_horiz_obs {L T : ℕ} (β : ℝ)
    (Φ : (Fin T → Fin L → SU3) → ℂ) (hΦ : Continuous Φ) :
    ∫ U : TorusLinkConfig L T,
        Φ (fun t r => U.horiz r t) *
          (Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T, (torusPlaquette U r t).mat.trace.re) : ℂ)
        ∂torusHaar L T =
      ∫ u : Fin T → Fin L → SU3,
        Φ u * (∏ t : Fin T, (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ))
        ∂gridHaar T L := by
  let e_tr : ((Fin L → Fin T → SU3) × (Fin L → Fin T → SU3)) ≃ᵐ
      ((Fin T → Fin L → SU3) × (Fin T → Fin L → SU3)) :=
    (gridTransposeEquiv L T).prodCongr (gridTransposeEquiv L T)
  have htr_mp : MeasurePreserving e_tr
      ((gridHaar L T).prod (gridHaar L T)) ((gridHaar T L).prod (gridHaar T L)) :=
    (measurePreserving_gridHaar_transpose L T).prod (measurePreserving_gridHaar_transpose L T)
  have hcont_orig : Continuous (fun U : TorusLinkConfig L T =>
      Φ (fun t r => U.horiz r t) *
        (Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T,
          (torusPlaquette U r t).mat.trace.re) : ℂ)) :=
    (hΦ.comp (continuous_pi fun t => continuous_pi fun r =>
      (continuous_apply t).comp ((continuous_apply r).comp
        (continuous_fst.comp (torusLinkHomeomorph L T).continuous)))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum Finset.univ fun r _ =>
          continuous_finsetSum Finset.univ fun t _ =>
            Complex.continuous_re.comp (SU3.continuous_trace.comp
              (continuous_torusPlaquette_local r t))))))
  let H : (Fin T → Fin L → SU3) × (Fin T → Fin L → SU3) → ℂ := fun p =>
    Φ p.1 * (∏ t : Fin T, ∏ r : Fin L,
      (su3HaarPlaqWeight β (sliceGaugeAct (fun s => (p.2 t s)⁻¹) (p.1 t) r *
        (p.1 (finWrapSucc t) r)⁻¹) : ℂ))
  have hcont_tr : Continuous H :=
    (hΦ.comp continuous_fst).mul (continuous_finsetProd Finset.univ fun t _ =>
      continuous_finsetProd Finset.univ fun r _ =>
        continuous_plaqWeight_slice β
          ((continuous_apply t).comp continuous_snd)
          ((continuous_apply t).comp continuous_fst)
          ((continuous_apply (finWrapSucc t)).comp continuous_fst) r)
  have h1 :
      (∫ U : TorusLinkConfig L T,
        Φ (fun t r => U.horiz r t) *
          (Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T,
            (torusPlaquette U r t).mat.trace.re) : ℂ) ∂torusHaar L T) =
        ∫ p : (Fin T → Fin L → SU3) × (Fin T → Fin L → SU3),
          H p ∂((gridHaar T L).prod (gridHaar T L)) := by
    unfold torusHaar
    rw [integral_map (torusLinkMeasEquiv L T).symm.measurable.aemeasurable
      hcont_orig.aestronglyMeasurable]
    have hid : (fun p : (Fin L → Fin T → SU3) × (Fin L → Fin T → SU3) =>
        Φ (fun t r => ((torusLinkMeasEquiv L T).symm p).horiz r t) *
          (Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T,
            (torusPlaquette ((torusLinkMeasEquiv L T).symm p) r t).mat.trace.re) : ℂ)) =
        fun p => H (e_tr p) := by
      funext ⟨h, v⟩
      change Φ (fun t r => h r t) * _ = H (e_tr (h, v))
      dsimp [H, e_tr]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      exact congrArg Complex.ofReal (su3HaarPlaqWeight_torusPlaquette_eq β h v r t).symm
    rw [hid]
    exact htr_mp.integral_comp e_tr.measurableEmbedding H
  rw [h1, integral_prod _ (hcont_tr.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only [H]
  rw [integral_const_mul]
  congr 1
  have hmeas_inv : Measurable (fun (v : Fin T → Fin L → SU3) (t : Fin T) (r : Fin L) =>
      (v t r)⁻¹) :=
    measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun r =>
      continuous_inv.measurable.comp ((measurable_pi_apply r).comp (measurable_pi_apply t))
  let e_inv : (Fin T → Fin L → SU3) ≃ᵐ (Fin T → Fin L → SU3) :=
    ⟨⟨fun v t r => (v t r)⁻¹, fun v t r => (v t r)⁻¹,
      fun v => by funext t r; simp, fun v => by funext t r; simp⟩, hmeas_inv, hmeas_inv⟩
  have hinv_t : MeasurePreserving e_inv (gridHaar T L) (gridHaar T L) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_rowHaar_inv L
  have hcomp_v := hinv_t.integral_comp e_inv.measurableEmbedding (fun w : Fin T → Fin L → SU3 =>
    ∏ t : Fin T, ∏ r : Fin L,
      (su3HaarPlaqWeight β (sliceGaugeAct (w t) (u t) r * (u (finWrapSucc t) r)⁻¹) : ℂ))
  have hfn_eq :
      (fun a : Fin T → Fin L → SU3 =>
        ∏ t : Fin T, ∏ r : Fin L,
          (su3HaarPlaqWeight β (sliceGaugeAct (fun s => (a t s)⁻¹) (u t) r *
            (u (finWrapSucc t) r)⁻¹) : ℂ)) =
        fun a =>
          ∏ t : Fin T, ∏ r : Fin L,
            (su3HaarPlaqWeight β (sliceGaugeAct (e_inv a t) (u t) r *
              (u (finWrapSucc t) r)⁻¹) : ℂ) := rfl
  rw [hfn_eq, hcomp_v]
  unfold gridHaar
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod
    (μ := fun _ : Fin T => rowHaar L)
    (fun t (c : Fin L → SU3) =>
      ∏ r : Fin L,
        (su3HaarPlaqWeight β (sliceGaugeAct c (u t) r * (u (finWrapSucc t) r)⁻¹) : ℂ))]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hre_int : Integrable (fun c : Fin L → SU3 =>
      ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c (u t) r) (u (finWrapSucc t) r))
      (rowHaar L) :=
    (continuous_finsetProd _ fun r _ => (continuous_su3HaarPlaqWeight β).comp
      ((((continuous_apply r).mul continuous_const).mul
        (continuous_apply (finWrapSucc r)).inv).mul continuous_const))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold su3SliceTransferKernel
  rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hre_int]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  dsimp only [Complex.ofRealCLM_apply]
  rw [Complex.ofReal_prod]
  rfl

theorem integral_gridHaar_chain_kernel {L : ℕ} (β : ℝ) :
    ∀ (m : ℕ) (uStart uEnd : Fin L → SU3),
      ∫ u' : Fin m → Fin L → SU3,
          (su3SliceTransferKernel β uStart (if h0 : 0 < m then u' ⟨0, h0⟩ else uEnd) : ℂ) *
            (∏ j : Fin m,
              (su3SliceTransferKernel β (u' j)
                (if hj : j.1 + 1 < m then u' ⟨j.1 + 1, hj⟩ else uEnd) : ℂ))
          ∂gridHaar m L =
        (su3IterKernel L (m + 1) β uStart uEnd : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro uStart uEnd
    simp [gridHaar, su3IterKernel]
  | succ m ih =>
    intro uStart uEnd
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin L → SU3) 0
    have hmp : MeasurePreserving e (gridHaar (m + 1) L) ((rowHaar L).prod (gridHaar m L)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => rowHaar L) 0
    let g : (Fin L → SU3) × (Fin m → Fin L → SU3) → ℂ := fun p' =>
      (su3SliceTransferKernel β uStart p'.1 : ℂ) *
        ((su3SliceTransferKernel β p'.1 (if h0 : 0 < m then p'.2 ⟨0, h0⟩ else uEnd) : ℂ) *
          ∏ j : Fin m,
            (su3SliceTransferKernel β (p'.2 j)
              (if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else uEnd) : ℂ))
    have hcomp :
        (fun u' : Fin (m + 1) → Fin L → SU3 =>
          (su3SliceTransferKernel β uStart (if h0 : 0 < m + 1 then u' ⟨0, h0⟩ else uEnd) : ℂ) *
            (∏ j : Fin (m + 1),
              (su3SliceTransferKernel β (u' j)
                (if hj : j.1 + 1 < m + 1 then u' ⟨j.1 + 1, hj⟩ else uEnd) : ℂ))) =
          fun u' => g (e u') := by
      funext u'
      dsimp [g, e]
      rw [Fin.prod_univ_succ]
      have hhead :
          (if h : (0 : Fin (m + 1)).1 + 1 < m + 1 then u' ⟨(0 : Fin (m + 1)).1 + 1, h⟩ else uEnd) =
            if h0 : 0 < m then u' (⟨0, h0⟩ : Fin m).succ else uEnd := by
        by_cases h0 : 0 < m
        · simp [h0]
        · have hm0 : m = 0 := by omega
          subst hm0; simp
      have htail : ∀ j : Fin m,
          (if h : j.succ.1 + 1 < m + 1 then u' ⟨j.succ.1 + 1, h⟩ else uEnd) =
            if hj : j.1 + 1 < m then u' (⟨j.1 + 1, hj⟩ : Fin m).succ else uEnd := by
        intro j
        by_cases hj : j.1 + 1 < m
        · simp [hj]
        · have hj1 : ¬ (j.1 + 1 + 1 < m + 1) := by omega
          have hj2 : ¬ (j.succ.1 + 1 < m + 1) := by simpa [Fin.val_succ] using hj1
          simp only [hj, hj2, ↓reduceDIte]
      have hprod_eq :
          (∏ j : Fin m,
            (su3SliceTransferKernel β (u' j.succ)
              (if h : j.succ.1 + 1 < m + 1 then u' ⟨j.succ.1 + 1, h⟩ else uEnd) : ℂ)) =
            ∏ j : Fin m,
              (su3SliceTransferKernel β (u' j.succ)
                (if hj : j.1 + 1 < m then u' (⟨j.1 + 1, hj⟩ : Fin m).succ else uEnd) : ℂ) :=
        Finset.prod_congr rfl fun j _ => by rw [htail j]
      simp only [hhead]
      rw [hprod_eq]
      rfl
    have hwrap0 : Continuous (fun p' : (Fin L → SU3) × (Fin m → Fin L → SU3) =>
        if h0 : 0 < m then p'.2 ⟨0, h0⟩ else uEnd) := by
      by_cases h0 : 0 < m
      · have hfn : (fun p' : (Fin L → SU3) × (Fin m → Fin L → SU3) =>
            if h0 : 0 < m then p'.2 ⟨0, h0⟩ else uEnd) = fun p' => p'.2 ⟨0, h0⟩ := by
          funext p'; simp [h0]
        rw [hfn]; exact (continuous_apply (⟨0, h0⟩ : Fin m)).comp continuous_snd
      · have hfn : (fun p' : (Fin L → SU3) × (Fin m → Fin L → SU3) =>
            if h0 : 0 < m then p'.2 ⟨0, h0⟩ else uEnd) = fun _ => uEnd := by
          funext p'; simp [h0]
        rw [hfn]; exact continuous_const
    have hwrapj : ∀ j : Fin m, Continuous (fun p' : (Fin L → SU3) × (Fin m → Fin L → SU3) =>
        if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else uEnd) := by
      intro j
      by_cases hj : j.1 + 1 < m
      · have hfn : (fun p' : (Fin L → SU3) × (Fin m → Fin L → SU3) =>
            if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else uEnd) =
            fun p' => p'.2 ⟨j.1 + 1, hj⟩ := by
          funext p'; simp [hj]
        rw [hfn]; exact (continuous_apply (⟨j.1 + 1, hj⟩ : Fin m)).comp continuous_snd
      · have hfn : (fun p' : (Fin L → SU3) × (Fin m → Fin L → SU3) =>
            if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else uEnd) = fun _ => uEnd := by
          funext p'; simp [hj]
        rw [hfn]; exact continuous_const
    have hg_int : Integrable g ((rowHaar L).prod (gridHaar m L)) :=
      ((Complex.continuous_ofReal.comp ((continuous_su3SliceTransferKernel β).comp
        (continuous_const.prodMk continuous_fst))).mul
        ((Complex.continuous_ofReal.comp ((continuous_su3SliceTransferKernel β).comp
          (continuous_fst.prodMk hwrap0))).mul
          (continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
            ((continuous_su3SliceTransferKernel β).comp
              (((continuous_apply j).comp continuous_snd).prodMk
                (hwrapj j)))))).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
    rw [hcomp, hmp.integral_comp e.measurableEmbedding g, integral_prod _ hg_int]
    have hinner : ∀ u₁ : Fin L → SU3,
        ∫ u'' : Fin m → Fin L → SU3, g (u₁, u'') ∂gridHaar m L =
          (su3SliceTransferKernel β uStart u₁ : ℂ) *
            (su3IterKernel L (m + 1) β u₁ uEnd : ℂ) := by
      intro u₁
      dsimp only [g]
      rw [integral_const_mul]
      congr 1
      exact ih u₁ uEnd
    simp_rw [hinner]
    have hre_int : Integrable (fun w : Fin L → SU3 =>
        su3SliceTransferKernel β uStart w * su3IterKernel L (m + 1) β w uEnd) (rowHaar L) :=
      (((continuous_su3SliceTransferKernel β).comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_su3IterKernel L (m + 1) β).comp
          (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    have hdef : su3IterKernel L (m + 2) β uStart uEnd =
        ∫ w : Fin L → SU3,
          su3SliceTransferKernel β uStart w * su3IterKernel L (m + 1) β w uEnd ∂rowHaar L := rfl
    rw [hdef, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hre_int]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp [Complex.ofReal_mul]

/-- Exact genus-1 torus Haar partition function derivation:
`su3HaarTorusZ L T β = su3PlaqZ β ^ (L * T) * su3TorusRatio (L * T) β`. -/
theorem su3HaarTorusZ_eq_migdal {L T : ℕ} (hL : 0 < L) (hT : 0 < T) (β : ℝ) :
    su3HaarTorusZ L T β = su3TorusZ (L * T) β := by
  apply Complex.ofReal_injective
  have hof : (su3HaarTorusZ L T β : ℂ) =
      ∫ U : TorusLinkConfig L T,
        (1 : ℂ) * (Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T,
          (torusPlaquette U r t).mat.trace.re) : ℂ) ∂torusHaar L T := by
    have hre_int : Integrable (fun U : TorusLinkConfig L T =>
        Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T, (torusPlaquette U r t).mat.trace.re))
        (torusHaar L T) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun r _ =>
        continuous_finsetSum _ fun t _ =>
          Complex.continuous_re.comp (SU3.continuous_trace.comp
            (continuous_torusPlaquette_local r t))))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
    unfold su3HaarTorusZ
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hre_int]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp
  rw [hof, integral_torusHaar_horiz_obs β (fun _ => (1 : ℂ)) continuous_const]
  rcases Nat.exists_eq_succ_of_ne_zero hT.ne' with ⟨T', rfl⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T' + 1) => Fin L → SU3) 0
  have hmp : MeasurePreserving e (gridHaar (T' + 1) L) ((rowHaar L).prod (gridHaar T' L)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (T' + 1) => rowHaar L) 0
  let g : (Fin L → SU3) × (Fin T' → Fin L → SU3) → ℂ := fun p' =>
    (su3SliceTransferKernel β p'.1 (if h0 : 0 < T' then p'.2 ⟨0, h0⟩ else p'.1) : ℂ) *
      ∏ j : Fin T',
        (su3SliceTransferKernel β (p'.2 j)
          (if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) : ℂ)
  have hcomp :
      (fun u : Fin (T' + 1) → Fin L → SU3 =>
        (1 : ℂ) * ∏ t : Fin (T' + 1),
          (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ)) = fun u => g (e u) := by
    funext u
    rw [one_mul, Fin.prod_univ_succ]
    dsimp [g, e]
    have h0w : u (finWrapSucc (0 : Fin (T' + 1))) =
        if h0 : 0 < T' then u (⟨0, h0⟩ : Fin T').succ else u 0 := by
      by_cases h0 : 0 < T'
      · have hw : finWrapSucc (0 : Fin (T' + 1)) = (⟨0, h0⟩ : Fin T').succ := by
          apply Fin.ext; simp [finWrapSucc, Nat.mod_eq_of_lt (by omega : 1 < T' + 1)]
        simp [h0, hw]
      · have hT0 : T' = 0 := by omega
        subst hT0
        have hw : finWrapSucc (0 : Fin 1) = 0 := Fin.ext (by simp [finWrapSucc])
        simp [hw]
    have hjw : ∀ j : Fin T',
        u (finWrapSucc j.succ) =
          if hj : j.1 + 1 < T' then u (⟨j.1 + 1, hj⟩ : Fin T').succ else u 0 := by
      intro j
      by_cases hj : j.1 + 1 < T'
      · have hw : finWrapSucc j.succ = (⟨j.1 + 1, hj⟩ : Fin T').succ := by
          apply Fin.ext
          simp [finWrapSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega : j.1 + 1 + 1 < T' + 1)]
        simp [hj, hw]
      · have heq : j.1 + 1 = T' := by omega
        have hw : finWrapSucc j.succ = 0 := by
          apply Fin.ext; simp [finWrapSucc, Fin.val_succ, heq]
        simp [hj, hw]
    rw [h0w]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hjw j]
    rfl
  have hg_int : Integrable g ((rowHaar L).prod (gridHaar T' L)) := by
    have hwrap0 : Continuous (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
        if h0 : 0 < T' then p'.2 ⟨0, h0⟩ else p'.1) := by
      by_cases h0 : 0 < T'
      · have hfn : (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
            if h0 : 0 < T' then p'.2 ⟨0, h0⟩ else p'.1) = fun p' => p'.2 ⟨0, h0⟩ := by
          funext p'; simp [h0]
        rw [hfn]; exact (continuous_apply (⟨0, h0⟩ : Fin T')).comp continuous_snd
      · have hfn : (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
            if h0 : 0 < T' then p'.2 ⟨0, h0⟩ else p'.1) = fun p' => p'.1 := by
          funext p'; simp [h0]
        rw [hfn]; exact continuous_fst
    have hwrapj : ∀ j : Fin T', Continuous (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
        if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) := by
      intro j
      by_cases hj : j.1 + 1 < T'
      · have hfn : (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
            if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) =
            fun p' => p'.2 ⟨j.1 + 1, hj⟩ := by
          funext p'; simp [hj]
        rw [hfn]; exact (continuous_apply (⟨j.1 + 1, hj⟩ : Fin T')).comp continuous_snd
      · have hfn : (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
            if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) = fun p' => p'.1 := by
          funext p'; simp [hj]
        rw [hfn]; exact continuous_fst
    exact ((Complex.continuous_ofReal.comp ((continuous_su3SliceTransferKernel β).comp
      (continuous_fst.prodMk hwrap0))).mul
      (continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
        ((continuous_su3SliceTransferKernel β).comp
          (((continuous_apply j).comp continuous_snd).prodMk
            (hwrapj j))))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ u : Fin (T' + 1) → Fin L → SU3,
      (1 : ℂ) * ∏ t : Fin (T' + 1),
        (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ) ∂gridHaar (T' + 1) L) =
      ∫ u₀ : Fin L → SU3, (su3IterKernel L (T' + 1) β u₀ u₀ : ℂ) ∂rowHaar L := by
    rw [hcomp, hmp.integral_comp e.measurableEmbedding g, integral_prod _ hg_int]
    refine integral_congr_ae (ae_of_all _ fun u₀ => ?_)
    exact integral_gridHaar_chain_kernel β T' u₀ u₀
  have hspec : ∀ u₀ : Fin L → SU3,
      (su3IterKernel L (T' + 1) β u₀ u₀ : ℂ) =
        ∑' r : ℕ × ℕ,
          (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ) *
            (star (su3MatChar r.1 r.2 (slicePolyakov u₀)) *
              su3MatChar r.1 r.2 (slicePolyakov u₀)) := fun u₀ => by
    rw [su3IterKernel_spectral_expansion hL (T' + 1) (Nat.succ_pos T') β u₀ u₀]
    refine tsum_congr fun r => ?_
    ring
  rw [h1]
  simp_rw [hspec]
  let F : ℕ × ℕ → (Fin L → SU3) → ℂ := fun r u₀ =>
    (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ) *
      (star (su3MatChar r.1 r.2 (slicePolyakov u₀)) * su3MatChar r.1 r.2 (slicePolyakov u₀))
  let b : ℕ × ℕ → ℝ := fun r =>
    |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1))| * (irrepDim r.1 r.2 : ℝ) ^ 2
  have hb := summable_su3SliceKernel_bound (Nat.mul_pos hL (Nat.succ_pos T')) β
  have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) (rowHaar L) := fun r =>
    (continuous_const.mul ((continuous_star.comp ((continuous_su3MatChar r.1 r.2).comp
      continuous_slicePolyakov)).mul ((continuous_su3MatChar r.1 r.2).comp
        continuous_slicePolyakov))).aestronglyMeasurable
  have hbd : ∀ r : ℕ × ℕ, ∀ u₀ : Fin L → SU3, ‖F r u₀‖ ≤ b r := fun r u₀ => by
    dsimp [F, b]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, sq]
    gcongr <;> exact norm_su3MatChar_le r.1 r.2 (slicePolyakov u₀)
  rw [integral_tsum_of_bound (rowHaar L) F b hb hmeas hbd]
  have hterm : ∀ r : ℕ × ℕ,
      ∫ u₀ : Fin L → SU3, F r u₀ ∂rowHaar L =
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ) := fun r => by
    dsimp [F]
    rw [integral_const_mul]
    have hnorm :
        ∫ u₀ : Fin L → SU3,
          star (su3MatChar r.1 r.2 (slicePolyakov u₀)) *
            su3MatChar r.1 r.2 (slicePolyakov u₀) ∂rowHaar L = 1 := by
      have hmap := (measurePreserving_slicePolyakov hL).map_eq
      have hmg : AEStronglyMeasurable (fun U : SU3 =>
          star (su3MatChar r.1 r.2 U) * su3MatChar r.1 r.2 U) ((rowHaar L).map slicePolyakov) := by
        rw [hmap]
        exact ((continuous_star.comp (continuous_su3MatChar r.1 r.2)).mul
          (continuous_su3MatChar r.1 r.2)).aestronglyMeasurable
      have him := integral_map continuous_slicePolyakov.aemeasurable hmg
      rw [hmap] at him
      have horth := su3Haar_matChar_orthonormal r.1 r.2 r.1 r.2
      simp only [and_self, ↓reduceIte] at horth
      exact him.symm.trans horth
    simpa [mul_one] using congrArg
      ((((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ) * ·) hnorm
  simp_rw [hterm]
  have hsum_r : Summable (fun r : ℕ × ℕ => su3CharRatio r.1 r.2 β ^ (L * (T' + 1))) := by
    have hb0 := summable_su3SliceKernel_bound (Nat.mul_pos hL (Nat.succ_pos T')) β
    have hz : 0 < su3PlaqZ β := by rw [← su3HaarPlaqZ_eq_su3PlaqZ]; exact su3HaarPlaqZ_pos β
    have hpow_z : 0 < su3PlaqZ β ^ (L * (T' + 1)) := pow_pos hz _
    have hs1 :
        Summable fun r : ℕ × ℕ => |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1))| := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_) hb0
      have hd : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
        nlinarith
      exact le_mul_of_one_le_right (abs_nonneg _) hd
    refine (hs1.div_const (su3PlaqZ β ^ (L * (T' + 1)))).of_norm_bounded fun r => ?_
    rw [Real.norm_eq_abs, abs_pow, mul_pow, abs_mul, abs_pow, abs_of_pos hz]
    field_simp [hpow_z.ne']
    rw [← abs_pow]
  have heq_c :
      (∑' r : ℕ × ℕ, (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ)) =
        (((su3PlaqZ β ^ (L * (T' + 1)) * su3TorusRatio (L * (T' + 1)) β : ℝ)) : ℂ) := by
    unfold su3TorusRatio
    have hmul : ∀ r : ℕ × ℕ,
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ) =
          (su3PlaqZ β ^ (L * (T' + 1)) : ℂ) *
            ((su3CharRatio r.1 r.2 β ^ (L * (T' + 1)) : ℝ) : ℂ) := by
      intro r; push_cast; rw [mul_pow]
    simp_rw [hmul, tsum_mul_left, ← Complex.ofReal_tsum]
    push_cast; ring
  rw [heq_c]
  unfold su3TorusZ
  rfl

/-- Exact genus-1 torus Wilson-action partition function:
`su3HaarTorusWilsonZ L T β = exp(-β L T) · z₁(β)^(L T) · su3TorusRatio (L * T) β`. -/
theorem su3HaarTorusWilsonZ_eq_migdal {L T : ℕ} (hL : 0 < L) (hT : 0 < T) (β : ℝ) :
    su3HaarTorusWilsonZ L T β =
      Real.exp (-β * ((L * T : ℕ) : ℝ)) * su3TorusZ (L * T) β := by
  rw [su3HaarTorusWilsonZ_eq_mul_torusZ, su3HaarTorusZ_eq_migdal hL hT β]

/-! ### Part 4: Cylinder partition function and boundary Polyakov correlator -/

/-- Shifted-Boltzmann Haar partition function on the `L × T` open-time cylinder. -/
noncomputable def su3HaarCylinderZ (L T : ℕ) (β : ℝ) : ℝ :=
  ∫ U : CylinderLinkConfig L T,
    ∏ r : Fin L, ∏ t : Fin T, su3HaarPlaqWeight β (cylinderPlaquette U r t)
      ∂cylinderHaar L T

/-- Full Wilson-action Haar partition function on the `L × T` open-time cylinder. -/
noncomputable def su3HaarCylinderWilsonZ (L T : ℕ) (β : ℝ) : ℝ :=
  ∫ U : CylinderLinkConfig L T, Real.exp (-cylinderWilsonAction β U) ∂cylinderHaar L T

theorem su3HaarCylinderWilsonZ_eq_mul_cylinderZ (L T : ℕ) (β : ℝ) :
    su3HaarCylinderWilsonZ L T β =
      Real.exp (-β * ((L * T : ℕ) : ℝ)) * su3HaarCylinderZ L T β := by
  unfold su3HaarCylinderWilsonZ su3HaarCylinderZ
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have hre :
      Real.exp (-cylinderWilsonAction β U) =
        Real.exp (-β * ((L * T : ℕ) : ℝ)) *
          ∏ r : Fin L, ∏ t : Fin T, su3HaarPlaqWeight β (cylinderPlaquette U r t) := by
    unfold cylinderWilsonAction su3HaarPlaqWeight
    have hprod :
        (∏ r : Fin L, ∏ t : Fin T,
          Real.exp ((β / 3) * (cylinderPlaquette U r t).mat.trace.re)) =
          Real.exp (∑ r : Fin L, ∑ t : Fin T,
            (β / 3) * (cylinderPlaquette U r t).mat.trace.re) := by
      simp_rw [← Real.exp_sum]
    rw [hprod, ← Real.exp_add]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, mul_sub, Finset.mul_sum]
    ring
  exact hre

private theorem su3HaarPlaqWeight_cylinderPlaquette_eq {L T : ℕ} (β : ℝ)
    (U : CylinderLinkConfig L T) (r : Fin L) (t : Fin T) :
    su3HaarPlaqWeight β
        (sliceGaugeAct (fun s => (U.vert s t)⁻¹) (fun s => U.horiz s t.castSucc) r *
          (U.horiz r t.succ)⁻¹) =
      su3HaarPlaqWeight β (cylinderPlaquette U r t) := by
  have hconj :
      sliceGaugeAct (fun s => (U.vert s t)⁻¹) (fun s => U.horiz s t.castSucc) r *
          (U.horiz r t.succ)⁻¹ =
        (U.vert r t)⁻¹ * cylinderPlaquette U r t * ((U.vert r t)⁻¹)⁻¹ := by
    unfold sliceGaugeAct cylinderPlaquette
    dsimp only
    group
  rw [hconj]
  exact su3HaarPlaqWeight_conj β (U.vert r t)⁻¹ (cylinderPlaquette U r t)

private theorem integral_cylinderHaar_horiz_obs {L T : ℕ} (β : ℝ)
    (f : (Fin (T + 1) → Fin L → SU3) → ℂ) (hf : Continuous f) :
    ∫ U : CylinderLinkConfig L T,
        f (fun t r => U.horiz r t) *
          (∏ r : Fin L, ∏ t : Fin T, (su3HaarPlaqWeight β (cylinderPlaquette U r t) : ℂ))
        ∂cylinderHaar L T =
      ∫ u : Fin (T + 1) → Fin L → SU3,
        f u * (∏ t : Fin T, (su3SliceTransferKernel β (u t.castSucc) (u t.succ) : ℂ))
        ∂gridHaar (T + 1) L := by
  let e1 := cylinderLinkMeasEquiv L T
  have hmp1_symm : MeasurePreserving e1.symm
      ((gridHaar L (T + 1)).prod (gridHaar L T)) (cylinderHaar L T) :=
    ⟨e1.symm.measurable, rfl⟩
  have hmp1 : MeasurePreserving e1 (cylinderHaar L T)
      ((gridHaar L (T + 1)).prod (gridHaar L T)) :=
    hmp1_symm.symm
  let eh := gridTransposeEquiv L (T + 1)
  let ev := gridTransposeEquiv L T
  let e2 := eh.prodCongr ev
  have hmp2 : MeasurePreserving e2 ((gridHaar L (T + 1)).prod (gridHaar L T))
      ((gridHaar (T + 1) L).prod (gridHaar T L)) :=
    (measurePreserving_gridHaar_transpose L (T + 1)).prod
      (measurePreserving_gridHaar_transpose L T)
  let e := e1.trans e2
  have hmp : MeasurePreserving e (cylinderHaar L T)
      ((gridHaar (T + 1) L).prod (gridHaar T L)) := hmp2.comp hmp1
  let G : (Fin (T + 1) → Fin L → SU3) × (Fin T → Fin L → SU3) → ℂ := fun p =>
    f p.1 * ∏ t : Fin T, ∏ r : Fin L,
      (su3HaarPlaqWeight β
        (sliceGaugeAct (fun s => (p.2 t s)⁻¹) (p.1 t.castSucc) r * (p.1 t.succ r)⁻¹) : ℂ)
  have hrew :
      (fun U : CylinderLinkConfig L T =>
        f (fun t r => U.horiz r t) *
          (∏ r : Fin L, ∏ t : Fin T,
            (su3HaarPlaqWeight β (cylinderPlaquette U r t) : ℂ))) =
        fun U => G (e U) := by
    funext U
    dsimp [G, e, e2, e1, eh, ev, cylinderLinkMeasEquiv, gridTransposeEquiv]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun r _ => ?_
    exact congrArg Complex.ofReal (su3HaarPlaqWeight_cylinderPlaquette_eq β U r t).symm
  rw [hrew, hmp.integral_comp e.measurableEmbedding G]
  have hGint : Integrable G ((gridHaar (T + 1) L).prod (gridHaar T L)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hK : Continuous (fun p : (Fin (T + 1) → Fin L → SU3) × (Fin T → Fin L → SU3) =>
        ∏ t : Fin T, ∏ r : Fin L,
          (su3HaarPlaqWeight β
            (sliceGaugeAct (fun s => (p.2 t s)⁻¹) (p.1 t.castSucc) r *
              (p.1 t.succ r)⁻¹) : ℂ)) :=
      continuous_finsetProd _ fun t _ => continuous_finsetProd _ fun r _ =>
        continuous_plaqWeight_slice β
          ((continuous_apply t).comp continuous_snd)
          ((continuous_apply t.castSucc).comp continuous_fst)
          ((continuous_apply t.succ).comp continuous_fst) r
    exact (hf.comp continuous_fst).mul hK
  rw [integral_prod _ hGint]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp [G]
  rw [integral_const_mul]
  congr 1
  have hmeas_inv : Measurable (fun v : Fin T → Fin L → SU3 => fun t r => (v t r)⁻¹) :=
    measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun r =>
      continuous_inv.measurable.comp ((measurable_pi_apply r).comp (measurable_pi_apply t))
  let e_inv : (Fin T → Fin L → SU3) ≃ᵐ (Fin T → Fin L → SU3) :=
    ⟨⟨fun v t r => (v t r)⁻¹, fun v t r => (v t r)⁻¹,
      fun v => by funext t r; simp, fun v => by funext t r; simp⟩, hmeas_inv, hmeas_inv⟩
  have hinv_t : MeasurePreserving e_inv (gridHaar T L) (gridHaar T L) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_rowHaar_inv L
  have hcomp_v := hinv_t.integral_comp e_inv.measurableEmbedding (fun w : Fin T → Fin L → SU3 =>
    ∏ t : Fin T, ∏ r : Fin L,
      (su3HaarPlaqWeight β (sliceGaugeAct (w t) (u t.castSucc) r * (u t.succ r)⁻¹) : ℂ))
  have hfn_eq :
      (fun a : Fin T → Fin L → SU3 =>
        ∏ t : Fin T, ∏ r : Fin L,
          (su3HaarPlaqWeight β (sliceGaugeAct (fun s => (a t s)⁻¹) (u t.castSucc) r *
            (u t.succ r)⁻¹) : ℂ)) =
        fun a =>
          ∏ t : Fin T, ∏ r : Fin L,
            (su3HaarPlaqWeight β (sliceGaugeAct (e_inv a t) (u t.castSucc) r *
              (u t.succ r)⁻¹) : ℂ) := rfl
  rw [hfn_eq, hcomp_v]
  unfold gridHaar
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod (μ := fun _ : Fin T => rowHaar L)
    (fun t c => ∏ r : Fin L,
      (su3HaarPlaqWeight β (sliceGaugeAct c (u t.castSucc) r * (u t.succ r)⁻¹) : ℂ))]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hre_int : Integrable (fun c : Fin L → SU3 =>
      ∏ r : Fin L, su3HaarPlaqWeight β (sliceGaugeAct c (u t.castSucc) r * (u t.succ r)⁻¹))
      (rowHaar L) :=
    (continuous_finsetProd _ fun r _ => (continuous_su3HaarPlaqWeight β).comp
      ((((continuous_apply r).mul continuous_const).mul
        (continuous_apply (finWrapSucc r)).inv).mul continuous_const))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold su3SliceTransferKernel
  have hrew_prod :
      (fun x : Fin L → SU3 =>
        ∏ r : Fin L,
          (su3HaarPlaqWeight β (sliceGaugeAct x (u t.castSucc) r * (u t.succ r)⁻¹) : ℂ)) =
        fun x => (Complex.ofRealCLM (∏ r : Fin L,
          su3HaarPlaqWeight β (sliceGaugeAct x (u t.castSucc) r * (u t.succ r)⁻¹))) := by
    funext x
    simp [Complex.ofReal_prod]
  rw [hrew_prod, Complex.ofRealCLM.integral_comp_comm hre_int]
  rfl

private theorem continuous_sliceKernel_pair {L : ℕ} (β : ℝ) {X : Type} [TopologicalSpace X]
    {f g : X → Fin L → SU3} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (su3SliceTransferKernel β (f x) (g x) : ℂ)) := by
  simpa only [Function.comp_def] using
    Continuous.comp (continuous_sliceKernel_complex β) (hf.prodMk hg)

private def cylTwoPtIdx (m : ℕ) : (Unit ⊕ Unit) ⊕ Fin m ≃ Fin (m + 2) where
  toFun
    | .inl (.inl ()) => ⟨0, Nat.succ_pos _⟩
    | .inl (.inr ()) => ⟨m + 1, Nat.lt_succ_self _⟩
    | .inr j => ⟨j.1 + 1, by omega⟩
  invFun i :=
    if h0 : i.1 = 0 then .inl (.inl ())
    else if hm : i.1 = m + 1 then .inl (.inr ())
    else .inr ⟨i.1 - 1, by omega⟩
  left_inv x := by
    rcases x with (⟨⟨⟩ | ⟨⟩⟩ | j)
    · simp
    · simp
    · simp [show j.1 ≠ m by omega]
  right_inv i := by
    by_cases h0 : i.1 = 0
    · ext; simp [h0]
    · by_cases hm : i.1 = m + 1
      · ext; simp [hm]
      · ext; simp [h0, hm]; omega

private noncomputable def cylTwoPtMeasEquiv (L m : ℕ) :
    (Fin (m + 2) → Fin L → SU3) ≃ᵐ
      ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) :=
  let e0 := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) => Fin L → SU3) (cylTwoPtIdx m)
  let e1 := MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Unit ⊕ Unit) ⊕ Fin m => Fin L → SU3)
  let eEnds := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit => Fin L → SU3)).trans
    ((MeasurableEquiv.piUnique (fun _ : Unit => Fin L → SU3)).prodCongr
      (MeasurableEquiv.piUnique (fun _ : Unit => Fin L → SU3)))
  (e0.symm.trans e1).trans (eEnds.prodCongr (MeasurableEquiv.refl (Fin m → Fin L → SU3)))

private theorem measurePreserving_cylTwoPtMeasEquiv (L m : ℕ) :
    MeasurePreserving (cylTwoPtMeasEquiv L m) (gridHaar (m + 2) L)
      (((rowHaar L).prod (rowHaar L)).prod (gridHaar m L)) := by
  have hmp0 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) => Fin L → SU3) (cylTwoPtIdx m)).symm
      (gridHaar (m + 2) L) (Measure.pi fun _ : (Unit ⊕ Unit) ⊕ Fin m => rowHaar L) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (m + 2) => rowHaar L) (cylTwoPtIdx m)).symm
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Unit ⊕ Unit) ⊕ Fin m => Fin L → SU3))
      (Measure.pi fun _ : (Unit ⊕ Unit) ⊕ Fin m => rowHaar L)
      ((Measure.pi fun _ : Unit ⊕ Unit => rowHaar L).prod (gridHaar m L)) :=
    measurePreserving_sumPiEquivProdPi _
  have hmpEnds : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit => Fin L → SU3)).trans
        ((MeasurableEquiv.piUnique (fun _ : Unit => Fin L → SU3)).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Unit => Fin L → SU3))))
      (Measure.pi fun _ : Unit ⊕ Unit => rowHaar L)
      ((rowHaar L).prod (rowHaar L)) :=
    ((measurePreserving_piUnique (fun _ : Unit => rowHaar L)).prod
      (measurePreserving_piUnique (fun _ : Unit => rowHaar L))).comp
      (measurePreserving_sumPiEquivProdPi _)
  exact (hmpEnds.prod (MeasurePreserving.id _)).comp (hmp1.comp hmp0)

theorem su3HaarCylinder_polyakov_twoPt {L T : ℕ} (hL : 0 < L) (p q : ℕ) (β : ℝ) :
    ∫ U : CylinderLinkConfig L T,
        star (su3MatChar p q (cylinderPolyakov U 0)) *
          su3MatChar p q (cylinderPolyakov U (Fin.last T)) *
          (∏ r : Fin L, ∏ t : Fin T, (su3HaarPlaqWeight β (cylinderPlaquette U r t) : ℂ))
        ∂cylinderHaar L T =
      (((su3PlaqZ β * su3CharRatio p q β) ^ (L * T) : ℝ) : ℂ) := by
  let f : (Fin (T + 1) → Fin L → SU3) → ℂ := fun u =>
    star (su3MatChar p q (slicePolyakov (u 0))) *
      su3MatChar p q (slicePolyakov (u (Fin.last T)))
  have hf : Continuous f :=
    (continuous_star.comp ((continuous_su3MatChar p q).comp
      (continuous_slicePolyakov.comp (continuous_apply 0)))).mul
      ((continuous_su3MatChar p q).comp
        (continuous_slicePolyakov.comp (continuous_apply (Fin.last T))))
  have heq :
      (fun U : CylinderLinkConfig L T =>
        star (su3MatChar p q (cylinderPolyakov U 0)) *
          su3MatChar p q (cylinderPolyakov U (Fin.last T)) *
          (∏ r : Fin L, ∏ t : Fin T, (su3HaarPlaqWeight β (cylinderPlaquette U r t) : ℂ))) =
        fun U => f (fun t r => U.horiz r t) *
          (∏ r : Fin L, ∏ t : Fin T, (su3HaarPlaqWeight β (cylinderPlaquette U r t) : ℂ)) := rfl
  rw [heq, integral_cylinderHaar_horiz_obs β f hf]
  rcases T with _ | m
  · let e0 := MeasurableEquiv.piUnique (fun _ : Fin 1 => Fin L → SU3)
    have hmp0 : MeasurePreserving e0 (gridHaar 1 L) (rowHaar L) :=
      measurePreserving_piUnique (fun _ : Fin 1 => rowHaar L)
    have hrew0 :
        (fun u : Fin 1 → Fin L → SU3 =>
          f u * ∏ t : Fin 0, (su3SliceTransferKernel β (u t.castSucc) (u t.succ) : ℂ)) =
          fun u => star (su3MatChar p q (slicePolyakov (e0 u))) *
            su3MatChar p q (slicePolyakov (e0 u)) := by
      funext u
      dsimp [f, e0]
      simp
    rw [hrew0, hmp0.integral_comp e0.measurableEmbedding
      (fun u₀ : Fin L → SU3 => star (su3MatChar p q (slicePolyakov u₀)) *
        su3MatChar p q (slicePolyakov u₀))]
    have hmap := (measurePreserving_slicePolyakov hL).map_eq
    have hmg : AEStronglyMeasurable (fun U : SU3 =>
        star (su3MatChar p q U) * su3MatChar p q U) ((rowHaar L).map slicePolyakov) := by
      rw [hmap]
      exact ((continuous_star.comp (continuous_su3MatChar p q)).mul
        (continuous_su3MatChar p q)).aestronglyMeasurable
    have him := integral_map continuous_slicePolyakov.aemeasurable hmg
    rw [hmap] at him
    have horth := su3Haar_matChar_orthonormal p q p q
    simp only [and_self, ↓reduceIte] at horth
    simpa [Nat.mul_zero] using him.symm.trans horth
  · let e := cylTwoPtMeasEquiv L m
    have hmp := measurePreserving_cylTwoPtMeasEquiv L m
    let g : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) → ℂ := fun p' =>
      (star (su3MatChar p q (slicePolyakov p'.1.1)) *
          su3MatChar p q (slicePolyakov p'.1.2)) *
        ((su3SliceTransferKernel β p'.1.1 (if h0 : 0 < m then p'.2 ⟨0, h0⟩ else p'.1.2) : ℂ) *
          ∏ j : Fin m, (su3SliceTransferKernel β (p'.2 j)
            (if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else p'.1.2) : ℂ))
    have hcomp :
        (fun u : Fin (m + 2) → Fin L → SU3 =>
          f u * ∏ t : Fin (m + 1), (su3SliceTransferKernel β (u t.castSucc) (u t.succ) : ℂ)) =
          fun u => g (e u) := by
      funext u
      have hu0 : (e u).1.1 = u 0 := rfl
      have huLast : (e u).1.2 = u (Fin.last (m + 1)) := rfl
      have huj : ∀ j : Fin m, (e u).2 j = u ⟨j.1 + 1, by omega⟩ := fun _ => rfl
      dsimp [f, g]
      rw [hu0, huLast, Fin.prod_univ_succ]
      congr 1
      have hhead :
          u (0 : Fin (m + 1)).succ =
            if h0 : 0 < m then (e u).2 ⟨0, h0⟩ else u (Fin.last (m + 1)) := by
        by_cases h0 : 0 < m
        · simp only [h0, ↓reduceDIte, huj]
          rfl
        · have hm0 : m = 0 := by omega
          subst hm0; simp [Fin.last]
      have htail : ∀ j : Fin m,
          u j.succ.succ =
            if hj : j.1 + 1 < m then (e u).2 ⟨j.1 + 1, hj⟩ else u (Fin.last (m + 1)) := by
        intro j
        by_cases hj : j.1 + 1 < m
        · simp only [hj, ↓reduceDIte, huj]
          congr 1
        · simp only [hj, ↓reduceDIte]
          congr 1
          ext
          simp only [Fin.val_succ, Fin.val_last]
          omega
      simp_rw [hhead, htail, huj]
      rfl
    have hg_int : Integrable g (((rowHaar L).prod (rowHaar L)).prod (gridHaar m L)) := by
      have hwrap0 : Continuous
          (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
            if h0 : 0 < m then p'.2 ⟨0, h0⟩ else p'.1.2) := by
        by_cases h0 : 0 < m
        · have hfn :
              (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
                if h0 : 0 < m then p'.2 ⟨0, h0⟩ else p'.1.2) = fun p' => p'.2 ⟨0, h0⟩ := by
            funext p'; simp [h0]
          rw [hfn]; exact (continuous_apply (⟨0, h0⟩ : Fin m)).comp continuous_snd
        · have hfn :
              (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
                if h0 : 0 < m then p'.2 ⟨0, h0⟩ else p'.1.2) = fun p' => p'.1.2 := by
            funext p'; simp [h0]
          rw [hfn]; exact continuous_snd.comp continuous_fst
      have hwrapj : ∀ j : Fin m, Continuous
          (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
            if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else p'.1.2) := fun j => by
        by_cases hj : j.1 + 1 < m
        · have hfn :
              (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
                if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else p'.1.2) =
                fun p' => p'.2 ⟨j.1 + 1, hj⟩ := by
            funext p'; simp [hj]
          rw [hfn]; exact (continuous_apply (⟨j.1 + 1, hj⟩ : Fin m)).comp continuous_snd
        · have hfn :
              (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
                if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else p'.1.2) =
                fun p' => p'.1.2 := by
            funext p'; simp [hj]
          rw [hfn]; exact continuous_snd.comp continuous_fst
      have hc_obs : Continuous
          (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
            star (su3MatChar p q (slicePolyakov p'.1.1)) *
              su3MatChar p q (slicePolyakov p'.1.2)) :=
        (continuous_star.comp ((continuous_su3MatChar p q).comp
          (continuous_slicePolyakov.comp (continuous_fst.comp continuous_fst)))).mul
          ((continuous_su3MatChar p q).comp
            (continuous_slicePolyakov.comp (continuous_snd.comp continuous_fst)))
      have hc0 : Continuous
          (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
            (su3SliceTransferKernel β p'.1.1
              (if h0 : 0 < m then p'.2 ⟨0, h0⟩ else p'.1.2) : ℂ)) :=
        continuous_sliceKernel_pair β (continuous_fst.comp continuous_fst) hwrap0
      have hc_prod : Continuous
          (fun p' : ((Fin L → SU3) × (Fin L → SU3)) × (Fin m → Fin L → SU3) =>
            ∏ j : Fin m, (su3SliceTransferKernel β (p'.2 j)
              (if hj : j.1 + 1 < m then p'.2 ⟨j.1 + 1, hj⟩ else p'.1.2) : ℂ)) :=
        continuous_finsetProd _ fun j _ =>
          continuous_sliceKernel_pair β ((continuous_apply j).comp continuous_snd) (hwrapj j)
      exact (hc_obs.mul (hc0.mul hc_prod)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hcomp, hmp.integral_comp e.measurableEmbedding g, integral_prod _ hg_int]
    have hinner : ∀ uPair : (Fin L → SU3) × (Fin L → SU3),
        (∫ u' : Fin m → Fin L → SU3, g (uPair, u') ∂gridHaar m L) =
          (star (su3MatChar p q (slicePolyakov uPair.1)) *
              su3MatChar p q (slicePolyakov uPair.2)) *
            (su3IterKernel L (m + 1) β uPair.1 uPair.2 : ℂ) := by
      intro uPair
      dsimp [g]
      rw [integral_const_mul, integral_gridHaar_chain_kernel β m uPair.1 uPair.2]
    simp_rw [hinner]
    let F : ℕ × ℕ → (Fin L → SU3) × (Fin L → SU3) → ℂ := fun r uPair =>
      (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1)) : ℝ) : ℂ) *
        (star (su3MatChar p q (slicePolyakov uPair.1)) *
          su3MatChar r.1 r.2 (slicePolyakov uPair.1)) *
        (star (su3MatChar r.1 r.2 (slicePolyakov uPair.2)) *
          su3MatChar p q (slicePolyakov uPair.2))
    have hexp :
        (fun uPair : (Fin L → SU3) × (Fin L → SU3) =>
          (star (su3MatChar p q (slicePolyakov uPair.1)) *
              su3MatChar p q (slicePolyakov uPair.2)) *
            (su3IterKernel L (m + 1) β uPair.1 uPair.2 : ℂ)) =
          fun uPair => ∑' r : ℕ × ℕ, F r uPair := by
      funext uPair
      rw [su3IterKernel_spectral_expansion hL (m + 1) (Nat.succ_pos m) β uPair.1 uPair.2,
        ← tsum_mul_left]
      refine tsum_congr fun r => ?_
      dsimp [F]
      ring
    let b : ℕ × ℕ → ℝ := fun r =>
      (irrepDim p q : ℝ) ^ 2 *
        (|(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1))| * (irrepDim r.1 r.2 : ℝ) ^ 2)
    have hb : Summable b :=
      (summable_su3SliceKernel_bound (Nat.mul_pos hL (Nat.succ_pos m)) β).mul_left
        ((irrepDim p q : ℝ) ^ 2)
    have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) ((rowHaar L).prod (rowHaar L)) :=
      fun r => ((continuous_const.mul
        ((continuous_star.comp ((continuous_su3MatChar p q).comp
          (continuous_slicePolyakov.comp continuous_fst))).mul
          ((continuous_su3MatChar r.1 r.2).comp
            (continuous_slicePolyakov.comp continuous_fst)))).mul
        ((continuous_star.comp ((continuous_su3MatChar r.1 r.2).comp
          (continuous_slicePolyakov.comp continuous_snd))).mul
          ((continuous_su3MatChar p q).comp
            (continuous_slicePolyakov.comp continuous_snd)))).aestronglyMeasurable
    have hbd : ∀ r : ℕ × ℕ, ∀ uPair : (Fin L → SU3) × (Fin L → SU3), ‖F r uPair‖ ≤ b r :=
      fun r uPair => by
        dsimp [F, b]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          RCLike.norm_conj, RCLike.norm_conj]
        have hp1 := norm_su3MatChar_le p q (slicePolyakov uPair.1)
        have hp2 := norm_su3MatChar_le p q (slicePolyakov uPair.2)
        have hr1 := norm_su3MatChar_le r.1 r.2 (slicePolyakov uPair.1)
        have hr2 := norm_su3MatChar_le r.1 r.2 (slicePolyakov uPair.2)
        have hpp : ‖su3MatChar p q (slicePolyakov uPair.1)‖ *
            ‖su3MatChar p q (slicePolyakov uPair.2)‖ ≤ (irrepDim p q : ℝ) ^ 2 := by
          rw [sq]; gcongr
        have hrr : ‖su3MatChar r.1 r.2 (slicePolyakov uPair.1)‖ *
            ‖su3MatChar r.1 r.2 (slicePolyakov uPair.2)‖ ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by
          rw [sq]; gcongr
        calc |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1))| *
              (‖su3MatChar p q (slicePolyakov uPair.1)‖ *
                ‖su3MatChar r.1 r.2 (slicePolyakov uPair.1)‖) *
              (‖su3MatChar r.1 r.2 (slicePolyakov uPair.2)‖ *
                ‖su3MatChar p q (slicePolyakov uPair.2)‖)
            = (‖su3MatChar p q (slicePolyakov uPair.1)‖ *
                ‖su3MatChar p q (slicePolyakov uPair.2)‖) *
                (|(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1))| *
                  (‖su3MatChar r.1 r.2 (slicePolyakov uPair.1)‖ *
                    ‖su3MatChar r.1 r.2 (slicePolyakov uPair.2)‖)) := by ring
          _ ≤ (irrepDim p q : ℝ) ^ 2 *
                (|(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1))| *
                  (irrepDim r.1 r.2 : ℝ) ^ 2) := by
              gcongr
    rw [hexp, integral_tsum_of_bound ((rowHaar L).prod (rowHaar L)) F b hb hmeas hbd]
    have hterm : ∀ r : ℕ × ℕ,
        ∫ uPair : (Fin L → SU3) × (Fin L → SU3), F r uPair ∂((rowHaar L).prod (rowHaar L)) =
          (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1)) : ℝ) : ℂ) *
            if r.1 = p ∧ r.2 = q then 1 else 0 := by
      intro r
      have hrew : (fun uPair : (Fin L → SU3) × (Fin L → SU3) => F r uPair) = fun uPair =>
          (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1)) : ℝ) : ℂ) *
            ((star (su3MatChar p q (slicePolyakov uPair.1)) *
              su3MatChar r.1 r.2 (slicePolyakov uPair.1)) *
             (star (su3MatChar r.1 r.2 (slicePolyakov uPair.2)) *
              su3MatChar p q (slicePolyakov uPair.2))) := by
        funext uPair; dsimp [F]; ring
      rw [hrew, integral_const_mul, integral_prod_mul (μ := rowHaar L) (ν := rowHaar L)
        (fun u₁ : Fin L → SU3 => star (su3MatChar p q (slicePolyakov u₁)) *
          su3MatChar r.1 r.2 (slicePolyakov u₁))
        (fun u₂ : Fin L → SU3 => star (su3MatChar r.1 r.2 (slicePolyakov u₂)) *
          su3MatChar p q (slicePolyakov u₂))]
      have hmap := (measurePreserving_slicePolyakov hL).map_eq
      have h1 :
          (∫ u₁ : Fin L → SU3,
            star (su3MatChar p q (slicePolyakov u₁)) * su3MatChar r.1 r.2 (slicePolyakov u₁)
            ∂rowHaar L) = if p = r.1 ∧ q = r.2 then (1 : ℂ) else 0 := by
        have hmg : AEStronglyMeasurable (fun P : SU3 =>
            star (su3MatChar p q P) * su3MatChar r.1 r.2 P) ((rowHaar L).map slicePolyakov) := by
          rw [hmap]
          exact ((continuous_star.comp (continuous_su3MatChar p q)).mul
            (continuous_su3MatChar r.1 r.2)).aestronglyMeasurable
        have him := integral_map continuous_slicePolyakov.aemeasurable hmg
        rw [hmap] at him
        exact him.symm.trans (su3Haar_matChar_orthonormal p q r.1 r.2)
      have h2 :
          (∫ u₂ : Fin L → SU3,
            star (su3MatChar r.1 r.2 (slicePolyakov u₂)) * su3MatChar p q (slicePolyakov u₂)
            ∂rowHaar L) = if r.1 = p ∧ r.2 = q then (1 : ℂ) else 0 := by
        have hmg : AEStronglyMeasurable (fun P : SU3 =>
            star (su3MatChar r.1 r.2 P) * su3MatChar p q P) ((rowHaar L).map slicePolyakov) := by
          rw [hmap]
          exact ((continuous_star.comp (continuous_su3MatChar r.1 r.2)).mul
            (continuous_su3MatChar p q)).aestronglyMeasurable
        have him := integral_map continuous_slicePolyakov.aemeasurable hmg
        rw [hmap] at him
        exact him.symm.trans (su3Haar_matChar_orthonormal r.1 r.2 p q)
      rw [h1, h2]
      by_cases hr : r.1 = p ∧ r.2 = q
      · simp [hr]
      · have hr' : ¬ (p = r.1 ∧ q = r.2) := fun ⟨h1, h2⟩ => hr ⟨h1.symm, h2.symm⟩
        simp [hr, hr']
    simp_rw [hterm]
    have hts :
        (∑' r : ℕ × ℕ, (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1)) : ℝ) : ℂ) *
          if r.1 = p ∧ r.2 = q then (1 : ℂ) else 0) =
          (((su3PlaqZ β * su3CharRatio p q β) ^ (L * (m + 1)) : ℝ) : ℂ) := by
      have hrew : (fun r : ℕ × ℕ =>
          (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1)) : ℝ) : ℂ) *
            if r.1 = p ∧ r.2 = q then (1 : ℂ) else 0) =
          fun r => if r = (p, q) then
            (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (m + 1)) : ℝ) : ℂ) else 0 := by
        funext r
        by_cases hr : r = (p, q)
        · subst hr; simp
        · have hr' : ¬ (r.1 = p ∧ r.2 = q) := fun ⟨a, b⟩ => hr (Prod.ext a b)
          simp [hr, hr']
      rw [hrew, tsum_ite_eq]
    exact hts

/-- Exact cylinder shifted-Boltzmann partition function: `su3HaarCylinderZ L T β = z₁(β)^(L T)`. -/
theorem su3HaarCylinderZ_eq_pow {L T : ℕ} (hL : 0 < L) (β : ℝ) :
    su3HaarCylinderZ L T β = su3PlaqZ β ^ (L * T) := by
  have hspec := su3HaarCylinder_polyakov_twoPt (T := T) hL 0 0 β
  simp only [su3MatChar_zero_zero, star_one, one_mul, su3CharRatio_zero_zero, mul_one] at hspec
  have hre : (su3HaarCylinderZ L T β : ℂ) = ((su3PlaqZ β ^ (L * T) : ℝ) : ℂ) := by
    rw [← hspec]
    unfold su3HaarCylinderZ
    have hint : Integrable (fun U : CylinderLinkConfig L T =>
        ∏ r : Fin L, ∏ t : Fin T, su3HaarPlaqWeight β (cylinderPlaquette U r t))
        (cylinderHaar L T) :=
      (continuous_finsetProd _ fun r _ => continuous_finsetProd _ fun t _ =>
        (continuous_su3HaarPlaqWeight β).comp (continuous_cylinderPlaquette r t))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [Complex.ofRealCLM_apply]
    simp only [Complex.ofReal_prod]
  exact_mod_cast hre

/-- Exact cylinder Wilson-action partition function:
`su3HaarCylinderWilsonZ L T β = exp(-β L T) · z₁(β)^(L T)`. -/
theorem su3HaarCylinderWilsonZ_eq_migdal {L T : ℕ} (hL : 0 < L) (β : ℝ) :
    su3HaarCylinderWilsonZ L T β =
      Real.exp (-β * ((L * T : ℕ) : ℝ)) * su3PlaqZ β ^ (L * T) := by
  rw [su3HaarCylinderWilsonZ_eq_mul_cylinderZ, su3HaarCylinderZ_eq_pow hL β]

/-- Exact cylinder boundary-to-boundary Polyakov correlator in irrep `(p, q)`:
`⟨χ_{p,q}(P₀)^* χ_{p,q}(P_T)⟩_cyl = u_{p,q}(β)^(L T)`. -/
theorem su3HaarCylinder_polyakov_corr {L T : ℕ} (hL : 0 < L) (p q : ℕ) (β : ℝ) :
    (∫ U : CylinderLinkConfig L T,
        star (su3MatChar p q (cylinderPolyakov U 0)) *
          su3MatChar p q (cylinderPolyakov U (Fin.last T)) *
          Real.exp (-cylinderWilsonAction β U) ∂cylinderHaar L T) /
        (su3HaarCylinderWilsonZ L T β : ℂ) =
      ((su3CharRatio p q β ^ (L * T) : ℝ) : ℂ) := by
  have hz : 0 < su3PlaqZ β := by rw [← su3HaarPlaqZ_eq_su3PlaqZ]; exact su3HaarPlaqZ_pos β
  have hexp_pos : 0 < Real.exp (-β * ((L * T : ℕ) : ℝ)) := Real.exp_pos _
  have hrew :
      (∫ U : CylinderLinkConfig L T,
        star (su3MatChar p q (cylinderPolyakov U 0)) *
          su3MatChar p q (cylinderPolyakov U (Fin.last T)) *
          Real.exp (-cylinderWilsonAction β U) ∂cylinderHaar L T) =
        ((Real.exp (-β * ((L * T : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∫ U : CylinderLinkConfig L T,
            star (su3MatChar p q (cylinderPolyakov U 0)) *
              su3MatChar p q (cylinderPolyakov U (Fin.last T)) *
              (∏ r : Fin L, ∏ t : Fin T, (su3HaarPlaqWeight β (cylinderPlaquette U r t) : ℂ))
            ∂cylinderHaar L T := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    have hew :
        Real.exp (-cylinderWilsonAction β U) =
          Real.exp (-β * ((L * T : ℕ) : ℝ)) *
            ∏ r : Fin L, ∏ t : Fin T, su3HaarPlaqWeight β (cylinderPlaquette U r t) := by
      unfold cylinderWilsonAction su3HaarPlaqWeight
      have hprod :
          (∏ r : Fin L, ∏ t : Fin T,
            Real.exp ((β / 3) * (cylinderPlaquette U r t).mat.trace.re)) =
            Real.exp (∑ r : Fin L, ∑ t : Fin T,
              (β / 3) * (cylinderPlaquette U r t).mat.trace.re) := by
        simp_rw [← Real.exp_sum]
      rw [hprod, ← Real.exp_add]
      congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, mul_sub, Finset.mul_sum]
      ring
    simp only [hew, Complex.ofReal_mul, Complex.ofReal_prod]
    ring
  rw [hrew, su3HaarCylinder_polyakov_twoPt hL p q β, su3HaarCylinderWilsonZ_eq_migdal hL β]
  have hzc : (su3PlaqZ β : ℂ) ^ (L * T) ≠ 0 := by
    exact_mod_cast pow_ne_zero (L * T) hz.ne'
  have hec : ((Real.exp (-β * ((L * T : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hexp_pos.ne'
  push_cast
  rw [mul_pow]
  field_simp [hzc, hec]

end
end BotgeAnalysisLean
