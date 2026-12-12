/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Spectral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Compact-Group Haar Measure on `SU(3)`, Open-Lattice Factorization, and Matrix Area Law

Establishes:
1. Compact, Hausdorff, second-countable topological and Borel measurable group instances on `SU3`.
2. Normalized probability Haar measure `su3Haar` via `MeasureTheory.Measure.haarMeasure`, together
   with left, right, inversion, and conjugation invariance.
3. Product Haar measure `linkHaar R T` on open-lattice configurations `LinkConfig R T`, axial-gauge
   reduction, and measure preservation of `axialPlaquetteEquiv R T`.
4. Exact Haar open-lattice partition function factorization
   `Z^{Haar}_{R×T}(β) = z₁^{Haar}(β)^(R * T)` (and the shifted Wilson-action form).
5. Self-contained Schur-on-`ℂ³` conjugacy averaging lemma and the exact fundamental matrix
   Wilson-loop area law `⟨(1/3) Tr(rectWilsonLoop U)⟩_{R×T} = u_{1,0}^{Haar}(β)^(R * T)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory TopologicalSpace Topology

/-! ### Compact Topological and Borel Measurable Group Instances on `SU(3)` -/

theorem SU3.isEmbedding_mat : IsEmbedding SU3.mat := ⟨SU3.isInducing_mat, fun _ _ h => SU3.ext h⟩
instance : T2Space SU3 := SU3.isEmbedding_mat.t2Space
instance : SecondCountableTopology SU3 := by
  have : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℂ) :=
    (inferInstance : SecondCountableTopology (Fin 3 → Fin 3 → ℂ))
  exact SU3.isInducing_mat.secondCountableTopology

private theorem SU3.norm_entry_le_one (U : SU3) (i j : Fin 3) : ‖U.mat i j‖ ≤ 1 := by
  have hdiag : (U.matᴴ * U.mat) j j = 1 := by rw [U.conjTranspose_mul_self]; simp
  have hsum : ∑ k : Fin 3, Complex.normSq (U.mat k j) = 1 := by
    have hc := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
    rw [← hc, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
  have hle : Complex.normSq (U.mat i j) ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k j)) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (U.mat i j)]

private theorem continuous_matrix_entry (i j : Fin 3) :
    Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem continuous_matrix_mul :
    Continuous (fun p : Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun p : Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ =>
    ∑ k : Fin 3, p.1 i k * p.2 k j)
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_matrix_entry i k).comp continuous_fst).mul
      ((continuous_matrix_entry k j).comp continuous_snd)

private theorem continuous_matrix_conjTranspose :
    Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => Mᴴ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_star.comp (continuous_matrix_entry j i)

private theorem continuous_matrix_det :
    Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.det) := by
  have heq : (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.det) = fun M =>
      M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 := by
    funext M
    rw [Matrix.det_fin_three]
  rw [heq]
  have e := continuous_matrix_entry
  exact ((((((e 0 0).mul (e 1 1)).mul (e 2 2)).sub (((e 0 0).mul (e 1 2)).mul (e 2 1))).sub
    (((e 0 1).mul (e 1 0)).mul (e 2 2))).add (((e 0 1).mul (e 1 2)).mul (e 2 0))).add
      (((e 0 2).mul (e 1 0)).mul (e 2 1)) |>.sub (((e 0 2).mul (e 1 1)).mul (e 2 0))

instance : CompactSpace SU3 := by
  refine ⟨SU3.isInducing_mat.isCompact_iff.mpr ?_⟩
  rw [Set.image_univ]
  have hrange : Set.range SU3.mat =
      {M : Matrix (Fin 3) (Fin 3) ℂ | Mᴴ * M = 1} ∩
        {M : Matrix (Fin 3) (Fin 3) ℂ | M.det = 1} := by
    ext M
    constructor
    · rintro ⟨U, rfl⟩
      exact ⟨U.conjTranspose_mul_self, U.det_eq_one⟩
    · rintro ⟨hunit, hdet⟩
      have hmem : M ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
        Matrix.mem_unitaryGroup_iff'.mpr (by simpa [star_eq_conjTranspose] using hunit)
      exact ⟨⟨⟨M, hmem⟩, hdet⟩, rfl⟩
  have hclosed : IsClosed (Set.range SU3.mat) := by
    rw [hrange]
    have : T2Space (Matrix (Fin 3) (Fin 3) ℂ) :=
      (inferInstance : T2Space (Fin 3 → Fin 3 → ℂ))
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq
        (continuous_matrix_mul.comp (continuous_matrix_conjTranspose.prodMk continuous_id))
        continuous_const
    · exact isClosed_eq continuous_matrix_det continuous_const
  let K : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
    Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 => Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : Set.range SU3.mat ⊆ K := by
    rintro M ⟨U, rfl⟩ i _ j _
    simpa [Metric.mem_closedBall, dist_zero_right] using U.norm_entry_le_one i j
  exact hK.of_isClosed_subset hclosed hsub

instance : IsTopologicalGroup SU3 where
  continuous_mul := by
    rw [SU3.isInducing_mat.continuous_iff]
    exact continuous_matrix_mul.comp
      ((SU3.continuous_mat.comp continuous_fst).prodMk (SU3.continuous_mat.comp continuous_snd))
  continuous_inv := by
    rw [SU3.isInducing_mat.continuous_iff]
    change Continuous (fun U : SU3 => U.matᴴ)
    exact continuous_matrix_conjTranspose.comp SU3.continuous_mat

noncomputable instance : MeasurableSpace SU3 := borel SU3

instance : BorelSpace SU3 := ⟨rfl⟩

/-! ### Normalized Probability Haar Measure on `SU(3)` -/

/-- The whole compact group `SU(3)` as a positive compact set. -/
def su3PositiveCompact : PositiveCompacts SU3 :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Normalized probability Haar measure on `SU(3)`. -/
noncomputable def su3Haar : Measure SU3 :=
  Measure.haarMeasure su3PositiveCompact

instance : Measure.IsHaarMeasure su3Haar :=
  Measure.isHaarMeasure_haarMeasure su3PositiveCompact

instance : IsProbabilityMeasure su3Haar := by
  constructor
  simpa [su3Haar, su3PositiveCompact] using
    (Measure.haarMeasure_self (K₀ := su3PositiveCompact))

instance : Measure.IsMulLeftInvariant su3Haar :=
  Measure.isMulLeftInvariant_haarMeasure su3PositiveCompact

private theorem su3Haar_eq_of_left_invariant_prob (μ : Measure SU3)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] : μ = su3Haar := by
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ su3Haar
  have huniv := congrArg (fun m : Measure SU3 => m Set.univ) hsmul
  simp only [measure_univ, smul_apply] at huniv
  have hc : Measure.haarScalarFactor μ su3Haar = 1 := by
    apply ENNReal.coe_injective
    simpa [ENNReal.smul_def] using huniv.symm
  simpa [hc] using hsmul

instance : Measure.IsMulRightInvariant su3Haar := by
  rw [← forall_measure_preimage_mul_right_iff]
  have hmap : ∀ g : SU3, su3Haar.map (· * g) = su3Haar := by
    intro g
    let μ' : Measure SU3 := su3Haar.map (· * g)
    have hmeas_g : Measurable (fun x : SU3 => x * g) :=
      (continuous_id.mul continuous_const).measurable
    have : IsProbabilityMeasure μ' :=
      (Measure.isProbabilityMeasure_map_iff hmeas_g.aemeasurable).mpr inferInstance
    have : Measure.IsMulLeftInvariant μ' := by
      rw [← forall_measure_preimage_mul_iff]
      intro a s hs
      dsimp [μ']
      have hmeas_a : Measurable (fun x : SU3 => a * x) :=
        (continuous_const.mul continuous_id).measurable
      rw [Measure.map_apply hmeas_g (hmeas_a hs), Measure.map_apply hmeas_g hs]
      have hpre : (fun x : SU3 => x * g) ⁻¹' ((fun x : SU3 => a * x) ⁻¹' s) =
          (fun x : SU3 => a * x) ⁻¹' ((fun x : SU3 => x * g) ⁻¹' s) := by
        ext x; simp [mul_assoc]
      rw [hpre, measure_preimage_mul]
    exact su3Haar_eq_of_left_invariant_prob μ'
  intro g s hs
  have hmeas_g : Measurable (fun x : SU3 => x * g) :=
    (continuous_id.mul continuous_const).measurable
  have h := congrArg (fun m : Measure SU3 => m s) (hmap g)
  rwa [Measure.map_apply hmeas_g hs] at h

instance : Measure.IsInvInvariant su3Haar := by
  constructor
  change su3Haar.map (·⁻¹) = su3Haar
  let ν : Measure SU3 := su3Haar.map (·⁻¹)
  have hmeas_inv : Measurable (fun x : SU3 => x⁻¹) := continuous_inv.measurable
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas_inv.aemeasurable).mpr inferInstance
  have : Measure.IsMulLeftInvariant ν := by
    rw [← forall_measure_preimage_mul_iff]
    intro a s hs
    dsimp [ν]
    have hmeas_a : Measurable (fun x : SU3 => a * x) :=
      (continuous_const.mul continuous_id).measurable
    rw [Measure.map_apply hmeas_inv (hmeas_a hs), Measure.map_apply hmeas_inv hs]
    have hpre : (fun x : SU3 => x⁻¹) ⁻¹' ((fun x : SU3 => a * x) ⁻¹' s) =
        (fun x : SU3 => x * a⁻¹) ⁻¹' ((fun x : SU3 => x⁻¹) ⁻¹' s) := by
      ext x; simp [_root_.mul_inv_rev]
    rw [hpre, measure_preimage_mul_right]
  exact su3Haar_eq_of_left_invariant_prob ν

theorem measurePreserving_su3Haar_mul_left (g : SU3) :
    MeasurePreserving (fun x : SU3 => g * x) su3Haar su3Haar :=
  MeasureTheory.measurePreserving_mul_left su3Haar g

theorem measurePreserving_su3Haar_mul_right (g : SU3) :
    MeasurePreserving (fun x : SU3 => x * g) su3Haar su3Haar :=
  MeasureTheory.measurePreserving_mul_right su3Haar g

theorem measurePreserving_su3Haar_inv :
    MeasurePreserving (fun x : SU3 => x⁻¹) su3Haar su3Haar :=
  Measure.measurePreserving_inv su3Haar

theorem measurePreserving_su3Haar_conj (g : SU3) :
    MeasurePreserving (fun x : SU3 => g * x * g⁻¹) su3Haar su3Haar :=
  (measurePreserving_su3Haar_mul_right g⁻¹).comp (measurePreserving_su3Haar_mul_left g)

private theorem measureReal_univ_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by simp [Measure.real]

/-! ### Product Haar Measures on Open-Lattice Configurations and `axialPlaquetteEquiv` -/

/-- Product Haar probability measure on a single spatial/temporal link array `Fin n → SU3`. -/
noncomputable def rowHaar (n : ℕ) : Measure (Fin n → SU3) := Measure.pi fun _ : Fin n => su3Haar

/-- Product Haar probability measure on an `m × n` grid `Fin m → Fin n → SU3`. -/
noncomputable def gridHaar (m n : ℕ) : Measure (Fin m → Fin n → SU3) :=
  Measure.pi fun _ : Fin m => rowHaar n

instance (n : ℕ) : IsProbabilityMeasure (rowHaar n) := by unfold rowHaar; infer_instance
instance (m n : ℕ) : IsProbabilityMeasure (gridHaar m n) := by unfold gridHaar; infer_instance

/-- Underlying product equivalence for `LinkConfig R T`. -/
def linkConfigEquiv (R T : ℕ) :
    LinkConfig R T ≃ (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) where
  toFun U := (U.horiz, U.vert)
  invFun p := ⟨p.1, p.2⟩
  left_inv U := by cases U; rfl
  right_inv p := by cases p; rfl

noncomputable instance (R T : ℕ) : TopologicalSpace (LinkConfig R T) :=
  TopologicalSpace.induced (linkConfigEquiv R T) inferInstance

noncomputable instance (R T : ℕ) : MeasurableSpace (LinkConfig R T) :=
  MeasurableSpace.comap (linkConfigEquiv R T) inferInstance

/-- Measurable equivalence identifying `LinkConfig R T` with horizontal × vertical grids. -/
noncomputable def linkConfigMeasEquiv (R T : ℕ) :
    LinkConfig R T ≃ᵐ (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) where
  toEquiv := linkConfigEquiv R T
  measurable_toFun := comap_measurable (linkConfigEquiv R T)
  measurable_invFun := by
    rintro s ⟨t, ht, rfl⟩
    simpa [show (linkConfigEquiv R T).symm ⁻¹' (linkConfigEquiv R T ⁻¹' t) = t by
      ext p; simp [linkConfigEquiv]] using ht

/-- Product Haar probability measure on `LinkConfig R T`. -/
noncomputable def linkHaar (R T : ℕ) : Measure (LinkConfig R T) :=
  ((gridHaar R (T + 1)).prod (gridHaar (R + 1) T)).map (linkConfigMeasEquiv R T).symm

instance (R T : ℕ) : IsProbabilityMeasure (linkHaar R T) :=
  (Measure.isProbabilityMeasure_map_iff
    (linkConfigMeasEquiv R T).symm.measurable.aemeasurable).mpr inferInstance

theorem measurePreserving_linkConfigMeasEquiv_symm (R T : ℕ) :
    MeasurePreserving (linkConfigMeasEquiv R T).symm
      ((gridHaar R (T + 1)).prod (gridHaar (R + 1) T)) (linkHaar R T) :=
  ⟨(linkConfigMeasEquiv R T).symm.measurable, rfl⟩

theorem integral_linkHaar {R T : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : LinkConfig R T → E) :
    ∫ U, f U ∂linkHaar R T =
      ∫ p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3),
        f ⟨p.1, p.2⟩ ∂((gridHaar R (T + 1)).prod (gridHaar (R + 1) T)) :=
  ((measurePreserving_linkConfigMeasEquiv_symm R T).integral_comp
    (linkConfigMeasEquiv R T).symm.measurableEmbedding f).symm

private theorem measurePreserving_pi_map {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {μ : ∀ i, Measure (α i)} {ν : ∀ i, Measure (β i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (g : ∀ i, α i → β i) (hg : ∀ i, MeasurePreserving (g i) (μ i) (ν i)) :
    MeasurePreserving (fun f (i : ι) => g i (f i)) (Measure.pi μ) (Measure.pi ν) where
  measurable := measurable_pi_iff.mpr fun i => (hg i).measurable.comp (measurable_pi_apply i)
  map_eq := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hmeas : Measurable (fun (f : ∀ i, α i) (i : ι) => g i (f i)) :=
      measurable_pi_iff.mpr fun i => (hg i).measurable.comp (measurable_pi_apply i)
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun (f : ∀ i, α i) (i : ι) => g i (f i)) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i => g i ⁻¹' s i := by
      ext f; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (hg i).measure_preimage (hs i).nullMeasurableSet

/-- Coordinatewise left/right shift on `gridHaar m n` is measure-preserving. -/
theorem measurePreserving_gridHaar_shift {m n : ℕ} (a b : Fin m → Fin n → SU3) :
    MeasurePreserving (fun h : Fin m → Fin n → SU3 => fun r t => a r t * h r t * b r t)
      (gridHaar m n) (gridHaar m n) := by
  refine measurePreserving_pi_map
    (fun (r : Fin m) (row : Fin n → SU3) (t : Fin n) => a r t * row t * b r t) fun r => ?_
  refine measurePreserving_pi_map (fun (t : Fin n) (x : SU3) => a r t * x * b r t) fun t => ?_
  exact (measurePreserving_su3Haar_mul_right (b r t)).comp
    (measurePreserving_su3Haar_mul_left (a r t))

private theorem measurePreserving_skew_inv_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : α → SU3) (ha : Measurable a) :
    MeasurePreserving (fun p : α × SU3 => (p.1, a p.1 * p.2⁻¹))
      (μ.prod su3Haar) (μ.prod su3Haar) where
  measurable := measurable_fst.prodMk
    ((ha.comp measurable_fst).mul (continuous_inv.measurable.comp measurable_snd))
  map_eq := by
    let F : α × SU3 → α × SU3 := fun p => (p.1, a p.1 * p.2⁻¹)
    have hF : Measurable F := measurable_fst.prodMk
      ((ha.comp measurable_fst).mul (continuous_inv.measurable.comp measurable_snd))
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.prod_apply hs]
    refine lintegral_congr fun x => ?_
    have hsec : MeasurableSet (Prod.mk x ⁻¹' s) := hs.preimage measurable_prodMk_left
    have hpre : Prod.mk x ⁻¹' (F ⁻¹' s) = (fun y : SU3 => a x * y⁻¹) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    rw [hpre]
    have hmp : MeasurePreserving (fun y : SU3 => a x * y⁻¹) su3Haar su3Haar :=
      (measurePreserving_su3Haar_mul_left (a x)).comp measurePreserving_su3Haar_inv
    exact hmp.measure_preimage hsec.nullMeasurableSet

/-- Single-column bijection `(Fin (T + 1) → SU3) ≃ SU3 × (Fin T → SU3)` sending `u` to its base
`u 0` and adjacent ratios `u t * (u (t + 1))⁻¹`. -/
noncomputable def colPlaquetteEquiv (T : ℕ) :
    (Fin (T + 1) → SU3) ≃ SU3 × (Fin T → SU3) where
  toFun u := (u 0, fun t => u t.castSucc * (u t.succ)⁻¹)
  invFun p t := (axialPlaquetteEquiv 1 T).symm (fun _ => p.1, fun _ => p.2) 0 t
  left_inv u := by
    have h := (axialPlaquetteEquiv 1 T).left_inv (fun _ => u)
    exact congrFun h 0
  right_inv p := by
    rcases p with ⟨b, pl⟩
    have h := (axialPlaquetteEquiv 1 T).right_inv (fun _ => b, fun _ => pl)
    exact Prod.ext (congrFun (congrArg Prod.fst h) 0) (congrFun (congrArg Prod.snd h) 0)

/-- Measurable equivalence version of `colPlaquetteEquiv T`. -/
noncomputable def colPlaquetteMeasEquiv (T : ℕ) :
    (Fin (T + 1) → SU3) ≃ᵐ SU3 × (Fin T → SU3) where
  toEquiv := colPlaquetteEquiv T
  measurable_toFun := by
    refine (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun t => ?_)
    exact (measurable_pi_apply t.castSucc).mul
      (continuous_inv.measurable.comp (measurable_pi_apply t.succ))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun t => ?_
    rcases t with ⟨k, hk⟩
    induction k with
    | zero => exact measurable_fst
    | succ k ih =>
      have hkT : k < T := by omega
      have hstep :
          (fun p : SU3 × (Fin T → SU3) => (colPlaquetteEquiv T).symm p ⟨k + 1, hk⟩) =
            fun p => (p.2 ⟨k, hkT⟩)⁻¹ * (colPlaquetteEquiv T).symm p ⟨k, by omega⟩ := by
        funext p
        change axialReconstruct (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => p.2) 0 (k + 1) = _
        rw [axialReconstruct, dite_eq_left_of_eq_true (eq_true hkT)]
        rfl
      rw [hstep]
      have h1 : Measurable (fun p : SU3 × (Fin T → SU3) => (p.2 ⟨k, hkT⟩)⁻¹) :=
        continuous_inv.measurable.comp
          ((measurable_pi_apply (⟨k, hkT⟩ : Fin T)).comp measurable_snd)
      exact h1.mul (ih (by omega))

theorem measurePreserving_colPlaquetteEquiv (T : ℕ) :
    MeasurePreserving (colPlaquetteMeasEquiv T) (rowHaar (T + 1)) (su3Haar.prod (rowHaar T)) := by
  induction T with
  | zero =>
    have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) SU3)
        (rowHaar 1) su3Haar := measurePreserving_funUnique su3Haar (Fin 1)
    let g0 : SU3 → SU3 × (Fin 0 → SU3) := fun x => (x, fun i : Fin 0 => i.elim0)
    have hg0 : Measurable g0 := measurable_id.prodMk measurable_const
    have hmp2 : MeasurePreserving g0 su3Haar (su3Haar.prod (rowHaar 0)) := by
      refine ⟨hg0, Measure.ext fun s hs => ?_⟩
      rw [Measure.map_apply hg0 hs, Measure.prod_apply hs]
      have hempty : rowHaar 0 = Measure.dirac (fun i : Fin 0 => i.elim0) := by
        unfold rowHaar
        rw [Measure.pi_of_empty]
        congr 1
      rw [hempty]
      have hlint : ∫⁻ x, Measure.dirac (fun i : Fin 0 => i.elim0) (Prod.mk x ⁻¹' s) ∂su3Haar =
          ∫⁻ x, (Set.indicator (g0 ⁻¹' s) 1) x ∂su3Haar := by
        refine lintegral_congr fun x => ?_
        rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
        rfl
      rw [hlint, lintegral_indicator_one (hg0 hs)]
    have hcomp := hmp2.comp hmp1
    have hfun : (colPlaquetteMeasEquiv 0 : (Fin 1 → SU3) → SU3 × (Fin 0 → SU3)) =
        g0 ∘ MeasurableEquiv.funUnique (Fin 1) SU3 := by
      funext u
      apply Prod.ext
      · rfl
      · funext i; exact i.elim0
    simpa [hfun] using hcomp
  | succ T ih =>
    have hsplit : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 2) => SU3) (Fin.last (T + 1)))
        (rowHaar (T + 2)) (su3Haar.prod (rowHaar (T + 1))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (T + 2) => su3Haar) (Fin.last (T + 1))
    have hswap1 : MeasurePreserving (fun p : SU3 × (Fin (T + 1) → SU3) => (p.2, p.1))
        (su3Haar.prod (rowHaar (T + 1))) ((rowHaar (T + 1)).prod su3Haar) :=
      Measure.measurePreserving_swap
    have hskew : MeasurePreserving
        (fun p : (Fin (T + 1) → SU3) × SU3 => (p.1, p.1 (Fin.last T) * p.2⁻¹))
        ((rowHaar (T + 1)).prod su3Haar) ((rowHaar (T + 1)).prod su3Haar) :=
      measurePreserving_skew_inv_mul (rowHaar (T + 1)) (fun f => f (Fin.last T))
        (measurable_pi_apply (Fin.last T))
    have hrec : MeasurePreserving
        (fun p : (Fin (T + 1) → SU3) × SU3 => (colPlaquetteMeasEquiv T p.1, p.2))
        ((rowHaar (T + 1)).prod su3Haar) ((su3Haar.prod (rowHaar T)).prod su3Haar) :=
      ih.prod (MeasurePreserving.id su3Haar)
    have hassoc : MeasurePreserving
        (MeasurableEquiv.prodAssoc (α := SU3) (β := Fin T → SU3) (γ := SU3))
        ((su3Haar.prod (rowHaar T)).prod su3Haar) (su3Haar.prod ((rowHaar T).prod su3Haar)) :=
      MeasureTheory.measurePreserving_prodAssoc su3Haar (rowHaar T) su3Haar
    have hjoin_inner : MeasurePreserving
        (MeasurableEquiv.prodComm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => SU3) (Fin.last T)).symm)
        ((rowHaar T).prod su3Haar) (rowHaar (T + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => su3Haar) (Fin.last T)).symm.comp
        Measure.measurePreserving_swap
    have hjoin : MeasurePreserving
        (fun p : SU3 × ((Fin T → SU3) × SU3) =>
          (p.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => SU3)
            (Fin.last T)).symm (p.2.2, p.2.1)))
        (su3Haar.prod ((rowHaar T).prod su3Haar)) (su3Haar.prod (rowHaar (T + 1))) :=
      (MeasurePreserving.id su3Haar).prod hjoin_inner
    have htot := hjoin.comp (hassoc.comp (hrec.comp (hskew.comp (hswap1.comp hsplit))))
    have hfun : (colPlaquetteMeasEquiv (T + 1) : (Fin (T + 2) → SU3) → SU3 × (Fin (T + 1) → SU3)) =
        (fun p : SU3 × ((Fin T → SU3) × SU3) =>
          (p.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => SU3)
            (Fin.last T)).symm (p.2.2, p.2.1))) ∘
        (MeasurableEquiv.prodAssoc (α := SU3) (β := Fin T → SU3) (γ := SU3)) ∘
        (fun p : (Fin (T + 1) → SU3) × SU3 => (colPlaquetteMeasEquiv T p.1, p.2)) ∘
        (fun p : (Fin (T + 1) → SU3) × SU3 => (p.1, p.1 (Fin.last T) * p.2⁻¹)) ∘
        (fun p : SU3 × (Fin (T + 1) → SU3) => (p.2, p.1)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 2) => SU3) (Fin.last (T + 1))) := by
      funext u
      apply Prod.ext
      · change u 0 = u ((Fin.last (T + 1)).succAbove 0)
        congr 1
      · funext t
        change u t.castSucc * (u t.succ)⁻¹ =
          Fin.insertNth (α := fun _ : Fin (T + 1) => SU3) (Fin.last T)
            (u ((Fin.last (T + 1)).succAbove (Fin.last T)) * (u (Fin.last (T + 1)))⁻¹)
            (fun j : Fin T => u ((Fin.last (T + 1)).succAbove j.castSucc) *
              (u ((Fin.last (T + 1)).succAbove j.succ))⁻¹) t
        by_cases ht : t = Fin.last T
        · subst ht
          rw [Fin.insertNth_apply_same]
          have h1 : (Fin.last (T + 1)).succAbove (Fin.last T) = (Fin.last T).castSucc := by
            ext; simp [Fin.succAbove]
          have h2 : (Fin.last T).succ = Fin.last (T + 1) := rfl
          rw [h1, h2]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr ht
          have hsucc_j : (Fin.last T).succAbove j = j.castSucc := by
            ext; simp [Fin.succAbove]
          rw [← hsucc_j, Fin.insertNth_apply_succAbove]
          have ha : (Fin.last (T + 1)).succAbove j.castSucc = j.castSucc.castSucc := by
            ext; simp [Fin.succAbove]
          have hb : (Fin.last (T + 1)).succAbove j.succ = j.castSucc.succ := by
            ext; simp [Fin.succAbove, Fin.lt_def]
          rw [hsucc_j, ha, hb]
    simpa [hfun] using htot

/-- Measurable equivalence version of `axialPlaquetteEquiv R T`. -/
noncomputable def axialPlaquetteMeasEquiv (R T : ℕ) :
    (Fin R → Fin (T + 1) → SU3) ≃ᵐ (Fin R → SU3) × (Fin R → Fin T → SU3) where
  toEquiv := axialPlaquetteEquiv R T
  measurable_toFun := by
    refine (measurable_pi_iff.mpr fun r =>
      (measurable_pi_apply 0).comp (measurable_pi_apply r)).prodMk ?_
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun t => ?_
    have h1 : Measurable (fun h : Fin R → Fin (T + 1) → SU3 => h r t.castSucc) :=
      (measurable_pi_apply t.castSucc).comp (measurable_pi_apply r)
    have h2 : Measurable (fun h : Fin R → Fin (T + 1) → SU3 => (h r t.succ)⁻¹) :=
      continuous_inv.measurable.comp ((measurable_pi_apply t.succ).comp (measurable_pi_apply r))
    exact h1.mul h2
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun t => ?_
    rcases t with ⟨k, hk⟩
    induction k with
    | zero => exact (measurable_pi_apply r).comp measurable_fst
    | succ k ih =>
      have hkT : k < T := by omega
      have hstep :
          (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
            (axialPlaquetteEquiv R T).symm p r ⟨k + 1, hk⟩) =
          fun p => (p.2 r ⟨k, hkT⟩)⁻¹ * (axialPlaquetteEquiv R T).symm p r ⟨k, by omega⟩ := by
        funext p
        change axialReconstruct p.1 p.2 r (k + 1) = _
        rw [axialReconstruct, dite_eq_left_of_eq_true (eq_true hkT)]
        rfl
      rw [hstep]
      have h1 : Measurable (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
          (p.2 r ⟨k, hkT⟩)⁻¹) :=
        continuous_inv.measurable.comp
          ((measurable_pi_apply (⟨k, hkT⟩ : Fin T)).comp
            ((measurable_pi_apply r).comp measurable_snd))
      exact h1.mul (ih (by omega))

/-- `axialPlaquetteEquiv R T` is measure-preserving between `gridHaar R (T + 1)` and
`(rowHaar R).prod (gridHaar R T)`. -/
theorem measurePreserving_axialPlaquetteEquiv (R T : ℕ) :
    MeasurePreserving (axialPlaquetteMeasEquiv R T)
      (gridHaar R (T + 1)) ((rowHaar R).prod (gridHaar R T)) := by
  have hcol : MeasurePreserving
      (fun h : Fin R → Fin (T + 1) → SU3 => fun r : Fin R => colPlaquetteMeasEquiv T (h r))
      (gridHaar R (T + 1)) (Measure.pi fun _ : Fin R => su3Haar.prod (rowHaar T)) :=
    measurePreserving_pi_map (fun _ => colPlaquetteMeasEquiv T)
      (fun _ => measurePreserving_colPlaquetteEquiv T)
  have harrow : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow SU3 (Fin T → SU3) (Fin R))
      (Measure.pi fun _ : Fin R => su3Haar.prod (rowHaar T))
      ((rowHaar R).prod (gridHaar R T)) :=
    measurePreserving_arrowProdEquivProdArrow SU3 (Fin T → SU3) (Fin R)
      (fun _ => su3Haar) (fun _ => rowHaar T)
  have hcomp := harrow.comp hcol
  have hfun : (axialPlaquetteMeasEquiv R T :
        (Fin R → Fin (T + 1) → SU3) → (Fin R → SU3) × (Fin R → Fin T → SU3)) =
      (MeasurableEquiv.arrowProdEquivProdArrow SU3 (Fin T → SU3) (Fin R)) ∘
        (fun h r => colPlaquetteMeasEquiv T (h r)) := rfl
  simpa [hfun] using hcomp

/-! ### Axial-Gauge Reduction for Haar Integrals on `LinkConfig R T` -/

/-- Reconstruct an axial-gauge `LinkConfig R T` (`U^t = 1`) from `(base, plaq)`. -/
noncomputable def axialLink {R T : ℕ} (base : Fin R → SU3) (plaq : Fin R → Fin T → SU3) :
    LinkConfig R T :=
  ⟨(axialPlaquetteEquiv R T).symm (base, plaq), fun _ _ => 1⟩

@[simp] theorem axialLink_vert {R T : ℕ} (base : Fin R → SU3) (plaq : Fin R → Fin T → SU3)
    (r : Fin (R + 1)) (t : Fin T) : (axialLink base plaq).vert r t = 1 := rfl
@[simp] theorem axialLink_horiz_zero {R T : ℕ} (base : Fin R → SU3) (plaq : Fin R → Fin T → SU3)
    (r : Fin R) : (axialLink base plaq).horiz r 0 = base r := rfl
@[simp] theorem axialLink_plaquette {R T : ℕ} (base : Fin R → SU3) (plaq : Fin R → Fin T → SU3)
    (r : Fin R) (t : Fin T) : plaquette (axialLink base plaq) r t = plaq r t := by
  unfold plaquette axialLink; simp only [mul_one, inv_one]
  exact congrFun (congrFun (congrArg Prod.snd
    ((axialPlaquetteEquiv R T).right_inv (base, plaq))) r) t

private theorem vertPrefix_depends_only_on_vert {R T : ℕ} (h₁ h₂ : Fin R → Fin (T + 1) → SU3)
    (v : Fin (R + 1) → Fin T → SU3) (r : Fin (R + 1)) (t : Fin (T + 1)) :
    vertPrefix (⟨h₁, v⟩ : LinkConfig R T) r t = vertPrefix (⟨h₂, v⟩ : LinkConfig R T) r t := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => exact (vertPrefix_zero _ r).trans (vertPrefix_zero _ r).symm
  | succ k ih => rw [vertPrefix, vertPrefix, ih (by omega)]

/-- Axial-gauge reduction: any gauge-invariant integrable observable on `LinkConfig R T` reduces
to an integral over `(base, plaq)` on `(rowHaar R).prod (gridHaar R T)`. -/
theorem integral_linkHaar_eq_axial {R T : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Φ : LinkConfig R T → E)
    (hgi : ∀ (g : GaugeTransform R T) (U : LinkConfig R T), Φ (gaugeAct g U) = Φ U)
    (hint : Integrable (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
      Φ ⟨p.1, p.2⟩) ((gridHaar R (T + 1)).prod (gridHaar (R + 1) T))) :
    ∫ U, Φ U ∂linkHaar R T =
      ∫ p : (Fin R → SU3) × (Fin R → Fin T → SU3),
        Φ (axialLink p.1 p.2) ∂((rowHaar R).prod (gridHaar R T)) := by
  rw [integral_linkHaar, integral_prod_symm _ hint]
  have hinner : ∀ v : Fin (R + 1) → Fin T → SU3,
      ∫ h : Fin R → Fin (T + 1) → SU3, Φ ⟨h, v⟩ ∂gridHaar R (T + 1) =
        ∫ h : Fin R → Fin (T + 1) → SU3, Φ ⟨h, fun _ _ => 1⟩ ∂gridHaar R (T + 1) := by
    intro v
    let g : GaugeTransform R T := fun r t => vertPrefix (⟨fun _ _ => 1, v⟩ : LinkConfig R T) r t
    have hshift :
        ∀ h : Fin R → Fin (T + 1) → SU3,
          Φ ⟨h, v⟩ = Φ ⟨fun r t => g r.castSucc t * h r t * (g r.succ t)⁻¹, fun _ _ => 1⟩ := by
      intro h
      rw [(hgi (axialGauge ⟨h, v⟩) ⟨h, v⟩).symm]
      congr 1
      apply LinkConfig.ext
      · funext r t
        simp only [gaugeAct, axialGauge, g]
        rw [vertPrefix_depends_only_on_vert h (fun _ _ => 1) v r.castSucc t,
          vertPrefix_depends_only_on_vert h (fun _ _ => 1) v r.succ t]
      · funext r t
        exact gaugeAct_axialGauge_vert ⟨h, v⟩ r t
    simp_rw [hshift]
    have hmeas_shift : ∀ a b : Fin R → Fin (T + 1) → SU3,
        Measurable (fun h : Fin R → Fin (T + 1) → SU3 => fun r t => a r t * h r t * b r t) :=
      fun a b => measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun t =>
        have hrt : Measurable (fun h : Fin R → Fin (T + 1) → SU3 => h r t) :=
          (measurable_pi_apply t).comp (measurable_pi_apply r)
        (measurable_const.mul hrt).mul measurable_const
    let e : (Fin R → Fin (T + 1) → SU3) ≃ᵐ (Fin R → Fin (T + 1) → SU3) :=
      { toFun := fun h r t => g r.castSucc t * h r t * (g r.succ t)⁻¹
        invFun := fun h r t => (g r.castSucc t)⁻¹ * h r t * g r.succ t
        left_inv := fun h => by funext r t; simp [mul_assoc]
        right_inv := fun h => by funext r t; simp [mul_assoc]
        measurable_toFun := hmeas_shift (fun r t => g r.castSucc t) (fun r t => (g r.succ t)⁻¹)
        measurable_invFun := hmeas_shift (fun r t => (g r.castSucc t)⁻¹) (fun r t => g r.succ t) }
    have hmp : MeasurePreserving e (gridHaar R (T + 1)) (gridHaar R (T + 1)) :=
      measurePreserving_gridHaar_shift (fun r t => g r.castSucc t) (fun r t => (g r.succ t)⁻¹)
    exact hmp.integral_comp e.measurableEmbedding (fun h => Φ ⟨h, fun _ _ => 1⟩)
  simp_rw [hinner]
  rw [integral_const, measureReal_univ_prob, one_smul]
  have hmp_ax := (measurePreserving_axialPlaquetteEquiv R T).symm
  exact (hmp_ax.integral_comp (axialPlaquetteMeasEquiv R T).symm.measurableEmbedding
    (fun h => Φ ⟨h, fun _ _ => 1⟩)).symm

/-! ### Open-Lattice Haar Partition Function and Exact Factorization -/

/-- Single-plaquette Boltzmann weight `exp((β / 3) Re Tr P)`. -/
noncomputable def su3HaarPlaqWeight (β : ℝ) (P : SU3) : ℝ :=
  Real.exp ((β / 3) * P.mat.trace.re)

theorem continuous_su3HaarPlaqWeight (β : ℝ) : Continuous (su3HaarPlaqWeight β) :=
  Real.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_re.comp SU3.continuous_trace))

theorem su3HaarPlaqWeight_pos (β : ℝ) (P : SU3) : 0 < su3HaarPlaqWeight β P := Real.exp_pos _

theorem su3HaarPlaqWeight_conj (β : ℝ) (Q P : SU3) :
    su3HaarPlaqWeight β (Q * P * Q⁻¹) = su3HaarPlaqWeight β P := by
  rw [su3HaarPlaqWeight, su3HaarPlaqWeight, SU3.trace_conj]

theorem su3HaarPlaqWeight_inv (β : ℝ) (P : SU3) :
    su3HaarPlaqWeight β P⁻¹ = su3HaarPlaqWeight β P := by
  rw [su3HaarPlaqWeight, su3HaarPlaqWeight, SU3.trace_inv]; simp

private theorem abs_beta_div_three_mul_trace_re_le (β : ℝ) (P : SU3) :
    |(β / 3) * P.mat.trace.re| ≤ |β| := by
  have hnorm : ‖P.mat.trace‖ ≤ 3 := by
    simpa [su3MatChar_one_zero, irrepDim_one_zero] using norm_su3MatChar_le 1 0 P
  have habs : |P.mat.trace.re| ≤ 3 := (Complex.abs_re_le_norm P.mat.trace).trans hnorm
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 : |β| / 3 * |P.mat.trace.re| ≤ |β| / 3 * 3 :=
    mul_le_mul_of_nonneg_left habs (by positivity)
  linarith

private theorem exp_plaquette_sum_le {R T : ℕ} (β : ℝ) (U : LinkConfig R T) :
    Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) ≤
      Real.exp (|β| * ((R * T : ℕ) : ℝ)) := by
  refine Real.exp_le_exp.mpr ?_
  rw [Finset.mul_sum]
  calc
    ∑ r : Fin R, (β / 3) * ∑ t : Fin T, (plaquette U r t).mat.trace.re
        = ∑ r : Fin R, ∑ t : Fin T, (β / 3) * (plaquette U r t).mat.trace.re :=
          Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    _ ≤ ∑ _r : Fin R, ∑ _t : Fin T, |β| :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ =>
            (abs_le.mp (abs_beta_div_three_mul_trace_re_le β (plaquette U r t))).2
    _ = |β| * ((R * T : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; ring

/-- Single-plaquette Haar partition function `z₁^{Haar}(β) = ∫_{SU(3)} exp((β/3) Re Tr P) dμ`. -/
noncomputable def su3HaarPlaqZ (β : ℝ) : ℝ :=
  ∫ P : SU3, su3HaarPlaqWeight β P ∂su3Haar

theorem su3HaarPlaqZ_pos (β : ℝ) : 0 < su3HaarPlaqZ β := by
  unfold su3HaarPlaqZ
  have hlo : ∀ P : SU3, Real.exp (-|β|) ≤ su3HaarPlaqWeight β P := fun P =>
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (abs_beta_div_three_mul_trace_re_le β P)).1])
  have hint : Integrable (su3HaarPlaqWeight β) su3Haar :=
    (continuous_su3HaarPlaqWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono (integrable_const _) hint hlo
  rw [integral_const, measureReal_univ_prob, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

/-- Open-lattice Haar partition function `Z^{Haar}_{R×T}(β)` with unshifted Boltzmann weight
`exp((β / 3) ∑_{r,t} Re Tr U_□(r, t))`. -/
noncomputable def su3HaarRectZ (R T : ℕ) (β : ℝ) : ℝ :=
  ∫ U : LinkConfig R T,
    Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) ∂linkHaar R T

/-- Open-lattice Haar partition function with Wilson action `exp(-S_W(β, U))`. -/
noncomputable def su3HaarWilsonZ (R T : ℕ) (β : ℝ) : ℝ :=
  ∫ U : LinkConfig R T, Real.exp (-wilsonAction β U) ∂linkHaar R T

private theorem integral_rowHaar_prod {n : ℕ} (f : SU3 → ℝ) :
    ∫ row : Fin n → SU3, (∏ t : Fin n, f (row t)) ∂rowHaar n =
      (∫ P : SU3, f P ∂su3Haar) ^ n := by
  induction n with
  | zero => simp [rowHaar]
  | succ n ih =>
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU3) (0 : Fin (n + 1)))
        (rowHaar (n + 1)) (su3Haar.prod (rowHaar n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => su3Haar) (0 : Fin (n + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU3) (0 : Fin (n + 1))
    let g : (Fin n → SU3) → ℝ := fun row => ∏ t : Fin n, f (row t)
    have heq :
        ∫ row : Fin (n + 1) → SU3, (∏ t : Fin (n + 1), f (row t)) ∂rowHaar (n + 1) =
          ∫ p : SU3 × (Fin n → SU3), f p.1 * g p.2 ∂(su3Haar.prod (rowHaar n)) := by
      rw [← hmp.integral_comp e.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun row => ?_)
      dsimp only [e, g]
      rw [Fin.prod_univ_succ]
      rfl
    rw [heq, integral_prod_mul f g, ih, pow_succ']

private theorem integral_gridHaar_prod {m n : ℕ} (f : SU3 → ℝ) :
    ∫ g : Fin m → Fin n → SU3, (∏ r : Fin m, ∏ t : Fin n, f (g r t)) ∂gridHaar m n =
      (∫ P : SU3, f P ∂su3Haar) ^ (m * n) := by
  induction m with
  | zero => simp [gridHaar]
  | succ m ih =>
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → SU3) (0 : Fin (m + 1)))
        (gridHaar (m + 1) n) ((rowHaar n).prod (gridHaar m n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => rowHaar n) (0 : Fin (m + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → SU3) (0 : Fin (m + 1))
    let g1 : (Fin n → SU3) → ℝ := fun row => ∏ t : Fin n, f (row t)
    let g2 : (Fin m → Fin n → SU3) → ℝ := fun gr => ∏ r : Fin m, ∏ t : Fin n, f (gr r t)
    have heq :
        ∫ gr : Fin (m + 1) → Fin n → SU3, (∏ r : Fin (m + 1), ∏ t : Fin n, f (gr r t))
            ∂gridHaar (m + 1) n =
          ∫ p : (Fin n → SU3) × (Fin m → Fin n → SU3), g1 p.1 * g2 p.2
            ∂((rowHaar n).prod (gridHaar m n)) := by
      rw [← hmp.integral_comp e.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun gr => ?_)
      dsimp only [e, g1, g2]
      rw [Fin.prod_univ_succ]
      rfl
    rw [heq, integral_prod_mul g1 g2, integral_rowHaar_prod, ih, ← pow_add]
    congr 1; ring

private theorem continuous_plaquette_prod {R T : ℕ} (r : Fin R) (t : Fin T) :
    Continuous (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
      plaquette ⟨p.1, p.2⟩ r t) := by
  have hh1 : Continuous (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
      p.1 r t.castSucc) :=
    (continuous_apply t.castSucc).comp ((continuous_apply r).comp continuous_fst)
  have hv1 : Continuous (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
      p.2 r.succ t) :=
    (continuous_apply t).comp ((continuous_apply r.succ).comp continuous_snd)
  have hh2 : Continuous (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
      p.1 r t.succ) :=
    (continuous_apply t.succ).comp ((continuous_apply r).comp continuous_fst)
  have hv2 : Continuous (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
      p.2 r.castSucc t) :=
    (continuous_apply t).comp ((continuous_apply r.castSucc).comp continuous_snd)
  exact ((hh1.mul hv1).mul hh2.inv).mul hv2.inv

private theorem integrable_of_continuous_bound {α E : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [SecondCountableTopologyEither α E]
    {f : α → E} (hf : Continuous f) (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Open-lattice Haar partition function factorization: `Z^{Haar}_{R×T}(β) = z₁^{Haar}(β)^(R*T)`. -/
theorem su3HaarRectZ_eq_pow (R T : ℕ) (β : ℝ) :
    su3HaarRectZ R T β = su3HaarPlaqZ β ^ (R * T) := by
  let Φ : LinkConfig R T → ℝ := fun U =>
    Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re)
  have hgi : ∀ (g : GaugeTransform R T) (U : LinkConfig R T), Φ (gaugeAct g U) = Φ U := by
    intro g U
    refine congrArg (fun x : ℝ => Real.exp ((β / 3) * x)) ?_
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    rw [plaquette_gaugeAct, SU3.trace_conj]
  have hcont : Continuous
      (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) => Φ ⟨p.1, p.2⟩) := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun t _ =>
      Complex.continuous_re.comp (SU3.continuous_trace.comp (continuous_plaquette_prod r t))
  have hint : Integrable
      (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) => Φ ⟨p.1, p.2⟩)
      ((gridHaar R (T + 1)).prod (gridHaar (R + 1) T)) :=
    integrable_of_continuous_bound hcont (Real.exp (|β| * ((R * T : ℕ) : ℝ))) fun p => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact exp_plaquette_sum_le β ⟨p.1, p.2⟩
  change ∫ U, Φ U ∂linkHaar R T = _
  rw [integral_linkHaar_eq_axial Φ hgi hint]
  have hexp : ∀ p : (Fin R → SU3) × (Fin R → Fin T → SU3),
      Φ (axialLink p.1 p.2) = ∏ r : Fin R, ∏ t : Fin T, su3HaarPlaqWeight β (p.2 r t) := by
    intro p
    dsimp [Φ, su3HaarPlaqWeight]
    simp_rw [axialLink_plaquette, Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp]
  let g : (Fin R → Fin T → SU3) → ℝ := fun gr =>
    ∏ r : Fin R, ∏ t : Fin T, su3HaarPlaqWeight β (gr r t)
  change ∫ p : (Fin R → SU3) × (Fin R → Fin T → SU3), g p.2
      ∂((rowHaar R).prod (gridHaar R T)) = _
  rw [integral_fun_snd g, measureReal_univ_prob, one_smul]
  exact integral_gridHaar_prod (su3HaarPlaqWeight β)

theorem su3HaarRectZ_pos (R T : ℕ) (β : ℝ) : 0 < su3HaarRectZ R T β := by
  rw [su3HaarRectZ_eq_pow]; exact pow_pos (su3HaarPlaqZ_pos β) (R * T)

theorem su3HaarWilsonZ_eq_mul_rectZ (R T : ℕ) (β : ℝ) :
    su3HaarWilsonZ R T β = Real.exp (-β * ((R * T : ℕ) : ℝ)) * su3HaarRectZ R T β := by
  unfold su3HaarWilsonZ su3HaarRectZ
  have hshift : ∀ U : LinkConfig R T,
      Real.exp (-wilsonAction β U) = Real.exp (-β * ((R * T : ℕ) : ℝ)) *
        Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) := by
    intro U; rw [← Real.exp_add]; congr 1; unfold wilsonAction
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]; ring
  simp_rw [hshift, integral_const_mul]

theorem su3HaarWilsonZ_eq_pow (R T : ℕ) (β : ℝ) :
    su3HaarWilsonZ R T β = (Real.exp (-β) * su3HaarPlaqZ β) ^ (R * T) := by
  rw [su3HaarWilsonZ_eq_mul_rectZ, su3HaarRectZ_eq_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; ring

theorem su3HaarWilsonZ_pos (R T : ℕ) (β : ℝ) : 0 < su3HaarWilsonZ R T β := by
  rw [su3HaarWilsonZ_eq_pow]; exact pow_pos (mul_pos (Real.exp_pos _) (su3HaarPlaqZ_pos β)) (R * T)

/-! ### Entrywise Matrix Haar Integration and Schur-on-`ℂ³` Conjugacy Averaging -/

/-- Entrywise Bochner integral of a `3 × 3` complex matrix-valued function. -/
noncomputable def matIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ∫ a, F a i j ∂μ

private theorem integral_sum_fin3 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Fin 3 → α → ℂ) (hf : ∀ k : Fin 3, Integrable (f k) μ) :
    ∫ a, (∑ k : Fin 3, f k a) ∂μ = ∑ k : Fin 3, ∫ a, f k a ∂μ := by
  simp only [Fin.sum_univ_three]
  have h1 : ∫ a, ((f 0 a + f 1 a) + f 2 a) ∂μ =
      (∫ a, (f 0 a + f 1 a) ∂μ) + ∫ a, f 2 a ∂μ :=
    integral_add ((hf 0).add (hf 1)) (hf 2)
  rw [h1, integral_add (hf 0) (hf 1)]

private theorem integrable_sum_fin3 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Fin 3 → α → ℂ) (hf : ∀ k : Fin 3, Integrable (f k) μ) :
    Integrable (fun a => ∑ k : Fin 3, f k a) μ := by
  have heq : (fun a => ∑ k : Fin 3, f k a) = fun a => f 0 a + f 1 a + f 2 a := by
    funext a; simp [Fin.sum_univ_three]
  rw [heq]
  exact ((hf 0).add (hf 1)).add (hf 2)

theorem matIntegral_trace {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F : α → Matrix (Fin 3) (Fin 3) ℂ}
    (hF : ∀ i j : Fin 3, Integrable (fun a => F a i j) μ) :
    (matIntegral μ F).trace = ∫ a, (F a).trace ∂μ := by
  change ∑ i : Fin 3, ∫ a, F a i i ∂μ = ∫ a, ∑ i : Fin 3, F a i i ∂μ
  exact (integral_sum_fin3 μ (fun i a => F a i i) (fun i => hF i i)).symm

theorem matIntegral_const_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : Matrix (Fin 3) (Fin 3) ℂ) {F : α → Matrix (Fin 3) (Fin 3) ℂ}
    (hF : ∀ i j : Fin 3, Integrable (fun a => F a i j) μ) :
    A * matIntegral μ F = matIntegral μ (fun a => A * F a) := by
  ext i j
  simp only [matIntegral, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_sum_fin3 μ (fun k a => A i k * F a k j) (fun k => (hF k j).const_mul (A i k))]
  refine Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

theorem matIntegral_mul_const {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (B : Matrix (Fin 3) (Fin 3) ℂ) {F : α → Matrix (Fin 3) (Fin 3) ℂ}
    (hF : ∀ i j : Fin 3, Integrable (fun a => F a i j) μ) :
    matIntegral μ F * B = matIntegral μ (fun a => F a * B) := by
  ext i j
  simp only [matIntegral, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_sum_fin3 μ (fun k a => F a i k * B k j) (fun k => (hF i k).mul_const (B k j))]
  refine Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm

theorem matIntegral_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {F : α → Matrix (Fin 3) (Fin 3) ℂ} {G : β → Matrix (Fin 3) (Fin 3) ℂ}
    (hF : ∀ i j : Fin 3, Integrable (fun a => F a i j) μ)
    (hG : ∀ i j : Fin 3, Integrable (fun b => G b i j) ν) :
    matIntegral (μ.prod ν) (fun p => F p.1 * G p.2) = matIntegral μ F * matIntegral ν G := by
  ext i j
  simp only [matIntegral, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_sum_fin3 (μ.prod ν) (fun k p => F p.1 i k * G p.2 k j)
    (fun k => (hF i k).mul_prod (hG k j))]
  refine Finset.sum_congr rfl fun k _ => integral_prod_mul (fun a => F a i k) (fun b => G b k j)

private noncomputable def su3Sign0 : SU3 :=
  ⟨⟨Matrix.diagonal ![(1 : ℂ), -1, -1], by
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
      constructor <;> (ext i; fin_cases i <;> simp)⟩, by
    change (Matrix.diagonal ![(1 : ℂ), -1, -1]).det = 1
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num⟩

private noncomputable def su3Sign1 : SU3 :=
  ⟨⟨Matrix.diagonal ![(-1 : ℂ), 1, -1], by
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
      constructor <;> (ext i; fin_cases i <;> simp)⟩, by
    change (Matrix.diagonal ![(-1 : ℂ), 1, -1]).det = 1
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num⟩

private noncomputable def su3Cycle : SU3 :=
  let C : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  ⟨⟨C, by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [C, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]⟩, by
    change C.det = 1; rw [Matrix.det_fin_three]; simp [C]⟩

private theorem diag_sign_zero_of_eq {M : Matrix (Fin 3) (Fin 3) ℂ}
    {d : Fin 3 → ℂ} (h : Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ = M)
    {i j : Fin 3} (hi : d i = 1) (hj : d j = -1) :
    M i j = 0 ∧ M j i = 0 := by
  have h1 := congrFun (congrFun h i) j
  have h2 := congrFun (congrFun h j) i
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.star_apply, hi, hj, star_one, star_neg, one_mul, mul_neg, mul_one, neg_mul] at h1 h2
  exact ⟨by linear_combination h1 / (-2), by linear_combination h2 / (-2)⟩

/-- Schur-on-`ℂ³` conjugacy averaging lemma: for any continuous conjugation-invariant weight `f`,
`∫_{SU(3)} f(P) • P dμ = ((1 / 3) ∫_{SU(3)} f(P) Tr(P) dμ) • I₃`. -/
theorem su3Haar_matIntegral_conj_invariant (f : SU3 → ℂ) (hf : Continuous f)
    (hconj : ∀ Q P : SU3, f (Q * P * Q⁻¹) = f P) :
    matIntegral su3Haar (fun P => f P • P.mat) =
      (((1 / 3 : ℂ) * ∫ P : SU3, f P * P.mat.trace ∂su3Haar) •
        (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  set M : Matrix (Fin 3) (Fin 3) ℂ := matIntegral su3Haar (fun P => f P • P.mat)
  have hint : ∀ i j : Fin 3, Integrable (fun P : SU3 => (f P • P.mat) i j) su3Haar := fun i j =>
    (hf.mul ((continuous_matrix_entry i j).comp
      SU3.continuous_mat)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm : ∀ Q : SU3, Q.mat * M * Q.matᴴ = M := by
    intro Q
    have hint_l : ∀ i j : Fin 3,
        Integrable (fun P : SU3 => (Q.mat * (f P • P.mat)) i j) su3Haar :=
      fun i j => integrable_sum_fin3 su3Haar (fun k P => Q.mat i k * (f P • P.mat) k j)
        (fun k => (hint k j).const_mul (Q.mat i k))
    dsimp [M]
    rw [matIntegral_const_mul su3Haar Q.mat hint, matIntegral_mul_const su3Haar Q.matᴴ hint_l]
    ext i j
    simp only [matIntegral, Matrix.of_apply]
    have hsmul : ∀ P : SU3, (Q.mat * (f P • P.mat) * Q.matᴴ) i j =
        (f (Q * P * Q⁻¹) • (Q * P * Q⁻¹).mat) i j := by
      intro P
      rw [hconj Q P, Matrix.mul_smul, Matrix.smul_mul]
      simp [SU3.mat_mul, SU3.mat_inv]
    simp_rw [hsmul]
    let e : SU3 ≃ᵐ SU3 :=
      { toFun := fun P => Q * P * Q⁻¹
        invFun := fun P => Q⁻¹ * P * Q
        left_inv := fun P => by group
        right_inv := fun P => by group
        measurable_toFun :=
          ((continuous_const.mul continuous_id).mul continuous_const).measurable
        measurable_invFun :=
          ((continuous_const.mul continuous_id).mul continuous_const).measurable }
    exact (measurePreserving_su3Haar_conj Q).integral_comp e.measurableEmbedding
      (fun P => (f P • P.mat) i j)
  have hS0 := hcomm su3Sign0
  have hS1 := hcomm su3Sign1
  have hC := hcomm su3Cycle
  rcases diag_sign_zero_of_eq hS0 (i := 0) (j := 1) rfl rfl with ⟨h01, h10⟩
  rcases diag_sign_zero_of_eq hS0 (i := 0) (j := 2) rfl rfl with ⟨h02, h20⟩
  rcases diag_sign_zero_of_eq hS1 (i := 1) (j := 2) rfl rfl with ⟨h12, h21⟩
  have h11 : M 1 1 = M 0 0 := by
    simpa [su3Cycle, SU3.mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using
      congrFun (congrFun hC 0) 0
  have h22 : M 2 2 = M 0 0 :=
    (by simpa [su3Cycle, SU3.mat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three] using congrFun (congrFun hC 1) 1 : M 2 2 = M 1 1).trans h11
  have htr_M : M.trace = 3 * M 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h11, h22]; ring
  have htr_int : M.trace = ∫ P : SU3, f P * P.mat.trace ∂su3Haar := by
    rw [matIntegral_trace su3Haar hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => by simp [Matrix.trace_smul])
  have h00 : M 0 0 = (1 / 3 : ℂ) * ∫ P : SU3, f P * P.mat.trace ∂su3Haar := by
    rw [← htr_int, htr_M]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20, h12, h21, h11, h22, h00]

/-! ### Self-Contained Fundamental Matrix Wilson-Loop Area Law -/

/-- Fundamental Haar character coefficient `c_{1,0}^{Haar}(β) = ∫ Re Tr(P) exp((β/3) Re Tr P)`. -/
noncomputable def su3HaarFundCoeff (β : ℝ) : ℝ :=
  ∫ P : SU3, P.mat.trace.re * su3HaarPlaqWeight β P ∂su3Haar

/-- Fundamental Haar character ratio `u_{1,0}^{Haar}(β) = c_{1,0}^{Haar}(β) / (3 z₁^{Haar}(β))`. -/
noncomputable def su3HaarFundRatio (β : ℝ) : ℝ :=
  su3HaarFundCoeff β / (3 * su3HaarPlaqZ β)

theorem su3Haar_integral_trace_plaqWeight (β : ℝ) :
    ∫ P : SU3, (su3HaarPlaqWeight β P : ℂ) * P.mat.trace ∂su3Haar =
      (su3HaarFundCoeff β : ℂ) := by
  have hinv_eq :
      ∫ P : SU3, (su3HaarPlaqWeight β P : ℂ) * P.mat.trace ∂su3Haar =
        ∫ P : SU3, (su3HaarPlaqWeight β P : ℂ) * star P.mat.trace ∂su3Haar := by
    let e : SU3 ≃ᵐ SU3 :=
      { toFun := fun P => P⁻¹
        invFun := fun P => P⁻¹
        left_inv := inv_inv
        right_inv := inv_inv
        measurable_toFun := continuous_inv.measurable
        measurable_invFun := continuous_inv.measurable }
    have hmp := measurePreserving_su3Haar_inv.integral_comp e.measurableEmbedding
      (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) * P.mat.trace)
    rw [← hmp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
    simp [su3HaarPlaqWeight_inv]
  have hint_c : Integrable (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) * P.mat.trace) su3Haar :=
    ((Complex.continuous_ofReal.comp (continuous_su3HaarPlaqWeight β)).mul
      SU3.continuous_trace).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_s : Integrable
      (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) * star P.mat.trace) su3Haar :=
    ((Complex.continuous_ofReal.comp (continuous_su3HaarPlaqWeight β)).mul
      (continuous_star.comp SU3.continuous_trace)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsum :
      2 * ∫ P : SU3, (su3HaarPlaqWeight β P : ℂ) * P.mat.trace ∂su3Haar =
        ∫ P : SU3, ((((2 * (P.mat.trace.re * su3HaarPlaqWeight β P)) : ℝ)) : ℂ) ∂su3Haar := by
    rw [two_mul]
    conv_lhs => rhs; rw [hinv_eq]
    rw [← integral_add hint_c hint_s]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
    have hre : P.mat.trace + star P.mat.trace = ((2 * P.mat.trace.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    calc
      (su3HaarPlaqWeight β P : ℂ) * P.mat.trace +
          (su3HaarPlaqWeight β P : ℂ) * star P.mat.trace
          = (su3HaarPlaqWeight β P : ℂ) * (P.mat.trace + star P.mat.trace) := by ring
      _ = (((2 * (P.mat.trace.re * su3HaarPlaqWeight β P)) : ℝ) : ℂ) := by
            rw [hre]; push_cast; ring
  have hint_r : Integrable (fun P : SU3 => 2 * (P.mat.trace.re * su3HaarPlaqWeight β P)) su3Haar :=
    (continuous_const.mul ((Complex.continuous_re.comp SU3.continuous_trace).mul
      (continuous_su3HaarPlaqWeight β))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hofReal :
      ∫ P : SU3, ((((2 * (P.mat.trace.re * su3HaarPlaqWeight β P)) : ℝ)) : ℂ) ∂su3Haar =
        2 * (su3HaarFundCoeff β : ℂ) := by
    have hclm := Complex.ofRealCLM.integral_comp_comm hint_r
    change ∫ P : SU3, Complex.ofRealCLM (2 * (P.mat.trace.re * su3HaarPlaqWeight β P)) ∂su3Haar = _
    rw [hclm, integral_const_mul]
    change ((2 * su3HaarFundCoeff β : ℝ) : ℂ) = 2 * (su3HaarFundCoeff β : ℂ)
    push_cast; ring
  rw [hofReal] at hsum; linear_combination hsum / 2

private theorem continuous_list_prod_matrix {α : Type*} [TopologicalSpace α] {n : ℕ}
    (g : Fin n → α → Matrix (Fin 3) (Fin 3) ℂ) (hg : ∀ i : Fin n, Continuous (g i)) :
    Continuous (fun x : Fin n → α => (List.ofFn fun i : Fin n => g i (x i)).prod) := by
  induction n with
  | zero => exact continuous_const
  | succ m ihm =>
    have h1 : Continuous (fun x : Fin (m + 1) → α => g 0 (x 0)) :=
      (hg 0).comp (continuous_apply 0)
    have h2 : Continuous (fun x : Fin (m + 1) → α =>
        (List.ofFn fun i : Fin m => g i.succ (x i.succ)).prod) :=
      (ihm (fun i => g i.succ) (fun i => hg i.succ)).comp
        (continuous_pi fun i => continuous_apply i.succ)
    have heq : (fun x : Fin (m + 1) → α => (List.ofFn fun i : Fin (m + 1) => g i (x i)).prod) =
        (fun p : Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ => p.1 * p.2) ∘
          fun x => (g 0 (x 0), (List.ofFn fun i : Fin m => g i.succ (x i.succ)).prod) := by
      funext x
      simp only [Function.comp_apply, List.ofFn_succ, List.prod_cons]
    rw [heq]
    exact continuous_matrix_mul.comp (h1.prodMk h2)

private theorem continuous_reverse_list_prod_matrix {α : Type*} [TopologicalSpace α] {n : ℕ}
    (g : Fin n → α → Matrix (Fin 3) (Fin 3) ℂ) (hg : ∀ i : Fin n, Continuous (g i)) :
    Continuous (fun x : Fin n → α => (List.ofFn fun i : Fin n => g i (x i)).reverse.prod) := by
  induction n with
  | zero => exact continuous_const
  | succ m ihm =>
    have h1 : Continuous (fun x : Fin (m + 1) → α => g (Fin.last m) (x (Fin.last m))) :=
      (hg (Fin.last m)).comp (continuous_apply (Fin.last m))
    have h2 : Continuous (fun x : Fin (m + 1) → α =>
        (List.ofFn fun i : Fin m => g i.castSucc (x i.castSucc)).reverse.prod) :=
      (ihm (fun i => g i.castSucc) (fun i => hg i.castSucc)).comp
        (continuous_pi fun i => continuous_apply i.castSucc)
    have heq : (fun x : Fin (m + 1) → α =>
          (List.ofFn fun i : Fin (m + 1) => g i (x i)).reverse.prod) =
        (fun p : Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ => p.1 * p.2) ∘
          fun x => (g (Fin.last m) (x (Fin.last m)),
            (List.ofFn fun i : Fin m => g i.castSucc (x i.castSucc)).reverse.prod) := by
      funext x
      simp only [Function.comp_apply, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.prod_cons]
    rw [heq]
    exact continuous_matrix_mul.comp (h1.prodMk h2)

private theorem matIntegral_list_prod_rowHaar {n : ℕ} (f : SU3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hf : Continuous f) :
    matIntegral (rowHaar n) (fun row => (List.ofFn fun t : Fin n => f (row t)).prod) =
      (matIntegral su3Haar f) ^ n := by
  induction n with
  | zero => ext i j; simp [matIntegral, rowHaar]
  | succ n ih =>
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU3) (0 : Fin (n + 1)))
        (rowHaar (n + 1)) (su3Haar.prod (rowHaar n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => su3Haar) (0 : Fin (n + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU3) (0 : Fin (n + 1))
    have hstep :
        matIntegral (rowHaar (n + 1))
            (fun row => (List.ofFn fun t : Fin (n + 1) => f (row t)).prod) =
          matIntegral (su3Haar.prod (rowHaar n))
            (fun p => f p.1 * (List.ofFn fun t : Fin n => f (p.2 t)).prod) := by
      ext i j
      simp only [matIntegral, Matrix.of_apply]
      rw [← hmp.integral_comp e.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun row => ?_)
      dsimp only [e]
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    have hcont_f : ∀ i j : Fin 3, Integrable (fun P : SU3 => f P i j) su3Haar := fun i j =>
      ((continuous_matrix_entry i j).comp hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcont_tail : ∀ i j : Fin 3,
        Integrable (fun row : Fin n → SU3 => (List.ofFn fun t : Fin n => f (row t)).prod i j)
          (rowHaar n) := fun i j =>
      ((continuous_matrix_entry i j).comp
        (continuous_list_prod_matrix (fun _ => f) (fun _ => hf))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hstep, matIntegral_prod_mul su3Haar (rowHaar n) hcont_f hcont_tail, ih, pow_succ']

private theorem matIntegral_reverse_list_prod_gridHaar {R T : ℕ}
    (g : Fin R → (Fin T → SU3) → Matrix (Fin 3) (Fin 3) ℂ)
    (hg : ∀ r : Fin R, Continuous (g r)) :
    matIntegral (gridHaar R T)
        (fun plaq => (List.ofFn fun r : Fin R => g r (plaq r)).reverse.prod) =
      (List.ofFn fun r : Fin R => matIntegral (rowHaar T) (g r)).reverse.prod := by
  induction R with
  | zero => ext i j; simp [matIntegral, gridHaar]
  | succ R ih =>
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 1) => Fin T → SU3) (Fin.last R))
        (gridHaar (R + 1) T) ((rowHaar T).prod (gridHaar R T)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (R + 1) => rowHaar T) (Fin.last R)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 1) => Fin T → SU3) (Fin.last R)
    have hstep :
        matIntegral (gridHaar (R + 1) T)
            (fun plaq => (List.ofFn fun r : Fin (R + 1) => g r (plaq r)).reverse.prod) =
          matIntegral ((rowHaar T).prod (gridHaar R T))
            (fun p => g (Fin.last R) p.1 *
              (List.ofFn fun r : Fin R => g r.castSucc (p.2 r)).reverse.prod) := by
      ext i j
      simp only [matIntegral, Matrix.of_apply]
      rw [← hmp.integral_comp e.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun plaq => ?_)
      dsimp only [e]
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
      have hsub : (List.ofFn fun r : Fin R => g r.castSucc (plaq r.castSucc)) =
          List.ofFn fun r : Fin R => g r.castSucc (plaq ((Fin.last R).succAbove r)) := by
        congr 1; funext r
        have hs : (Fin.last R).succAbove r = r.castSucc := by ext; simp [Fin.succAbove]
        rw [hs]
      rw [hsub]
      rfl
    have hint_head : ∀ i j : Fin 3,
        Integrable (fun row : Fin T → SU3 => g (Fin.last R) row i j) (rowHaar T) := fun i j =>
      ((continuous_matrix_entry i j).comp (hg (Fin.last R))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_tail : ∀ i j : Fin 3,
        Integrable (fun pl : Fin R → Fin T → SU3 =>
          (List.ofFn fun r : Fin R => g r.castSucc (pl r)).reverse.prod i j) (gridHaar R T) :=
      fun i j =>
        ((continuous_matrix_entry i j).comp (continuous_reverse_list_prod_matrix
          (fun r => g r.castSucc) (fun r => hg r.castSucc))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    rw [hstep, matIntegral_prod_mul (rowHaar T) (gridHaar R T) hint_head hint_tail,
      ih (fun r => g r.castSucc) (fun r => hg r.castSucc)]
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons]

private theorem list_prod_su3_mat (L : List SU3) : (L.prod).mat = (L.map SU3.mat).prod := by
  induction L with | nil => simp | cons x xs ih => simp [ih]

private theorem list_prod_smul_mat {α : Type*} (L : List α)
    (c : α → ℂ) (M : α → Matrix (Fin 3) (Fin 3) ℂ) :
    (L.map fun a => c a • M a).prod = (L.map c).prod • (L.map M).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm]

private theorem list_prod_ofFn_eq_finset_prod {n : ℕ} (c : Fin n → ℂ) :
    (List.ofFn c).prod = ∏ i : Fin n, c i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private theorem list_prod_reverse_comm (L : List ℂ) : L.reverse.prod = L.prod := by
  induction L with | nil => simp | cons x xs ih => simp [ih, mul_comm]

private theorem continuous_list_prod_su3 {n : ℕ} :
    Continuous (fun f : Fin n → SU3 => (List.ofFn f).prod) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have heq : (fun f : Fin (n + 1) → SU3 => (List.ofFn f).prod) =
        fun f => f 0 * (List.ofFn fun i : Fin n => f i.succ).prod := by
      funext f; rw [List.ofFn_succ, List.prod_cons]
    rw [heq]
    exact (continuous_apply 0).mul (ih.comp (continuous_pi fun i => continuous_apply i.succ))

private noncomputable def wilsonIntegrand {R T : ℕ} (β : ℝ) (U : LinkConfig R T) : ℂ :=
  (1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace *
    (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) : ℂ)

private theorem su3Haar_rectWilsonLoop_axial_inner (R T : ℕ) (β : ℝ) (base : Fin R → SU3) :
    ∫ plaq : Fin R → Fin T → SU3, wilsonIntegrand β (axialLink base plaq) ∂gridHaar R T =
      (((su3HaarFundCoeff β / 3 : ℝ) : ℂ) ^ (R * T)) := by
  set lam : ℂ := ((su3HaarFundCoeff β / 3 : ℝ) : ℂ)
  have hschur : matIntegral su3Haar (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) • P.mat) =
      lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [su3Haar_matIntegral_conj_invariant (fun P => (su3HaarPlaqWeight β P : ℂ))
      (Complex.continuous_ofReal.comp (continuous_su3HaarPlaqWeight β))
      (fun Q P => by rw [su3HaarPlaqWeight_conj]), su3Haar_integral_trace_plaqWeight]
    congr 1; dsimp [lam]; push_cast; ring
  have hcont_cell : Continuous (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) • P.mat) :=
    continuous_pi fun i => continuous_pi fun j =>
      (Complex.continuous_ofReal.comp (continuous_su3HaarPlaqWeight β)).mul
        ((continuous_matrix_entry i j).comp SU3.continuous_mat)
  have hcont_row : Continuous (fun row : Fin T → SU3 =>
      (List.ofFn fun t : Fin T => (su3HaarPlaqWeight β (row t) : ℂ) • (row t).mat).prod) :=
    continuous_list_prod_matrix (fun _ => fun P => (su3HaarPlaqWeight β P : ℂ) • P.mat)
      (fun _ => hcont_cell)
  let c : Fin R → SU3 := fun r => horizPrefix (axialLink (T := T) base (fun _ _ => 1)) 0 r.castSucc
  have hc_eq : ∀ (plaq : Fin R → Fin T → SU3) (r : Fin R),
      horizPrefix (axialLink base plaq) 0 r.castSucc = c r := by
    intro plaq r
    suffices ∀ (k : ℕ) (hk : k ≤ R),
        horizPrefix (axialLink base plaq) 0 ⟨k, by omega⟩ =
          horizPrefix (axialLink (T := T) base (fun _ _ => 1)) 0 ⟨k, by omega⟩ from
      this r.1 (by omega)
    intro k hk
    induction k with
    | zero => exact (horizPrefix_zero _ 0).trans (horizPrefix_zero _ 0).symm
    | succ k ih =>
      rw [horizPrefix, horizPrefix, ih (by omega), axialLink_horiz_zero, axialLink_horiz_zero]
  let fCol : Fin R → (Fin T → SU3) → Matrix (Fin 3) (Fin 3) ℂ := fun r row =>
    (c r).mat *
      ((List.ofFn fun t : Fin T => (su3HaarPlaqWeight β (row t) : ℂ) • (row t).mat).prod) *
      (c r)⁻¹.mat
  have hΦ_eq : ∀ plaq : Fin R → Fin T → SU3,
      wilsonIntegrand β (axialLink base plaq) =
        (1 / 3 : ℂ) * ((List.ofFn fun r : Fin R => fCol r (plaq r)).reverse.prod).trace := by
    intro plaq
    unfold wilsonIntegrand
    have hwt : (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T,
          (plaquette (axialLink base plaq) r t).mat.trace.re) : ℂ) =
        ∏ r : Fin R, ∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ) := by
      simp_rw [axialLink_plaquette, Finset.mul_sum, Real.exp_sum, su3HaarPlaqWeight]
      push_cast; rfl
    rw [hwt, rectWilsonLoop_axial (axialLink_vert base plaq)]
    have hfCol_eq : ∀ r : Fin R,
        fCol r (plaq r) =
          (∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ)) •
            (horizPrefix (axialLink base plaq) 0 r.castSucc *
              (List.ofFn fun t : Fin T => plaquette (axialLink base plaq) r t).prod *
              (horizPrefix (axialLink base plaq) 0 r.castSucc)⁻¹).mat := by
      intro r
      change (c r).mat *
          (List.ofFn fun t : Fin T => (su3HaarPlaqWeight β (plaq r t) : ℂ) • (plaq r t).mat).prod *
          (c r)⁻¹.mat = _
      rw [hc_eq plaq r]
      have hrow_smul :
          (List.ofFn fun t : Fin T =>
              (su3HaarPlaqWeight β (plaq r t) : ℂ) • (plaq r t).mat).prod =
            (∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ)) •
              (List.ofFn fun t : Fin T => (plaq r t).mat).prod := by
        have h1 := list_prod_smul_mat (List.ofFn fun t : Fin T => plaq r t)
          (fun P => (su3HaarPlaqWeight β P : ℂ)) SU3.mat
        simp only [List.map_ofFn, Function.comp_def] at h1
        rw [h1, list_prod_ofFn_eq_finset_prod]
      rw [hrow_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [SU3.mat_mul, axialLink_plaquette, list_prod_su3_mat, List.map_ofFn,
        Function.comp_def]
    have hmat :
        ((List.ofFn fun r : Fin R => fCol r (plaq r)).reverse.prod) =
          (∏ r : Fin R, ∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ)) •
            (((List.ofFn fun r : Fin R =>
              horizPrefix (axialLink base plaq) 0 r.castSucc *
                (List.ofFn fun t : Fin T => plaquette (axialLink base plaq) r t).prod *
                (horizPrefix (axialLink base plaq) 0 r.castSucc)⁻¹).reverse).prod).mat := by
      have hlist : (List.ofFn fun r : Fin R => fCol r (plaq r)).reverse =
          (List.ofFn fun r : Fin R => r).reverse.map fun r =>
            (∏ t : Fin T, (su3HaarPlaqWeight β (plaq r t) : ℂ)) •
              (horizPrefix (axialLink base plaq) 0 r.castSucc *
                (List.ofFn fun t : Fin T => plaquette (axialLink base plaq) r t).prod *
                (horizPrefix (axialLink base plaq) 0 r.castSucc)⁻¹).mat := by
        rw [List.map_reverse, List.map_ofFn]
        congr 2; funext r; exact hfCol_eq r
      rw [hlist, list_prod_smul_mat]
      congr 1
      · rw [List.map_reverse, list_prod_reverse_comm, List.map_ofFn,
          list_prod_ofFn_eq_finset_prod]
        rfl
      · rw [list_prod_su3_mat, List.map_reverse, List.map_reverse, List.map_ofFn, List.map_ofFn]
        rfl
    rw [hmat, Matrix.trace_smul, smul_eq_mul]; ring
  have hcont_fCol : ∀ r : Fin R, Continuous (fCol r) := fun r =>
    continuous_matrix_mul.comp
      ((continuous_matrix_mul.comp (continuous_const.prodMk hcont_row)).prodMk continuous_const)
  have hint_prod : ∀ i j : Fin 3,
      Integrable (fun plaq : Fin R → Fin T → SU3 =>
        (List.ofFn fun r : Fin R => fCol r (plaq r)).reverse.prod i j) (gridHaar R T) :=
    fun i j =>
      ((continuous_matrix_entry i j).comp
        (continuous_reverse_list_prod_matrix fCol hcont_fCol)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  simp_rw [hΦ_eq]
  rw [integral_const_mul, ← matIntegral_trace (gridHaar R T) hint_prod,
    matIntegral_reverse_list_prod_gridHaar fCol hcont_fCol]
  have hcol_val : ∀ r : Fin R, matIntegral (rowHaar T) (fCol r) =
      lam ^ T • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    intro r
    have hint_in : ∀ i j : Fin 3, Integrable (fun row : Fin T → SU3 =>
        (List.ofFn fun t : Fin T =>
          (su3HaarPlaqWeight β (row t) : ℂ) • (row t).mat).prod i j) (rowHaar T) := fun i j =>
      ((continuous_matrix_entry i j).comp hcont_row).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_in_l : ∀ i j : Fin 3, Integrable (fun row : Fin T → SU3 =>
        ((c r).mat * (List.ofFn fun t : Fin T =>
          (su3HaarPlaqWeight β (row t) : ℂ) • (row t).mat).prod) i j) (rowHaar T) := fun i j =>
      ((continuous_matrix_entry i j).comp
        (continuous_matrix_mul.comp
          (continuous_const.prodMk hcont_row))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    change matIntegral (rowHaar T) (fun row => (c r).mat *
      (List.ofFn fun t : Fin T => (su3HaarPlaqWeight β (row t) : ℂ) • (row t).mat).prod *
      (c r)⁻¹.mat) = _
    rw [← matIntegral_mul_const (rowHaar T) (c r)⁻¹.mat hint_in_l,
      ← matIntegral_const_mul (rowHaar T) (c r).mat hint_in,
      matIntegral_list_prod_rowHaar _ hcont_cell, hschur, smul_pow, one_pow, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, SU3.mat_inv, (c r).mul_conjTranspose_self]
  have houter : (List.ofFn fun r : Fin R => matIntegral (rowHaar T) (fCol r)).reverse.prod =
      lam ^ (R * T) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hfn : (List.ofFn fun r : Fin R => matIntegral (rowHaar T) (fCol r)) =
        List.replicate R (lam ^ T • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
      simp_rw [hcol_val]; exact List.ofFn_const R _
    rw [hfn, List.reverse_replicate, List.prod_replicate, smul_pow, one_pow, ← pow_mul, mul_comm]
  rw [houter, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [Nat.cast_ofNat, smul_eq_mul]; ring

private theorem continuous_axialPlaquetteEquiv_symm (R T : ℕ) :
    Continuous (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
      (axialPlaquetteEquiv R T).symm p) := by
  refine continuous_pi fun r => continuous_pi fun t => ?_
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => exact (continuous_apply r).comp continuous_fst
  | succ k ih =>
    have hkT : k < T := by omega
    have hstep :
        (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
          (axialPlaquetteEquiv R T).symm p r ⟨k + 1, hk⟩) =
        fun p => (p.2 r ⟨k, hkT⟩)⁻¹ * (axialPlaquetteEquiv R T).symm p r ⟨k, by omega⟩ := by
      funext p
      change axialReconstruct p.1 p.2 r (k + 1) = _
      rw [axialReconstruct, dite_eq_left_of_eq_true (eq_true hkT)]
      rfl
    rw [hstep]
    have hr : Continuous (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) => p.2 r) :=
      (continuous_apply r).comp continuous_snd
    have h1 : Continuous (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
        (p.2 r ⟨k, hkT⟩)⁻¹) :=
      ((continuous_apply (⟨k, hkT⟩ : Fin T)).comp hr).inv
    exact h1.mul (ih (by omega))

private theorem continuous_wilsonIntegrand (R T : ℕ) (β : ℝ) :
    Continuous (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
      wilsonIntegrand β ⟨p.1, p.2⟩) := by
  have hh : ∀ t : Fin (T + 1), Continuous
      (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
        horizLine ⟨p.1, p.2⟩ t) := fun t =>
    continuous_list_prod_su3.comp
      (continuous_pi fun r => (continuous_apply t).comp ((continuous_apply r).comp continuous_fst))
  have hv : ∀ r : Fin (R + 1), Continuous
      (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
        vertLine ⟨p.1, p.2⟩ r) := fun r =>
    continuous_list_prod_su3.comp
      (continuous_pi fun t => (continuous_apply t).comp ((continuous_apply r).comp continuous_snd))
  have hloop : Continuous
      (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
        rectWilsonLoop ⟨p.1, p.2⟩) :=
    (((hh 0).mul (hv (Fin.last R))).mul (hh (Fin.last T)).inv).mul (hv 0).inv
  exact (continuous_const.mul (SU3.continuous_trace.comp hloop)).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun t _ =>
        Complex.continuous_re.comp (SU3.continuous_trace.comp (continuous_plaquette_prod r t))))))

private theorem norm_wilsonIntegrand_le {R T : ℕ} (β : ℝ) (U : LinkConfig R T) :
    ‖wilsonIntegrand β U‖ ≤ Real.exp (|β| * ((R * T : ℕ) : ℝ)) := by
  unfold wilsonIntegrand
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have htr : ‖(1 / 3 : ℂ)‖ * ‖(rectWilsonLoop U).mat.trace‖ ≤ 1 := by
    have h1 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    have h2 : ‖(rectWilsonLoop U).mat.trace‖ ≤ 3 := by
      simpa [su3MatChar_one_zero, irrepDim_one_zero] using
        norm_su3MatChar_le 1 0 (rectWilsonLoop U)
    rw [h1]; linarith
  calc
    ‖(1 / 3 : ℂ)‖ * ‖(rectWilsonLoop U).mat.trace‖ *
        Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re)
        ≤ 1 * Real.exp (|β| * ((R * T : ℕ) : ℝ)) :=
          mul_le_mul htr (exp_plaquette_sum_le β U) (Real.exp_nonneg _) zero_le_one
    _ = Real.exp (|β| * ((R * T : ℕ) : ℝ)) := one_mul _

private theorem wilsonIntegrand_gauge_invariant {R T : ℕ} (β : ℝ)
    (g : GaugeTransform R T) (U : LinkConfig R T) :
    wilsonIntegrand β (gaugeAct g U) = wilsonIntegrand β U := by
  unfold wilsonIntegrand
  rw [rectWilsonLoop_trace_gauge_invariant]
  refine congrArg (fun x : ℝ => (1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace *
    (Real.exp ((β / 3) * x) : ℂ)) ?_
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [plaquette_gaugeAct, SU3.trace_conj]

private theorem integrable_wilsonIntegrand (R T : ℕ) (β : ℝ) :
    Integrable (fun p : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
        wilsonIntegrand β ⟨p.1, p.2⟩)
      ((gridHaar R (T + 1)).prod (gridHaar (R + 1) T)) :=
  integrable_of_continuous_bound (continuous_wilsonIntegrand R T β) _
    (fun p => norm_wilsonIntegrand_le β ⟨p.1, p.2⟩)

private theorem integrable_wilsonIntegrand_axial (R T : ℕ) (β : ℝ) :
    Integrable (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
        wilsonIntegrand β (axialLink p.1 p.2))
      ((rowHaar R).prod (gridHaar R T)) := by
  have heq : (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
        wilsonIntegrand β (axialLink p.1 p.2)) =
      (fun q : (Fin R → Fin (T + 1) → SU3) × (Fin (R + 1) → Fin T → SU3) =>
        wilsonIntegrand β ⟨q.1, q.2⟩) ∘
        fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
          ((axialPlaquetteEquiv R T).symm p, fun _ _ => 1) := by
    funext ⟨b, pl⟩; rfl
  have hcont : Continuous (fun p : (Fin R → SU3) × (Fin R → Fin T → SU3) =>
      wilsonIntegrand β (axialLink p.1 p.2)) := by
    rw [heq]
    exact (continuous_wilsonIntegrand R T β).comp
      ((continuous_axialPlaquetteEquiv_symm R T).prodMk continuous_const)
  exact integrable_of_continuous_bound hcont _
    (fun p => norm_wilsonIntegrand_le β (axialLink p.1 p.2))

/-- Exact numerator Haar integral of `(1 / 3) Tr(rectWilsonLoop U)` against the unshifted
Boltzmann weight. -/
theorem su3Haar_rectWilsonLoop_integral (R T : ℕ) (β : ℝ) :
    ∫ U : LinkConfig R T,
        (1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace *
          (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) : ℂ)
        ∂linkHaar R T =
      (((su3HaarFundCoeff β / 3) ^ (R * T) : ℝ) : ℂ) := by
  change ∫ U : LinkConfig R T, wilsonIntegrand β U ∂linkHaar R T = _
  rw [integral_linkHaar_eq_axial (wilsonIntegrand β) (wilsonIntegrand_gauge_invariant β)
    (integrable_wilsonIntegrand R T β)]
  rw [integral_prod _ (integrable_wilsonIntegrand_axial R T β)]
  simp_rw [su3Haar_rectWilsonLoop_axial_inner R T β]
  rw [integral_const, measureReal_univ_prob, one_smul]
  push_cast; rfl

/-- Self-contained fundamental matrix Wilson-loop area law (unshifted Boltzmann weight):
`⟨(1 / 3) Tr(rectWilsonLoop U)⟩_{R×T} = (u_{1,0}^{Haar}(β))^(R * T)`. -/
theorem su3Haar_rectWilsonLoop_area_law (R T : ℕ) (β : ℝ) :
    (∫ U : LinkConfig R T,
        (1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace *
          (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) : ℂ)
        ∂linkHaar R T) / (su3HaarRectZ R T β : ℂ) =
      (((su3HaarFundRatio β ^ (R * T)) : ℝ) : ℂ) := by
  rw [su3Haar_rectWilsonLoop_integral, su3HaarRectZ_eq_pow]; unfold su3HaarFundRatio
  push_cast; rw [div_pow, div_pow, mul_pow]
  have hz : (su3HaarPlaqZ β : ℂ) ^ (R * T) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (su3HaarPlaqZ_pos β).ne')
  field_simp [hz]

/-- Self-contained fundamental matrix Wilson-loop area law directly in terms of `wilsonAction`:
`(∫ (1 / 3) Tr(rectWilsonLoop U) exp(-S_W(β, U)) dμ) / Z_W(β) = (u_{1,0}^{Haar}(β))^(R * T)`. -/
theorem su3Haar_wilsonLoop_area_law (R T : ℕ) (β : ℝ) :
    (∫ U : LinkConfig R T,
        (1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace * (Real.exp (-wilsonAction β U) : ℂ)
        ∂linkHaar R T) / (su3HaarWilsonZ R T β : ℂ) =
      (((su3HaarFundRatio β ^ (R * T)) : ℝ) : ℂ) := by
  have hshift_num : ∀ U : LinkConfig R T,
      (1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace * (Real.exp (-wilsonAction β U) : ℂ) =
        (Real.exp (-β * ((R * T : ℕ) : ℝ)) : ℂ) *
          ((1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace *
            (Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T,
              (plaquette U r t).mat.trace.re) : ℂ)) := by
    intro U
    have hre : Real.exp (-wilsonAction β U) = Real.exp (-β * ((R * T : ℕ) : ℝ)) *
        Real.exp ((β / 3) * ∑ r : Fin R, ∑ t : Fin T, (plaquette U r t).mat.trace.re) := by
      rw [← Real.exp_add]; congr 1; unfold wilsonAction
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]; ring
    rw [hre, Complex.ofReal_mul]; ring
  simp_rw [hshift_num, integral_const_mul]; rw [su3HaarWilsonZ_eq_mul_rectZ, Complex.ofReal_mul]
  have hexp_ne : (Real.exp (-β * ((R * T : ℕ) : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [mul_div_mul_left _ _ hexp_ne]; exact su3Haar_rectWilsonLoop_area_law R T β

end

end BotgeAnalysisLean
