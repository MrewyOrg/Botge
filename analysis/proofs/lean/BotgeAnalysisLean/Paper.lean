/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.CertBounds
public import BotgeAnalysisLean.ContinuumLimit
public import BotgeAnalysisLean.DiscreteLaplacian
public import BotgeAnalysisLean.Embedding
public import BotgeAnalysisLean.Gaussian
public import BotgeAnalysisLean.Gibbs
public import BotgeAnalysisLean.HarmonicHermite
public import BotgeAnalysisLean.HarmonicOSReflection
public import BotgeAnalysisLean.HarmonicRates
public import BotgeAnalysisLean.HarmonicThermalTrace
public import BotgeAnalysisLean.HarmonicWallPoisson
public import BotgeAnalysisLean.LatticeAnimals
public import BotgeAnalysisLean.ModifiedBessel
public import BotgeAnalysisLean.PenroseTree
public import BotgeAnalysisLean.PlaquetteGirth
public import BotgeAnalysisLean.PolymerCluster
public import BotgeAnalysisLean.PolymerExpansion
public import BotgeAnalysisLean.PolymerODE
public import BotgeAnalysisLean.ReflectionPositivity
public import BotgeAnalysisLean.SU3BesselPositivity
public import BotgeAnalysisLean.SU3CertBounds
public import BotgeAnalysisLean.SU3Continuum
public import BotgeAnalysisLean.SU3ContinuumTorus
public import BotgeAnalysisLean.SU3Convolution
public import BotgeAnalysisLean.SU3DAreaLaw
public import BotgeAnalysisLean.SU3DCertBounds
public import BotgeAnalysisLean.SU3DElitzur
public import BotgeAnalysisLean.SU3DLattice
public import BotgeAnalysisLean.SU3DMassGap
public import BotgeAnalysisLean.SU3DOSReflection
public import BotgeAnalysisLean.SU3DPolymer
public import BotgeAnalysisLean.SU3DSliceArea
public import BotgeAnalysisLean.SU3DTransferTrace
public import BotgeAnalysisLean.SU3DWeakCoupling
public import BotgeAnalysisLean.SU3Gauge
public import BotgeAnalysisLean.SU3Gaussian
public import BotgeAnalysisLean.SU3Haar
public import BotgeAnalysisLean.SU3Lattice
public import BotgeAnalysisLean.SU3MassGap
public import BotgeAnalysisLean.SU3MigdalChain
public import BotgeAnalysisLean.SU3MigdalDerivation
public import BotgeAnalysisLean.SU3MigdalTorus
public import BotgeAnalysisLean.SU3OSReflection
public import BotgeAnalysisLean.SU3Parseval
public import BotgeAnalysisLean.SU3ReflectionPositivity
public import BotgeAnalysisLean.SU3Spectral
public import BotgeAnalysisLean.SU3TorusCorrelator
public import BotgeAnalysisLean.SU3WeylFormula
public import BotgeAnalysisLean.SU3WeylIntegral
public import BotgeAnalysisLean.SU3WilsonGeneral

/-!
# Theorem-to-LaTeX Label Registry (`botge-analysis.tex`)

Thin theorem aliases mapping each formal definition and theorem in `BotgeAnalysisLean` to its
canonical LaTeX label in `analysis/docs/botge-analysis.tex`.
-/

namespace BotgeAnalysisLean.Paper

@[expose] public section

open Filter Matrix Topology

/-- Label `def:embedding`. -/
theorem def_embedding {α β κ : Type} [LinearOrder α] [LinearOrder κ] (fold : β → κ)
    (M : ℕ) (hM : 2 ≤ M) (i : Fin M) (x y : LabeledId α β) (id : α) (l₁ l₂ : β) :
    (orderKey fold x = orderKey fold y → x.id = y.id) ∧
      ¬ orderLt fold x x ∧
      (∀ z : LabeledId α β, orderLt fold x y → orderLt fold y z → orderLt fold x z) ∧
      (orderLt fold x y ∨ orderKey fold x = orderKey fold y ∨ orderLt fold y x) ∧
      (fold l₁ = fold l₂ →
        orderKey fold (LabeledId.mk id l₁) = orderKey fold (LabeledId.mk id l₂)) ∧
      (∀ W n s e : ℕ, W ≤ n → s ≤ e → e < n → e - s + 1 ≤ W →
        windowStart W n s e ≤ s ∧ e < windowStart W n s e + W ∧
          windowStart W n s e + W ≤ n) ∧
      (∀ W s e : ℕ, 2 ≤ W → s ≤ e → W - 1 ≤ e - s →
        stridePos W s e 0 = s ∧ stridePos W s e (W - 1) = e ∧
          ∀ k : ℕ, stridePos W s e k < stridePos W s e (k + 1)) ∧
      (-2 ≤ gridCoord M i ∧ gridCoord M i ≤ 2) ∧
      (∀ a b : Fin M, a.1 < b.1 → gridCoord M a < gridCoord M b) ∧
      projectGrid M hM (gridCoord M i) = i ∧
      (∀ φ : ℝ, -2 ≤ reflectField φ ∧ reflectField φ ≤ 2) ∧
      (∀ φ : ℝ, -2 ≤ φ → φ ≤ 2 → reflectField φ = φ) ∧
      (∀ φ : ℝ, reflectField (-4 - φ) = reflectField φ ∧ reflectField (4 - φ) = reflectField φ) ∧
      worldlineProject M hM (gridCoord M i) = i ∧
      (∀ φ : ℝ, worldlineProject M hM (-4 - φ) = worldlineProject M hM φ) ∧
      (∀ φ : ℝ, worldlineProject M hM (4 - φ) = worldlineProject M hM φ) :=
  BotgeAnalysisLean.def_embedding fold M hM i x y id l₁ l₂

/-- Label `thm:laplacian-spectrum`. -/
theorem thm_laplacian_spectrum (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (laplacianMat n a).IsSymm ∧
      (precisionMat n a ω).IsSymm ∧
      (∀ r s : Fin n, dotProduct (sineMode n r) (sineMode n s) = if r = s then 1 else 0) ∧
      (∀ r : Fin n, laplacianMat n a *ᵥ sineMode n r = laplacianEig n a r • sineMode n r) ∧
      (∀ r : Fin n, 0 < laplacianEig n a r) ∧
      (∀ r : Fin n, 0 < precisionEig n a ω r) ∧
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (precisionMat n a ω *ᵥ v)) :=
  BotgeAnalysisLean.thm_laplacian_spectrum n ha ω

/-- Label `thm:saddle-split`. -/
theorem thm_saddle_split (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω xa xb : ℝ) (φcl η : Fin n → ℝ)
    (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    harmonicAction n a ω xa xb (φcl + η) =
      harmonicAction n a ω xa xb φcl + (1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η) :=
  BotgeAnalysisLean.thm_saddle_split n ha ω xa xb φcl η hcl

/-- Label `thm:discrete-mehler`. -/
theorem thm_discrete_mehler (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    Real.sinh (latticeDispersion a ω * a / 2) = a * ω / 2 ∧
      Real.cosh (latticeDispersion a ω * a) = 1 + (a * ω) ^ 2 / 2 ∧
      (tridiagMat n (2 * Real.cosh (latticeDispersion a ω * a)) (-1)).det =
        chebRec (2 * Real.cosh (latticeDispersion a ω * a)) n ∧
      (precisionMat n a ω).det =
        a ^ (-(n : ℤ)) *
          Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a) /
          Real.sinh (latticeDispersion a ω * a) ∧
      precisionMat n a ω * discreteGreenMat n a ω = 1 :=
  BotgeAnalysisLean.thm_discrete_mehler n ha hω

/-- Label `def:gibbs-measure`. -/
theorem def_gibbs_measure (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (xa xb : ℝ)
    (φcl : Fin n → ℝ) (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    MeasureTheory.Integrable (fun φ : Fin n → ℝ => Real.exp (-harmonicAction n a ω xa xb φ)) ∧
      0 < partitionZ n a ω xa xb ∧
      partitionZ n a ω xa xb =
        discretePrefactor n a ω * Real.exp (-harmonicAction n a ω xa xb φcl) ∧
      (∀ φ : Fin n → ℝ, 0 < gibbsDensity n a ω xa xb φ) ∧
      ∫ φ : Fin n → ℝ, gibbsDensity n a ω xa xb φ = 1 :=
  BotgeAnalysisLean.def_gibbs_measure n ha hω xa xb φcl hcl

/-- Label `thm:continuum-limit`. -/
theorem thm_continuum_limit {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) (xa xb : ℝ) :
    (∀ N : ℕ, 0 < ω - latticeDispersion (T / ((N : ℝ) + 1)) ω ∧
      ω - latticeDispersion (T / ((N : ℝ) + 1)) ω ≤
        ω ^ 3 * (T / ((N : ℝ) + 1)) ^ 2 / 24) ∧
    Tendsto (fun N : ℕ => latticeDispersion (T / ((N : ℝ) + 1)) ω) atTop (𝓝 ω) ∧
    Tendsto (fun N : ℕ => discretePrefactor N (T / ((N : ℝ) + 1)) ω) atTop
      (𝓝 (Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * T))))) ∧
    Tendsto (fun m : ℕ =>
        discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
          ⟨m, by omega⟩ ⟨m, by omega⟩) atTop
      (𝓝 (Real.sinh (ω * T / 2) ^ 2 / (ω * Real.sinh (ω * T)))) ∧
    Tendsto (fun m : ℕ => canonicalMidpointExpectation m T ω xa xb) atTop
      (𝓝 (((xa + xb) * Real.sinh (ω * T / 2) / Real.sinh (ω * T)) ^ 2 +
        Real.sinh (ω * T / 2) ^ 2 / (ω * Real.sinh (ω * T)))) :=
  BotgeAnalysisLean.thm_continuum_limit hT hω xa xb

/-- Label `thm:reflection-positivity`. -/
theorem thm_reflection_positivity {ι : Type*} [Fintype ι]
    {a : ℝ} (ha : 0 < a) (ω : ℝ) (c x : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * transferKernel a ω (x i) (x j) :=
  BotgeAnalysisLean.thm_reflection_positivity ha ω c x

/-- Label `thm:reflection-positivity` (strict PD kernels, complex/real multi-slice OS
reflection positivity, self-adjoint positive parity-commuting transfer operator `T_{a,ω}`, and
exact lattice Hermite spectral gap). -/
theorem thm_harmonic_os_reflection_transfer :
    (∀ {a : ℝ}, 0 < a → ∀ (ω x y : ℝ), 0 < transferKernel a ω x y) ∧
      (∀ (a ω x y : ℝ), transferKernel a ω x y = transferKernel a ω y x) ∧
      (∀ (a ω x y : ℝ), transferKernel a ω (-x) (-y) = transferKernel a ω x y) ∧
      (∀ {a : ℝ}, 0 < a → ∀ (ω : ℝ) {n : ℕ} {x : Fin n → ℝ}, Function.Injective x →
        ∀ {c : Fin n → ℝ}, c ≠ 0 →
          0 < ∑ i : Fin n, ∑ j : Fin n, c i * c j * transferKernel a ω (x i) (x j)) ∧
      (∀ {m : ℕ} (Φ : HarmonicReflectConfig m),
        harmonicReflectTheta (harmonicReflectTheta Φ) = Φ) ∧
      (∀ (m : ℕ) (a ω : ℝ) (Φ : HarmonicReflectConfig m),
        harmonicReflectAction m a ω (harmonicReflectTheta Φ) =
          harmonicReflectAction m a ω Φ) ∧
      (∀ {m : ℕ} {a ω : ℝ}, 0 < a → 0 < ω →
        ∀ {F : HalfPath m → ℂ}, Continuous F →
        (∃ C : ℝ, ∀ φ : HalfPath m, ‖F φ‖ ≤ C) →
        0 ≤ (MeasureTheory.integral MeasureTheory.volume fun Φ : HarmonicReflectConfig m =>
            F Φ.2 * star (F (harmonicReflectTheta Φ).2) *
              (Real.exp (-harmonicReflectAction m a ω Φ) : ℂ)).re ∧
          (MeasureTheory.integral MeasureTheory.volume fun Φ : HarmonicReflectConfig m =>
            F Φ.2 * star (F (harmonicReflectTheta Φ).2) *
              (Real.exp (-harmonicReflectAction m a ω Φ) : ℂ)).im = 0) ∧
      (∀ {m : ℕ} {a ω : ℝ}, 0 < a → 0 < ω →
        ∀ {F : HalfPath m → ℝ}, Continuous F →
        (∃ C : ℝ, ∀ φ : HalfPath m, |F φ| ≤ C) →
        0 ≤ MeasureTheory.integral MeasureTheory.volume fun Φ : HarmonicReflectConfig m =>
          F Φ.2 * F (harmonicReflectTheta Φ).2 * Real.exp (-harmonicReflectAction m a ω Φ)) ∧
      (∀ {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω), IsSelfAdjoint (harmonicTransferOp ha hω)) ∧
      (∀ {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
          (ψ : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)),
        0 ≤ (inner ℂ ψ (harmonicTransferOp ha hω ψ)).re ∧
          (inner ℂ ψ (harmonicTransferOp ha hω ψ)).im = 0) ∧
      (∀ {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
          (ψ : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)),
        harmonicTransferOp ha hω (MeasureTheory.Lp.compMeasurePreserving Neg.neg
            (MeasureTheory.Measure.measurePreserving_neg MeasureTheory.volume) ψ) =
          MeasureTheory.Lp.compMeasurePreserving Neg.neg
            (MeasureTheory.Measure.measurePreserving_neg MeasureTheory.volume)
            (harmonicTransferOp ha hω ψ)) ∧
      (∀ {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (m n : ℕ),
        inner ℂ (harmonicEigenstateLp ha hω m) (harmonicEigenstateLp ha hω n) =
          if m = n then (1 : ℂ) else 0) ∧
      (∀ {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ),
        MeasureTheory.Lp.compMeasurePreserving Neg.neg
            (MeasureTheory.Measure.measurePreserving_neg MeasureTheory.volume)
            (harmonicEigenstateLp ha hω n) =
          ((-1 : ℂ) ^ n) • harmonicEigenstateLp ha hω n) ∧
      (∀ {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (n : ℕ),
        harmonicTransferOp ha hω (harmonicEigenstateLp ha hω n) =
          (harmonicEigenval a ω n : ℂ) • harmonicEigenstateLp ha hω n) ∧
      (∀ {a ω : ℝ}, 0 < a → 0 < ω → ∀ {m n : ℕ}, m < n →
        harmonicEigenval a ω n < harmonicEigenval a ω m) ∧
      (∀ {a ω : ℝ}, 0 < a → 0 < ω →
        -(1 / a) * Real.log (harmonicEigenval a ω 1 / harmonicEigenval a ω 0) =
          latticeDispersion a ω) ∧
      (∀ {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (k n : ℕ),
        (harmonicTransferOp ha hω ^ k) (harmonicEigenstateLp ha hω n) =
          ((harmonicEigenval a ω n ^ k : ℝ) : ℂ) • harmonicEigenstateLp ha hω n) ∧
      (∀ {a ω : ℝ}, 0 < a → 0 < ω → ∀ {k : ℕ}, 0 < k →
        -(1 / ((k : ℝ) * a)) *
            Real.log (harmonicEigenval a ω 1 ^ k / harmonicEigenval a ω 0 ^ k) =
          latticeDispersion a ω) :=
  ⟨fun ha ω x y => BotgeAnalysisLean.transferKernel_pos ha ω x y,
    BotgeAnalysisLean.transferKernel_symm,
    BotgeAnalysisLean.transferKernel_parity,
    fun ha ω _ _ hx _ hc => BotgeAnalysisLean.transferKernel_strict_pd ha ω hx hc,
    fun Φ => BotgeAnalysisLean.harmonicReflectTheta_involutive Φ,
    BotgeAnalysisLean.harmonicReflectAction_theta,
    fun ha hω _ hF hbd => BotgeAnalysisLean.harmonic_os_reflection_positivity ha hω hF hbd,
    fun ha hω _ hF hbd => BotgeAnalysisLean.harmonic_os_reflection_positivity_real ha hω hF hbd,
    fun ha hω => BotgeAnalysisLean.harmonicTransferOp_isSelfAdjoint ha hω,
    fun ha hω ψ => BotgeAnalysisLean.harmonicTransferOp_pos_semidef ha hω ψ,
    fun ha hω ψ => BotgeAnalysisLean.harmonicTransferOp_comm_parity ha hω ψ,
    fun ha hω m n => BotgeAnalysisLean.harmonicEigenstateLp_orthonormal ha hω m n,
    fun ha hω n => BotgeAnalysisLean.harmonicEigenstateLp_parity ha hω n,
    fun ha hω n => BotgeAnalysisLean.harmonicTransferOp_eigenstate ha hω n,
    fun ha hω _ _ hmn => BotgeAnalysisLean.harmonicEigenval_strictAnti ha hω hmn,
    fun ha hω => BotgeAnalysisLean.harmonicMassGap_eq_dispersion ha hω,
    fun ha hω k n => BotgeAnalysisLean.harmonicTransferOp_pow_eigenstate ha hω k n,
    fun ha hω _ hk => BotgeAnalysisLean.harmonicMassGap_pow_eq_dispersion ha hω hk⟩

/-- Label `def:embedding` (folded Gibbs pushforward probability measure on `[-2, 2]^N`, uniform
period-8 Voronoi preservation, and 1D method-of-images Neumann cosine Poisson duality). -/
theorem thm_harmonic_wall_poisson (n : ℕ) {a ω t : ℝ} (ha : 0 < a) (hω : 0 < ω) (ht : 0 < t)
    (xa xb x y : ℝ) :
    MeasureTheory.IsProbabilityMeasure (foldedGibbsMeasure n a ω xa xb) ∧
      foldedGibbsMeasure n a ω xa xb
        {ψ : Fin n → ℝ | ∀ j : Fin n, ψ j ∈ Set.Icc (-2) 2} = 1 ∧
      MeasureTheory.Measure.map reflectField
          ((8 : ENNReal)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc (-2 : ℝ) 6)) =
        (4 : ENNReal)⁻¹ • MeasureTheory.volume.restrict (Set.Icc (-2 : ℝ) 2) ∧
      (∑' k : ℤ, (freeHeatKernel t x (y + 8 * (k : ℝ)) +
          freeHeatKernel t x (4 - y + 8 * (k : ℝ)))) =
        1 / 4 + (1 / 2) * ∑' m : ℕ,
          Real.exp (-(((m : ℝ) + 1) * Real.pi / 4) ^ 2 * t) *
            Real.cos ((((m : ℝ) + 1) * Real.pi / 4) * (x + 2)) *
            Real.cos ((((m : ℝ) + 1) * Real.pi / 4) * (y + 2)) :=
  BotgeAnalysisLean.thm_harmonic_wall_poisson n ha hω ht xa xb x y

/-- Label `def:gibbs-measure` (Gibbs probability measure, Gaussian MGF, general two-point
correlator, and finite-lattice Schwinger–Dyson integration-by-parts identity). -/
theorem thm_harmonic_schwinger_dyson (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (j l : Fin n) (J : Fin n → ℝ) :
    MeasureTheory.IsProbabilityMeasure (gibbsMeasure n a ω xa xb) ∧
      MeasureTheory.integral MeasureTheory.volume
          (fun φ : Fin n → ℝ => Real.exp (dotProduct J φ) * gibbsDensity n a ω xa xb φ) =
        Real.exp (dotProduct J (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) +
          (1 / 2) * dotProduct J (discreteGreenMat n a ω *ᵥ J)) ∧
      MeasureTheory.integral MeasureTheory.volume
          (fun φ : Fin n → ℝ => φ j * φ l * gibbsDensity n a ω xa xb φ) =
        (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) j *
            (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) l +
          discreteGreen n a ω j l ∧
      (∀ (F dFj : (Fin n → ℝ) → ℝ),
        (∀ φ : Fin n → ℝ, HasDerivAt (fun t : ℝ => F (Function.update φ j t)) (dFj φ) (φ j)) →
        MeasureTheory.Integrable (fun φ => F φ * gibbsDensity n a ω xa xb φ) →
        (∀ k : Fin n,
          MeasureTheory.Integrable (fun φ => φ k * F φ * gibbsDensity n a ω xa xb φ)) →
        MeasureTheory.Integrable (fun φ => dFj φ * gibbsDensity n a ω xa xb φ) →
        ∑ k : Fin n, precisionMat n a ω j k *
            (MeasureTheory.integral MeasureTheory.volume
              (fun φ : Fin n → ℝ => φ k * F φ * gibbsDensity n a ω xa xb φ)) =
          boundaryRhs n a xa xb j *
              (MeasureTheory.integral MeasureTheory.volume
                (fun φ : Fin n → ℝ => F φ * gibbsDensity n a ω xa xb φ)) +
            MeasureTheory.integral MeasureTheory.volume
              (fun φ : Fin n → ℝ => dFj φ * gibbsDensity n a ω xa xb φ)) :=
  BotgeAnalysisLean.thm_harmonic_schwinger_dyson n ha hω xa xb j l J

/-- Label `thm:continuum-limit` (universal `O(a^2)` convergence rates, directional biases, and
even-`N` midpoint diagonal mirror symmetry). -/
theorem thm_harmonic_rates (N m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) (xa xb : ℝ) :
    (continuumPrefactor T ω < discretePrefactor N (T / ((N : ℝ) + 1)) ω ∧
      Real.log (discretePrefactor N (T / ((N : ℝ) + 1)) ω / continuumPrefactor T ω) <
        (ω ^ 2 / 16 + ω ^ 3 * T * (Real.cosh (ω * T) / Real.sinh (ω * T)) / 48) *
          (T / ((N : ℝ) + 1)) ^ 2) ∧
      (0 < continuumGreenMid T ω -
          discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
            ⟨m, by omega⟩ ⟨m, by omega⟩ ∧
        continuumGreenMid T ω -
            discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
              ⟨m, by omega⟩ ⟨m, by omega⟩ ≤
          (ω ^ 2 * T / 96 + ω * Real.tanh (ω * T / 2) / 16) *
            (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2) ∧
      (0 ≤ classicalSaddle (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω xa xb
            ⟨m, by omega⟩ ^ 2 - continuumSaddleMid T ω xa xb ^ 2 ∧
        classicalSaddle (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω xa xb
              ⟨m, by omega⟩ ^ 2 - continuumSaddleMid T ω xa xb ^ 2 ≤
          ((xa + xb) ^ 2 * ω ^ 3 * T * Real.tanh (ω * T / 2) / 96) *
            (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2) ∧
      |canonicalMidpointExpectation m T ω xa xb - canonicalMidpointContinuum T ω xa xb| ≤
        ((xa + xb) ^ 2 * ω ^ 3 * T * Real.tanh (ω * T / 2) / 96 +
          (ω ^ 2 * T / 96 + ω * Real.tanh (ω * T / 2) / 16)) *
          (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2 ∧
      (∀ (n : ℕ) (hn : 1 ≤ n) (a : ℝ),
        discreteGreen n a ω ⟨(n - 1) / 2, by omega⟩ ⟨(n - 1) / 2, by omega⟩ =
          discreteGreen n a ω ⟨n / 2, by omega⟩ ⟨n / 2, by omega⟩) :=
  BotgeAnalysisLean.thm_harmonic_rates N m hT hω xa xb

/-- Label `thm:reflection-positivity` (multi-slice Feynman–Kac kernel, periodic thermal circle
trace identity, continuum thermal limit, and Cauchy–Schwarz correlator log-convexity). -/
theorem thm_harmonic_thermal_trace (k m : ℕ) {a ω β : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (hβ : 0 < β) (x y : ℝ)
    (ψ : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    harmonicIterKernel a ω k x y = partitionZ k a ω x y ∧
      ((harmonicTransferOp ha hω ^ (k + 1)) ψ) =ᵐ[MeasureTheory.volume]
        (fun u : ℝ =>
          MeasureTheory.integral MeasureTheory.volume
            fun v : ℝ => (harmonicIterKernel a ω k u v : ℂ) * ψ v) ∧
      periodicPartitionZ m a ω = ∑' n : ℕ, harmonicEigenval a ω n ^ (m + 1) ∧
      Tendsto (fun M : ℕ => periodicPartitionZ M (β / ((M : ℝ) + 1)) ω) atTop
        (𝓝 ((2 * Real.sinh (ω * β / 2))⁻¹)) ∧
      (inner ℂ ψ ((harmonicTransferOp ha hω ^ (k + 1)) ψ)).re ^ 2 ≤
        (inner ℂ ψ ((harmonicTransferOp ha hω ^ k) ψ)).re *
          (inner ℂ ψ ((harmonicTransferOp ha hω ^ (k + 2)) ψ)).re :=
  BotgeAnalysisLean.thm_harmonic_thermal_trace k m ha hω hβ x y ψ

/-- Label `prop:certificate`. -/
theorem prop_certificate :
    (∀ r ∈ evaluatedRows,
      2 ≤ r.n ∧ 0 < r.t ∧ 0 < r.omegaNum ∧ 0 < r.omegaDen ∧
      let a := (r.t : ℝ) / ((r.n : ℝ) + 1)
      let ω := (r.omegaNum : ℝ) / (r.omegaDen : ℝ)
      let m := (r.n - 1) / 2
      ((r.kappaLo : ℝ) / 1000000 < latticeDispersion a ω ∧
        latticeDispersion a ω < (r.kappaHi : ℝ) / 1000000) ∧
      ((r.ratioLo : ℝ) / 1000000 <
        discretePrefactor r.n a ω / Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * r.t))) ∧
        discretePrefactor r.n a ω / Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * r.t))) <
          (r.ratioHi : ℝ) / 1000000) ∧
      (∃ hm : m < r.n,
        (r.gMidLo : ℝ) / 1000000 < discreteGreen r.n a ω ⟨m, hm⟩ ⟨m, hm⟩ ∧
        discreteGreen r.n a ω ⟨m, hm⟩ ⟨m, hm⟩ < (r.gMidHi : ℝ) / 1000000)) ∧
    ((380796 : ℝ) / 1000000 < Real.sinh 1 ^ 2 / (1 * Real.sinh 2) ∧
      Real.sinh 1 ^ 2 / (1 * Real.sinh 2) < (380798 : ℝ) / 1000000) ∧
    ((210858 : ℝ) / 1000000 < discretePrefactor 7 (2 / 8) 1 ∧
      discretePrefactor 7 (2 / 8) 1 < (210861 : ℝ) / 1000000) :=
  BotgeAnalysisLean.prop_certificate

/-- Label `def:su3-embedding`. -/
theorem def_su3_embedding (M L_r L_t bN bD : ℕ) (i : Fin M)
    (hAdm : SU3AdmissibleParams M L_r L_t bN bD) :
    (∀ {α β κ : Type} (fold : β → κ) (id : α) (l₁ l₂ : β),
        (∀ x y : LabeledId α β, orderKey fold x = orderKey fold y → x.id = y.id) ∧
          (fold l₁ = fold l₂ →
            orderKey fold (LabeledId.mk id l₁) = orderKey fold (LabeledId.mk id l₂))) ∧
      L_r * L_t ≤ su3MaxPlaquettes ∧
      (-(1 / 2 : ℝ) ≤ su3TraceGrid M i ∧ su3TraceGrid M i ≤ 1) ∧
      (∀ a b : Fin M, a.1 < b.1 → su3TraceGrid M a < su3TraceGrid M b) ∧
      su3ProjectGrid M hAdm.1 (su3TraceGrid M i) = i ∧
      (∀ w : ℝ, w ≤ -(1 / 2 : ℝ) → (su3ProjectGrid M hAdm.1 w).1 = 0) ∧
      (∀ w : ℝ, 1 ≤ w → (su3ProjectGrid M hAdm.1 w).1 = M - 1) :=
  BotgeAnalysisLean.def_su3_embedding M L_r L_t bN bD i hAdm

/-- Label `thm:su3-gauge-invariance`. -/
theorem thm_su3_gauge_invariance {L_r L_t : ℕ} (hLr : 0 < L_r) {β : ℝ} (hβ : 0 ≤ β)
    (g : GaugeTransform L_r L_t) (U : LinkConfig L_r L_t) {ζ : ℂ} (hζ : ζ ^ 3 = 1) :
    (∀ (r : Fin L_r) (t : Fin L_t),
        plaquette (gaugeAct g U) r t =
          g r.castSucc t.castSucc * plaquette U r t * (g r.castSucc t.castSucc)⁻¹) ∧
      wilsonAction β (gaugeAct g U) = wilsonAction β U ∧
      (rectWilsonLoop (gaugeAct g U)).mat.trace = (rectWilsonLoop U).mat.trace ∧
      (∀ V : SU3, su3CenterElem hζ * V = V * su3CenterElem hζ) ∧
      wilsonAction β (centerSliceAct hζ U) = wilsonAction β U ∧
      (∀ t : Fin (L_t + 1),
        horizLine (centerSliceAct hζ U) t = su3CenterElem hζ * horizLine U t) ∧
      (∀ r' t', (gaugeAct (axialGauge U) U).vert r' t' = 1) ∧
      0 ≤ wilsonAction β U :=
  BotgeAnalysisLean.thm_su3_gauge_invariance hLr hβ g U hζ

/-- Label `thm:su3-deltoid`. -/
theorem thm_su3_deltoid (θ₁ θ₂ φ : ℝ) :
    su3VandermondeSq θ₁ θ₂ =
        27 * su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im ∧
      0 ≤ su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im ∧
      (su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im = 0 ↔
        Complex.exp (Complex.I * θ₁) = Complex.exp (Complex.I * θ₂) ∨
          Complex.exp (Complex.I * θ₂) = Complex.exp (-Complex.I * (θ₁ + θ₂)) ∨
          Complex.exp (-Complex.I * (θ₁ + θ₂)) = Complex.exp (Complex.I * θ₁)) ∧
      (su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im = 0 →
        ∃ ψ : ℝ, su3CharTrace θ₁ θ₂ = su3DeltoidBoundary ψ) ∧
      su3DeltoidPoly (su3DeltoidBoundary φ).re (su3DeltoidBoundary φ).im = 0 ∧
      su3CharTrace 0 0 = 1 ∧
      su3CharTrace (2 * Real.pi / 3) (2 * Real.pi / 3) =
        Complex.exp (2 * Real.pi / 3 * Complex.I) ∧
      su3CharTrace (-2 * Real.pi / 3) (-2 * Real.pi / 3) =
        Complex.exp (-2 * Real.pi / 3 * Complex.I) ∧
      su3CharTrace (-θ₁) (-θ₂) = star (su3CharTrace θ₁ θ₂) ∧
      (-(1 / 2 : ℝ) ≤ (su3CharTrace θ₁ θ₂).re ∧ (su3CharTrace θ₁ θ₂).re ≤ 1) ∧
      (-(Real.sqrt 3 / 2) ≤ (su3CharTrace θ₁ θ₂).im ∧
        (su3CharTrace θ₁ θ₂).im ≤ Real.sqrt 3 / 2) :=
  BotgeAnalysisLean.thm_su3_deltoid θ₁ θ₂ φ

/-- Label `thm:su3-bessel-fourier`. -/
theorem thm_su3_bessel_fourier (n : ℤ) (m K : ℕ) (x θ : ℝ) (hx : 0 ≤ x)
    (hK : (x / 2) ^ 2 ≤ ((K + 1) * (K + m + 1) : ℝ) / 2) :
    besselI (-n) x = besselI n x ∧
      besselI n 0 = (if n = 0 then 1 else 0) ∧
      0 ≤ besselI n x ∧
      HasDerivAt (besselI n) ((besselI (n - 1) x + besselI (n + 1) x) / 2) x ∧
      2 * (n : ℝ) * besselI n x = x * (besselI (n - 1) x - besselI (n + 1) x) ∧
      besselI (m : ℤ) x ≤
        (x / 2) ^ m / (m.factorial : ℝ) * Real.exp ((x / 2) ^ 2 / ((m : ℝ) + 1)) ∧
      (0 ≤ besselI (m : ℤ) x - ∑ k ∈ Finset.range K, besselTerm m x k ∧
        besselI (m : ℤ) x - ∑ k ∈ Finset.range K, besselTerm m x k ≤ 2 * besselTerm m x K) ∧
      Complex.exp ((x * Real.cos θ : ℝ) : ℂ) =
        ∑' r : ℤ, (besselI r x : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) ∧
      (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi, Real.exp (x * Real.cos t) * Real.cos ((n : ℝ) * t) =
        besselI n x :=
  BotgeAnalysisLean.thm_su3_bessel_fourier n m K x θ hx hK

/-- Label `thm:su3-weyl-characters`. -/
theorem thm_su3_weyl_characters (p q p' q' : ℕ) (θ₁ θ₂ : ℝ) :
    0 < irrepDim p q ∧
      (irrepDim p q = 1 ↔ p = 0 ∧ q = 0) ∧
      irrepDim p q = irrepDim q p ∧
      irrepCasimir p q = irrepCasimir q p ∧
      ((p ≠ 0 ∨ q ≠ 0) → 0 < irrepCasimir p q) ∧
      su3Char p q θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂ =
        altPoly (irrepShift p q).1 (irrepShift p q).2.1 (irrepShift p q).2.2 θ₁ θ₂ ∧
      su3Char p q 0 0 = (irrepDim p q : ℂ) ∧
      ‖su3Char p q θ₁ θ₂‖ ≤ (irrepDim p q : ℝ) ∧
      ((p ≠ 0 ∨ q ≠ 0) → ‖su3Char p q Real.pi 0‖ < (irrepDim p q : ℝ)) ∧
      su3Char p q (-θ₁) (-θ₂) = star (su3Char p q θ₁ θ₂) ∧
      star (su3Char p q θ₁ θ₂) = su3Char q p θ₁ θ₂ ∧
      su3Char p q (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) =
        Complex.exp (2 * Real.pi / 3 * Complex.I * ((p + 2 * q : ℕ) : ℂ)) *
          su3Char p q θ₁ θ₂ ∧
      su3Char 1 0 θ₁ θ₂ * su3Char p q θ₁ θ₂ =
        su3Char (p + 1) q θ₁ θ₂ +
          (if 0 < p then su3Char (p - 1) (q + 1) θ₁ θ₂ else 0) +
          (if 0 < q then su3Char p (q - 1) θ₁ θ₂ else 0) ∧
      su3WeylIntegral (fun a b => star (su3Char p q a b) * su3Char p' q' a b) =
        if p = p' ∧ q = q' then 1 else 0 :=
  BotgeAnalysisLean.thm_su3_weyl_characters p q p' q' θ₁ θ₂

/-- Label `thm:su3-weyl-bessel`. -/
theorem thm_su3_weyl_bessel (p q R T : ℕ) (β : ℝ) :
    su3WeylIntegral (fun θ₁ θ₂ =>
        Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) =
        (su3CharCoeff p q β : ℂ) ∧
      su3CharCoeff p q β = su3CharCoeff q p β ∧
      su3PlaqZ 0 = 1 ∧
      (0 < β → 0 < su3CharCoeff p q β) ∧
      (0 < β → 0 < su3CharRatio p q β) ∧
      ((p ≠ 0 ∨ q ≠ 0) → su3CharRatio p q β < 1) ∧
      ((p ≠ 0 ∨ q ≠ 0) → 0 < β → 0 < su3StringTension p q β) ∧
      HasDerivAt su3PlaqZ (su3CharCoeff 1 0 β / 3) β ∧
      su3RectPartition R T β = su3PlaqZ β ^ (R * T) :=
  BotgeAnalysisLean.thm_su3_weyl_bessel p q R T β

/-- Label `thm:su3-migdal-torus`. -/
theorem thm_su3_migdal_torus {A L R p q : ℕ} (hA : 2 ≤ A) (hL : 1 ≤ L)
    (hpq : p ≠ 0 ∨ q ≠ 0) (htri : irrepTriality p q ≠ 0) {β : ℝ} (hβ : 0 < β)
    (F : Finset (ℕ × ℕ)) (θ₁ θ₂ : ℝ) :
    ∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 ≤ su3PlaqZ (2 * β) ∧
      1 < su3TorusRatio A β ∧
      su3TorusRatio A β ≤ su3SphereRatio A β ∧
      0 < su3CylinderEig L p q β ∧
      su3CylinderEig L p q β < 1 ∧
      0 < su3MassGap L β ∧
      su3Char p q θ₁ θ₂ +
        su3Char p q (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) +
        su3Char p q (θ₁ + 4 * Real.pi / 3) (θ₂ + 4 * Real.pi / 3) = 0 ∧
      Filter.Tendsto (fun T' : ℕ => su3TorusFundCorr L R T' β) Filter.atTop
        (nhds (su3CharRatio 1 0 β ^ (L * R))) ∧
      Filter.Tendsto (fun A' : ℕ => su3TorusRatio A' β) Filter.atTop (nhds 1) :=
  BotgeAnalysisLean.thm_su3_migdal_torus hA hL hpq htri hβ F θ₁ θ₂

/-- Label `thm:su3-continuum-limit`. -/
theorem thm_su3_continuum_limit {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    (∀ {β : ℝ}, 0 ≤ β → β ≤ 1 / 2 → |su3CharRatio 1 0 β - β / 18| ≤ 2 * β ^ 2) ∧
      Filter.Tendsto (fun β : ℝ => su3CharRatio 1 0 β / β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 18 : ℝ)) ∧
      StrictMono (su3CharRatio 1 0) ∧
      StrictAntiOn (su3StringTension 1 0) (Set.Ioi 0) ∧
      Filter.Tendsto (fun β : ℝ => β * su3StringTension p q β)
        Filter.atTop (nhds (3 * irrepCasimir p q)) ∧
      Filter.Tendsto (fun β : ℝ => su3StringTension p q β / su3StringTension 1 0 β)
        Filter.atTop (nhds (irrepCasimir p q / irrepCasimir 1 0)) :=
  BotgeAnalysisLean.thm_su3_continuum_limit hpq

/-- Label `thm:su3-reflection-positivity`. -/
theorem thm_su3_reflection_positivity :
    (∀ (β : ℝ) (U V : SU3), 0 < su3TransferKernel β U V) ∧
      (∀ (β : ℝ) (U V : SU3), su3TransferKernel β U V = su3TransferKernel β V U) ∧
      (∀ (β : ℝ) (G H U V : SU3),
        su3TransferKernel β (G * U * H) (G * V * H) = su3TransferKernel β U V) ∧
      (∀ (β : ℝ), 0 ≤ β → ∀ (n : ℕ) (U : Fin n → SU3) (f : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i * f j * su3TransferKernel β (U i) (U j)) ∧
      (∀ (β : ℝ), 0 ≤ β → ∀ (n L : ℕ) (U : Fin n → Fin L → SU3) (f : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          f i * f j * ∏ r : Fin L, su3TransferKernel β (U i r) (U j r)) :=
  BotgeAnalysisLean.thm_su3_reflection_positivity

/-- Label `prop:su3-certificate`. -/
theorem prop_su3_certificate :
    su3EvaluatedRows.map (fun r => (r.betaNum, r.betaDen)) = su3AllowedCouplings ∧
      (su3DefaultCouplingNum, su3DefaultCouplingDen) ∈ su3AllowedCouplings ∧
      ∀ r ∈ su3EvaluatedRows,
        0 < r.betaNum ∧ 0 < r.betaDen ∧
          let β := (r.betaNum : ℝ) / (r.betaDen : ℝ)
          ((r.plaqZLo : ℝ) / 1000000 < su3PlaqZ β ∧ su3PlaqZ β < (r.plaqZHi : ℝ) / 1000000) ∧
          ((r.fundRatioLo : ℝ) / 1000000 < su3CharRatio 1 0 β ∧
            su3CharRatio 1 0 β < (r.fundRatioHi : ℝ) / 1000000) ∧
          ((r.fundTensionLo : ℝ) / 1000000 < su3StringTension 1 0 β ∧
            su3StringTension 1 0 β < (r.fundTensionHi : ℝ) / 1000000) ∧
          ((r.adjRatioLo : ℝ) / 1000000 < su3CharRatio 1 1 β ∧
            su3CharRatio 1 1 β < (r.adjRatioHi : ℝ) / 1000000) ∧
          ((r.adjTensionLo : ℝ) / 1000000 < su3StringTension 1 1 β ∧
            su3StringTension 1 1 β < (r.adjTensionHi : ℝ) / 1000000) ∧
          ((r.torusRatio4x4Lo : ℝ) / 1000000 < su3TorusRatio 16 β ∧
            su3TorusRatio 16 β < (r.torusRatio4x4Hi : ℝ) / 1000000) :=
  BotgeAnalysisLean.prop_su3_certificate

/-! ### Additional Exported M1–M3 Results -/

/-- Axial-gauge plaquette equivalence exported at the paper interface. -/
noncomputable abbrev axialPlaquetteEquiv (R T : ℕ) :
    (Fin R → Fin (T + 1) → SU3) ≃ (Fin R → SU3) × (Fin R → Fin T → SU3) :=
  BotgeAnalysisLean.axialPlaquetteEquiv R T

/-- Factorized plaquette-product area law in independent Weyl-torus coordinates over
`A_loop ≤ A_tot`. -/
theorem su3PlanarLoopRatio_eq_area_law {A_loop A_tot : ℕ} (hle : A_loop ≤ A_tot)
    (p q : ℕ) {β : ℝ} (hβ : 0 < β) :
    su3PlanarLoopRatio A_loop A_tot p q β = su3CharRatio p q β ^ A_loop ∧
      su3CharRatio p q β ^ A_loop =
        Real.exp (-su3StringTension p q β * (A_loop : ℝ)) :=
  BotgeAnalysisLean.su3PlanarLoopRatio_eq_area_law hle p q hβ

/-- Exact Creutz ratio equals the character-ratio string tension `σ_{p,q}(β)`. -/
theorem su3CreutzRatio_eq_stringTension (p q R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    let W : ℕ → ℕ → ℝ := fun r t => su3CharRatio p q β ^ (r * t);
    -Real.log ((W (R + 1) (T + 1) * W R T) / (W (R + 1) T * W R (T + 1))) =
      su3StringTension p q β :=
  BotgeAnalysisLean.su3CreutzRatio_eq_stringTension p q R T hβ

/-- Label `thm:su3-gauge-invariance` (flatness iff zero Wilson action). -/
theorem thm_su3_gauge_action_zero_iff {R T : ℕ} {β : ℝ} (hβ : 0 < β) (V : SU3)
    (U : LinkConfig R T) :
    (V.mat.trace.re = 3 ↔ V = 1) ∧
      (wilsonAction β U = 0 ↔ ∃ g : GaugeTransform R T, U = gaugeAct g 1) :=
  ⟨BotgeAnalysisLean.SU3.trace_re_eq_three_iff V,
    BotgeAnalysisLean.wilsonAction_eq_zero_iff hβ U⟩

/-- Label `thm:su3-gauge-invariance` (periodic cylinder, torus, sphere, and reflection lattice
gauge, `ℤ₃` center, Bianchi, and `Θ` symmetries). -/
theorem thm_su3_periodic_lattices {A L T : ℕ} (hL : 0 < L) {ω : ℂ} (hω : ω ^ 3 = 1) (β : ℝ)
    (gc : CylinderGauge L T) (Uc : CylinderLinkConfig L T) (tc : Fin (T + 1))
    (gt : TorusGauge L T) (Ut : TorusLinkConfig L T)
    (gs : SU3) (Ps : SpherePlaquetteConfig A)
    (gNeg gPos : CylinderGauge L T) (Ur : ReflectConfig L T) :
    cylinderWilsonAction β (cylinderGaugeAct gc Uc) = cylinderWilsonAction β Uc ∧
      cylinderWilsonAction β (cylinderCenterAct hω Uc) = cylinderWilsonAction β Uc ∧
      cylinderPolyakov (cylinderCenterAct hω Uc) tc =
        su3CenterElem hω * cylinderPolyakov Uc tc ∧
      torusWilsonAction β (torusGaugeAct gt Ut) = torusWilsonAction β Ut ∧
      torusWilsonAction β (torusCenterAct hω Ut) = torusWilsonAction β Ut ∧
      (∀ tt : Fin T,
        torusPolyakov (torusCenterAct hω Ut) tt = su3CenterElem hω * torusPolyakov Ut tt) ∧
      (∀ hA : 1 ≤ A, (List.ofFn (spherePlaquette hA Ps)).prod = 1) ∧
      sphereWilsonAction β (sphereConjAct gs Ps) = sphereWilsonAction β Ps ∧
      reflectTheta (reflectTheta Ur) = Ur ∧
      reflectWilsonAction β (reflectTheta Ur) = reflectWilsonAction β Ur ∧
      reflectWilsonAction β (reflectGaugeAct gNeg gPos Ur) = reflectWilsonAction β Ur ∧
      reflectWilsonAction β (reflectCenterAct hω Ur) = reflectWilsonAction β Ur :=
  ⟨BotgeAnalysisLean.cylinderWilsonAction_gauge_invariant β gc Uc,
    BotgeAnalysisLean.cylinderCenterAct_wilsonAction hω β Uc,
    BotgeAnalysisLean.cylinderCenterAct_polyakov hL hω Uc tc,
    BotgeAnalysisLean.torusWilsonAction_gauge_invariant β gt Ut,
    BotgeAnalysisLean.torusCenterAct_wilsonAction hω β Ut,
    fun tt => BotgeAnalysisLean.torusCenterAct_polyakov hL hω Ut tt,
    fun hA => BotgeAnalysisLean.spherePlaquette_prod_eq_one hA Ps,
    BotgeAnalysisLean.sphereWilsonAction_conj_invariant β gs Ps,
    BotgeAnalysisLean.reflectTheta_involutive Ur,
    BotgeAnalysisLean.reflectWilsonAction_theta β Ur,
    BotgeAnalysisLean.reflectWilsonAction_gauge_invariant β gNeg gPos Ur,
    BotgeAnalysisLean.reflectWilsonAction_centerAct hω β Ur⟩

/-- Label `thm:su3-deltoid` (unitary diagonalization, trace deltoid iff, and class-function
characters). -/
theorem thm_su3_spectral_deltoid_chars (p q : ℕ) (Q U : SU3) (x y θ₁ θ₂ : ℝ) :
    (U.mat.trace.re = 3 ↔ U = 1) ∧
      (∃ P : SU3, ∃ a b : ℝ, P * U * P⁻¹ = su3Diag a b) ∧
      ((∃ V : SU3, V.mat.trace / 3 = ⟨x, y⟩) ↔ x ^ 2 + y ^ 2 ≤ 1 ∧ 0 ≤ su3DeltoidPoly x y) ∧
      su3MatChar p q (Q * U * Q⁻¹) = su3MatChar p q U ∧
      su3MatChar p q (su3Diag θ₁ θ₂) = su3Char p q θ₁ θ₂ ∧
      su3MatChar 1 0 U = U.mat.trace ∧
      su3MatChar 0 1 U = star U.mat.trace :=
  ⟨BotgeAnalysisLean.SU3.trace_re_eq_three_iff U,
    BotgeAnalysisLean.SU3.exists_conj_su3Diag U,
    BotgeAnalysisLean.exists_su3_trace_iff_deltoid x y,
    BotgeAnalysisLean.su3MatChar_conj p q Q U,
    BotgeAnalysisLean.su3MatChar_su3Diag p q θ₁ θ₂,
    BotgeAnalysisLean.su3MatChar_one_zero U,
    BotgeAnalysisLean.su3MatChar_zero_one U⟩

/-- Label `thm:su3-bessel-fourier` (modified Bessel ODE and Turán log-concavity inequality). -/
theorem thm_su3_bessel_ode_turan (n : ℤ) (x : ℝ) (hx : 0 < x) :
    (x ^ 2 * deriv (deriv (besselI n)) x + x * deriv (besselI n) x -
        (x ^ 2 + (n : ℝ) ^ 2) * besselI n x = 0) ∧
      besselI (n - 1) x * besselI (n + 1) x < besselI n x ^ 2 :=
  ⟨BotgeAnalysisLean.besselI_ode n x, BotgeAnalysisLean.besselI_turan n hx⟩

/-- Label `thm:su3-weyl-characters` (exact `SU(3)` Parseval equality and uniform Boltzmann
expansion). -/
theorem thm_su3_parseval_expansion (β θ₁ θ₂ : ℝ) :
    (∑' r : ℕ × ℕ, su3CharCoeff r.1 r.2 β ^ 2 = su3PlaqZ (2 * β)) ∧
      Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) =
        ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 θ₁ θ₂ ∧
      TendstoUniformly
        (fun F : Finset (ℕ × ℕ) => fun p : ℝ × ℝ =>
          ∑ r ∈ F, (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 p.1 p.2)
        (fun p : ℝ × ℝ => Complex.exp ((β / 3 * su3CosTrace p.1 p.2 : ℝ) : ℂ))
        Filter.atTop :=
  ⟨BotgeAnalysisLean.su3_parseval_eq β, BotgeAnalysisLean.su3_boltzmann_char_expansion β θ₁ θ₂,
    BotgeAnalysisLean.su3_boltzmann_char_tendstoUniformly β⟩

/-- Label `thm:su3-weyl-bessel` (open-lattice Haar partition function factorization and matrix
Wilson-loop area law). -/
theorem thm_su3_haar_area_law (R T : ℕ) (β : ℝ) :
    su3HaarRectZ R T β = su3HaarPlaqZ β ^ (R * T) ∧
      su3HaarWilsonZ R T β = Real.exp (-β * ((R * T : ℕ) : ℝ)) * su3HaarRectZ R T β ∧
      (∫ U : LinkConfig R T,
          (1 / 3 : ℂ) * (rectWilsonLoop U).mat.trace * (Real.exp (-wilsonAction β U) : ℂ)
          ∂linkHaar R T) / (su3HaarWilsonZ R T β : ℂ) =
        (((su3HaarFundRatio β ^ (R * T)) : ℝ) : ℂ) :=
  ⟨BotgeAnalysisLean.su3HaarRectZ_eq_pow R T β,
    BotgeAnalysisLean.su3HaarWilsonZ_eq_mul_rectZ R T β,
    BotgeAnalysisLean.su3Haar_wilsonLoop_area_law R T β⟩

/-- Label `thm:su3-migdal-torus` (exact Casimir minimum and universal minimal-gap dominance across
strong, weak, and all 9 allowed certificate couplings). -/
theorem thm_su3_mass_gap_minimal :
    (∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
      irrepCasimir 1 0 < irrepCasimir p q) ∧
      (∀ {β : ℝ}, 0 < β → β ≤ 1 / 50 →
        ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
          su3CharRatio p q β < su3CharRatio 1 0 β ∧
            su3StringTension 1 0 β < su3StringTension p q β) ∧
      (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
        ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
          su3CharRatio p q β < su3CharRatio 1 0 β ∧
            su3StringTension 1 0 β < su3StringTension p q β) ∧
      (∀ c ∈ su3AllowedCouplings,
        let β : ℝ := (c.1 : ℝ) / (c.2 : ℝ)
        ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
          su3CharRatio p q β < su3CharRatio 1 0 β ∧
            su3StringTension 1 0 β < su3StringTension p q β) ∧
      (∀ c ∈ su3AllowedCouplings,
        let β : ℝ := (c.1 : ℝ) / (c.2 : ℝ)
        ∀ {L : ℕ}, 1 ≤ L →
          ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
            su3CylinderEig L p q β < su3CylinderEig L 1 0 β ∧
              su3MassGap L β < (L : ℝ) * su3StringTension p q β) :=
  ⟨fun _ _ => BotgeAnalysisLean.irrepCasimir_one_zero_strict_min,
    fun h0 h1 _ _ => BotgeAnalysisLean.su3_mass_gap_dominance_strong h0 h1,
    BotgeAnalysisLean.su3_mass_gap_dominance_weak,
    BotgeAnalysisLean.su3_mass_gap_dominance_allowed,
    BotgeAnalysisLean.su3_cylinder_mass_gap_minimal_allowed⟩

/-- Label `thm:su3-continuum-limit` (general strong-coupling scaling, continuum YM₂ torus
convergence and limit summability, and finite-torus Creutz ratio limit). -/
theorem thm_su3_continuum_ym2_strong (p q L R : ℕ) (hL : 1 ≤ L) {β τ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) :
    Tendsto (fun b : ℝ => su3CharRatio p q b / (b / 6) ^ (p + q))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 / ((irrepDim p q : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)))) ∧
      Tendsto (fun b : ℝ => su3StringTension p q b / su3StringTension 1 0 b)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((p + q : ℕ) : ℝ)) ∧
      Summable (fun r : ℕ × ℕ => Real.exp (-3 * irrepCasimir r.1 r.2 * τ)) ∧
      Tendsto (fun A : ℕ => su3TorusRatio A ((A : ℝ) / τ)) atTop
        (nhds (∑' r : ℕ × ℕ, Real.exp (-3 * irrepCasimir r.1 r.2 * τ))) ∧
      Tendsto (fun T' : ℕ => su3TorusCreutzRatio L R T' β) atTop
        (nhds ((L : ℝ) * su3StringTension 1 0 β)) ∧
      (∀ θ₁ θ₂ : ℝ,
        |(β / 3) * (3 - su3CosTrace θ₁ θ₂) - (β / 3) * su3QuadForm θ₁ θ₂| ≤
          2 * β * (|θ₁| + |θ₂|) ^ 3) ∧
      (∀ {a : ℝ}, 0 < a → ∀ θ₁ θ₂ : ℝ,
        Real.exp (-(β / 3) * su3QuadForm θ₁ θ₂) =
          (2 * Real.pi * a) *
            transferKernel a (Real.sqrt (β / (2 * a))) (θ₁ + θ₂) (θ₁ + θ₂) *
            transferKernel a (Real.sqrt (β / (6 * a))) (θ₁ - θ₂) (θ₁ - θ₂)) :=
  ⟨BotgeAnalysisLean.tendsto_su3CharRatio_strong_general p q,
    BotgeAnalysisLean.tendsto_su3StringTension_strong_div p q,
    by
      have hs := BotgeAnalysisLean.summable_ym2_torus_term (t := 3 * τ) (by positivity)
      simpa [mul_assoc, mul_comm, mul_left_comm, neg_mul] using hs,
    BotgeAnalysisLean.tendsto_su3TorusRatio_continuum_ym2 hτ,
    BotgeAnalysisLean.tendsto_su3TorusCreutzRatio hL hβ,
    fun θ₁ θ₂ => BotgeAnalysisLean.su3CartanWilsonAction_quad_approx hβ.le θ₁ θ₂,
    fun {a} ha θ₁ θ₂ => by
      rw [BotgeAnalysisLean.su3CartanGaussian_factor β θ₁ θ₂]
      unfold transferKernel
      have hsq1 : Real.sqrt (β / (2 * a)) ^ 2 = β / (2 * a) :=
        Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (β / (6 * a)) ^ 2 = β / (6 * a) :=
        Real.sq_sqrt (by positivity)
      have hpre : (2 * Real.pi * a) * ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
          (2 * Real.pi * a) ^ (-(1 / 2 : ℝ))) = 1 := by
        rw [← Real.rpow_add (by positivity), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
        field_simp [(by positivity : 0 < 2 * Real.pi * a).ne']
      have hexp1 : Real.exp (-((θ₁ + θ₂ - (θ₁ + θ₂)) ^ 2 / (2 * a) +
          a * Real.sqrt (β / (2 * a)) ^ 2 / 4 * ((θ₁ + θ₂) ^ 2 + (θ₁ + θ₂) ^ 2))) =
          Real.exp (-(β / 4) * (θ₁ + θ₂) ^ 2) := by
        rw [hsq1]; congr 1; field_simp [ha.ne']; ring
      have hexp2 : Real.exp (-((θ₁ - θ₂ - (θ₁ - θ₂)) ^ 2 / (2 * a) +
          a * Real.sqrt (β / (6 * a)) ^ 2 / 4 * ((θ₁ - θ₂) ^ 2 + (θ₁ - θ₂) ^ 2))) =
          Real.exp (-(β / 12) * (θ₁ - θ₂) ^ 2) := by
        rw [hsq2]; congr 1; field_simp [ha.ne']; ring
      calc
        Real.exp (-(β / 4) * (θ₁ + θ₂) ^ 2) * Real.exp (-(β / 12) * (θ₁ - θ₂) ^ 2)
            = 1 * (Real.exp (-(β / 4) * (θ₁ + θ₂) ^ 2) *
                Real.exp (-(β / 12) * (θ₁ - θ₂) ^ 2)) := (one_mul _).symm
        _ = ((2 * Real.pi * a) * ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
              (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)))) *
              (Real.exp (-((θ₁ + θ₂ - (θ₁ + θ₂)) ^ 2 / (2 * a) +
                  a * Real.sqrt (β / (2 * a)) ^ 2 / 4 * ((θ₁ + θ₂) ^ 2 + (θ₁ + θ₂) ^ 2))) *
                Real.exp (-((θ₁ - θ₂ - (θ₁ - θ₂)) ^ 2 / (2 * a) +
                  a * Real.sqrt (β / (6 * a)) ^ 2 / 4 * ((θ₁ - θ₂) ^ 2 + (θ₁ - θ₂) ^ 2)))) := by
              rw [hpre, hexp1, hexp2]
        _ = _ := by ring⟩

/-- Label `thm:su3-reflection-positivity` (strict PD kernels, complex/real multi-slice OS
reflection positivity, and self-adjoint positive gauge-invariant transfer operator `T_β`). -/
theorem thm_su3_os_reflection_transfer :
    (∀ {β : ℝ}, 0 < β → ∀ {n : ℕ} {U : Fin n → SU3}, Function.Injective U →
      ∀ {f : Fin n → ℝ}, f ≠ 0 →
        0 < ∑ i : Fin n, ∑ j : Fin n, f i * f j * su3TransferKernel β (U i) (U j)) ∧
      (∀ {β : ℝ}, 0 < β → ∀ {n L : ℕ} {U : Fin n → Fin L → SU3}, Function.Injective U →
        ∀ {f : Fin n → ℝ}, f ≠ 0 →
          0 < ∑ i : Fin n, ∑ j : Fin n,
            f i * f j * ∏ r : Fin L, su3TransferKernel β (U i r) (U j r)) ∧
      (∀ {L T : ℕ} {β : ℝ}, 0 ≤ β → ∀ {F : CylinderLinkConfig L T → ℂ}, Continuous F →
        0 ≤ (∫ U : ReflectConfig L T,
            F U.pos * star (F (reflectTheta U).pos) * (Real.exp (-reflectWilsonAction β U) : ℂ)
              ∂reflectHaar L T).re ∧
          (∫ U : ReflectConfig L T,
            F U.pos * star (F (reflectTheta U).pos) * (Real.exp (-reflectWilsonAction β U) : ℂ)
              ∂reflectHaar L T).im = 0) ∧
      (∀ {L T : ℕ} {β : ℝ}, 0 ≤ β → ∀ {F : CylinderLinkConfig L T → ℝ}, Continuous F →
        0 ≤ ∫ U : ReflectConfig L T,
          F U.pos * F (reflectTheta U).pos * Real.exp (-reflectWilsonAction β U)
            ∂reflectHaar L T) ∧
      (∀ (L : ℕ) (β : ℝ), IsSelfAdjoint (su3TransferOp L β)) ∧
      (∀ (L : ℕ) {β : ℝ}, 0 ≤ β → ∀ ψ : MeasureTheory.Lp ℂ 2 (rowHaar L),
        0 ≤ (inner ℂ ψ (su3TransferOp L β ψ)).re ∧
          (inner ℂ ψ (su3TransferOp L β ψ)).im = 0) ∧
      (∀ (L : ℕ) (β : ℝ) (g : Fin L → SU3) (ψ : MeasureTheory.Lp ℂ 2 (rowHaar L)),
        su3TransferOp L β (MeasureTheory.Lp.compMeasurePreserving (sliceGaugeAct g)
          (measurePreserving_sliceGaugeAct L g) ψ) = su3TransferOp L β ψ ∧
        MeasureTheory.Lp.compMeasurePreserving (sliceGaugeAct g)
          (measurePreserving_sliceGaugeAct L g) (su3TransferOp L β ψ) = su3TransferOp L β ψ) ∧
      (∀ {L : ℕ}, 0 < L → ∀ p q p' q' : ℕ,
        inner ℂ (polyakovCharLp (L := L) p q) (polyakovCharLp p' q') =
          if p = p' ∧ q = q' then 1 else 0) ∧
      (∀ {L : ℕ}, 0 < L → ∀ (p q : ℕ) (β : ℝ),
        su3TransferOp L β (polyakovCharLp p q) =
          (((su3PlaqZ β * su3CharRatio p q β) ^ L : ℝ) : ℂ) • polyakovCharLp p q) :=
  ⟨fun hβ _ _ hU _ hf => BotgeAnalysisLean.su3TransferKernel_strict_pd hβ hU hf,
    fun hβ _ _ _ hU _ hf => BotgeAnalysisLean.su3SpatialSlice_strict_pd hβ hU hf,
    fun hβ _ hF => BotgeAnalysisLean.su3_os_reflection_positivity hβ hF,
    fun hβ _ hF => BotgeAnalysisLean.su3_os_reflection_positivity_real hβ hF,
    BotgeAnalysisLean.su3TransferOp_isSelfAdjoint,
    fun L _ hβ ψ => BotgeAnalysisLean.su3TransferOp_pos_semidef L hβ ψ,
    fun L β g ψ => ⟨BotgeAnalysisLean.su3TransferOp_comp_gaugeAct L β g ψ,
      BotgeAnalysisLean.gaugeAct_comp_su3TransferOp L β g ψ⟩,
    fun hL => BotgeAnalysisLean.polyakovCharLp_orthonormal hL,
    fun hL => BotgeAnalysisLean.su3TransferOp_polyakovCharLp hL⟩

/-- Label `thm:su3-weyl-characters` (explicit finite-dimensional unitary irrep realization,
Schur matrix-entry orthogonality, character convolution, and handle self-gluing on `SU(3)`). -/
theorem thm_su3_unitary_irreps_convolution :
    (∀ p q : ℕ, Module.finrank ℂ (irrepSpace p q) = irrepDim p q) ∧
      (∀ p q : ℕ, su3IrrepMat p q 1 = 1) ∧
      (∀ (p q : ℕ) (U V : SU3),
        su3IrrepMat p q (U * V) = su3IrrepMat p q U * su3IrrepMat p q V) ∧
      (∀ (p q : ℕ) (U : SU3), (su3IrrepMat p q U)ᴴ * su3IrrepMat p q U = 1) ∧
      (∀ (p q : ℕ) (U : SU3), (su3IrrepMat p q U).trace = su3MatChar p q U) ∧
      (∀ (p₁ q₁ p₂ q₂ : ℕ) (i₁ i₂ : Fin (irrepDim p₁ q₁))
        (j₁ j₂ : Fin (irrepDim p₂ q₂)),
        ∫ U : SU3, su3IrrepMat p₁ q₁ U i₁ i₂ * star (su3IrrepMat p₂ q₂ U j₁ j₂)
          ∂su3Haar =
          if h : p₁ = p₂ ∧ q₁ = q₂ then
            if i₁ = Fin.cast (by rw [h.1, h.2]) j₁ ∧ i₂ = Fin.cast (by rw [h.1, h.2]) j₂
            then (1 : ℂ) / irrepDim p₁ q₁ else 0
          else 0) ∧
      (∀ (p₁ q₁ p₂ q₂ : ℕ) (A B : SU3),
        ∫ U : SU3, su3MatChar p₁ q₁ (A * U) * su3MatChar p₂ q₂ (U⁻¹ * B) ∂su3Haar =
          if p₁ = p₂ ∧ q₁ = q₂ then
            (1 : ℂ) / irrepDim p₁ q₁ * su3MatChar p₁ q₁ (A * B)
          else 0) ∧
      (∀ (p q : ℕ) (A B : SU3),
        ∫ U : SU3, su3MatChar p q (A * U * B * U⁻¹) ∂su3Haar =
          (1 : ℂ) / irrepDim p q * su3MatChar p q A * su3MatChar p q B) ∧
      (∀ (p q : ℕ) (W : Submodule ℂ (irrepSpace p q)),
        (∀ U : SU3, ∀ v ∈ W, irrepAction p q U v ∈ W) → W = ⊥ ∨ W = ⊤) :=
  ⟨BotgeAnalysisLean.irrepSpace_finrank,
    BotgeAnalysisLean.su3IrrepMat_one,
    BotgeAnalysisLean.su3IrrepMat_mul,
    BotgeAnalysisLean.su3IrrepMat_conjTranspose_mul_self,
    BotgeAnalysisLean.su3IrrepMat_trace,
    BotgeAnalysisLean.su3IrrepMat_orthogonality,
    BotgeAnalysisLean.su3_char_conv,
    BotgeAnalysisLean.su3_char_self_conv,
    BotgeAnalysisLean.su3Irrep_irreducible⟩

/-- Label `thm:su3-weyl-bessel` (Weyl integration formula on `SU(3)`, Haar-Weyl coefficient and
partition unification, and general-irrep `(p, q)` open-lattice matrix Wilson-loop area law). -/
theorem thm_su3_weyl_formula_unification :
    (∀ (f : SU3 → ℂ), Continuous f → (∀ Q U : SU3, f (Q * U * Q⁻¹) = f U) →
      ∫ U : SU3, f U ∂su3Haar =
        su3WeylIntegral (fun θ₁ θ₂ => f (su3Diag θ₁ θ₂))) ∧
      (∀ p q p' q' : ℕ,
        ∫ U : SU3, star (su3MatChar p q U) * su3MatChar p' q' U ∂su3Haar =
          if p = p' ∧ q = q' then 1 else 0) ∧
      (∀ (p q : ℕ) (β : ℝ), su3HaarCharCoeff p q β = su3CharCoeff p q β) ∧
      (∀ β : ℝ, su3HaarPlaqZ β = su3PlaqZ β) ∧
      (∀ β : ℝ, su3HaarFundRatio β = su3CharRatio 1 0 β) ∧
      (∀ (R T : ℕ) (β : ℝ), su3HaarRectZ R T β = su3RectPartition R T β) ∧
      (∀ (R T : ℕ) (β : ℝ),
        su3HaarWilsonZ R T β = Real.exp (-β * ((R * T : ℕ) : ℝ)) * su3PlaqZ β ^ (R * T)) ∧
      (∀ (p q R T : ℕ) (β : ℝ),
        (∫ U : LinkConfig R T,
            ((1 : ℂ) / (irrepDim p q : ℂ)) * su3MatChar p q (rectWilsonLoop U) *
              (Real.exp (-wilsonAction β U) : ℂ) ∂linkHaar R T) /
          (su3HaarWilsonZ R T β : ℂ) =
          (((su3CharRatio p q β ^ (R * T)) : ℝ) : ℂ)) ∧
      (∀ (p q R T : ℕ) {β : ℝ}, 0 < β →
        su3CharRatio p q β ^ (R * T) =
          Real.exp (-su3StringTension p q β * ((R * T : ℕ) : ℝ))) :=
  ⟨BotgeAnalysisLean.su3Haar_integral_eq_weyl,
    BotgeAnalysisLean.su3Haar_matChar_orthonormal,
    BotgeAnalysisLean.su3HaarCharCoeff_eq_su3CharCoeff,
    BotgeAnalysisLean.su3HaarPlaqZ_eq_su3PlaqZ,
    BotgeAnalysisLean.su3HaarFundRatio_eq_su3CharRatio,
    BotgeAnalysisLean.su3HaarRectZ_eq_su3RectPartition,
    fun R T β => by
      rw [BotgeAnalysisLean.su3HaarWilsonZ_eq_exp_mul_su3PlaqZ_pow, mul_pow, ← Real.exp_nat_mul]
      congr 2; ring,
    BotgeAnalysisLean.su3Haar_wilsonLoop_area_law_general,
    fun p q R T _ hβ =>
      (BotgeAnalysisLean.su3PlanarLoopRatio_eq_area_law (le_refl (R * T)) p q hβ).2⟩

/-- Label `thm:su3-migdal-torus` (direct periodic lattice Haar derivations: transfer
diagonalization on Polyakov characters, genus-1 torus `Z`, open-time cylinder `Z` and correlator,
torus fundamental Polyakov 2-point correlator, and genus-0 sphere `Z`). -/
theorem thm_su3_migdal_haar_derivation :
    (∀ {L : ℕ}, 0 < L → ∀ p q p' q' : ℕ,
      inner ℂ (polyakovCharLp (L := L) p q) (polyakovCharLp p' q') =
        if p = p' ∧ q = q' then 1 else 0) ∧
      (∀ {L : ℕ}, 0 < L → ∀ (p q : ℕ) (β : ℝ),
        su3TransferOp L β (polyakovCharLp p q) =
          (((su3PlaqZ β * su3CharRatio p q β) ^ L : ℝ) : ℂ) • polyakovCharLp p q) ∧
      (∀ {L T : ℕ}, 0 < L → 0 < T → ∀ β : ℝ,
        su3HaarTorusZ L T β = su3TorusZ (L * T) β) ∧
      (∀ {L T : ℕ}, 0 < L → 0 < T → ∀ β : ℝ,
        su3HaarTorusWilsonZ L T β =
          Real.exp (-β * ((L * T : ℕ) : ℝ)) * su3TorusZ (L * T) β) ∧
      (∀ {L T : ℕ}, 0 < L → ∀ β : ℝ, su3HaarCylinderZ L T β = su3PlaqZ β ^ (L * T)) ∧
      (∀ {L T : ℕ}, 0 < L → ∀ β : ℝ,
        su3HaarCylinderWilsonZ L T β =
          Real.exp (-β * ((L * T : ℕ) : ℝ)) * su3PlaqZ β ^ (L * T)) ∧
      (∀ {L T : ℕ}, 0 < L → ∀ (p q : ℕ) (β : ℝ),
        (∫ U : CylinderLinkConfig L T,
            star (su3MatChar p q (cylinderPolyakov U 0)) *
              su3MatChar p q (cylinderPolyakov U (Fin.last T)) *
              Real.exp (-cylinderWilsonAction β U) ∂cylinderHaar L T) /
            (su3HaarCylinderWilsonZ L T β : ℂ) =
          ((su3CharRatio p q β ^ (L * T) : ℝ) : ℂ)) ∧
      (∀ {L R T : ℕ}, 0 < L → ∀ (hT : 0 < T) (hRT : R < T), ∀ β : ℝ,
        (∫ U : TorusLinkConfig L T, (torusPolyakov U ⟨0, hT⟩).mat.trace *
            star ((torusPolyakov U ⟨R, hRT⟩).mat.trace) * (Real.exp ((β / 3) *
              ∑ r : Fin L, ∑ t : Fin T, (torusPlaquette U r t).mat.trace.re) : ℂ)
            ∂torusHaar L T) / (su3HaarTorusZ L T β : ℂ) =
          (su3TorusFundCorr L R T β : ℂ)) ∧
      (∀ {L R T : ℕ}, 0 < L → ∀ (hT : 0 < T) (hRT : R < T), ∀ β : ℝ,
        (∫ U : TorusLinkConfig L T,
            (torusPolyakov U ⟨0, hT⟩).mat.trace *
              star ((torusPolyakov U ⟨R, hRT⟩).mat.trace) *
              (Real.exp (-torusWilsonAction β U) : ℂ) ∂torusHaar L T) /
            (su3HaarTorusWilsonZ L T β : ℂ) =
          (su3TorusFundCorr L R T β : ℂ)) ∧
      (∀ {A : ℕ}, 1 ≤ A → ∀ β : ℝ,
        su3HaarSphereZ A β = su3PlaqZ β ^ A * su3SphereRatio A β) ∧
      (∀ {A : ℕ}, 1 ≤ A → ∀ β : ℝ,
        su3HaarSphereWilsonZ A β =
          Real.exp (-β * (A : ℝ)) * (su3PlaqZ β ^ A * su3SphereRatio A β)) :=
  ⟨fun hL => BotgeAnalysisLean.polyakovCharLp_orthonormal hL,
    fun hL => BotgeAnalysisLean.su3TransferOp_polyakovCharLp hL,
    fun hL hT => BotgeAnalysisLean.su3HaarTorusZ_eq_migdal hL hT,
    fun hL hT => BotgeAnalysisLean.su3HaarTorusWilsonZ_eq_migdal hL hT,
    fun hL => BotgeAnalysisLean.su3HaarCylinderZ_eq_pow hL,
    fun hL => BotgeAnalysisLean.su3HaarCylinderWilsonZ_eq_migdal hL,
    fun hL => BotgeAnalysisLean.su3HaarCylinder_polyakov_corr hL,
    fun hL hT hRT => BotgeAnalysisLean.su3HaarTorusFundCorr_eq_su3TorusFundCorr hL hT hRT,
    fun hL hT hRT => BotgeAnalysisLean.su3HaarTorusWilsonFundCorr_eq_su3TorusFundCorr hL hT hRT,
    fun hA => BotgeAnalysisLean.su3HaarSphereZ_eq_migdal hA,
    fun hA => BotgeAnalysisLean.su3HaarSphereWilsonZ_eq_migdal hA⟩

/-- Label `def:su3d-lattice`. -/
theorem def_su3d_lattice :
    (∀ {D : ℕ} {L : Fin D → ℕ} {β : ℝ}, 0 ≤ β → ∀ U : LinkConfigD D L,
        0 ≤ wilsonActionD β U) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (g : GaugeTransformD D L) (U : LinkConfigD D L)
          (p : PlaqD D L),
        plaquetteD (gaugeActD g U) p = g p.1 * plaquetteD U p * (g p.1)⁻¹) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (g : GaugeTransformD D L) (U : LinkConfigD D L),
        wilsonActionD β (gaugeActD g U) = wilsonActionD β U) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L) (R T : ℕ)
          (g : GaugeTransformD D L) (U : LinkConfigD D L),
        rectWilsonLoopD hD x₀ R T (gaugeActD g U) =
          g x₀ * rectWilsonLoopD hD x₀ R T U * (g x₀)⁻¹) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (μ : Fin D) (s : Fin (L μ))
          (U : LinkConfigD D L) (p : PlaqD D L),
        plaquetteD (centerSheetActDAt hω μ s U) p = plaquetteD U p) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (β : ℝ) (μ : Fin D)
          (s : Fin (L μ)) (U : LinkConfigD D L),
        wilsonActionD β (centerSheetActDAt hω μ s U) = wilsonActionD β U) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (x : SiteD D L) (μ : Fin D)
          (s : Fin (L μ)) (U : LinkConfigD D L),
        polyakovD x μ (centerSheetActDAt hω μ s U) = su3CenterElem hω * polyakovD x μ U) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (U : LinkConfigD D L) (x : SiteD D L) (μ ν ρ : Fin D),
        orientedPlaqD U x μ ν *
          (U (x, ν) * orientedPlaqD U (stepSucc x ν) μ ρ * (U (x, ν))⁻¹) *
          orientedPlaqD U x ν ρ *
          (U (x, ρ) * (orientedPlaqD U (stepSucc x ρ) μ ν)⁻¹ * (U (x, ρ))⁻¹) *
          (orientedPlaqD U x μ ρ)⁻¹ *
          (U (x, μ) * (orientedPlaqD U (stepSucc x μ) ν ρ)⁻¹ * (U (x, μ))⁻¹) = 1) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ}, (∀ α, 2 ≤ L α) → ∀ e : LinkD D L,
        (linkPlaqs e).card = 2 * (D - 1)) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ}, 2 ≤ D → ∀ p : PlaqD D L,
        (Finset.univ.filter (fun q : PlaqD D L => q ≠ p ∧ plaqSharesLink p q)).card ≤
          plaqMaxDeg D) :=
  ⟨fun hβ U => BotgeAnalysisLean.wilsonActionD_nonneg hβ U,
    fun g U p => BotgeAnalysisLean.plaquetteD_gaugeActD g U p,
    fun β g U => BotgeAnalysisLean.wilsonActionD_gaugeActD β g U,
    fun hD x₀ R T g U => BotgeAnalysisLean.rectWilsonLoopD_gaugeActD hD x₀ R T g U,
    fun hω μ s U p => BotgeAnalysisLean.plaquetteD_centerSheetActDAt hω μ s U p,
    fun hω β μ s U => BotgeAnalysisLean.wilsonActionD_centerSheetActDAt hω β μ s U,
    fun hω x μ s U => BotgeAnalysisLean.polyakovD_centerSheetActDAt hω x μ s U,
    fun U x μ ν ρ => BotgeAnalysisLean.su3d_bianchi_cube U x μ ν ρ,
    fun hL e => BotgeAnalysisLean.linkPlaqs_card_eq hL e,
    fun hD p => BotgeAnalysisLean.plaq_neighbors_card_le hD p⟩

/-- Label `thm:su3d-elitzur-center`. -/
theorem thm_su3d_elitzur_center :
    (∀ {D : ℕ} {L : Fin D → ℕ} (β : ℝ) {F : LinkConfigD D L → ℂ}, Continuous F →
        (∫ U : LinkConfigD D L,
          F U * (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L) =
        ∫ U : LinkConfigD D L,
          (∫ g : GaugeTransformD D L, F (gaugeActD g U) ∂gaugeHaarD D L) *
            (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (x : SiteD D L) (γ : List (Fin D × Bool)),
        pathEnd x γ ≠ x → ∀ {p q : ℕ}, (p ≠ 0 ∨ q ≠ 0) →
          ∀ i j : Fin (irrepDim p q),
          ∫ U : LinkConfigD D L,
            su3IrrepMat p q (pathHolonomyD U x γ) i j *
              (Real.exp (-wilsonActionD β U) : ℂ) ∂linkHaarD D L = 0) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (x : SiteD D L) (μ : Fin D),
        ∫ U : LinkConfigD D L,
          (polyakovD x μ U).mat.trace * (Real.exp (-wilsonActionD β U) : ℂ)
            ∂linkHaarD D L = 0) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (x₀ : SiteD D L) (μ : Fin D), 2 ≤ L μ → ∀ β h : ℝ,
        ‖su3dFieldExpectation (D := D) (L := L) β h
            (fun U => (1 / 3 : ℂ) * (U (x₀, μ)).mat.trace)‖ ≤
          Real.exp (4 * (D : ℝ) * |h|) - 1) :=
  ⟨by intro D L β F hF; exact BotgeAnalysisLean.su3d_gauge_averaging β hF,
    by intro D L β x γ hopen p q hpq i j
       exact BotgeAnalysisLean.su3d_open_path_irrep_expectation_zero β x γ hopen hpq i j,
    by intro D L β x μ; exact BotgeAnalysisLean.su3d_polyakov_expectation_zero β x μ,
    by intro D L x₀ μ hL β h; exact BotgeAnalysisLean.elitzur_external_field_bound x₀ μ hL β h⟩

/-- Label `thm:su3d-os-reflection`. -/
theorem thm_su3d_os_reflection :
    (∀ {d T : ℕ} {L_s : Fin d → ℕ} {β : ℝ}, 0 ≤ β →
        ∀ {F : CylinderConfigD d L_s T → ℂ}, Continuous F →
          0 ≤ (∫ U : ReflectConfigD d L_s T,
              F U.pos * star (F (reflectThetaD U).pos) *
                (Real.exp (-reflectWilsonActionD β U) : ℂ) ∂reflectHaarD d L_s T).re ∧
            (∫ U : ReflectConfigD d L_s T,
              F U.pos * star (F (reflectThetaD U).pos) *
                (Real.exp (-reflectWilsonActionD β U) : ℂ) ∂reflectHaarD d L_s T).im = 0) ∧
      (∀ (d : ℕ) (L_s : Fin d → ℕ) (β : ℝ),
        IsSelfAdjoint (su3dTransferOp d L_s β)) ∧
      (∀ (d : ℕ) (L_s : Fin d → ℕ) {β : ℝ}, 0 ≤ β →
        ∀ ψ : MeasureTheory.Lp ℂ 2 (linkHaarD d L_s),
          0 ≤ (@inner ℂ _ _ ψ (su3dTransferOp d L_s β ψ)).re ∧
            (@inner ℂ _ _ ψ (su3dTransferOp d L_s β ψ)).im = 0) ∧
      (∀ {d T : ℕ} (L_s : Fin d → ℕ) (β : ℝ),
        su3dPartitionZ (D := d + 1) (L := Fin.cons (T + 1) L_s) β =
          Real.exp (-β * ((T + 1 : ℕ) * Fintype.card (LinkD d L_s) : ℝ)) *
            su3dIterKernelTrace d L_s (T + 1) β) ∧
      (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          {T : H →L[ℂ] H}, IsSelfAdjoint T →
          (∀ φ : H, 0 ≤ (@inner ℂ _ _ φ (T φ)).re ∧ (@inner ℂ _ _ φ (T φ)).im = 0) →
          ∀ (ψ : H) (t : ℕ), 0 < osCorrelator T ψ t → 0 < osCorrelator T ψ (t + 1) →
            osEffectiveMass T ψ (t + 1) ≤ osEffectiveMass T ψ t) :=
  ⟨by intro d T L_s β hβ F hF; exact BotgeAnalysisLean.su3d_os_reflection_positivity hβ hF,
    BotgeAnalysisLean.su3dTransferOp_isSelfAdjoint,
    by intro d L_s β hβ ψ; exact BotgeAnalysisLean.su3dTransferOp_pos_semidef d L_s hβ ψ,
    by intro d T L_s β; exact BotgeAnalysisLean.su3d_torus_partition_eq_transfer_trace L_s β,
    by intro H _ _ _ T hsa hpos ψ t h0 h1
       exact BotgeAnalysisLean.osEffectiveMass_antitone hsa hpos ψ t h0 h1⟩

/-- Label `thm:kotecky-preiss`. -/
theorem thm_kotecky_preiss :
    (∀ {Γ : Type} [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat],
        (∀ a b, incompat a b → incompat b a) → (∀ γ, incompat γ γ) →
        ∀ (w a : Γ → ℝ) (Λ : Finset Γ), (∀ γ ∈ Λ, 0 ≤ a γ) →
          (∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ) →
          polymerZ incompat w Λ = Real.exp (∑' k : ℕ, clusterTerm incompat w Λ k) ∧
            0 < polymerZ incompat w Λ ∧
            |Real.log (polymerZ incompat w Λ)| ≤ ∑ γ ∈ Λ, |w γ| * Real.exp (a γ)) ∧
      (∀ {Γ : Type} [DecidableEq Γ] (incompat : Γ → Γ → Prop) [DecidableRel incompat],
        (∀ a b, incompat a b → incompat b a) → (∀ γ, incompat γ γ) →
        ∀ (w a : Γ → ℝ) (B Λ : Finset Γ), B ⊆ Λ → (∀ γ ∈ Λ, 0 ≤ a γ) →
          (∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ') ≤ a γ) →
          |Real.log (polymerZ incompat w Λ / polymerZ incompat w B)| ≤
            ∑ γ ∈ Λ \ B, |w γ| * Real.exp (a γ)) ∧
      (∀ {Γ : Type} (incompat : Γ → Γ → Prop) [DecidableRel incompat],
        (∀ a b, incompat a b → incompat b a) →
        ∀ (w a size : Γ → ℝ) (Λ : Finset Γ) (c D_min : ℝ)
          (hitsA : Γ → Prop) [DecidablePred hitsA],
          0 ≤ c → (∀ γ ∈ Λ, 0 ≤ a γ) →
          (∀ γ ∈ Λ,
            ∑ γ' ∈ Λ.filter (incompat γ), |w γ'| * Real.exp (a γ' + c * size γ') ≤ a γ) →
          ∑' k : ℕ, (1 / (((k + 1).factorial : ℕ) : ℝ)) *
            ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ =>
              (∃ i, hitsA (v i)) ∧ D_min ≤ ∑ i, size (v i)),
              |ursellCoeff incompat (fun i => (v i : Γ))| * ∏ i : Fin (k + 1), |w (v i)| ≤
            Real.exp (-c * D_min) *
              ∑ γ ∈ Λ.filter hitsA, |w γ| * Real.exp (a γ + c * size γ)) :=
  ⟨by intro Γ _ incompat _ hsymm hrefl w a Λ ha hkp
      exact ⟨BotgeAnalysisLean.polymerZ_eq_exp_clusterSum incompat hsymm hrefl w a Λ ha hkp,
        BotgeAnalysisLean.polymerZ_pos incompat hsymm hrefl w a Λ ha hkp,
        BotgeAnalysisLean.polymerZ_log_bound incompat hsymm hrefl w a Λ ha hkp⟩,
    by intro Γ _ incompat _ hsymm hrefl w a B Λ hBΛ ha hkp
       exact BotgeAnalysisLean.polymerZ_ratio_bound incompat hsymm hrefl w a B Λ hBΛ ha hkp,
    by intro Γ incompat _ hsymm w a size Λ c D_min hitsA _ hc ha hkpt
       exact (BotgeAnalysisLean.kotecky_preiss_connected_decay incompat hsymm w a size Λ c D_min
         hitsA hc ha hkpt).2⟩

open scoped Classical in
/-- Label `thm:su3d-polymer-convergence`. -/
theorem thm_su3d_polymer_convergence :
    (∀ {D : ℕ} {L : Fin D → ℕ}, (∀ α, 3 ≤ L α) →
        ∀ {P : Finset (PlaqD D L)}, P.Nonempty → NoDanglingLinks P → 6 ≤ P.card) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D),
        (∀ μ : Fin D, μ.1 ≠ 0 → 4 ≤ L μ) → ∀ s : Fin (L ⟨0, by omega⟩),
          ∀ {P : Finset (PlaqD D L)}, NoDanglingLinks P →
            (temporalSlabPlaqs (by omega) s P).Nonempty →
            4 ≤ (temporalSlabPlaqs (by omega) s P).card) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
          (Δ : ℕ), 0 < Δ →
          (∀ v : V, (Finset.univ.filter fun u : V => u ≠ v ∧ adj v u).card ≤ Δ) →
          ∀ (r : V) (n : ℕ),
            (Finset.univ.filter fun S : Finset V =>
              r ∈ S ∧ S.card = n + 1 ∧ IsConnectedOn adj S).card ≤
              (4 * Δ) ^ n) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ}, 2 ≤ D → ∀ [∀ μ, NeZero (L μ)]
          (B : Finset (PlaqD D L)) (q : ℝ),
        0 ≤ q → 5 * (plaqMaxDeg D : ℝ) * q ≤ 1 →
        ∑ S ∈ Finset.univ.filter (fun S : Finset (PlaqD D L) =>
            S.Nonempty ∧ (S ∩ B).Nonempty ∧ IsConnectedOn plaqSharesLink S),
          q ^ S.card ≤ (B.card : ℝ) * (5 * q)) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ}, 3 ≤ D → (∀ α, 3 ≤ L α) → ∀ {β : ℝ}, 0 ≤ β →
        5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β ≤ 1 →
        ∀ P ∈ closedPolymers D L,
          ∑ Q ∈ (closedPolymers D L).filter
              (plaqPolyIncompat (D := D) (L := L) P),
            |su3dPolymerActivity β Q| * Real.exp ((1 / 2 : ℝ) * (Q.1.card : ℝ)) ≤
          (1 / 2 : ℝ) * (P.1.card : ℝ)) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ}, 3 ≤ D → (∀ α, 3 ≤ L α) → ∀ {β : ℝ}, 0 ≤ β →
        5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β ≤ 1 →
        let Z_norm := (∫ U : LinkConfigD D L,
          Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ))
            ∂linkHaarD D L) / su3PlaqZ β ^ Fintype.card (PlaqD D L)
        0 < Z_norm ∧ |Real.log Z_norm| ≤ (Fintype.card (PlaqD D L) : ℝ) *
          (5120 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6)) :=
  ⟨by intro D L hL P hne hcl; exact BotgeAnalysisLean.closed_polymer_card_ge_six hL hne hcl,
    by intro D L hD hL s P hcl hne
       exact BotgeAnalysisLean.temporal_slab_card_ge_girth hD hL s hcl hne,
    by intro V _ _ adj _ Δ hΔ hdeg r n
       exact BotgeAnalysisLean.connected_card_le_four_mul_deg_pow adj Δ hΔ hdeg r n,
    by intro D L hD _ B q hq0 hq
       exact BotgeAnalysisLean.boundary_anchored_plaq_sum_le hD B q hq0 hq,
    by intro D L hD hL β hβ hkp; exact BotgeAnalysisLean.su3d_kotecky_preiss hD hL hβ hkp,
    by intro D L hD hL β hβ hkp
       exact BotgeAnalysisLean.su3d_free_energy_deviation_bound hD hL hβ hkp⟩

/-- Label `thm:su3d-area-law`. -/
theorem thm_su3d_area_law :
    (∀ {D : ℕ}, 2 ≤ D → ∀ {β : ℝ}, 0 < β →
        8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 →
        0 < su3dStringTensionLB D β) ∧
      (∀ {D : ℕ}, 2 ≤ D →
        Tendsto (su3dStringTensionLB D) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L) (R T : ℕ),
        R ≤ L ⟨1, by omega⟩ → 2 * T ≤ L ⟨0, by omega⟩ → ∀ (β : ℝ) (P : Finset (PlaqD D L)),
        (∫ U : LinkConfigD D L,
          (rectWilsonLoopD hD x₀ R T U).mat.trace.re *
            (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) ≠ 0 →
        R * T ≤ P.card) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L) (R : ℕ),
        2 * R ≤ L ⟨1, by omega⟩ → ∀ (β : ℝ) (P : Finset (PlaqD D L)),
        (∫ U : LinkConfigD D L,
          ((polyakovD x₀ ⟨0, by omega⟩ U).mat.trace *
            star (polyakovD (shiftSite x₀ ⟨1, by omega⟩ R) ⟨0, by omega⟩ U).mat.trace).re *
            (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) ≠ 0 →
        R * L ⟨0, by omega⟩ ≤ P.card) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D), (∀ α, 3 ≤ L α) →
        ∀ (x₀ : SiteD D L) (R T : ℕ), R ≤ L ⟨1, by omega⟩ → 2 * T ≤ L ⟨0, by omega⟩ →
          ∀ {β : ℝ}, 0 ≤ β → 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 →
          |(∫ U : LinkConfigD D L,
              (1 / 3 : ℝ) * (rectWilsonLoopD (by omega) x₀ R T U).mat.trace.re *
                Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
              su3dPartitionZ (D := D) (L := L) β| ≤
            Real.exp (3 * (D : ℝ) * ((R + T : ℕ) : ℝ)) *
              Real.exp (-su3dStringTensionLB D β * ((R * T : ℕ) : ℝ))) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D), (∀ α, 3 ≤ L α) →
        ∀ (x₀ : SiteD D L) {R T : ℕ}, 0 < R → 0 < T →
          R ≤ L ⟨1, by omega⟩ → 2 * T ≤ L ⟨0, by omega⟩ → ∀ {β : ℝ}, 0 ≤ β →
          8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 →
          (∫ U : LinkConfigD D L,
              (1 / 3 : ℝ) * (rectWilsonLoopD (by omega) x₀ R T U).mat.trace.re *
                Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
              su3dPartitionZ (D := D) (L := L) β ≠ 0 →
          su3dStringTensionLB D β -
              3 * (D : ℝ) * ((R + T : ℕ) : ℝ) / ((R * T : ℕ) : ℝ) ≤
            -Real.log |(∫ U : LinkConfigD D L,
              (1 / 3 : ℝ) * (rectWilsonLoopD (by omega) x₀ R T U).mat.trace.re *
                Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
              su3dPartitionZ (D := D) (L := L) β| / ((R * T : ℕ) : ℝ)) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D), (∀ α, 3 ≤ L α) →
        ∀ (x₀ : SiteD D L) (R : ℕ), 2 * R ≤ L ⟨1, by omega⟩ → ∀ {β : ℝ}, 0 ≤ β →
          8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 →
          |(∫ U : LinkConfigD D L,
              polyakovCorrObs (by omega) x₀ R U *
                Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
              su3dPartitionZ (D := D) (L := L) β| ≤
            Real.exp (3 * (D : ℝ) * (L ⟨0, by omega⟩ : ℝ)) *
              Real.exp (-su3dStringTensionLB D β * ((R * L ⟨0, by omega⟩ : ℕ) : ℝ))) ∧
      (∀ (L T : ℕ) (β : ℝ),
        su3dPartitionZ (D := 2) (L := ![L, T]) β =
          ∫ V : TorusLinkConfig L T, Real.exp (-torusWilsonAction β V) ∂torusHaar L T) ∧
      (∀ {D : ℕ}, 3 ≤ D →
        Tendsto (fun β : ℝ => su3dStringTensionLB D β / su3StringTension 1 0 β)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :=
  ⟨by intro D hD β hβ hstrong; exact BotgeAnalysisLean.su3dStringTensionLB_pos hD hβ hstrong,
    by intro D hD; exact BotgeAnalysisLean.tendsto_su3dStringTensionLB_atTop hD,
    by intro D L hD x₀ R T hR hT β P hne
       exact BotgeAnalysisLean.su3d_wilson_loop_minimal_area hD x₀ R T hR hT β P hne,
    by intro D L hD x₀ R hR β P hne
       exact BotgeAnalysisLean.su3d_polyakov_minimal_area hD x₀ R hR β P hne,
    by intro D L hD hL x₀ R T hR hT β hβ hstrong
       exact BotgeAnalysisLean.su3d_wilson_loop_area_law hD hL x₀ R T hR hT hβ hstrong,
    by intro D L hD hL x₀ R T hR0 hT0 hR hT β hβ hstrong hne
       exact BotgeAnalysisLean.su3d_effective_string_tension_lower_bound hD hL x₀ hR0 hT0 hR hT
         hβ hstrong hne,
    by intro D L hD hL x₀ R hR β hβ hstrong
       exact BotgeAnalysisLean.su3d_polyakov_correlator_area_law hD hL x₀ R hR hβ hstrong,
    by intro L T β; exact (BotgeAnalysisLean.su3d_dim2_equiv_torus L T β).2.2,
    by intro D hD; exact BotgeAnalysisLean.tendsto_su3d_stringTension_div_2d hD⟩

/-- Label `thm:su3d-glueball-gap`. -/
theorem thm_su3d_glueball_gap :
    (∀ {D : ℕ}, 3 ≤ D → ∀ {β : ℝ}, 0 < β →
        5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 →
        0 < su3dGlueballGapLB D β) ∧
      (∀ {D : ℕ}, 3 ≤ D →
        Tendsto (su3dGlueballGapLB D) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D), (∀ α, 4 ≤ L α) → ∀ {β : ℝ}, 0 ≤ β →
        5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 →
        ∀ p₁ p₂ : PlaqD D L, p₁.2.1.1 ≠ ⟨0, by omega⟩ → p₂.2.1.1 ≠ ⟨0, by omega⟩ →
          |su3dPlaqInvCorr₂ β p₁ p₂ - su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂| ≤
            Real.exp 1 * Real.exp (-su3dGlueballGapLB D β *
              (su3dTimeDist (L ⟨0, by omega⟩) (p₁.1 ⟨0, by omega⟩)
                (p₂.1 ⟨0, by omega⟩) : ℝ))) ∧
      (∀ (d : ℕ) (L_s : Fin d → ℕ) {β m C₀ : ℝ}, 0 ≤ β → 0 < C₀ →
        ∀ ψ : MeasureTheory.Lp ℂ 2 (linkHaarD d L_s),
          (∀ t : ℕ, 0 < osCorrelator (su3dTransferOp d L_s β) ψ t) →
          (∀ t : ℕ, osCorrelator (su3dTransferOp d L_s β) ψ t ≤ C₀ * Real.exp (-m * (t : ℝ))) →
          (∀ t : ℕ, m ≤ osEffectiveMass (su3dTransferOp d L_s β) ψ t) ∧
            osCorrelator (su3dTransferOp d L_s β) ψ 1 ≤
              Real.exp (-m) * osCorrelator (su3dTransferOp d L_s β) ψ 0) ∧
      (∀ {D : ℕ} {L : Fin D → ℕ} (A : LinkD D L → ℝ) (x : SiteD D L) {μ ν ρ : Fin D}
          (hμν : μ < ν) (hνρ : ν < ρ),
        (abelianCurvature A (stepSucc x ρ, ⟨(μ, ν), hμν⟩) -
          abelianCurvature A (x, ⟨(μ, ν), hμν⟩)) +
        (abelianCurvature A (x, ⟨(μ, ρ), hμν.trans hνρ⟩) -
          abelianCurvature A (stepSucc x ν, ⟨(μ, ρ), hμν.trans hνρ⟩)) +
        (abelianCurvature A (stepSucc x μ, ⟨(ν, ρ), hνρ⟩) -
          abelianCurvature A (x, ⟨(ν, ρ), hνρ⟩)) = 0) ∧
      (∀ θ₁ θ₂ : ℝ,
        |3 - (Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂)) -
            (θ₁ ^ 2 + θ₁ * θ₂ + θ₂ ^ 2)| ≤
          (1 / 24 : ℝ) * (θ₁ ^ 4 + θ₂ ^ 4 + (θ₁ + θ₂) ^ 4)) ∧
      (∀ (n : ℕ) {a : ℝ}, a ≠ 0 → ∀ φ : Fin n → ℝ,
        ∑ k ∈ Finset.range (n + 1), (zeroPad n φ (k + 1) - zeroPad n φ k) ^ 2 / (2 * a) =
          (a / 2) * dotProduct φ (laplacianMat n a *ᵥ φ)) :=
  ⟨by intro D hD β hβ hstrong; exact BotgeAnalysisLean.su3dGlueballGapLB_pos hD hβ hstrong,
    by intro D hD; exact BotgeAnalysisLean.tendsto_su3dGlueballGapLB_atTop hD,
    by intro D L hD hL β hβ hstrong p₁ p₂ hp₁ hp₂
       exact BotgeAnalysisLean.su3d_glueball_correlator_decay hD hL hβ hstrong p₁ p₂ hp₁ hp₂,
    by intro d L_s β m C₀ hβ hC₀ ψ hpos hdec
       exact BotgeAnalysisLean.su3d_os_effective_mass_ge_decay_rate d L_s hβ hC₀ ψ hpos hdec,
    by intro D L A x μ ν ρ hμν hνρ
       exact BotgeAnalysisLean.abelian_bianchi_cube A x hμν hνρ,
    by intro θ₁ θ₂; exact BotgeAnalysisLean.su3_diag_plaquette_quad_bound θ₁ θ₂,
    by intro n a ha φ; exact BotgeAnalysisLean.su3d_cartan_dirichlet_eq_laplacian n ha φ⟩

/-- Label `prop:su3d-certificate`. -/
theorem prop_su3d_certificate :
    su3dEvaluatedRows.length = 6 ∧
      ∀ r ∈ su3dEvaluatedRows,
        3 ≤ r.dim ∧ 0 < r.betaNum ∧ 0 < r.betaDen ∧
          let β : ℝ := (r.betaNum : ℝ) / (r.betaDen : ℝ)
          8 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 ∧
          5 * (plaqMaxDeg r.dim : ℝ) * Real.exp (1 / 2) * su3dEta β < 1 ∧
          0 < su3dStringTensionLB r.dim β ∧
          0 < su3dGlueballGapLB r.dim β ∧
          ((r.plaqZLo : ℝ) / 1000000 < su3PlaqZ β ∧ su3PlaqZ β < (r.plaqZHi : ℝ) / 1000000) ∧
          ((r.etaLo : ℝ) / 1000000 < su3dEta β ∧ su3dEta β < (r.etaHi : ℝ) / 1000000) ∧
          ((r.sigmaLBlo : ℝ) / 1000000 < su3dStringTensionLB r.dim β ∧
            su3dStringTensionLB r.dim β < (r.sigmaLBhi : ℝ) / 1000000) ∧
          ((r.massGapLBlo : ℝ) / 1000000 < su3dGlueballGapLB r.dim β ∧
            su3dGlueballGapLB r.dim β < (r.massGapLBhi : ℝ) / 1000000) :=
  BotgeAnalysisLean.prop_su3d_certificate

end

end BotgeAnalysisLean.Paper
