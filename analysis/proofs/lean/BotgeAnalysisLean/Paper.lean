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
public import BotgeAnalysisLean.ModifiedBessel
public import BotgeAnalysisLean.ReflectionPositivity
public import BotgeAnalysisLean.SU3BesselPositivity
public import BotgeAnalysisLean.SU3CertBounds
public import BotgeAnalysisLean.SU3Continuum
public import BotgeAnalysisLean.SU3Gauge
public import BotgeAnalysisLean.SU3MigdalTorus
public import BotgeAnalysisLean.SU3ReflectionPositivity
public import BotgeAnalysisLean.SU3WeylIntegral

/-!
# Theorem-to-LaTeX Label Registry (`botge-analysis.tex`)

Thin theorem aliases mapping each formal definition and theorem in `BotgeAnalysisLean` to its
canonical LaTeX label in `analysis/docs/botge-analysis.tex`.
-/

namespace BotgeAnalysisLean.Paper

@[expose] public section

open Filter Matrix Topology

/-- Label `def:embedding`. -/
theorem def_embedding {α β : Type} [LinearOrder α] (hash : α → UInt64)
    (M : ℕ) (hM : 2 ≤ M) (i : Fin M) (id : α) (label₁ label₂ : β) :
    Function.Injective (orderKey hash) ∧
      (∀ z : α, (orderLt hash id z ↔ orderLt hash id z)) ∧
      orderKey hash (LabeledId.mk id label₁).id = orderKey hash (LabeledId.mk id label₂).id ∧
      (-2 ≤ gridCoord M i ∧ gridCoord M i ≤ 2) ∧
      (∀ a b : Fin M, a.1 < b.1 → gridCoord M a < gridCoord M b) ∧
      projectGrid M hM (gridCoord M i) = i ∧
      (∀ φ : ℝ, φ ≤ -2 → (projectGrid M hM φ).1 = 0) ∧
      (∀ φ : ℝ, 2 ≤ φ → (projectGrid M hM φ).1 = M - 1) :=
  BotgeAnalysisLean.def_embedding hash M hM i id label₁ label₂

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
theorem def_su3_embedding (M R T bN bD : ℕ) (hM : 2 ≤ M) (i : Fin M)
    (hAdm : SU3AdmissibleParams M R T bN bD) :
    R * T ≤ su3MaxPlaquettes ∧
      (-(1 / 2 : ℝ) ≤ su3TraceGrid M i ∧ su3TraceGrid M i ≤ 1) ∧
      (∀ a b : Fin M, a.1 < b.1 → su3TraceGrid M a < su3TraceGrid M b) ∧
      su3ProjectGrid M hM (su3TraceGrid M i) = i ∧
      (∀ w : ℝ, w ≤ -(1 / 2 : ℝ) → (su3ProjectGrid M hM w).1 = 0) ∧
      (∀ w : ℝ, 1 ≤ w → (su3ProjectGrid M hM w).1 = M - 1) :=
  BotgeAnalysisLean.def_su3_embedding M R T bN bD hM i hAdm

/-- Label `thm:su3-gauge-invariance`. -/
theorem thm_su3_gauge_invariance {R T : ℕ} (hR : 0 < R) {β : ℝ} (hβ : 0 ≤ β)
    (g : GaugeTransform R T) (U : LinkConfig R T) (r : Fin R) (t : Fin T) {ω : ℂ}
    (hω : ω ^ 3 = 1) :
    plaquette (gaugeAct g U) r t =
        g r.castSucc t.castSucc * plaquette U r t * (g r.castSucc t.castSucc)⁻¹ ∧
      wilsonAction β (gaugeAct g U) = wilsonAction β U ∧
      (rectWilsonLoop (gaugeAct g U)).mat.trace = (rectWilsonLoop U).mat.trace ∧
      su3CenterElem hω * U.horiz r t.castSucc = U.horiz r t.castSucc * su3CenterElem hω ∧
      wilsonAction β (centerSliceAct hω U) = wilsonAction β U ∧
      horizLine (centerSliceAct hω U) t.castSucc =
        su3CenterElem hω * horizLine U t.castSucc ∧
      (∀ r' t', (gaugeAct (axialGauge U) U).vert r' t' = 1) ∧
      0 ≤ wilsonAction β U :=
  BotgeAnalysisLean.thm_su3_gauge_invariance hR hβ g U r t hω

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
theorem thm_su3_weyl_bessel {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) {β : ℝ} (hβ : 0 < β)
    (R T : ℕ) :
    su3WeylIntegral (fun θ₁ θ₂ =>
        Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) =
        (su3CharCoeff p q β : ℂ) ∧
      su3CharCoeff p q β = su3CharCoeff q p β ∧
      su3PlaqZ 0 = 1 ∧
      0 < su3CharCoeff p q β ∧
      0 < su3CharRatio p q β ∧
      su3CharRatio p q β < 1 ∧
      0 < su3StringTension p q β ∧
      HasDerivAt su3PlaqZ (su3CharCoeff 1 0 β / 3) β ∧
      su3RectPartition R T β = su3PlaqZ β ^ (R * T) :=
  BotgeAnalysisLean.thm_su3_weyl_bessel hpq hβ R T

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

end

end BotgeAnalysisLean.Paper
