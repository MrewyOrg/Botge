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
public import BotgeAnalysisLean.ReflectionPositivity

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

end

end BotgeAnalysisLean.Paper
